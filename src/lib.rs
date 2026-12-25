//! The public statement "there is a linear [228,7,d] code over GF(4) with
//! d >= 163" as a Halo2 circuit, and the check of a proof of it.

use ff::Field;
use halo2_proofs::{
    circuit::{Cell, Layouter, SimpleFloorPlanner, Value},
    pasta::{EqAffine, Fp},
    plonk::{
        keygen_vk, verify_proof, Advice, Circuit, Column, ConstraintSystem, Error, Expression,
        Fixed, SingleVerifier, VerifyingKey,
    },
    poly::{commitment::Params, Rotation},
    transcript::{Blake2bRead, Challenge255},
};

pub mod geometry;
use geometry::{
    butterflies, point_numbers, points, sign, BITS, BOUND, DIM, LENGTH, POINTS, VECTORS,
};

/// The circuit has 2^K rows.
pub const K: u32 = 13;
/// Butterflies per row.
pub const SLOTS: usize = 4;
/// Rows of one layer of the transform.
pub const LAYER_ROWS: usize = VECTORS / 4 / SLOTS;
/// Rows used by the transform.
pub const ROWS: usize = DIM * LAYER_ROWS;
/// Value of the transform at a = 0: every column is counted for its three nonzero multiples.
pub const TOTAL: u64 = 3 * LENGTH;
/// Value of the transform at a hyperplane with BOUND columns: 4 BOUND - LENGTH.
pub const LIMIT: u64 = 4 * BOUND - LENGTH;

const _: () = assert!(LAYER_ROWS * SLOTS * 4 == VECTORS && POINTS <= ROWS);

/// The cells that carry values. The verifier never knows any of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// The multiplicity of point number p.
    Multiplicity(usize),
    /// Bit i of the multiplicity of point number p.
    MultiplicityBit(usize, usize),
    /// The value of layer j (0 to DIM) of the transform at vector v.
    Layer(usize, usize),
    /// Bit i of the slack BOUND - S(a) for the hyperplane of point number a.
    SlackBit(usize, usize),
}

#[derive(Clone, Debug)]
pub struct Config {
    pub input: [[Column<Advice>; 4]; SLOTS],
    pub output: [[Column<Advice>; 4]; SLOTS],
    pub multiplicity: Column<Advice>,
    pub multiplicity_bit: [Column<Advice>; BITS],
    pub transform: Column<Advice>,
    pub slack_bit: [Column<Advice>; BITS],
    pub point_row: Column<Fixed>,
    pub butterfly_row: Column<Fixed>,
    pub constant: Column<Fixed>,
}

/// The public statement. It carries no values.
#[derive(Clone, Copy, Default)]
pub struct Statement;

impl Circuit<Fp> for Statement {
    type Config = Config;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Config {
        configure(meta)
    }

    fn synthesize(&self, config: Config, mut layouter: impl Layouter<Fp>) -> Result<(), Error> {
        lay_out(&config, &mut layouter, &|_| Value::unknown())
    }
}

fn bits(c: Vec<Expression<Fp>>) -> Expression<Fp> {
    c.into_iter()
        .enumerate()
        .fold(Expression::Constant(Fp::ZERO), |s, (i, b)| {
            s + b * Fp::from(1 << i)
        })
}

/// Columns and constraints. Shared by every circuit with the same verification key.
pub fn configure(meta: &mut ConstraintSystem<Fp>) -> Config {
    let mut equal = || {
        let c = meta.advice_column();
        meta.enable_equality(c);
        c
    };
    let input = std::array::from_fn(|_| std::array::from_fn(|_| equal()));
    let output = std::array::from_fn(|_| std::array::from_fn(|_| equal()));
    let multiplicity = equal();
    let transform = equal();
    let multiplicity_bit = std::array::from_fn(|_| meta.advice_column());
    let slack_bit = std::array::from_fn(|_| meta.advice_column());
    let point_row = meta.fixed_column();
    let butterfly_row = meta.fixed_column();
    let constant = meta.fixed_column();
    meta.enable_constant(constant);
    let one = Expression::Constant(Fp::ONE);

    meta.create_gate("a multiplicity is a 7-bit number", |m| {
        let on = m.query_fixed(point_row);
        let c: Vec<_> = multiplicity_bit
            .iter()
            .map(|&col| m.query_advice(col, Rotation::cur()))
            .collect();
        let mut r: Vec<_> = c
            .iter()
            .map(|b| on.clone() * b.clone() * (b.clone() - one.clone()))
            .collect();
        r.push(on * (m.query_advice(multiplicity, Rotation::cur()) - bits(c)));
        r
    });

    meta.create_gate("one butterfly of the transform", |m| {
        let on = m.query_fixed(butterfly_row);
        let mut r = Vec::new();
        for s in 0..SLOTS {
            let x: Vec<_> = input[s]
                .iter()
                .map(|&col| m.query_advice(col, Rotation::cur()))
                .collect();
            for b in 0..4 {
                let y = m.query_advice(output[s][b], Rotation::cur());
                let sum = (0..4).fold(Expression::Constant(Fp::ZERO), |acc, t| {
                    if sign(b, t) > 0 {
                        acc + x[t].clone()
                    } else {
                        acc - x[t].clone()
                    }
                });
                r.push(on.clone() * (y - sum));
            }
        }
        r
    });

    meta.create_gate("a hyperplane holds at most 65 columns", |m| {
        let on = m.query_fixed(point_row);
        let c: Vec<_> = slack_bit
            .iter()
            .map(|&col| m.query_advice(col, Rotation::cur()))
            .collect();
        let mut r: Vec<_> = c
            .iter()
            .map(|b| on.clone() * b.clone() * (b.clone() - one.clone()))
            .collect();
        let f = m.query_advice(transform, Rotation::cur());
        r.push(on * (f + bits(c) * Fp::from(4) - Expression::Constant(Fp::from(LIMIT))));
        r
    });

    Config {
        input,
        output,
        multiplicity,
        multiplicity_bit,
        transform,
        slack_bit,
        point_row,
        butterfly_row,
        constant,
    }
}

/// Places every cell, fixed value and copy constraint. The values of the cells
/// come from `value`; the public statement passes unknown values.
pub fn lay_out(
    config: &Config,
    layouter: &mut impl Layouter<Fp>,
    value: &dyn Fn(Slot) -> Value<Fp>,
) -> Result<(), Error> {
    let number = point_numbers();
    let point: Vec<usize> = points().collect();
    layouter.assign_region(
        || "certificate",
        |mut region| {
            let on = || Value::known(Fp::ONE);
            // Row p: multiplicity of point p, its bits, and the bound for the hyperplane of point p.
            let mut multiplicity = Vec::with_capacity(POINTS);
            let mut transform = Vec::with_capacity(POINTS);
            for p in 0..POINTS {
                region.assign_fixed(|| "point row", config.point_row, p, on)?;
                let m = region.assign_advice(
                    || "m",
                    config.multiplicity,
                    p,
                    || value(Slot::Multiplicity(p)),
                )?;
                multiplicity.push(m.cell());
                for i in 0..BITS {
                    region.assign_advice(
                        || "m bit",
                        config.multiplicity_bit[i],
                        p,
                        || value(Slot::MultiplicityBit(p, i)),
                    )?;
                }
                let f = region.assign_advice(
                    || "F",
                    config.transform,
                    p,
                    || value(Slot::Layer(DIM, point[p])),
                )?;
                transform.push(f.cell());
                for i in 0..BITS {
                    region.assign_advice(
                        || "slack bit",
                        config.slack_bit[i],
                        p,
                        || value(Slot::SlackBit(p, i)),
                    )?;
                }
            }
            // Layer j occupies rows j LAYER_ROWS to (j + 1) LAYER_ROWS - 1.
            let mut last: Vec<Option<Cell>> = vec![None; VECTORS];
            for j in 0..DIM {
                let mut next: Vec<Option<Cell>> = vec![None; VECTORS];
                for (k, group) in butterflies(j).enumerate() {
                    let (row, s) = (j * LAYER_ROWS + k / SLOTS, k % SLOTS);
                    if s == 0 {
                        region.assign_fixed(|| "butterfly row", config.butterfly_row, row, on)?;
                    }
                    for (t, &v) in group.iter().enumerate() {
                        let x = region.assign_advice(
                            || "in",
                            config.input[s][t],
                            row,
                            || value(Slot::Layer(j, v)),
                        )?;
                        match (j, number[v]) {
                            (0, Some(p)) => region.constrain_equal(multiplicity[p], x.cell())?,
                            (0, None) => region.constrain_constant(x.cell(), Fp::ZERO)?,
                            _ => region
                                .constrain_equal(last[v].expect("previous layer"), x.cell())?,
                        }
                        let y = region.assign_advice(
                            || "out",
                            config.output[s][t],
                            row,
                            || value(Slot::Layer(j + 1, v)),
                        )?;
                        next[v] = Some(y.cell());
                    }
                }
                last = next;
            }
            region.constrain_constant(last[0].expect("F(0)"), Fp::from(TOTAL))?;
            for (p, &a) in point.iter().enumerate() {
                region.constrain_equal(last[a].expect("F(a)"), transform[p])?;
            }
            Ok(())
        },
    )
}

/// Commitment parameters and verification key, both recomputed from public data.
pub fn setup() -> (Params<EqAffine>, VerifyingKey<EqAffine>) {
    let params = Params::new(K);
    let vk = keygen_vk(&params, &Statement).expect("the statement fits the domain");
    (params, vk)
}

/// Accepts exactly the byte strings that are a complete valid proof.
pub fn check(params: &Params<EqAffine>, vk: &VerifyingKey<EqAffine>, proof: &[u8]) -> bool {
    let mut rest = proof;
    let mut transcript = Blake2bRead::<_, _, Challenge255<_>>::init(&mut rest);
    let strategy = SingleVerifier::new(params);
    verify_proof(params, vk, strategy, &[&[]], &mut transcript).is_ok() && rest.is_empty()
}

/// Altered copies of a proof. None of them may be accepted.
pub fn altered(proof: &[u8]) -> Vec<(&'static str, Vec<u8>)> {
    let n = proof.len();
    let flip = |k: usize| {
        let mut p = proof.to_vec();
        p[k] ^= 1;
        p
    };
    let mut swapped = proof.to_vec();
    swapped[..64].rotate_left(32);
    vec![
        ("first byte changed", flip(0)),
        ("byte at one quarter changed", flip(n / 4)),
        ("middle byte changed", flip(n / 2)),
        ("byte at three quarters changed", flip(n / 4 * 3)),
        ("last byte changed", flip(n - 1)),
        ("first two elements exchanged", swapped),
        ("last byte removed", proof[..n - 1].to_vec()),
        ("last element removed", proof[..n - 32].to_vec()),
        ("one byte appended", [proof, &[0]].concat()),
        ("empty", vec![]),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With 0 <= S <= LENGTH the slack BOUND - S has a 7-bit form exactly when S <= BOUND,
    /// and F = 4 S - LENGTH turns the bound gate into F + 4 (BOUND - S) = LIMIT.
    #[test]
    fn slack() {
        for s in 0..=LENGTH as i64 {
            let r = BOUND as i64 - s;
            assert_eq!((0..1 << BITS).contains(&r), s <= BOUND as i64);
            assert_eq!(4 * s - LENGTH as i64 + 4 * r, LIMIT as i64);
        }
        assert_eq!(geometry::DISTANCE, 163);
    }
}
