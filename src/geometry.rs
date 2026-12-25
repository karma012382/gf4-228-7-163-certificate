//! GF(4), the vectors of GF(4)^7, the points of PG(6,4) and the order of the
//! Walsh transform used by the circuit.

/// Dimension of the code and of the vector space.
pub const DIM: usize = 7;
/// Number of vectors of GF(4)^7.
pub const VECTORS: usize = 1 << (2 * DIM);
/// Number of points of PG(6,4). It is also the number of hyperplanes.
pub const POINTS: usize = (VECTORS - 1) / 3;
/// Length of the code.
pub const LENGTH: u64 = 228;
/// Largest number of columns, counted with multiplicity, on one hyperplane.
pub const BOUND: u64 = 65;
/// The certified lower bound on the minimum distance.
pub const DISTANCE: u64 = LENGTH - BOUND;
/// Bits of a multiplicity and of a slack value.
pub const BITS: usize = 7;

/// Addition in GF(4) = GF(2)[w]/(w^2 + w + 1). The element a + bw is the number a + 2b.
pub fn add(x: usize, y: usize) -> usize {
    x ^ y
}

/// Multiplication in GF(4), from (a + bw)(c + dw) = ac + bd + (ad + bc + bd)w.
pub fn mul(x: usize, y: usize) -> usize {
    let (a, b, c, d) = (x & 1, x >> 1 & 1, y & 1, y >> 1 & 1);
    (a & c ^ b & d) | (a & d ^ b & c ^ b & d) << 1
}

/// The absolute trace x + x^2 of GF(4) over GF(2). Its value is 0 or 1.
pub fn trace(x: usize) -> usize {
    add(x, mul(x, x))
}

/// The sign (-1)^Tr(bt).
pub fn sign(b: usize, t: usize) -> i64 {
    1 - 2 * trace(mul(b, t)) as i64
}

/// The vector with number v has coordinate i equal to the base-4 digit i of v.
pub fn coordinate(v: usize, i: usize) -> usize {
    v >> (2 * i) & 3
}

/// The vector c v.
pub fn scale(c: usize, v: usize) -> usize {
    (0..DIM).fold(0, |s, i| s | mul(c, coordinate(v, i)) << (2 * i))
}

/// The bilinear form a_0 v_0 + ... + a_6 v_6.
pub fn dot(a: usize, v: usize) -> usize {
    (0..DIM).fold(0, |s, i| add(s, mul(coordinate(a, i), coordinate(v, i))))
}

/// The representative of the point spanned by v: the multiple of v whose last
/// nonzero coordinate is 1. None for the zero vector.
pub fn normal(v: usize) -> Option<usize> {
    let top = (0..DIM).rev().find(|&i| coordinate(v, i) != 0)?;
    Some(scale([0, 1, 3, 2][coordinate(v, top)], v))
}

/// The representatives of the points of PG(6,4) in increasing order.
pub fn points() -> impl Iterator<Item = usize> {
    (1..VECTORS).filter(|&v| normal(v) == Some(v))
}

/// For every vector the number of its point in the order of `points`.
pub fn point_numbers() -> Vec<Option<usize>> {
    let mut number = vec![None; VECTORS];
    for (n, p) in points().enumerate() {
        number[p] = Some(n);
    }
    (0..VECTORS)
        .map(|v| normal(v).and_then(|p| number[p]))
        .collect()
}

/// The butterflies of layer j < DIM: for each vector v with coordinate j equal
/// to 0, in increasing order, the four vectors v + t 4^j for t = 0, 1, 2, 3.
pub fn butterflies(j: usize) -> impl Iterator<Item = [usize; 4]> {
    (0..VECTORS)
        .filter(move |&v| coordinate(v, j) == 0)
        .map(move |v| std::array::from_fn(|t| v | t << (2 * j)))
}

/// All layers of the transform of f. Layer 0 is f. Layer j + 1 replaces in
/// each butterfly of layer j the four values x_t by y_b = sum_t (-1)^Tr(bt) x_t.
/// The last layer is F(a) = sum_v f(v) (-1)^Tr(a.v).
pub fn layers(f: &[i64]) -> Vec<Vec<i64>> {
    assert_eq!(f.len(), VECTORS);
    let mut out = vec![f.to_vec()];
    for j in 0..DIM {
        let x = &out[j];
        let mut y = vec![0; VECTORS];
        for g in butterflies(j) {
            for b in 0..4 {
                y[g[b]] = (0..4).map(|t| sign(b, t) * x[g[t]]).sum();
            }
        }
        out.push(y);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field() {
        let inverse = |x| (1..4).find(|&y| mul(x, y) == 1);
        for x in 0..4 {
            assert_eq!(mul(1, x), x);
            assert!(x == 0 || inverse(x).is_some());
            assert!(trace(x) < 2);
            for y in 0..4 {
                assert_eq!(mul(x, y), mul(y, x));
                for z in 0..4 {
                    assert_eq!(mul(mul(x, y), z), mul(x, mul(y, z)));
                    assert_eq!(mul(x, add(y, z)), add(mul(x, y), mul(x, z)));
                }
            }
        }
        assert_eq!(mul(2, 2), 3);
        assert_eq!((0..4).map(trace).collect::<Vec<_>>(), [0, 0, 1, 1]);
    }

    #[test]
    fn signs_form_a_hadamard_matrix() {
        for b in 0..4 {
            for c in 0..4 {
                let s: i64 = (0..4).map(|t| sign(b, t) * sign(c, t)).sum();
                assert_eq!(s, if b == c { 4 } else { 0 });
            }
        }
    }

    #[test]
    fn points_of_pg64() {
        let p: Vec<usize> = points().collect();
        assert_eq!(p.len(), POINTS);
        let number = point_numbers();
        let mut seen = vec![0; POINTS];
        for v in 1..VECTORS {
            let n = number[v].unwrap();
            seen[n] += 1;
            assert!((1..4).filter(|&c| scale(c, p[n]) == v).count() == 1);
        }
        assert!(seen.iter().all(|&s| s == 3) && number[0].is_none());
    }

    #[test]
    fn butterflies_partition_every_layer() {
        for j in 0..DIM {
            let mut seen = vec![false; VECTORS];
            for g in butterflies(j) {
                for v in g {
                    assert!(!seen[v]);
                    seen[v] = true;
                }
            }
            assert!(seen.iter().all(|&s| s));
        }
    }

    /// 4 S(a) = n + F(a) for a multiset of points with n elements, where S(a)
    /// counts the elements on the hyperplane a.x = 0 and F is the transform of
    /// the function that gives each nonzero vector the multiplicity of its point.
    /// Checked for an arbitrary public multiset, directly from the definitions.
    #[test]
    fn transform_counts_hyperplanes() {
        let p: Vec<usize> = points().collect();
        let m: Vec<i64> = (0..POINTS as i64)
            .map(|i| (13 * i * i + 5 * i + 1) % 4)
            .collect();
        let n: i64 = m.iter().sum();
        let number = point_numbers();
        let f: Vec<i64> = (0..VECTORS)
            .map(|v| number[v].map_or(0, |k| m[k]))
            .collect();
        let big = layers(&f);
        let last = &big[DIM];
        assert_eq!(last[0], 3 * n);
        for &a in &p {
            let s: i64 = (0..POINTS)
                .filter(|&k| dot(a, p[k]) == 0)
                .map(|k| m[k])
                .sum();
            assert_eq!(4 * s, n + last[a]);
        }
        // Integer sizes stay far below the order of the constraint field.
        let peak = big.iter().flatten().map(|x| x.abs()).max().unwrap();
        assert!(peak <= 3 * n);
    }
}
