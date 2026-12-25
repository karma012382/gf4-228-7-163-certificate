# A linear [228,7,163] code over GF(4)

This package verifies a Halo2 zero-knowledge proof that there is a linear code over GF(4) of length 228, dimension 7 and minimum distance at least 163. The result holds under the correctness and soundness assumptions of the specified Halo2 implementation. The privacy of the code rests on the zero-knowledge property of the same proof system.

The package contains the proof, the verifier source and pinned dependencies. It does not contain a generator matrix, a codeword, a list of coordinates, a description of the code, a search routine, a proving key or a proof generator. The constraints are fixed by the public parameters (q, n, k, d) = (4, 228, 7, 163).

Priority claim: subject to the proof-system assumptions above, this is to our knowledge, as of 25 December 2026, the first linear [228,7,163] code over GF(4). The table of Grassl, consulted on 25 December 2026, gives 162 ≤ d ≤ 167 for linear [228,7,d] codes over GF(4). Released by KΛRMA Research. First public release: 25 December 2026 (UTC), [doi:10.5281/zenodo.25628269](https://doi.org/10.5281/zenodo.25628269).

## Independent check

Use a 64-bit system, Rust 1.88 or later, and Cargo. The package pins dependencies in Cargo.lock. Cargo fetches public crates unless cached. From this directory run

```
cargo test --locked --release
cargo run --locked --release --bin verify -- gf4code.proof --test
```

Both commands must exit successfully. The second prints `ACCEPT linear [228,7,d] code over GF(4) with d >= 163` and `10 negative checks passed`. These checks change, exchange, remove or append parts of the proof and require a rejection each time.

The verifier exits with 0 for an accepted proof, with 1 and the word `REJECT` for a rejected or unreadable file, and with 2 for wrong arguments. It recreates the commitment parameters and the verification key locally from the source. No key or claimed result is read from a file. There is no trusted setup.

A local run of the compiled verifier, including the ten negative checks, took about 2 seconds on a 12-core desktop (about 10 seconds of processor time) and less than 0.1 GiB of memory. Compilation has different requirements. `SHA256SUMS.txt` lists the other files of the package.

The proof is randomized and was generated with fresh randomness from the operating system. It is not bound to a date or an author.

## Statement

Let V be the seven-dimensional vector space over GF(4). A point is a one-dimensional subspace of V, and the hyperplane of a nonzero vector a is the set of x with a·x = a₀x₀ + … + a₆x₆ = 0. PG(6,4) has 5,461 points and 5,461 hyperplanes, and every hyperplane contains 1,365 points.

The circuit states: there are integers m_p ≥ 0, one for each point p, with sum 228, such that for every hyperplane H the sum of m_p over the points p in H is at most 65.

This gives the code. Choose a nonzero vector g_p in each point p and let G be the 7 × 228 matrix that has m_p columns equal to g_p. For a nonzero u in V, the word uG is zero exactly in the columns that lie in the hyperplane of u. So uG has at least 228 − 65 = 163 nonzero entries. In particular uG ≠ 0, so the rows of G are independent, and G generates a linear [228,7,d] code with d ≥ 163. Conversely, the columns of a generator matrix of any such code without zero coordinates give numbers m_p as above. The statement therefore says only that such a code exists.

Write GF(4) = GF(2)[w]/(w² + w + 1) and let the number a + 2b stand for a + bw. A vector x is written as the number x₀ + 4x₁ + … + 4⁶x₆. Each point is represented by its vector whose last nonzero coordinate is 1, and the points are numbered in increasing order of these numbers.

## Transform

Let Tr(x) = x + x² be the trace of GF(4) over GF(2). For a function f on V put F(a) = Σ_v f(v)·(−1)^Tr(a·v). Let f(v) = m_p for a nonzero vector v in the point p, and f(0) = 0. For t in GF(4) the sum of (−1)^Tr(ct) over the three nonzero c is 3 if t = 0 and −1 otherwise. Hence

- F(0) = 3·Σ m_p, and
- F(a) = 4·S(a) − Σ m_p for a ≠ 0, where S(a) is the sum of m_p over the points of the hyperplane of a.

The unit test `transform_counts_hyperplanes` checks both identities for an arbitrary public choice of the numbers m_p, with S(a) counted directly from the definition.

F is computed one coordinate at a time. Layer j, for j = 0, …, 6, divides the 16,384 vectors into the 4,096 groups {v + t·4ʲ : t = 0, 1, 2, 3} with coordinate j of v equal to 0. In each group it replaces the four values x₀, …, x₃ by y_b = Σ_t (−1)^Tr(bt)·x_t. Starting from f, the seventh layer is F.

## Circuit

The constraint field is the Pasta field Fp. GF(4) is used only to index vectors and to choose signs.

1. Row p, for each of the 5,461 points, holds a private multiplicity m_p and seven private bits c₀, …, c₆ with c(c−1) = 0 and m_p = Σ 2ⁱcᵢ. So 0 ≤ m_p ≤ 127.
2. Each of the rows 0 to 7,167 holds four groups of the transform, with four input cells, four output cells and the four constraints y_b = Σ_t (−1)^Tr(bt)·x_t each. Layer j uses rows 1,024j to 1,024j + 1,023.
3. Copy constraints feed the inputs of layer 0 with the multiplicity of the point of each nonzero vector and with the constant 0 at the zero vector, and the inputs of each later layer with the outputs of the previous one. The output at a = 0 of the last layer is tied to the constant 684 = 3·228. Every row p also holds a copy of the output F(a) for the vector a that represents point p. There are 120,150 copy constraints.
4. Row p holds seven private bits b₀, …, b₆ with b(b−1) = 0 and F(a) + 4·Σ 2ⁱbᵢ = 32, where 32 = 4·65 − 228.

Fixed selectors enable these constraints on the intended rows only. The circuit uses 7,168 of 8,192 rows, 48 private columns and constraints of degree three. There is no public input, because the whole statement is part of the circuit.

All values that occur are integers of absolute value at most 3·127·5,461 < 2²¹, far below the order of Fp, so every constraint holds as an equation of integers. By step 3, F(0) = 684 gives Σ m_p = 228, so F(a) = 4·S(a) − 228. Step 4 then gives S(a) = 65 − Σ 2ⁱbᵢ ≤ 65 for every hyperplane. Conversely, the multiplicities of the columns of such a code, with the values of the transform and the bits of 65 − S(a), satisfy the circuit.

## Consequence

The lower bound for linear [228,7,d] codes over GF(4) rises from 162 to 163. Puncturing gives [227,7,162] and extension gives [229,7,163], which are known. Within the table range n = 201, …, 256 and k = 1, …, 20, the usual derivations from this code (puncturing, extension, subcodes, shortening) improve no other entry. The upper bound 167 of the table is unchanged, and no optimality is asserted.

[M. Grassl, Bounds on the minimum distance of linear codes and quantum codes](https://www.codetables.de/BKLC/BKLC.php?q=4&n=228&k=7), consulted on 25 December 2026.

[Halo2 project](https://github.com/zcash/halo2)
