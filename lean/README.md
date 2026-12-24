# Lean 4 formalization

This project formalizes Theorem 1 of the paper in full (the value of `f_d(n)` and the sphere statement) and
Lemma 2 (`orth`, inequality and equality cases). Lemma 3 (`comp`) is proved in the form the
main proof needs. The conjecture of Section 6 is neither proved nor formalized.

The result covers the finite range `2d ≤ n ≤ (5d−3)/2`. It does not settle Erdős Problem 1085, which asks for an
estimate of `f_d(n)` in general.

- Lean `v4.36.0` (`lean-toolchain`) and Mathlib `v4.36.0`, with every revision fixed in `lake-manifest.json`.
- No `sorry`, `admit`, `native_decide` or added axiom. The final theorems depend only on `propext`,
  `Classical.choice` and `Quot.sound`. The full output is in `audit.expected.txt`.

## Main statement

```lean
theorem erdos_1085_main (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : (n : ℝ) ≤ (5 * d - 3) / 2) :
    (f d n : ℝ) = (n.choose 2 : ℝ) - 4 * n + 7 * d ∧
    (2 * (n : ℝ) ≤ 5 * d - 4 → ∀ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n →
      unitDistNum s = f d n → ∃ c : EuclideanSpace ℝ (Fin d),
        (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere c (1 / √2))
```

`f` and `unitDistNum` are the definitions of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).
`Statement.lean` restates the value using Mathlib notions only, with a direct count of ordered pairs.

## Reproduction

From this directory, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # new copy only: downloads the compiled Mathlib (about 7 GB on disk)
bash check.sh        # builds the project, prints the axioms and compares them with audit.expected.txt
```

It ends with `LEAN CHECK PASSED`. Lake warns that the whole of `Mathlib` is imported without the module system.
This affects build time only.

The compiled modules can also be replayed through the kernel, one at a time:

```sh
for m in Defs Orthogonal Components UpperBound LowerBound Main; do lake env leanchecker Erdos1085.$m; done
```

## Paper and Lean

| Paper | Lean |
| --- | --- |
| `n` distinct points of `ℝ^d` | `s : Finset (EuclideanSpace ℝ (Fin d))` with `s.card = n` |
| Number of pairs at distance exactly 1 | `unitDistNum s` |
| `f_d(n)` | `f d n`; the supremum is shown to be bounded in `unitDistNum_le_f` |
| **Theorem 1** | `erdos_1085_main` |
| "At least `d + 4j` pairs at distance different from 1" | no separate statement; immediate from `erdos_1085_band_upper` and `erdos_1085_band_lower` |
| Theorem 1, value only (ℕ without subtraction, ℤ, ℝ, as a maximum) | `erdos_1085_band`, `erdos_1085_band_int`, `erdos_1085_band_real`, `erdos_1085_band_isGreatest` |
| Theorem 1, upper and lower bounds | `erdos_1085_band_upper`, `erdos_1085_band_lower` |
| Theorem 1, sphere | `erdos_1085_sphere` |
| **Lemma 2**, inequality for all `n, r ≥ 0` | `orth_lemma` |
| **Lemma 2**, equality for `2r ≤ n ≤ 2r + 2⌊r/2⌋` | `orth_lemma_eq` |
| Section 2, Reduction | `reduce` |
| Section 3, matrix `M` | `distM` |
| **Lemma 3**, Step 1 (vertex cover) | `exists_cover` |
| **Lemma 3** | `comp_bound`, summed over components in `closed_bound` |
| Section 4, Case 1 | `sphere_of_ker`, `sphere_bound` |
| Section 4, Case 2 | `finrank_ker`, `sphere_or_bound` |
| `f_5(11) = 46` and the table `f_7(16) = 105, …, f_11(26) = 298` | the two `example`s at the end of `Main.lean` |

## Where the formal proofs differ from the paper

The statements are those of the paper. Some proofs are different, so Lean certifies the results but not every
step of the written proof.

1. **Counting.** Internal counts use ordered pairs (twice the edges). Parity replaces the edge-by-edge count in the
   cases `|T| = 5` of Section 2. In step (c), if some edge leaves `T`, the degree sum 18 and parity
   give `t(T) ≥ 10`. If none does, three pairwise orthogonal vectors of `T` give `s = 3`. This replaces the count of `x`.
2. **Case 1.** If `My = 0` and `∑ y_p ≠ 0`, the point `c = ∑ y_p p / ∑ y_p` satisfies `|p − c|² = 1/2` for every `p`.
   The unit vectors `√2 (p − c)` replace the Gram factorization of `M`, and the sphere statement follows at once.
3. **Case 2.** `ker M` contains every `x` with `∑ x_p = 0`, `∑ x_p p = 0` and `∑ x_p |p|² = 0`. These are `d + 2`
   linear equations, so `dim ker M ≥ n − d − 2`. This is the bound the paper takes from its inequality for `dim D`.
4. **Lemma 3.** Step 1 uses an orientation with the fewest vertices of odd in-degree in place of the spanning
   tree. If `S` is the vertex cover of Step 1, a kernel vector is determined by its coordinates in `S`, so `k ≤ #S`. If
   the bound failed, then `k = #S`, and each vertex of `S` would have at least three neighbours outside `S`. No
   eigenvalues are used. `comp_bound` assumes `ker M ⊂ 1^⊥` for the whole matrix. It does not assume `n_C ≥ 3`, and it
   concludes that `ker M_C = 0` or `2k_C ≤ e_C − 1`.

## Attribution

`unitDistNum` and `f` come from Formal Conjectures (`FormalConjecturesForMathlib/Geometry/Metric.lean`, revision
`1888ddd409b7063999cf825847611f92f786f481`, and `FormalConjectures/ErdosProblems/1085.lean`), Copyright 2025 The
Formal Conjectures Authors, Apache License 2.0 (`LICENSE-APACHE-2.0`). The rest of the Lean code in this directory is
under the MIT license of the package. The formalization was written by a Claude Opus 5.6 agent in Claude Code on 24 December 2026.
