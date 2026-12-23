# Exact unit-distance counts near the cross-polytope

Fernando Moreno Ruiz · 23 December 2026

The manuscript proves

    f_d(n) = n(n-1)/2 - 4n + 7d

for every integer d >= 3 and 2d <= n <= floor((5d-3)/2). Here f_d(n) is the maximum number of unordered pairs at distance exactly one among n distinct points of real d-dimensional space. Distances below one are allowed. Every extremal set is spherical with radius 1/sqrt(2) when 2n <= 5d-4.

The first exact value covered beyond the earlier note on n=2d+1 is f_7(16)=105. This preprint establishes a finite-cardinality part of Erdős Problem #1085. The general estimation problem remains open.

## Proof and antecedents

The key lemma states that n distinct unit vectors in real r-dimensional space have at least 4n-7r nonorthogonal pairs. Equality is attained for 2r <= n <= 2r+2 floor(r/2). Its proof uses induction, degree counts, and orthogonal complements. The passage to arbitrary point sets uses their squared-distance matrix and a bound on the kernel of each connected component of the graph of nonunit pairs. All inequalities are proved in the manuscript.

The earlier note by the same author proves f_d(2d+1)=2d²-4 for d >= 4 with a finite graph enumeration. The present theorem contains that result for d >= 5 and supplies further exact values. Dimension four is covered by Brass and van Wamelen. Swanepoel already determines the optimum among Lenz configurations for even d>=6 and every n in Proposition 9, and proves unrestricted optimality for sufficiently large n in Corollary 2. The contribution here is the unrestricted upper bound on the explicit small-cardinality interval. A completed literature audit dated 23 December 2026 found no antecedent covering the additional unrestricted exact values or the distinct-vector lemma. The manuscript claims novelty to the best of our knowledge, with exact comparisons and access limitations recorded in LITERATURE.md.

- Earlier note and reproducible code, https://github.com/f3rnandomoreno/erdos-1085-unit-distances-2d-plus-1
- Swanepoel, https://arxiv.org/abs/0707.0213
- Van Wamelen, Theorem 1, https://emis.de/ft/10958

## Reproduction

Run from this directory

    bash run_checks.sh

The checks require Python 3.8 or later and its standard library. The script writes fresh results in out/ and compares them with logs/. It ends with ALL CHECKS PASSED. The mathematical proofs stand independently of these supplementary checks.

The four main checks cover explicit extremal sets, boundary examples in Q(sqrt(5)), small exact tests of the two lemmas, and altered inputs that must be rejected. The independent verification in code/independent_check.py checks the constructions and the connected-graph covering inequality by a separate implementation.

Build the PDF from its source with Tectonic

    tectonic paper.tex --outdir .

Standard LaTeX with the packages listed in paper.tex can also compile the source. The supplied paper.pdf is the reviewed reading copy.

## Contents

- paper.pdf and paper.tex contain the statement, proof, examples and references.
- code/ contains the original exact-arithmetic checks and the independent checker.
- logs/ contains expected outputs.
- referee/README.md records the scope of the independent AI review.
- LITERATURE.md records the completed bibliographic assessment, primary-source comparisons, and access limitations.
- run_checks.sh executes the checks.
- LICENSE covers the text under CC BY 4.0 and the code under MIT.

## Preparation and review

The initial mathematical manuscript and original checks were produced by Claude agents in Claude Code. Codex agents reviewed the proof, checked nearby literature, prepared this edition and rehearsed the review using the package. Earlier model versions were not independently established for this edition. Fernando Moreno Ruiz has not verified the proof by hand. Human peer review and proof-assistant formalization remain pending.
