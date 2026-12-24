# Verification record

## Mathematical review

Two independent Codex sessions reconstructed the mathematical proof on 23 December 2026. The original source had SHA-256 `e682fc169f68822e4c22fa002d1ff4f05ee0b2f1ea19eb61ccff7378032b559c`. The first publication edition had SHA-256 `371e8b3a58f0af306176628a3ae638e2aa53caa6dcb31ea8448f85db72f644e2`.

No mathematical error was found in the vector lemma, component lemma, exact formula for integers d>=3 and 2d<=n<=floor((5d-3)/2), or the conclusion that every extremal set is spherical when additionally 2n<=5d-4. Sections 2 through 4 containing the proof are unchanged in the final bibliographic edition.

The second kernel case gives e>=2n-2d-3. Its gap over 4n-7d is 5d-2n-3, which verifies the endpoint and the strict condition needed for the sphere conclusion. The equality construction realizes every integer in its stated range. The five additional endpoint values in the introduction were also checked.

Independent exact checks covered 1301 constructions in dimensions 0 through 50, hypothesis controls, and the graph-cover inequality on all 27476 connected labelled graphs with at most six vertices. Both original programs and their negative controls passed. All five runner steps were reproduced from a clean copy. The independent checker uses integer arithmetic and the Python standard library. These checks supplement the written proof; they do not prove universal statements by enumeration.

## Bibliographic revision

Separate audits checked the metadata and use of all thirteen bibliography entries, the unit-distance antecedents, and the related orthogonal-representation bounds. The final edition distinguishes Swanepoel's Proposition 9 on Lenz configurations from Corollary 2 on unrestricted optimality for sufficiently large n. It also distinguishes projection-based orthogonal removal from the closed-neighborhood restriction in the proof. No bibliographic corrections remain from these audits.

The completed assessment in `LITERATURE.md` found no earlier unrestricted upper bound for the additional band or the distinct-vector inequality among the sources examined. It records the three original texts that were unavailable and the later primary sources used to check their results. The novelty statement is qualified by “to the best of our knowledge”.

Manuscript source SHA-256 of the edition of 23 December 2026

```text
2aee59cf02332e533278e2802dda6b5e0cb2c797c5a84347db841e9127c19075
```

This verdict concerns a partial result. These are AI-assisted mathematical and editorial reviews. No human peer review is claimed. The edition reviewed above did not include a Lean formalization.

## Lean formalization, 24 December 2026

A Claude Opus 5.6 agent wrote the formalization in lean/. The coordinating Claude Opus 5.6 session, which did not write the proofs, then made these checks.

- It rebuilt the project from a copy without compiled files of the project. Mathlib was taken from its compiled cache.
- It compared the final Lean statements with Theorem 1 and Lemma 2 of the manuscript, including hypotheses, ranges and quantifiers.
- It compared the definition of unitDistNum with the public source in Formal Conjectures.
- It confirmed that the audited theorems depend only on propext, Classical.choice and Quot.sound, and that the sources contain no sorry, admit, native_decide or added axiom.
- It replayed the six compiled modules with leanchecker.
- It restated the value of f_d(n) with Mathlib notions only and proved that statement from the project's theorem (lean/Statement.lean).

This check was made by the session that coordinated the formalization and is not an independent review. A further Claude agent, which had not seen the conclusions of that session, then read the package. It compared the Lean statements with the manuscript, searched the sources for added assumptions, and found no mathematical error. It asked for corrections to the accompanying text, which were made. It did not compile the project.

The formal proof takes a different route in some steps, listed in lean/README.md. It certifies the statements and does not certify each step of the written proof.
