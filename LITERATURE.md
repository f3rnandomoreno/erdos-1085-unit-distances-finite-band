# Literature audit for the finite band of Erdős #1085

Completed on 23 December 2026. This audit concerns the unrestricted maximum of unordered unit-distance pairs among distinct real points. Put n=2d+j. The manuscript proves f_d(n)=n(n-1)/2-d-4j for 0<=j<=floor((d-3)/2), and proves a sharp inequality e>=4n-7r for nonorthogonal pairs of distinct unit vectors.

## Assessment of the contribution

We found no earlier statement or theorem covering the unrestricted upper bound for 2<=j<=floor((d-3)/2), or the distinct-vector inequality, in the sources examined. We regard these as new to the best of our knowledge. The first additional exact value beyond the author's earlier note is f_7(16)=105.

The classical constructions and restricted optima receive their established attributions in the manuscript. The contribution concerns the unrestricted maximum on the explicit finite interval.

## Comparison of hypotheses and ranges

| Source and verified location | Scope of the earlier result | Relation to the present result |
| --- | --- | --- |
| Erdős Problem a Day, report #1085, Theorem 1, dated 29 July 2026 | Exact values in the band n<=2d | Supplies the starting endpoint j=0. [Report](https://erdosproblemaday.com/report/1085) |
| F. Moreno Ruiz, earlier note, commit c562b0f4b92cced6be3c71c5086583b2e33e4efd | f_d(2d+1)=2d²-4 for d>=4, with a finite graph enumeration | The present elementary proof recovers j=1 for d>=5 and adds j>=2. [Source and code](https://github.com/f3rnandomoreno/erdos-1085-unit-distances-2d-plus-1/tree/c562b0f4b92cced6be3c71c5086583b2e33e4efd) |
| P. Brass (1997) and P. van Wamelen (1999), Theorem 1, p. 477 | Exact formula for f_4(n) for every n>=5 | Includes f_4(8)=24 and f_4(10)=35. The additional band j>=2 starts in dimension seven. [Van Wamelen](https://emis.de/ft/10958) |
| P. Brass, W. Moser and J. Pach (2005), section 5.2, especially pp. 193-194 | Lenz constructions, higher-dimensional asymptotics, and the dimension-four formula | The section contains no exact interval near twice the dimension or the distinct-vector lemma. [Book record](https://doi.org/10.1007/0-387-29929-7) |
| K. J. Swanepoel (2009), Proposition 9 and Corollary 2 | Proposition 9 determines the optimum within Lenz configurations for even d>=6 and every n. Corollary 2 gives the unrestricted optimum for n sufficiently large depending on d | The expression coincides on the band. Its unrestricted small-cardinality upper bound is the claimed contribution. [Primary preprint, pp. 3 and 9](https://arxiv.org/pdf/0707.0213) |
| M. Rosenfeld (1991), and L. Deaett (2011), with the precise theorem restated in Deaett-Hall (2017), Theorem 1.6 | A connected triangle-free support graph on n>=2 vertices has minimum semidefinite rank at least n/2 | The vector lemma here controls the total edge count while allowing triangles, subject to distinct real unit vectors. [Deaett-Hall](https://arxiv.org/pdf/1708.07741) |
| Z. Füredi and R. P. Stanley (1992), pp. 391-394 | Largest families for which each small subset contains an orthogonal pair | The parameter is a local forbidden-subset condition. [Author's full text](https://math.mit.edu/~rstan/pubs/pubfiles/95.pdf) |
| L. H. Mitchell, S. K. Narayan and A. M. Zimmer (2012), section 2.2 | Orthogonal removal by deleting one vertex and projecting the other vectors | The proof here deletes a closed neighborhood and restricts to vectors already in the orthogonal complement. [Published article](https://doi.org/10.1016/j.laa.2011.07.004) |
| A. Glazyrin and J. Park (2020), Theorem 4.2 and section 5 | Low-order frame energies, including repeated-vector minimizers | Distinct real unit points impose G_ij<1 in the Gram matrix. A faithful representation fixes zero products and can still assign the same vector twice. [Preprint](https://arxiv.org/abs/1901.06096) |
| H. Maehara (1988), abstract and statement | Strict Euclidean dimension of complete multipartite graphs | Covers complements that are unions of cliques. The unit-distance maximum permits arbitrary realizable complements. [Editorial record](https://doi.org/10.1016/0012-365X(88)90217-8) |
| N. Frankl, A. Kupavskii and K. J. Swanepoel (2020), Theorems 3-4 and Lemma 13 | Realizability and Ramsey statements for distance graphs, including the orthoplex matching construction | These existence statements supply realizations under graph hypotheses. They do not determine the maximum over all point configurations in the additional band. [Primary preprint](https://arxiv.org/abs/1802.03092) |

## Search and access record

The search used the exact formulas and equivalent formulations involving unit-distance graphs with sparse complements, maximum orthogonal pairs, support size of positive semidefinite Gram matrices, minimum semidefinite rank, and low-order frame energies. It followed earlier references and later citations of Swanepoel, Maehara, Rosenfeld, and Deaett. Later work, including Nearly k-Distance Sets, continues to state Swanepoel's even-dimensional unrestricted result with its large-n hypothesis. [Later primary discussion](https://doi.org/10.1007/s00454-023-00489-x)

The current problem tracker lists the earlier note and a three-dimensional asymptotic submission by N. F. Martini. The latter concerns a different regime. Public repository searches for Erdős 1085 located those works and formalizations of previously known planar and Lenz bounds. [Tracker consulted on 23 December 2026](https://erdosproblemaday.com/problem/1085)

Complete texts were checked for Swanepoel, van Wamelen, Balla-Letzter-Sudakov, Deaett-Hall, Füredi-Stanley, Mitchell-Narayan-Zimmer, Glazyrin-Park, the report and the earlier note. The public OCR text of the entire section 5.2 of Brass-Moser-Pach was read. The original complete texts of Brass (1997), Rosenfeld (1991), and Deaett (2011) were not recovered. Brass's dimension-four result is stated in the primary paper of van Wamelen. Rosenfeld and Deaett are cited through the exact theorem in the later primary paper of Deaett-Hall and the historical account in Balla-Letzter-Sudakov. Deaett's editorial abstract was also checked directly.

This is a dated literature assessment. It supports the conventional qualification “to the best of our knowledge”. A search cannot establish that no equivalent result exists in unindexed literature. The publication decision uses the explicit comparison above, and the manuscript's mathematical proof is self-contained.

## Lean developments, 24 December 2026

GitHub code searches for the identifiers erdos_1085 and Erdos1085 in Lean files returned 87 files in 17 repositories. They are the statements in Formal Conjectures, copies or variants of those statements, and developments on the asymptotic bounds. The developments include

- [xccElephant/erdos-lean-proofs](https://github.com/xccElephant/erdos-lean-proofs/tree/main/erdos1085), the upper bound of Erdős (1960) for dimension at least four;
- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), files on dimensions two and three, dimension at least four, and odd dimension at least five;
- [BeaconLight-Research/beaconlight-lean4-preprints-2027](https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027), Lenz lower bounds, including f_4(8)>=24. This is one half of a value already known from Brass and van Wamelen, which also lies in the range of Theorem 1.

These files were searched as text and were not compiled. None of them contains the general formula of this note or the distinct-vector lemma.
