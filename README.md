# Lean-Verified Refutation of WOWII Conjecture 394

This repository presents the Lean 4 formalization of Yuekun Wang's counterexample to Conjecture 394 in [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

## Research Records

- [Zenodo](https://doi.org/10.5281/zenodo.24908227) — Original research and computational certificate.
- [Google DeepMind Formal Conjectures — PR #10124](https://github.com/google-deepmind/formal-conjectures/pull/10124) — Merged; classified as `research solved`.
- [Palomar Registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000039&version=1) — Registered formal proof.
- [Wolfram MathWorld](https://mathworld.wolfram.com/DominationNumber.html) — Citation in the Domination Number entry.
- [Delphi](https://delphi.science/r/palomar/PALOMAR-2026-12-12-000039) — Machine-checked proof record.
- [Thesis](https://thsis.org/problems/written-on-the-wall-ii-graph-conjecture394) — Related research listing.

## Statement and Proof

Conjecture 394 asserts that every finite simple connected graph with more than two vertices satisfies:

**γ₂(G) ≤ μ(G) + |E(G[A₂])| + |M|**

Yuekun Wang constructed a connected triangle-free graph with 12 vertices and 15 edges that refutes this conjecture.

The counterexample has the following properties:

- 2-domination number: 7
- Matching number: 5
- Edges induced by degree-two vertices: 0
- Vertices attaining minimum local independence: 1

The conjectured inequality therefore becomes:

**7 ≤ 5 + 0 + 1 = 6**

This contradiction establishes that Conjecture 394 is false.

Graph6 representation: `KL_GGS@@GOs?`

The formal refutation is stated as `WOWII394.conjecture394_false` and proved in [Solution.lean](Solution.lean) using Lean 4 and Mathlib.

## License

[Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).