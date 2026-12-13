# Lean refutation of WOWII Conjecture 394

A Lean-Verified Refutation of WOWII Conjecture 394

This repository contains the Lean 4 formalization of Yuekun Wang's 12-vertex counterexample to Conjecture 394 in "Written on the Wall II" (https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

Research Records

- "Zenodo" (https://doi.org/10.5281/zenodo.24908227) — Original counterexample, research materials, and computational certificate.
- "Google DeepMind Formal Conjectures — PR #10124" (https://github.com/google-deepmind/formal-conjectures/pull/10124) — Merged; the conjecture is classified as "research solved" and linked to the formal proof.
- "Palomar Registry — PALOMAR-2026-12-12-000039 (v1)" (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000039&version=1) — Formal proof registration.
- "Wolfram MathWorld — Domination Number" (https://mathworld.wolfram.com/DominationNumber.html) — Citation of the counterexample and research archive.
- "Delphi" (https://delphi.science/r/palomar/PALOMAR-2026-12-12-000039) — Machine-checked proof record.
- "Thesis" (https://thsis.org/problems/written-on-the-wall-ii-graph-conjecture394) — Related research listing.

Statement and Proof

Conjecture 394 asserts that every finite simple connected graph with more than two vertices satisfies

$$
\gamma_2(G)\leq\mu(G)+|E(G[A_2])|+|M|,
$$

where $\gamma_2(G)$ is the 2-domination number, $\mu(G)$ is the matching number, $A_2$ is the set of degree-two vertices, and $M$ is the set of vertices attaining the minimum local independence number.

The counterexample is a connected triangle-free graph with 12 vertices and 15 edges (graph6: "KL_GGS@@GOs?"). Its parameters are:

Quantity| Value
2-domination number| 7
Matching number| 5
Edges induced by degree-two vertices| 0
Vertices attaining minimum local independence| 1

The conjectured inequality becomes $7\leq5+0+1=6$, a contradiction.

The Lean proof formalizes the finite certificate, verifies the relevant properties of the witness graph, and establishes the matching-number upper bound. The refutation is stated as "WOWII394.conjecture394_false" and proved in ""Solution.lean"" (Solution.lean).

License

"CC BY 4.0" (https://creativecommons.org/licenses/by/4.0/), consistent with the original Zenodo archive.