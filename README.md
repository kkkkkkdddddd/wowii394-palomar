# Lean refutation of WOWII Conjecture 394

Yuekun Wang's connected twelve-vertex graph refutes Conjecture 394 in
[Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).
The graph has 2-domination number 7 and matching number 5. Its degree-two
vertices induce no edges, and exactly one vertex has minimum local independence
number. The conjectured upper bound is therefore 6.

- [Original certificate and research archive](https://doi.org/10.5281/zenodo.24908227)
- [Reference statement in Formal Conjectures PR #10124](https://github.com/google-deepmind/formal-conjectures/pull/10124) Which has been merged into main
- Palomar Registry entry https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000039&version=1

## Statement and proof

The submission concerns the refutation by the twelve-vertex witness. In
Challenge.lean, the theorem WOWII394.conjecture394_false states the negation of
the universal bound for finite simple connected graphs of order greater than
two. The four quantities use the definitions in PR #10124. Its intentional
proof placeholder gives Comparator a statement to check against Solution.lean.

Certificate.lean ports the original finite certificate and retains its edge list.
Witness.lean transfers connectivity, the 2-domination number, and both local
counts to Mathlib's SimpleGraph. MatchingBridge.lean maps each matching subgraph
to the corresponding finite set of canonically oriented edges. The original
certificate bounds the number of such edges by five. Solution.lean applies these
facts to the proposed universal inequality and obtains a contradiction.

## Local verification

The project pins Lean 4.35.0 and the matching Mathlib release. From the project
root, fetch the Mathlib cache for the imports used here, then run the build and
Comparator.

~~~sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Matching \
  Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Data.Finset.Prod \
  Mathlib.Data.Fintype.Powerset Mathlib.Order.RelClasses Mathlib.Tactic.FinCases \
  Mathlib.Tactic.IntervalCases Mathlib.Tactic.NormNum
lake build
lake comparator --config comparator.json
~~~

Comparator's default sandbox uses Linux and bubblewrap. Palomar verifies the
exact public GitHub commit specified in the submission.

## Palomar submission

Place these files at the root of a public GitHub repository you can write to.
Use git rev-parse HEAD or GitHub's commit view to copy the full 40-character
commit SHA. Enter the repository URL and SHA in the
[Palomar submission form](https://submit.palomar-registry.org/). The project,
metadata, and Comparator configuration use the default paths. Keep the status
page link for review and registration. Once the entry is registered, share the
public Palomar entry URL in PR #10124 for the formal_proof attribute.

See the [Palomar submission guide](https://palomar-registry.org/how-to-submit).
This repository uses CC BY 4.0, as does the original Zenodo archive.
