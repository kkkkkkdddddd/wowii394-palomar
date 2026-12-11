module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Written on the Wall II, Conjecture 394

The conjecture says that for every finite simple connected graph G of order
greater than two, its 2-domination number is at most its matching number plus
the number of edges joining two degree-two vertices plus the number of
vertices with minimum local independence number. These are the quantifiers
and four parameters in Formal Conjectures PR #10124. The theorem below says
that this universal assertion is false.

The catalogue is maintained by the University of Houston-Downtown.
Yuekun Wang's 12-vertex counterexample is archived at
https://doi.org/10.5281/zenodo.24908227. There are no claims here about
the minimum order of a counterexample.
-/

@[expose] public section

namespace WOWII394

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every vertex outside the set has at least two neighbors in the set. -/
def isTwoDominating (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ v ∉ D, 2 ≤ (D.filter (G.Adj v)).card

/-- The least cardinality of a 2-dominating set. -/
noncomputable def twoDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {n | ∃ D : Finset V, isTwoDominating G D ∧ D.card = n}

open scoped Classical in
/-- The maximum number of edges in a matching subgraph. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℝ :=
  sSup ((fun M : G.Subgraph => (M.edgeSet.toFinset.card : ℝ)) '' {M | M.IsMatching})

/-- The independence number of the graph induced on the open neighborhood of v. -/
noncomputable def localIndependenceNumber (G : SimpleGraph V) (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The edges with both endpoints in S, counted as unordered pairs. -/
def internalEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- The negation of WOWII Conjecture 394 for finite simple connected graphs of order > 2. -/
theorem conjecture394_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V →
      let A₂ := Finset.univ.filter fun v => G.degree v = 2
      let M := Finset.univ.filter fun v =>
        ∀ w, localIndependenceNumber G v ≤ localIndependenceNumber G w
      (twoDominationNumber G : ℝ) ≤ matchingNumber G + (internalEdges G A₂).card + M.card := by
  sorry

end WOWII394
