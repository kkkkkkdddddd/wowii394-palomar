module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Certificate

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


open Finset
open WOWII394Small

/-- The published graph, interpreted as a Mathlib simple graph. -/
def witness : SimpleGraph (Fin 12) where
  Adj u v := W u v = true
  symm := ⟨fun u v h => (W_simple.1 v u).trans h⟩
  loopless := ⟨fun v h => Bool.false_ne_true ((W_simple.2 v).symm.trans h)⟩

instance : DecidableRel witness.Adj := fun u v =>
  inferInstanceAs (Decidable (W u v = true))

theorem witness_connected : witness.Connected := by
  refine ⟨?_⟩
  intro u v
  exact (witness.reachable_iff_reflTransGen u v).2 (W_connected u v)

private theorem witness_twoDom_iff (D : Finset (Fin 12)) :
    isTwoDominating witness D ↔ TwoDom W D := by
  constructor
  · intro h v hv
    obtain ⟨u, w, hu, hw, hne⟩ := Finset.one_lt_card_iff.mp (h v hv)
    exact ⟨u, (mem_filter.mp hu).1, w, (mem_filter.mp hw).1, hne,
      (mem_filter.mp hu).2, (mem_filter.mp hw).2⟩
  · intro h v hv
    obtain ⟨u, hu, w, hw, hne, hadj, hadj'⟩ := h v hv
    exact Finset.one_lt_card_iff.mpr
      ⟨u, w, mem_filter.mpr ⟨hu, hadj⟩, mem_filter.mpr ⟨hw, hadj'⟩, hne⟩

theorem witness_twoDominationNumber : twoDominationNumber witness = 7 := by
  obtain ⟨⟨D, hD, hcard⟩, hlower⟩ := W_gamma2
  have h7 : 7 ∈ {n | ∃ S : Finset (Fin 12), isTwoDominating witness S ∧ S.card = n} :=
    ⟨D, (witness_twoDom_iff D).2 hD, hcard⟩
  apply le_antisymm (Nat.sInf_le h7)
  obtain ⟨S, hS, hcardS⟩ := Nat.sInf_mem ⟨7, h7⟩
  exact hcardS ▸ hlower S ((witness_twoDom_iff S).1 hS)

private theorem witness_degree (v : Fin 12) : witness.degree v = prof v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rfl

private theorem witness_localIndependenceNumber (v : Fin 12) :
    localIndependenceNumber witness v = prof v := by
  let H := witness.induce (witness.neighborSet v)
  have hfull : H.IsIndepSet (Finset.univ : Finset (witness.neighborSet v)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u _ w _ _ h
    exact Bool.false_ne_true ((W_trianglefree v u w u.property w.property).symm.trans h)
  have hmax : H.IsMaximumIndepSet Finset.univ :=
    ⟨hfull, fun t _ => Finset.card_le_card (Finset.subset_univ t)⟩
  change H.indepNum = prof v
  rw [← H.maximumIndepSet_card_eq_indepNum _ hmax, Finset.card_univ]
  rw [SimpleGraph.card_neighborSet_eq_degree, witness_degree]

theorem witness_internalEdges :
    (internalEdges witness (Finset.univ.filter fun v => witness.degree v = 2)).card = 0 := by
  have hn : ∀ u v : Fin 12, prof u = 2 → prof v = 2 → W u v = false := by
    decide +kernel
  simp_rw [witness_degree]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro he
    obtain ⟨hedge, hends⟩ := Finset.mem_filter.mp he
    have hu : u ∈ (Sym2.mk u v).toFinset := by simp [Sym2.toFinset_mk_eq]
    have hv : v ∈ (Sym2.mk u v).toFinset := by simp [Sym2.toFinset_mk_eq]
    have hadj : W u v = true := SimpleGraph.mem_edgeFinset.mp hedge
    exact Bool.false_ne_true
      ((hn u v (Finset.mem_filter.mp (hends hu)).2 (Finset.mem_filter.mp (hends hv)).2).symm.trans
        hadj)

theorem witness_minimumLocal
    [DecidablePred (fun v => ∀ w, localIndependenceNumber witness v ≤
      localIndependenceNumber witness w)] :
    (Finset.univ.filter fun v => ∀ w, localIndependenceNumber witness v ≤
      localIndependenceNumber witness w).card = 1 := by
  have hM : (Finset.univ.filter fun v => ∀ w, localIndependenceNumber witness v ≤
      localIndependenceNumber witness w) = MinLocal prof := by
    ext v
    simp only [MinLocal, Finset.mem_filter, witness_localIndependenceNumber]
  rw [hM]
  exact W_min_local

end WOWII394
