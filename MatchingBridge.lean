module

public import Witness

@[expose] public section

namespace WOWII394
open WOWII394Small

open scoped Classical in
private theorem matching_card_le (M : witness.Subgraph) (hm : M.IsMatching) :
    M.edgeSet.toFinset.card ≤ 5 := by
  classical
  let T : Finset (Fin 12 × Fin 12) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ M.Adj p.1 p.2
  have hT : Matching W T := by
    constructor
    · intro p hp
      obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨by simp, hlt, hadj.adj_sub⟩
    · rintro ⟨u, v⟩ he ⟨x, y⟩ hf hne
      obtain ⟨huv, me⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨hxy, mf⟩ := (Finset.mem_filter.mp hf).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        change u = x at h
        subst x
        have heq : v = y := hm.eq_of_adj_left me mf
        subst y
        exact hne rfl
      · intro h
        change u = y at h
        subst y
        have heq : v = x := hm.eq_of_adj_left me mf.symm
        subst x
        exact (not_lt_of_gt huv) hxy
      · intro h
        change v = x at h
        subst x
        have heq : u = y := hm.eq_of_adj_left me.symm mf
        subst y
        exact (not_lt_of_gt huv) hxy
      · intro h
        change v = y at h
        subst y
        have heq : u = x := hm.eq_of_adj_left me.symm mf.symm
        subst x
        exact hne rfl
  have hEdges : M.edgeSet.toFinset = T.image (fun p => Sym2.mk p.1 p.2) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro he
        rw [Set.mem_toFinset, SimpleGraph.Subgraph.mem_edgeSet] at he
        rcases lt_or_gt_of_ne he.ne with hlt | hgt
        · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨by simp, hlt, he⟩, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨(v, u), Finset.mem_filter.mpr ⟨by simp, hgt, he.symm⟩, Sym2.eq_swap⟩
      · intro he
        rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, hab'⟩
        rw [← hab', Set.mem_toFinset, SimpleGraph.Subgraph.mem_edgeSet]
        exact (Finset.mem_filter.mp hab).2.2
  rw [hEdges]
  exact Finset.card_image_le.trans (W_matching.2 T hT)

theorem witness_matchingNumber_le : matchingNumber witness ≤ 5 := by
  classical
  unfold matchingNumber
  apply csSup_le
  · refine ⟨_, ⊥, ?_, rfl⟩
    intro v hv
    exact False.elim hv
  · rintro _ ⟨M, hM, rfl⟩
    change (M.edgeSet.toFinset.card : ℝ) ≤ (5 : ℝ)
    exact_mod_cast matching_card_le M hM

end WOWII394
