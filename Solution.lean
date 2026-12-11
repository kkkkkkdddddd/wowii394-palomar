module

public import MatchingBridge
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace WOWII394

/-- The negation of WOWII Conjecture 394 for finite simple connected graphs of order > 2. -/
theorem conjecture394_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V →
      let A₂ := Finset.univ.filter fun v => G.degree v = 2
      let M := Finset.univ.filter fun v =>
        ∀ w, localIndependenceNumber G v ≤ localIndependenceNumber G w
      (twoDominationNumber G : ℝ) ≤ matchingNumber G + (internalEdges G A₂).card + M.card := by
  intro h
  have bound := h (Fin 12) witness witness_connected (by decide)
  simp only [witness_twoDominationNumber, witness_internalEdges, witness_minimumLocal,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at bound
  have impossible : (7 : ℝ) ≤ 5 + 1 :=
    bound.trans (add_le_add witness_matchingNumber_le (le_refl (1 : ℝ)))
  norm_num at impossible

end WOWII394
