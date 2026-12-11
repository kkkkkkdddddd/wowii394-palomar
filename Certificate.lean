module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# The twelve-vertex certificate

Adapted from Yuekun Wang's Zenodo archive, DOI 10.5281/zenodo.24908227
(CC BY 4.0). This port retains the original graph and proof structure.
-/

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace WOWII394Small
open Finset

abbrev Adj (n : ℕ) := Fin n → Fin n → Bool

def Simple {n} (A : Adj n) : Prop :=
  (∀ x y, A x y = A y x) ∧ (∀ x, A x x = false)

def Connected {n} (A : Adj n) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun u v => A u v = true) x y

def inds {n} (A : Adj n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, A u v = false

def N {n} (A : Adj n) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => A v u = true

def D₂ {n} (A : Adj n) : Finset (Fin n) :=
  univ.filter fun u => (N A u).card = 2

def LocalProfile {n} (A : Adj n) (f : Fin n → ℕ) : Prop :=
  ∀ v, (∃ T ⊆ N A v, inds A T ∧ T.card = f v) ∧
       ∀ T ⊆ N A v, inds A T → T.card ≤ f v

def MinLocal {n} (f : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun v => ∀ u, f v ≤ f u

def OrientedEdges {n} (A : Adj n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun e => e.1 < e.2 ∧ A e.1 e.2 = true

def TwoDom {n} (A : Adj n) (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ A v u = true ∧ A v w = true

def GammaTwo {n} (A : Adj n) (q : ℕ) : Prop :=
  (∃ S, TwoDom A S ∧ S.card = q) ∧ ∀ S, TwoDom A S → q ≤ S.card

def DisjointEnds {n} (T : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ T, ∀ h ∈ T, e ≠ h →
    e.1 ≠ h.1 ∧ e.1 ≠ h.2 ∧ e.2 ≠ h.1 ∧ e.2 ≠ h.2

def Matching {n} (A : Adj n) (T : Finset (Fin n × Fin n)) : Prop :=
  T ⊆ OrientedEdges A univ ∧ DisjointEnds T

def MatchingNumber {n} (A : Adj n) (m : ℕ) : Prop :=
  (∃ T, Matching A T ∧ T.card = m) ∧ ∀ T, Matching A T → T.card ≤ m

def Conjecture394 : Prop :=
  ∀ n (A : Adj n), 2 < n → Simple A → Connected A →
    ∀ (f : Fin n → ℕ) (g m : ℕ),
      LocalProfile A f → GammaTwo A g → MatchingNumber A m →
      g ≤ m + (OrientedEdges A (D₂ A)).card + (MinLocal f).card

def moduleEdges : List (ℕ × ℕ) :=
  [(0,1),(0,3),(0,6),(1,2),(1,5),(2,3),(3,4),(4,5),(5,6)]

def J (u v : Fin 7) : Bool :=
  moduleEdges.contains (u.val,v.val) || moduleEdges.contains (v.val,u.val)


def edgeList : List (ℕ × ℕ) :=
  [(0,3),(0,4),(0,11),(1,2),(2,3),(2,11),(4,5),(4,7),(4,10),
   (5,6),(5,9),(6,7),(7,8),(8,9),(9,10)]

def W (u v : Fin 12) : Bool :=
  edgeList.contains (u.val, v.val) || edgeList.contains (v.val,u.val)

theorem W_simple : Simple W := by
  unfold Simple
  decide +kernel

theorem W_connected : Connected W := by
  suffices h : ∀ v : Fin 12, Relation.ReflTransGen (fun u v => W u v = true) v 4 by
    intro v w
    let _ : Std.Symm (fun u v => W u v = true) :=
      ⟨fun u v h => (W_simple.1 v u).trans h⟩
    exact (h v).trans (symm (h w))
  have edge (u v : Fin 12) (h : W u v = true) :
      Relation.ReflTransGen (fun u v => W u v = true) u v :=
    Relation.ReflTransGen.single h
  have p0 := edge 0 4 (by decide)
  have p3 := (edge 3 0 (by decide)).trans p0
  have p2 := (edge 2 3 (by decide)).trans p3
  have p5 := edge 5 4 (by decide)
  have p7 := edge 7 4 (by decide)
  intro v
  fin_cases v
  · exact p0
  · exact (edge 1 2 (by decide)).trans p2
  · exact p2
  · exact p3
  · exact Relation.ReflTransGen.refl
  · exact p5
  · exact (edge 6 5 (by decide)).trans p5
  · exact p7
  · exact (edge 8 7 (by decide)).trans p7
  · exact (edge 9 5 (by decide)).trans p5
  · exact edge 10 4 (by decide)
  · exact (edge 11 0 (by decide)).trans p0

theorem W_trianglefree :
    ∀ u v w : Fin 12, W u v = true → W u w = true → W v w = false := by decide +kernel

def prof (v : Fin 12) : ℕ := (N W v).card

theorem W_profile : LocalProfile W prof := by
  intro v
  refine ⟨⟨N W v, subset_rfl, ?_, rfl⟩, fun T h _ => card_le_card h⟩
  intro u hu w hw
  exact W_trianglefree v u w (mem_filter.mp hu).2 (mem_filter.mp hw).2

theorem W_D₂_edges : (OrientedEdges W (D₂ W)).card = 0 := by decide +kernel
theorem W_min_local : (MinLocal prof).card = 1 := by decide +kernel

def Jleft (u v : Fin 5) : Bool :=
  let L : List (ℕ × ℕ) := [(0,3),(0,4),(1,2),(2,3),(2,4)]
  L.contains (u.val,v.val) || L.contains (v.val,u.val)

def er : Fin 7 ↪ Fin 12 where
  toFun a := ⟨a.val+4, by omega⟩
  inj' := by
    intro u v h
    have hh := congrArg Fin.val h
    change u.val+4 = v.val+4 at hh
    exact Fin.ext (by omega)

def elFun (a : Fin 5) : Fin 12 :=
  if h : a.val < 4 then ⟨a.val,by omega⟩ else 11

def el : Fin 5 ↪ Fin 12 := ⟨elFun,by
  intro u v h
  have inj : ∀ a b : Fin 5, elFun a = elFun b → a = b := by decide +kernel
  exact inj u v h⟩

def grp {n : ℕ} (e : Fin n ↪ Fin 12) : Finset (Fin 12) := univ.map e

def Relaxed {n : ℕ} (B : Adj n) (r : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∉ S →
    (∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ B v u = true ∧ B v w = true) ∨
    (v = r ∧ ∃ u ∈ S, B v u = true)

private instance {n : ℕ} (B : Adj n) (r : Fin n) (S : Finset (Fin n)) :
    Decidable (Relaxed B r S) := by
  unfold Relaxed
  infer_instance

private theorem right_lower : ∀ s : Finset (Fin 7), Relaxed J 0 s → 4 ≤ s.card := by
  decide +kernel

private theorem left_lower : ∀ s : Finset (Fin 5), Relaxed Jleft 0 s → 3 ≤ s.card := by
  decide +kernel

private theorem group_dom_lower {n q : ℕ} (B : Adj n) (e : Fin n ↪ Fin 12)
    (r : Fin n) (c : Fin 12) (S : Finset (Fin 12)) (hd : TwoDom W S)
    (hx : ∀ v w, W (e v) w = true →
      (∃ t, w = e t ∧ B v t = true) ∨ (v = r ∧ w = c))
    (lb : ∀ s, Relaxed B r s → q ≤ s.card) :
    q ≤ (S ∩ grp e).card := by
  let T : Finset (Fin n) := univ.filter fun v => e v ∈ S
  have ht (v : Fin n) : v ∈ T ↔ e v ∈ S := by simp [T]
  have hr : Relaxed B r T := by
    intro v hv
    obtain ⟨u,hu,w,hw,hn,eu,ew⟩ := hd (e v) (fun h => hv ((ht v).2 h))
    rcases hx v u eu with ⟨a, rfl, ha⟩ | ⟨h1, rfl⟩ <;>
      rcases hx v w ew with ⟨b, rfl, hb⟩ | ⟨h2, rfl⟩
    · exact Or.inl ⟨a,(ht a).2 hu,b,(ht b).2 hw,
        fun he => hn (congrArg e he),ha,hb⟩
    · exact Or.inr ⟨h2,a,(ht a).2 hu,ha⟩
    · exact Or.inr ⟨h1,b,(ht b).2 hw,hb⟩
    · exact False.elim (hn rfl)
  have eq : T.map e = S ∩ grp e := by
    ext x
    simp only [mem_map,mem_inter,grp,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(ht v).1 hv,v,rfl⟩
    · rintro ⟨hs,v,rfl⟩
      exact ⟨v,(ht v).2 hs,rfl⟩
  simpa only [← eq,card_map] using lb T hr

theorem W_gamma2 : GammaTwo W 7 := by
  constructor
  · refine ⟨{0,1,2,4,5,7,9},?_,by decide⟩
    unfold TwoDom
    decide +kernel
  · intro S hd
    have hl := group_dom_lower Jleft el 0 4 S hd (by decide +kernel) left_lower
    have hr := group_dom_lower J er 0 0 S hd (by decide +kernel) right_lower
    have hdis : Disjoint (grp el) (grp er) := by decide +kernel
    have hsub : (S ∩ grp el) ∪ (S ∩ grp er) ⊆ S :=
      union_subset inter_subset_left inter_subset_left
    have hle := card_le_card hsub
    rw [card_union_of_disjoint (hdis.mono inter_subset_right inter_subset_right)] at hle
    omega

private theorem match_bound_by_vertices {n : ℕ} {A : Adj n} (T : Finset (Fin n × Fin n))
    (H : Finset (Fin n)) (hT : Matching A T)
    (hH : ∀ e ∈ T, e.1 ∈ H ∧ e.2 ∈ H) :
    2 * T.card ≤ H.card := by
  let X := T.image Prod.fst
  let Y := T.image Prod.snd
  have hf : X.card = T.card := card_image_iff.mpr (by
    intro e he f hf heq
    by_contra hne
    exact (hT.2 e he f hf hne).1 heq)
  have hg : Y.card = T.card := card_image_iff.mpr (by
    intro e he f hf heq
    by_contra hne
    exact (hT.2 e he f hf hne).2.2.2 heq)
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨e,he,ev⟩ := mem_image.mp hv
    obtain ⟨f,hf,fv⟩ := mem_image.mp hw
    by_cases hh : e = f
    · subst f
      have hz := (mem_filter.mp (hT.1 he)).2.1
      exact (ne_of_lt hz) (ev.trans fv.symm)
    · exact (hT.2 e he f hf hh).2.1 (ev.trans fv.symm)
  have hs : X ∪ Y ⊆ H := by
    intro v hv
    rcases mem_union.mp hv with hx | hy
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (hH e he).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      exact (hH e he).2
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, hf, hg] at hc
  omega


private theorem edge_location :
    ∀ e : Fin 12 × Fin 12, e ∈ OrientedEdges W univ →
      (e.1 ∈ grp er ∧ e.2 ∈ grp er) ∨
      (e.1 = 0 ∨ e.2 = 0) ∨ (e.1 = 2 ∨ e.2 = 2) := by decide +kernel

private theorem incident_at_most_one {n : ℕ} {A : Adj n}
    (T : Finset (Fin n × Fin n)) (v : Fin n) (hT : Matching A T) :
    (T.filter fun e => e.1 = v ∨ e.2 = v).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨heT,hec⟩ := mem_filter.mp he
  obtain ⟨hfT,hfc⟩ := mem_filter.mp hf
  by_contra hne
  obtain ⟨hx,hy,hz,hw⟩ := hT.2 e heT f hfT hne
  rcases hec with e1 | e2 <;> rcases hfc with f1 | f2
  · exact hx (e1.trans f1.symm)
  · exact hy (e1.trans f2.symm)
  · exact hz (e2.trans f1.symm)
  · exact hw (e2.trans f2.symm)

private theorem matching_small (T : Finset (Fin 12 × Fin 12)) (ht : Matching W T) :
    T.card ≤ 5 := by
  let P := T.filter (fun e => e.1 ∈ grp er ∧ e.2 ∈ grp er)
  let C (v : Fin 12) := T.filter (fun e => e.1 = v ∨ e.2 = v)
  have hp : P.card ≤ 3 := by
    have hsub : P ⊆ T := filter_subset ..
    have hP : Matching W P :=
      ⟨hsub.trans ht.1, fun e he f hf h => ht.2 e (hsub he) f (hsub hf) h⟩
    have hle := match_bound_by_vertices P (grp er) hP
      (fun e he => (mem_filter.mp he).2)
    have hsize : (grp er).card = 7 := by decide
    omega
  have h0 : (C 0).card ≤ 1 := incident_at_most_one T 0 ht
  have h2 : (C 2).card ≤ 1 := incident_at_most_one T 2 ht
  have hsub : T ⊆ (P ∪ C 0) ∪ C 2 := by
    intro e he
    rcases edge_location e (ht.1 he) with hP | hC | hD
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨he,hP⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨he,hC⟩))))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨he,hD⟩))
  have hT := card_le_card hsub
  have hU := card_union_le (P ∪ C 0) (C 2)
  have hV := card_union_le P (C 0)
  omega

theorem W_matching : MatchingNumber W 5 := by
  refine ⟨⟨{(0,3),(1,2),(4,10),(5,9),(6,7)},?_,by decide⟩, matching_small⟩
  unfold Matching DisjointEnds
  decide +kernel

theorem refutation394_12 : ¬ Conjecture394 := by
  intro h
  have hb := h 12 W (by decide) W_simple W_connected prof 7 5 W_profile W_gamma2 W_matching
  rw [W_D₂_edges,W_min_local] at hb
  omega


end WOWII394Small
