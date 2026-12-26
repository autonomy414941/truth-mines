module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourMarks

/-!
# Four-vertex shores of a marked signed assignment

Let a marked signed assignment be supported exactly on `M ∪ N` with the local shape of
`MarkData`, in a loopless cubic graph, and suppose no edge outside `M ∪ N` joins two marks.
`classify` shows that four vertices of the same sign with six boundary edges contain two
marks in one of three positions:

* two marks of the same sign joined by an edge, one of them meeting three edges of `M`;
* two marks of the same sign with three edges of `M` each, joined by a path of length
  three through two unmarked vertices whose middle edge lies outside `M ∪ N`, and whose
  end incidences both disagree with the signs;
* a mark with three edges of `M` one of whose incidences disagrees with its sign and leads
  to an unmarked vertex, which an edge outside `M ∪ N` joins to a mark of the same sign
  with one edge of `M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {M N : Finset E} {B Z Q : Finset V} {f : E → ℤ}

omit [Fintype V] [DecidableEq E] in
lemma exists_joins (hloop : ∀ e : E, G.src e ≠ G.dst e) {e : E} {p : V}
    (he : e ∈ incidentEdges G p) : ∃ q, q ≠ p ∧ Joins G e p q := by
  rw [incidentEdges, Finset.mem_filter] at he
  rcases he.2 with h | h
  · exact ⟨G.src e, fun h' => hloop e (h'.trans h.symm), Or.inr ⟨rfl, h⟩⟩
  · exact ⟨G.dst e, fun h' => hloop e (h.trans h'.symm), Or.inl ⟨h, rfl⟩⟩

omit [Fintype V] [DecidableEq E] in
lemma Joins.mem_incident {e : E} {p q : V} (h : Joins G e p q) : e ∈ incidentEdges G p := by
  rw [incidentEdges, Finset.mem_filter]
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨Finset.mem_univ e, Or.inr h⟩
  · exact ⟨Finset.mem_univ e, Or.inl h⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Joins.eq_right {e : E} {p q r : V} (h : Joins G e p q) (h' : Joins G e p r) : q = r := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact h₂.symm.trans h₄
  · exact (h₂.symm.trans h₄).trans (h₃.symm.trans h₁).symm
  · exact (h₁.symm.trans h₃).trans (h₄.symm.trans h₂).symm
  · exact h₁.symm.trans h₃

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Joins.eq_left {e : E} {p q r : V} (h : Joins G e p q) (h' : Joins G e r q) : p = r :=
  h.symm.eq_right h'.symm

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Joins.valueAt_neg (hloop : ∀ e : E, G.src e ≠ G.dst e) {e : E} {p q : V}
    (h : Joins G e p q) (f : E → ℤ) : valueAt G f q e = -valueAt G f p e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [valueAt, hloop e]
  · simp [valueAt, hloop e]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Joins.outward_eq {e : E} {p q : V} (h : Joins G e p q) (hp : p ∈ Q) (hq : q ∉ Q)
    (f : E → ℤ) : outward G f Q e = valueAt G f p e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [outward, valueAt, hp]
  · have hne : G.src e ≠ G.dst e := fun h => hq (by rw [h]; exact hp)
    simp [outward, valueAt, hq, hne]

omit [Fintype V] in
lemma Joins.mem_cut {e : E} {p q : V} (h : Joins G e p q) (hp : p ∈ Q) (hq : q ∉ Q) :
    e ∈ cutEdges G Q := by
  rw [mem_cutEdges_iff, CrossesCut]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hq, hp⟩

omit [Fintype V] [DecidableEq E] in
lemma Joins.mem_internalEdges {S : Finset V} {e : E} {p q : V} (h : Joins G e p q)
    (hp : p ∈ S) (hq : q ∈ S) : e ∈ internalEdges G S := by
  rw [internalEdges, Finset.mem_filter]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Finset.mem_univ e, hp, hq⟩
  · exact ⟨Finset.mem_univ e, hq, hp⟩

/-! ### Local degrees -/

omit [Fintype V] in
lemma MarkData.card_split (md : MarkData G M N Z) (hc : IsLooplessCubic G) (v : V) :
    (incidentEdges G v ∩ M).card + (incidentEdges G v ∩ N).card +
      (incidentEdges G v \ (M ∪ N)).card = 3 := by
  have h3 := card_incidentEdges_of_isLooplessCubic hc v
  have h₁ := Finset.card_sdiff_add_card_inter (incidentEdges G v) (M ∪ N)
  have h₂ : (incidentEdges G v ∩ (M ∪ N)).card =
      (incidentEdges G v ∩ M).card + (incidentEdges G v ∩ N).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right md.disjoint)
  omega

omit [Fintype V] in
lemma MarkData.card_unmarked (md : MarkData G M N Z) (hc : IsLooplessCubic G) {v : V}
    (hv : v ∉ Z) : (incidentEdges G v \ (M ∪ N)).card = 1 := by
  have h := md.card_split hc v
  obtain ⟨hM, hN⟩ := md.unmarked v hv
  omega

omit [Fintype V] in
/-- In a loopless cubic graph with `MarkData`, a mark meets one edge of `M` and two edges
outside `M ∪ N`, or three edges of `M`. -/
lemma MarkData.card_mark (md : MarkData G M N Z) (hc : IsLooplessCubic G) {v : V}
    (hv : v ∈ Z) :
    ((incidentEdges G v ∩ M).card = 1 ∧ (incidentEdges G v \ (M ∪ N)).card = 2) ∨
      ((incidentEdges G v ∩ M).card = 3 ∧ (incidentEdges G v \ (M ∪ N)).card = 0) := by
  have h := md.card_split hc v
  obtain ⟨hN, k, hk⟩ := md.mark v hv
  rw [hN, Finset.card_empty] at h
  omega

omit [Fintype V] in
lemma mem_of_card_three (hc : IsLooplessCubic G) {v : V}
    (h3 : (incidentEdges G v ∩ M).card = 3) {e : E} (he : e ∈ incidentEdges G v) : e ∈ M := by
  have heq : incidentEdges G v ∩ M = incidentEdges G v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h3, card_incidentEdges_of_isLooplessCubic hc])
  exact (Finset.mem_inter.mp (heq ▸ he)).2

omit [Fintype V] in
lemma MarkData.zero_unique (md : MarkData G M N Z) (hc : IsLooplessCubic G) {v : V}
    (hv : v ∉ Z) {s t : E} (hs : s ∈ incidentEdges G v) (hsz : s ∉ M ∪ N)
    (ht : t ∈ incidentEdges G v) (htz : t ∉ M ∪ N) : s = t :=
  Finset.card_le_one.mp (md.card_unmarked hc hv).le s (Finset.mem_sdiff.mpr ⟨hs, hsz⟩) t
    (Finset.mem_sdiff.mpr ⟨ht, htz⟩)

omit [Fintype V] in
lemma MarkData.matching_unique (md : MarkData G M N Z) {v : V} (hv : v ∉ Z) {s t : E}
    (hs : s ∈ incidentEdges G v) (hsM : s ∈ M) (ht : t ∈ incidentEdges G v) (htM : t ∈ M) :
    s = t :=
  Finset.card_le_one.mp (md.unmarked v hv).1.le s (Finset.mem_inter.mpr ⟨hs, hsM⟩) t
    (Finset.mem_inter.mpr ⟨ht, htM⟩)

/-! ### Saturated shores -/

omit [Fintype V] in
/-- For a marked signed assignment, a vertex set of imbalance four with exactly six
boundary edges is a `BadShore`. -/
lemma MarkedAssignment.badShore (h : MarkedAssignment G B Z f) (hbal : balance B Q = 4)
    (hQ6 : (cutEdges G Q).card = 6) : BadShore G B Z f Q := by
  have hs := h.cut_le Q
  have hsub : Q ∩ Z ∩ B ⊆ Z ∩ B := fun _ hv => Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2, (Finset.mem_inter.mp hv).2⟩
  have hp := Finset.card_le_card hsub
  rw [h.positive] at hp
  have hmark := Finset.card_inter_add_card_sdiff (Q ∩ Z) B
  have hZsize := balance_eq B (Q ∩ Z)
  have hm : Q ∩ Z = Z ∩ B := by
    have h₁ : Q ∩ Z ∩ B = Z ∩ B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h.positive]; omega)
    have h₂ : Q ∩ Z ∩ B = Q ∩ Z :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact h₂.symm.trans h₁
  refine ⟨hbal, hQ6, hm, ?_⟩
  apply (Finset.sum_eq_sum_iff_of_le (h.outward_le Q)).mp
  rw [h.cut_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  omega

omit [Fintype V] in
/-- An edge at a vertex of a `BadShore` whose value counted outwards from that vertex is
not `1` has its other end in the shore. -/
lemma BadShore.mem_of_value (hb : BadShore G B Z f Q) {e : E} {p q : V} (hj : Joins G e p q)
    (hp : p ∈ Q) (hval : valueAt G f p e ≠ 1) : q ∈ Q := by
  by_contra hq
  have h := hb.saturated e (hj.mem_cut hp hq)
  rw [hj.outward_eq hp hq] at h
  exact hval h

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma valueAt_ne_one_of_zero {e : E} (p : V) (h0 : f e = 0) : valueAt G f p e ≠ 1 := by
  unfold valueAt
  split_ifs <;> omega

omit [Fintype V] in
/-- In a loopless cubic graph, for a marked signed assignment supported exactly on
`M ∪ N`, a positive mark meeting three edges of `M` has an incidence of value `-1`. -/
lemma MarkedAssignment.exists_minority (h : MarkedAssignment G B Z f) (hc : IsLooplessCubic G)
    (hsupp : ∀ e, f e = 0 ↔ e ∉ M ∪ N) {v : V} (hvZ : v ∈ Z) (hvB : v ∈ B)
    (h3 : (incidentEdges G v ∩ M).card = 3) :
    ∃ e ∈ incidentEdges G v, valueAt G f v e = -1 := by
  by_contra hcon
  push Not at hcon
  have hone : ∀ e ∈ incidentEdges G v, valueAt G f v e = 1 := by
    intro e he
    have hne : f e ≠ 0 := fun h0 =>
      ((hsupp e).mp h0) (Finset.mem_union_left _ (mem_of_card_three hc h3 he))
    have hu := abs_le.mp (h.unit e)
    have hn := hcon e he
    unfold valueAt at hn ⊢
    split_ifs at hn ⊢ <;> omega
  have hdiv : divergence G f v = 1 := (h.div v).trans (by simp [hvZ, hvB])
  rw [divergence_eq_sum_incident hc.1, Finset.sum_congr rfl hone, Finset.sum_const,
    card_incidentEdges_of_isLooplessCubic hc] at hdiv
  norm_num at hdiv

/-! ### The three positions -/

/-- Two marks of the same sign joined by an edge, the first meeting three edges of `M`. -/
def ShoreAdjacent (G : OrientedGraph V E) (M : Finset E) (B Z : Finset V) : Prop :=
  ∃ (x y : V) (e : E), x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ (x ∈ B ↔ y ∈ B) ∧
    (incidentEdges G x ∩ M).card = 3 ∧ Joins G e x y

/-- Two marks of the same sign, with three edges of `M` each, joined by a path of length
three through unmarked vertices whose middle edge lies outside `M ∪ N`; both end
incidences disagree with the sign. -/
def ShorePath (G : OrientedGraph V E) (M N : Finset E) (B Z : Finset V) (f : E → ℤ) : Prop :=
  ∃ (x y u v : V) (e e' t : E), x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ (x ∈ B ↔ y ∈ B) ∧
    (incidentEdges G x ∩ M).card = 3 ∧ (incidentEdges G y ∩ M).card = 3 ∧
    u ∉ Z ∧ v ∉ Z ∧ Joins G e x u ∧ Joins G e' y v ∧ t ∉ M ∪ N ∧ Joins G t u v ∧
    ¬ Agrees G B f x e ∧ ¬ Agrees G B f y e'

/-- A mark with three edges of `M` one of whose incidences disagrees with its sign and
leads to an unmarked vertex joined, by an edge outside `M ∪ N`, to a mark of the same
sign with one edge of `M`. -/
def ShoreAttach (G : OrientedGraph V E) (M N : Finset E) (B Z : Finset V) (f : E → ℤ) : Prop :=
  ∃ (x z w : V) (e t : E), x ∈ Z ∧ z ∈ Z ∧ (x ∈ B ↔ z ∈ B) ∧
    (incidentEdges G x ∩ M).card = 3 ∧ (incidentEdges G z ∩ M).card = 1 ∧ w ∉ Z ∧
    Joins G e x w ∧ t ∉ M ∪ N ∧ Joins G t z w ∧ ¬ Agrees G B f x e

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma not_agrees {x : V} {e : E} (hxB : x ∈ B) (hval : valueAt G f x e = -1) :
    ¬ Agrees G B f x e := by
  intro hA
  rw [Agrees, hval] at hA
  simp [hxB] at hA

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma eq_or_eq_of_card_two {S : Finset V} (hS : S.card = 2) {w q p : V} (hw : w ∈ S)
    (hq : q ∈ S) (hwq : w ≠ q) (hp : p ∈ S) : p = w ∨ p = q := by
  obtain ⟨c, d, -, rfl⟩ := Finset.card_eq_two.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw hq hp
  rcases hw with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hp with rfl | rfl <;>
    simp_all

omit [Fintype V] in
/-- The case in which one of the two marks of the shore meets three edges of `M`. -/
private lemma classify_of_three (hc : IsLooplessCubic G) (md : MarkData G M N Z)
    (hTT : ∀ e, e ∉ M ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z))
    (h : MarkedAssignment G B Z f) (hsupp : ∀ e, f e = 0 ↔ e ∉ M ∪ N)
    (hb : BadShore G B Z f Q) (hQB : Q ⊆ B) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q)
    (hxZ : x ∈ Z) (hyZ : y ∈ Z) (hxy : x ≠ y) (hU : ∀ p ∈ Q, p ∈ Z → p = x ∨ p = y)
    (hW : (Q \ Z).card = 2) (h3 : (incidentEdges G x ∩ M).card = 3) :
    ShoreAdjacent G M B Z ∨ ShorePath G M N B Z f ∨ ShoreAttach G M N B Z f := by
  have hloop := hc.1
  have hxB := hQB hx
  have hyB := hQB hy
  have hsame : x ∈ B ↔ y ∈ B := ⟨fun _ => hyB, fun _ => hxB⟩
  obtain ⟨e, he, hval⟩ := h.exists_minority hc hsupp hxZ hxB h3
  obtain ⟨w, hwx, hj⟩ := exists_joins hloop he
  have hwQ : w ∈ Q := hb.mem_of_value hj hx (by rw [hval]; decide)
  have heM : e ∈ M := mem_of_card_three hc h3 he
  by_cases hwZ : w ∈ Z
  · rcases hU w hwQ hwZ with rfl | rfl
    · exact absurd rfl hwx
    · exact Or.inl ⟨x, w, e, hxZ, hwZ, hxy, hsame, h3, hj⟩
  -- the edge outside `M ∪ N` at `w`
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [md.card_unmarked hc hwZ]; decide :
    0 < (incidentEdges G w \ (M ∪ N)).card)
  obtain ⟨htw, htz⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨q, hqw, hjt⟩ := exists_joins hloop htw
  have hqQ : q ∈ Q :=
    hb.mem_of_value hjt hwQ (valueAt_ne_one_of_zero w ((hsupp t).mpr htz))
  have hqx : q ≠ x := by
    rintro rfl
    exact htz (Finset.mem_union_left _ (mem_of_card_three hc h3 hjt.symm.mem_incident))
  by_cases hqZ : q ∈ Z
  · rcases hU q hqQ hqZ with rfl | rfl
    · exact absurd rfl hqx
    · rcases md.card_mark hc hqZ with ⟨h1, -⟩ | ⟨h3', -⟩
      · exact Or.inr (Or.inr ⟨x, q, w, e, t, hxZ, hqZ, hsame, h3, h1, hwZ, hj, htz, hjt.symm,
          not_agrees hxB hval⟩)
      · exact absurd (Finset.mem_union_left _ (mem_of_card_three hc h3' hjt.symm.mem_incident))
          htz
  have hwW : w ∈ Q \ Z := Finset.mem_sdiff.mpr ⟨hwQ, hwZ⟩
  have hqW : q ∈ Q \ Z := Finset.mem_sdiff.mpr ⟨hqQ, hqZ⟩
  rcases md.card_mark hc hyZ with ⟨-, h2⟩ | ⟨h3', -⟩
  · -- `y` meets an edge outside `M ∪ N`, which has nowhere to go
    exfalso
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by rw [h2]; decide :
      0 < (incidentEdges G y \ (M ∪ N)).card)
    obtain ⟨hsy, hsz⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨r, -, hjs⟩ := exists_joins hloop hsy
    have hrQ : r ∈ Q :=
      hb.mem_of_value hjs hy (valueAt_ne_one_of_zero y ((hsupp s).mpr hsz))
    have hrZ : r ∉ Z := by
      intro hr
      apply hTT s hsz
      rcases hjs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₁ ▸ hyZ, h₂ ▸ hr⟩
      · exact ⟨h₁ ▸ hr, h₂ ▸ hyZ⟩
    rcases eq_or_eq_of_card_two hW hwW hqW (Ne.symm hqw) (Finset.mem_sdiff.mpr ⟨hrQ, hrZ⟩) with
      rfl | rfl
    · have hst : s = t := md.zero_unique hc hwZ hjs.symm.mem_incident hsz htw htz
      subst hst
      exact hqZ (hjs.symm.eq_right hjt ▸ hyZ)
    · have hst : s = t :=
        md.zero_unique hc hqZ hjs.symm.mem_incident hsz hjt.symm.mem_incident htz
      subst hst
      exact hwZ (hjs.eq_left hjt ▸ hyZ)
  · obtain ⟨e', he', hval'⟩ := h.exists_minority hc hsupp hyZ hyB h3'
    obtain ⟨w', hwy, hj'⟩ := exists_joins hloop he'
    have hwQ' : w' ∈ Q := hb.mem_of_value hj' hy (by rw [hval']; decide)
    by_cases hwZ' : w' ∈ Z
    · rcases hU w' hwQ' hwZ' with rfl | rfl
      · exact Or.inl ⟨y, w', e', hyZ, hwZ', hxy.symm, hsame.symm, h3', hj'⟩
      · exact absurd rfl hwy
    rcases eq_or_eq_of_card_two hW hwW hqW (Ne.symm hqw)
      (Finset.mem_sdiff.mpr ⟨hwQ', hwZ'⟩) with rfl | rfl
    · exfalso
      have hee : e' = e := md.matching_unique hwZ hj'.symm.mem_incident
        (mem_of_card_three hc h3' he') hj.symm.mem_incident heM
      subst hee
      exact hxy (hj.eq_left hj')
    · exact Or.inr (Or.inl ⟨x, y, w, w', e, e', t, hxZ, hyZ, hxy, hsame, h3, h3', hwZ, hwZ',
        hj, hj', htz, hjt, not_agrees hxB hval, not_agrees hyB hval'⟩)

omit [Fintype V] in
/-- The positive case of the classification. -/
private lemma classify_pos (hc : IsLooplessCubic G) (md : MarkData G M N Z)
    (hTT : ∀ e, e ∉ M ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z))
    (h : MarkedAssignment G B Z f) (hsupp : ∀ e, f e = 0 ↔ e ∉ M ∪ N)
    (hQ4 : Q.card = 4) (hQ6 : (cutEdges G Q).card = 6) (hbal : balance B Q = 4) :
    ShoreAdjacent G M B Z ∨ ShorePath G M N B Z f ∨ ShoreAttach G M N B Z f := by
  have hloop := hc.1
  have hb := h.badShore hbal hQ6
  have hQB : Q ⊆ B := by
    have h₁ := balance_eq B Q
    have h₂ := Finset.card_inter_add_card_sdiff Q B
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
  have hmarks : (Q ∩ Z).card = 2 := by rw [hb.marks, h.positive]
  have hW : (Q \ Z).card = 2 := by
    have := Finset.card_inter_add_card_sdiff Q Z
    omega
  obtain ⟨a, a', haa', hpair⟩ := Finset.card_eq_two.mp hmarks
  have ha : a ∈ Q ∧ a ∈ Z := Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_self a _)
  have ha' : a' ∈ Q ∧ a' ∈ Z :=
    Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a'))
  have hU : ∀ p ∈ Q, p ∈ Z → p = a ∨ p = a' := by
    intro p hpQ hpZ
    have hp : p ∈ Q ∩ Z := Finset.mem_inter.mpr ⟨hpQ, hpZ⟩
    rw [hpair] at hp
    simpa using hp
  rcases md.card_mark hc ha.2 with ⟨-, h2⟩ | ⟨h3, -⟩
  · rcases md.card_mark hc ha'.2 with ⟨-, h2'⟩ | ⟨h3', -⟩
    · -- two marks with one edge of `M` each cannot share the two unmarked vertices
      exfalso
      have step : ∀ s ∈ incidentEdges G a \ (M ∪ N), ∃ p, p ∈ Q \ Z ∧ Joins G s a p := by
        intro s hs
        obtain ⟨hsa, hsz⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨p, -, hjs⟩ := exists_joins hloop hsa
        have hpQ : p ∈ Q :=
          hb.mem_of_value hjs ha.1 (valueAt_ne_one_of_zero a ((hsupp s).mpr hsz))
        have hpZ : p ∉ Z := by
          intro hp
          apply hTT s hsz
          rcases hjs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact ⟨h₁ ▸ ha.2, h₂ ▸ hp⟩
          · exact ⟨h₁ ▸ hp, h₂ ▸ ha.2⟩
        exact ⟨p, Finset.mem_sdiff.mpr ⟨hpQ, hpZ⟩, hjs⟩
      obtain ⟨s₁, s₂, hs12, hss⟩ := Finset.card_eq_two.mp h2
      have hs₁ : s₁ ∈ incidentEdges G a \ (M ∪ N) := hss ▸ Finset.mem_insert_self s₁ _
      have hs₂ : s₂ ∈ incidentEdges G a \ (M ∪ N) :=
        hss ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
      obtain ⟨p₁, hp₁, hj₁⟩ := step s₁ hs₁
      obtain ⟨p₂, hp₂, hj₂⟩ := step s₂ hs₂
      have hp12 : p₁ ≠ p₂ := by
        rintro rfl
        exact hs12 (md.zero_unique hc (Finset.mem_sdiff.mp hp₁).2 hj₁.symm.mem_incident
          (Finset.mem_sdiff.mp hs₁).2 hj₂.symm.mem_incident (Finset.mem_sdiff.mp hs₂).2)
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by rw [h2']; decide :
        0 < (incidentEdges G a' \ (M ∪ N)).card)
      obtain ⟨hsa, hsz⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨p, -, hjs⟩ := exists_joins hloop hsa
      have hpQ : p ∈ Q :=
        hb.mem_of_value hjs ha'.1 (valueAt_ne_one_of_zero a' ((hsupp s).mpr hsz))
      have hpZ : p ∉ Z := by
        intro hp
        apply hTT s hsz
        rcases hjs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨h₁ ▸ ha'.2, h₂ ▸ hp⟩
        · exact ⟨h₁ ▸ hp, h₂ ▸ ha'.2⟩
      rcases eq_or_eq_of_card_two hW hp₁ hp₂ hp12 (Finset.mem_sdiff.mpr ⟨hpQ, hpZ⟩) with
        rfl | rfl
      · have hst : s = s₁ := md.zero_unique hc hpZ hjs.symm.mem_incident hsz
          hj₁.symm.mem_incident (Finset.mem_sdiff.mp hs₁).2
        subst hst
        exact haa' (hj₁.eq_left hjs)
      · have hst : s = s₂ := md.zero_unique hc hpZ hjs.symm.mem_incident hsz
          hj₂.symm.mem_incident (Finset.mem_sdiff.mp hs₂).2
        subst hst
        exact haa' (hj₂.eq_left hjs)
    · have hres := classify_of_three hc md hTT h hsupp hb hQB ha'.1 ha.1 ha'.2 ha.2 haa'.symm
        (fun p hpQ hpZ => (hU p hpQ hpZ).symm) hW h3'
      exact hres
  · exact classify_of_three hc md hTT h hsupp hb hQB ha.1 ha'.1 ha.2 ha'.2 haa' hU hW h3

/-! ### Reversing all signs -/

omit [DecidableEq E] in
/-- Reversing the assignment exchanges the two sign classes. -/
lemma MarkedAssignment.flip (h : MarkedAssignment G B Z f) :
    MarkedAssignment G (Finset.univ \ B) Z (fun e => -f e) where
  positive := by
    have heq : Z ∩ (Finset.univ \ B) = Z \ B := by
      ext v
      simp
    rw [heq, h.negative]
  negative := by
    have heq : Z \ (Finset.univ \ B) = Z ∩ B := by
      ext v
      simp
    rw [heq, h.positive]
  unit := fun e => by rw [abs_neg]; exact h.unit e
  div := by
    intro v
    have hd := h.div v
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    by_cases hv : v ∈ B <;> by_cases hz : v ∈ Z <;> simp [hv, hz] at hd ⊢ <;> linarith

lemma balance_flip (B X : Finset V) : balance (Finset.univ \ B) X = -balance B X := by
  unfold balance
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ B <;> simp [hx]

omit [Fintype E] [DecidableEq E] in
lemma agrees_flip (B : Finset V) (f : E → ℤ) (m : V) (e : E) :
    Agrees G (Finset.univ \ B) (fun e => -f e) m e ↔ Agrees G B f m e := by
  unfold Agrees valueAt
  by_cases hs : G.src e = m <;> by_cases hm : m ∈ B <;> simp [hs, hm] <;> constructor <;>
    intro h <;> linarith

/-- **Classification of four-vertex shores.** In a loopless cubic graph with `MarkData`
in which no edge outside `M ∪ N` joins two marks, let a marked signed assignment be
supported exactly on `M ∪ N`. If four vertices have imbalance four in absolute value and
exactly six boundary edges, two marks of the same sign are in the adjacent, the path or
the attachment position. -/
theorem classify (hc : IsLooplessCubic G) (md : MarkData G M N Z)
    (hTT : ∀ e, e ∉ M ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z))
    (h : MarkedAssignment G B Z f) (hsupp : ∀ e, f e = 0 ↔ e ∉ M ∪ N)
    (hQ4 : Q.card = 4) (hQ6 : (cutEdges G Q).card = 6) (hbal : |balance B Q| = 4) :
    ShoreAdjacent G M B Z ∨ ShorePath G M N B Z f ∨ ShoreAttach G M N B Z f := by
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 4)).mp hbal with hpos | hneg
  · exact classify_pos hc md hTT h hsupp hQ4 hQ6 hpos
  · have hsupp' : ∀ e, (fun e => -f e) e = 0 ↔ e ∉ M ∪ N := fun e => by
      rw [← hsupp e]
      exact neg_eq_zero
    have hres := classify_pos hc md hTT h.flip hsupp' hQ4 hQ6
      (by rw [balance_flip, hneg]; decide)
    have hiff : ∀ x y : V, (x ∈ Finset.univ \ B ↔ y ∈ Finset.univ \ B) → (x ∈ B ↔ y ∈ B) := by
      intro x y hxy
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hxy
      tauto
    rcases hres with ⟨x, y, e, hx, hy, hxy, hs, h3, hj⟩ |
      ⟨x, y, u, v, e, e', t, hx, hy, hxy, hs, h3, h3', hu, hv, hj, hj', ht, hjt, hA, hA'⟩ |
      ⟨x, z, w, e, t, hx, hz, hs, h3, h1, hw, hj, ht, hjt, hA⟩
    · exact Or.inl ⟨x, y, e, hx, hy, hxy, hiff x y hs, h3, hj⟩
    · exact Or.inr (Or.inl ⟨x, y, u, v, e, e', t, hx, hy, hxy, hiff x y hs, h3, h3', hu, hv,
        hj, hj', ht, hjt, fun hh => hA ((agrees_flip B f x e).mpr hh),
        fun hh => hA' ((agrees_flip B f y e').mpr hh)⟩)
    · exact Or.inr (Or.inr ⟨x, z, w, e, t, hx, hz, hiff x z hs, h3, h1, hw, hj, ht, hjt,
        fun hh => hA ((agrees_flip B f x e).mpr hh)⟩)

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
