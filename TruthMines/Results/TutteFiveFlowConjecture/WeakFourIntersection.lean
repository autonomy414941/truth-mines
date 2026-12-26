module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourAssignment

/-!
# Two cuts on different partitions of the four marks

Let `G` be a loopless cubic cyclically 6-edge-connected graph with two marked signed
assignments `f`, `g` on the same four marks, such that `g` vanishes wherever `f` does and
the two positive pairs share exactly one mark. Let `X` be a `BadShore` of `f` and `Y` a
`BadShore` of `g`, that is, vertex sets of imbalance four with exactly six boundary edges,
all of value one outwards, whose marks are exactly the positive marks. By
`MarkedAssignment.exists_saturated_six_cut` such shores exist when `G` has no nowhere-zero
5-flow.

Under these hypotheses the quadrant `X ∩ Y` contains exactly one mark and has an odd
number of boundary edges. `crossing` then derives from cut submodularity that one of the
four shores `X`, `Y` and their complements has exactly four vertices, and that one of the
four quadrants is a single vertex. No conclusion is drawn for arbitrary six-edge cuts or
from nested supports alone.

`fiveFlow_of_common_blocked` excludes the singleton quadrant when every vertex has an
incident edge that is blocked for both assignments, and `fiveFlow_of_separated_marks`
applies this to an assignment and its reversal on a vertex set whose boundary carries
only zeros.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {B B' Z X Y : Finset V} {f g : E → ℤ}

omit [Fintype V] in
private lemma BadShore.nonzero (hX : BadShore G B Z f X) {e : E}
    (he : e ∈ cutEdges G X) : f e ≠ 0 := by
  intro hz
  have := hX.saturated e he
  simp [outward, hz] at this

omit [Fintype V] in
private lemma inter_odd (h : MarkedAssignment G B Z f)
    (hX : BadShore G B Z f X) (hY : BadShore G B' Z g Y)
    (hs : ∀ e, f e = 0 → g e = 0) (hdiff : (Z ∩ B ∩ B').card = 1) :
    Odd (cutEdges G (X ∩ Y)).card := by
  have hn : ∀ e ∈ cutEdges G (X ∩ Y), f e ≠ 0 := by
    intro e he hf
    have hx : e ∉ cutEdges G X := fun heX => hX.nonzero heX hf
    have hy : e ∉ cutEdges G Y := fun heY => hY.nonzero heY (hs e hf)
    simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_inter] at he hx hy
    tauto
  have hpar : Even (∑ e ∈ cutEdges G (X ∩ Y), (1 - outward G f (X ∩ Y) e)) := by
    refine Finset.even_sum _ fun e he => ?_
    have hb := abs_le.mp (h.unit e)
    have hne := hn e he
    rw [Int.even_iff]
    unfold outward
    split <;> omega
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, h.cut_sum] at hpar
  have hmarks : X ∩ Y ∩ Z = Z ∩ B ∩ B' := by
    calc
      X ∩ Y ∩ Z = (X ∩ Z) ∩ (Y ∩ Z) := by ext; simp
      _ = Z ∩ B ∩ B' := by rw [hX.marks, hY.marks]; ext; simp; tauto
  rw [hmarks, balance_eq B (Z ∩ B ∩ B')] at hpar
  have hsz := Finset.card_inter_add_card_sdiff (Z ∩ B ∩ B') B
  obtain ⟨r, hr⟩ := hpar
  rw [Nat.odd_iff]
  omega

private lemma opposite_small (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (hne : 4 ≤ (Finset.univ \ X).card) (hne' : 4 ≤ (Finset.univ \ Y).card)
    (hod : Odd X.card) (hod' : Odd Y.card)
    (hs : (cutEdges G X).card + (cutEdges G Y).card ≤ 12) :
    X.card ≤ 3 ∨ Y.card ≤ 3 := by
  by_contra! h
  have hu := t_add_two_le_cutEdges_of_cyclicallySixConnected hc hcy X (t := 4)
    (by decide) le_rfl h.1 hne
  have hv := t_add_two_le_cutEdges_of_cyclicallySixConnected hc hcy Y (t := 4)
    (by decide) le_rfl h.2 hne'
  obtain ⟨i, hi⟩ := even_card_add_cutEdges_of_isLooplessCubic hc X
  obtain ⟨j, hj⟩ := even_card_add_cutEdges_of_isLooplessCubic hc Y
  obtain ⟨k, hk⟩ := hod
  obtain ⟨l, hl⟩ := hod'
  omega

private lemma sizes (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (h : MarkedAssignment G B Z f) (hX : BadShore G B Z f X) :
    (X.card = 4 ∨ 8 ≤ X.card) ∧
    ((Finset.univ \ X).card = 4 ∨ 8 ≤ (Finset.univ \ X).card) := by
  have hk : |balance B X| = 4 := by rw [hX.imbalance]; decide
  exact ⟨h.shore_size hc hcy hk hX.six, h.shore_size hc hcy
    (by rw [h.opposite, abs_neg, hk]) (by rw [cutEdges_compl_eq_hub, hX.six])⟩

private lemma opposite_card_le {S W : Finset V} (hs : S ⊆ W) (hw : 4 ≤ (Finset.univ \ W).card) :
    4 ≤ (Finset.univ \ S).card :=
  hw.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hs))

/-- **Two bad shores for different splits.** In a loopless cubic cyclically
6-edge-connected graph, let `f` and `g` be marked signed assignments on the same marks such
that `g` vanishes wherever `f` does and the two positive pairs share exactly one mark, and
let `X` be a `BadShore` of `f` and `Y` a `BadShore` of `g`. Then one of the four shores
`X`, `Y` and their complements has exactly four vertices, and one of the four quadrants
is a single vertex. -/
theorem crossing (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (h : MarkedAssignment G B Z f) (h' : MarkedAssignment G B' Z g)
    (hX : BadShore G B Z f X) (hY : BadShore G B' Z g Y)
    (hs : ∀ e, f e = 0 → g e = 0) (hdiff : (Z ∩ B ∩ B').card = 1) :
    (X.card = 4 ∨ Y.card = 4 ∨ (Finset.univ \ X).card = 4 ∨ (Finset.univ \ Y).card = 4) ∧
    ((X ∩ Y).card = 1 ∨ (X \ Y).card = 1 ∨ (Y \ X).card = 1 ∨
      ((Finset.univ \ X) ∩ (Finset.univ \ Y)).card = 1) := by
  have hx := sizes hc hcy h hX
  have hy := sizes hc hcy h' hY
  have hup : 4 ≤ (Finset.univ \ X).card := by omega
  have hvp : 4 ≤ (Finset.univ \ Y).card := by omega
  have hq : 4 ≤ (Finset.univ \ ((Finset.univ \ X) ∩ (Finset.univ \ Y))).card := by
    refine le_trans (show 4 ≤ X.card by omega) (Finset.card_le_card ?_)
    intro v hv
    simp [hv]
  have hxy := Finset.card_inter_add_card_sdiff X Y
  have hyx := Finset.card_inter_add_card_sdiff Y X
  rw [Finset.inter_comm Y X] at hyx
  have hux := Finset.card_inter_add_card_sdiff (Finset.univ \ X) (Finset.univ \ Y)
  have huy := Finset.card_inter_add_card_sdiff (Finset.univ \ Y) (Finset.univ \ X)
  have hUx : (Finset.univ \ X) \ (Finset.univ \ Y) = Y \ X := by ext; simp [and_comm]
  have hUy : (Finset.univ \ Y) \ (Finset.univ \ X) = X \ Y := by ext; simp [and_comm]
  rw [hUx] at hux
  rw [hUy, Finset.inter_comm (Finset.univ \ Y)] at huy
  have hsub := card_cutEdges_inter_compl_add_le G X Y
  have hdif := card_cutEdges_sdiff_add_le G X Y
  rw [hX.six, hY.six] at hsub hdif
  obtain ⟨i, hi⟩ := even_card_add_cutEdges_of_isLooplessCubic hc X
  obtain ⟨j, hj⟩ := even_card_add_cutEdges_of_isLooplessCubic hc Y
  obtain ⟨l, hl⟩ := even_card_add_cutEdges_of_isLooplessCubic hc (Finset.univ \ X)
  rw [cutEdges_compl_eq_hub, hX.six] at hl
  rw [hX.six] at hi
  rw [hY.six] at hj
  obtain ⟨m, hm⟩ := even_card_add_cutEdges_of_isLooplessCubic hc (X ∩ Y)
  obtain ⟨r, hr⟩ := inter_odd h hX hY hs hdiff
  have h₁ := opposite_small hc hcy (opposite_card_le Finset.inter_subset_left hup) hq
    (by rw [Nat.odd_iff]; omega) (by rw [Nat.odd_iff]; omega) hsub
  have h₂ := opposite_small hc hcy (opposite_card_le Finset.sdiff_subset hup)
    (opposite_card_le Finset.sdiff_subset hvp)
    (by rw [Nat.odd_iff]; omega) (by rw [Nat.odd_iff]; omega) hdif
  omega

/-- The edge `e` is blocked at the vertex `v`: it carries zero, or `v` is a mark and the
value of `e` counted outwards from `v` differs from the sign of `v`. A blocked edge
incident with `v` crosses no `BadShore` (`BadShore.stays`). -/
def BlockedAt (G : OrientedGraph V E) (B Z : Finset V) (f : E → ℤ) (v : V) (e : E) : Prop :=
  f e = 0 ∨ (v ∈ Z ∧ (if G.src e = v then f e else -f e) ≠ if v ∈ B then 1 else -1)

omit [Fintype V] in
/-- An edge incident with `v` and blocked at `v` has both ends on the same side of a
`BadShore`. -/
lemma BadShore.stays (hX : BadShore G B Z f X) {v : V} {e : E}
    (hi : e ∈ incidentEdges G v) (hb : BlockedAt G B Z f v e) :
    G.src e ∈ X ↔ G.dst e ∈ X := by
  by_contra hn
  have he : e ∈ cutEdges G X := by
    rw [mem_cutEdges_iff, CrossesCut]
    tauto
  rcases hb with hz | ⟨hv, hne⟩
  · exact hX.nonzero he hz
  have hvb : v ∈ X ↔ v ∈ B := by
    have hh := Finset.ext_iff.mp hX.marks v
    simpa [hv] using hh
  have hsat := hX.saturated e he
  apply hne
  unfold outward at hsat
  by_cases hs : G.src e = v
  · by_cases hvb' : v ∈ B <;> simp [hs, hvb, hvb'] at hsat ⊢ <;> omega
  · have hd : G.dst e = v := by
      simpa [incidentEdges, hs] using hi
    rw [hd, hvb] at hn
    by_cases h : v ∈ B
    · have hnot : G.src e ∉ X := by tauto
      simpa [hs, h, hnot] using hsat
    · have hin : G.src e ∈ X := by tauto
      simp only [hs, hin, h, ↓reduceIte] at hsat ⊢
      omega

omit [Fintype V] in
private lemma not_singleton (hc : IsLooplessCubic G) (hX : BadShore G B Z f X)
    (hY : BadShore G B' Z g Y)
    (hblock : ∀ v, ∃ e ∈ incidentEdges G v, BlockedAt G B Z f v e ∧ BlockedAt G B' Z g v e)
    (Q : Finset V)
    (hQ : ∀ a b, (a ∈ X ↔ b ∈ X) → (a ∈ Y ↔ b ∈ Y) → (a ∈ Q ↔ b ∈ Q)) :
    Q.card ≠ 1 := by
  intro hcard
  obtain ⟨v, hq⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨e, he, h₁, h₂⟩ := hblock v
  have hiff := hQ _ _ (hX.stays he h₁) (hY.stays he h₂)
  rw [hq, Finset.mem_singleton, Finset.mem_singleton] at hiff
  have hi := (Finset.mem_filter.mp he).2
  apply hc.1 e
  rcases hi with h | h
  · exact (hiff.mpr h).trans h.symm
  · exact h.trans (hiff.mp h).symm

/-- In a loopless cubic cyclically 6-edge-connected graph, let `f` and `g` be marked
signed assignments on the same marks such that `g` vanishes wherever `f` does and the two
positive pairs share exactly one mark. If every vertex has an incident edge that is
blocked for both assignments, the graph has a nowhere-zero integer 5-flow. -/
theorem fiveFlow_of_common_blocked (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (h : MarkedAssignment G B Z f) (h' : MarkedAssignment G B' Z g)
    (hs : ∀ e, f e = 0 → g e = 0) (hdiff : (Z ∩ B ∩ B').card = 1)
    (hblock : ∀ v, ∃ e ∈ incidentEdges G v, BlockedAt G B Z f v e ∧ BlockedAt G B' Z g v e) :
    HasNowhereZeroIntFlow G 5 := by
  by_contra hno
  obtain ⟨X,hX⟩ := h.exists_saturated_six_cut hc hcy hno
  obtain ⟨Y,hY⟩ := h'.exists_saturated_six_cut hc hcy hno
  have hns := not_singleton hc hX hY hblock
  rcases (crossing hc hcy h h' hX hY hs hdiff).2 with h₁ | h₂ | h₃ | h₄
  · exact hns (X ∩ Y) (by intro a b hu hv; simp [hu,hv]) h₁
  · exact hns (X \ Y) (by intro a b hu hv; simp [hu,hv]) h₂
  · exact hns (Y \ X) (by intro a b hu hv; simp [hu,hv]) h₃
  · exact hns ((Finset.univ \ X) ∩ (Finset.univ \ Y))
      (by intro a b hu hv; simp [hu,hv]) h₄

omit [Fintype V] in
/-- In a loopless cubic graph every vertex has an incident edge that is blocked for a
given marked signed assignment. -/
lemma MarkedAssignment.exists_blocked (h : MarkedAssignment G B Z f) (hc : IsLooplessCubic G)
    (v : V) : ∃ e ∈ incidentEdges G v, BlockedAt G B Z f v e := by
  by_contra! hnone
  have heq : cutEdges G {v} = incidentEdges G v := by
    ext e
    have hl := hc.1 e
    by_cases hs : G.src e = v
    · have hd : G.dst e ≠ v := fun he => hl (hs.trans he.symm)
      simp [mem_cutEdges_iff, CrossesCut, incidentEdges, hs, hd]
    simp [mem_cutEdges_iff, CrossesCut, incidentEdges, hs]
  have hsum := h.cut_sum {v}
  rw [heq] at hsum
  by_cases hv : v ∈ Z
  · have h₁ : ∀ e ∈ incidentEdges G v, outward G f {v} e = if v ∈ B then 1 else -1 := by
      intro e he
      simp only [outward, Finset.mem_singleton]
      exact of_not_not fun hn => hnone e he (Or.inr ⟨hv, hn⟩)
    have hZ : ({v} : Finset V) ∩ Z = {v} := by ext a; simp; grind
    rw [Finset.sum_congr rfl h₁, Finset.sum_const, card_incidentEdges_of_isLooplessCubic hc,
      hZ, balance, Finset.sum_singleton] at hsum
    split at hsum <;> norm_num at hsum
  · have hZ : ({v} : Finset V) ∩ Z = ∅ := by ext a; simp; grind
    have hp : Even (∑ e ∈ incidentEdges G v, (1 - outward G f {v} e)) := by
      refine Finset.even_sum _ fun e he => ?_
      have hn : f e ≠ 0 := fun hz => hnone e he (Or.inl hz)
      have hu := abs_le.mp (h.unit e)
      rw [Int.even_iff]
      unfold outward
      split <;> omega
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_incidentEdges_of_isLooplessCubic hc,
      hsum, hZ, show balance B ∅ = 0 by simp [balance]] at hp
    rw [Int.even_iff, nsmul_eq_mul] at hp
    omega

/-- In a loopless cubic cyclically 6-edge-connected graph, let `f` be a marked signed
assignment and `U` a vertex set that contains exactly one positive and exactly one
negative mark and whose boundary edges all carry zero. Then the graph has a nowhere-zero
integer 5-flow. The proof reverses the assignment on `U`, which keeps a blocked incidence
at every vertex blocked, and applies `fiveFlow_of_common_blocked`. -/
theorem fiveFlow_of_separated_marks (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (h : MarkedAssignment G B Z f) (U : Finset V)
    (hp : (Z ∩ B ∩ U).card = 1) (hm : ((Z \ B) ∩ U).card = 1)
    (hzero : ∀ e ∈ cutEdges G U, f e = 0) : HasNowhereZeroIntFlow G 5 := by
  let C := (B \ U) ∪ (U \ B)
  let g : E → ℤ := fun e => if G.src e ∈ U then -f e else f e
  have hloc : ∀ v, ∀ e ∈ incidentEdges G v, g e = if v ∈ U then -f e else f e := by
    intro v e hi
    rcases (Finset.mem_filter.mp hi).2 with rfl | rfl
    · by_cases hf : f e = 0
      · simp [g, hf]
      have he : e ∉ cutEdges G U := fun he => hf (hzero e he)
      rw [mem_cutEdges_iff, CrossesCut] at he
      have hh : G.src e ∈ U ↔ G.dst e ∈ U := by tauto
      simp [g, hh]
    · rfl
  have hs : ∀ e, f e = 0 → g e = 0 := by intro e he; simp [g, he]
  have hpm := Finset.card_inter_add_card_sdiff (Z ∩ B) U
  have hnm := Finset.card_inter_add_card_sdiff (Z \ B) U
  rw [h.positive, hp] at hpm
  rw [h.negative, hm] at hnm
  have hdiff : (Z ∩ B ∩ C).card = 1 := by
    have he : Z ∩ B ∩ C = (Z ∩ B) \ U := by ext; simp [C]; tauto
    rw [he]; omega
  have h' : MarkedAssignment G C Z g := by
    constructor
    · have he : Z ∩ C = ((Z ∩ B) \ U) ∪ ((Z \ B) ∩ U) := by ext; simp [C]; tauto
      rw [he, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp; tauto)]
      omega
    · have he : Z \ C = ((Z \ B) \ U) ∪ (Z ∩ B ∩ U) := by ext; simp [C]; tauto
      rw [he, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp; tauto)]
      omega
    · intro e
      unfold g
      split <;> simpa using h.unit e
    · intro v
      have h₁ := Finset.sum_congr (s₁ := Finset.univ.filter (fun e => G.src e = v))
        rfl (fun e he => hloc v e (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp he).2⟩))
      have h₂ := Finset.sum_congr (s₁ := Finset.univ.filter (fun e => G.dst e = v))
        rfl (fun e he => hloc v e (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he).2⟩))
      rw [h₁, h₂]
      by_cases hu : v ∈ U
      · simp only [hu, ↓reduceIte, Finset.sum_neg_distrib, ← neg_sub', h.div]
        by_cases hv : v ∈ B <;> simp [C, hu, hv]
      · simp [hu, h.div, C]
  refine fiveFlow_of_common_blocked hc hcy h h' hs hdiff (fun v => ?_)
  obtain ⟨e, he, hb⟩ := h.exists_blocked hc v
  refine ⟨e, he, hb, ?_⟩
  rcases hb with hz | ⟨hv, hg⟩
  · exact Or.inl (hs e hz)
  refine Or.inr ⟨hv, ?_⟩
  rw [hloc v e he]
  by_cases hu : v ∈ U <;> by_cases hB : v ∈ B <;> by_cases hv' : G.src e = v <;>
    simp [C, hu, hB, hv'] at hg ⊢ <;> omega

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
