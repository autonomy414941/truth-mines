module

public import TruthMines.Results.FewDistances.ThreeDistance64.ManyGroups
public import TruthMines.Results.FewDistances.SharpThree.Barycentric

/-! # The omitted color in a unit-scale four-anchor chart

Only a short diameter is required of the omitted set. The older one-scale
chart lemmas are applied to two marks at a time, never to the whole set.
-/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open TruthMines.FewDistances.FiniteRatio.SWFive
  (Apex Line ChartFrame coexistence_apex_height_eq maximal_chart_territory unit_support_on_chart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The omitted chart data, allowing several distances within C. -/
structure UnitOmittedFrame (B : AffineBasis (Fin 4) ℝ E) (S C : Finset E) : Prop where
  subset : C ⊆ S
  anchors : ∀ i,B i∈S
  diameter : ∀ x∈S,∀ y∈S,‖x-y‖≤1
  anchorDistances : ∀ i j,i≠j → ‖B i-B j‖=1
  crossDistances : ∀ x∈C,∀ j,‖x-B j‖=1
  short : ∀ x∈C,∀ y∈C,‖x-y‖<1/2
  cap : ∀ x∈C,∀ i,|B.coord i x|≤1

variable {B : AffineBasis (Fin 4) ℝ E} {S C : Finset E}

theorem UnitOmittedFrame.territory (h : UnitOmittedFrame B S C) {x : E} (hx : x∈C) :
    (∃ i,Apex (fun k => B.coord k x) i) ∨ (∃ i j,Line (fun k => B.coord k x) i j) := by
  apply maximal_chart_territory _ (B.sum_coord_apply_eq_one x) (h.cap x hx)
  intro j
  obtain ⟨f,hf,hfx,hfj,_,_⟩ := unit_support_on_chart B (S : Set E) h.anchors h.diameter
    x (B j) (h.subset hx) (h.anchors j) (h.crossDistances x hx j)
  rw [TruthMines.FewDistances.FiniteRatio.SWFive.ev_at_anchor] at hfj
  exact ⟨f,hf,hfj,hfx⟩

private theorem UnitOmittedFrame.pairFrame [DecidableEq E]
    (h : UnitOmittedFrame B S C) {x y : E} (hx : x∈C) (hy : y∈C) (hxy : x≠y) :
    ChartFrame B S ({x,y} : Finset E) ‖x-y‖ := by
  have hsub (z : E) (hz : z∈({x,y} : Finset E)) : z∈C := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hxy),h.short x hx y hy,
    fun z hz => h.subset (hsub z hz),h.anchors,h.diameter,h.anchorDistances,
    fun z hz j => h.crossDistances z (hsub z hz) j,?_,fun z hz j => h.cap z (hsub z hz) j⟩
  intro p hp q hq hpq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact (hpq rfl).elim
  · rfl
  · exact norm_sub_rev _ _
  · exact (hpq rfl).elim

theorem UnitOmittedFrame.apex_same_index (h : UnitOmittedFrame B S C)
    {x y : E} (hx : x∈C) (hy : y∈C) {i j : Fin 4}
    (hi : Apex (fun k => B.coord k x) i) (hj : Apex (fun k => B.coord k y) j) :
    i=j := by
  classical
  by_cases hxy : x=y
  · subst y
    by_contra hij
    have ho := (hi.2.2 j (fun he => hij he.symm)).1
    linarith [hi.2.1,hj.1]
  · exact (h.pairFrame hx hy hxy).apex_same_index (by simp) (by simp) hi hj

theorem UnitOmittedFrame.line_same_pair (h : UnitOmittedFrame B S C)
    {x y : E} (hx : x∈C) (hy : y∈C) {i j k l : Fin 4}
    (hi : Line (fun n => B.coord n x) i j) (hj : Line (fun n => B.coord n y) k l) :
    Line (fun n => B.coord n y) i j := by
  classical
  by_cases hxy : x=y
  · simpa [hxy] using hi
  · exact (h.pairFrame hx hy hxy).line_members_same_negative_pair (by simp) (by simp) hi hj

/-- One strict apex is the only pure apex in its omitted group, without
requiring an order-minimum choice among the apices. -/
theorem UnitOmittedFrame.strict_apex_unique (h : UnitOmittedFrame B S C)
    {x y : E} (hx : x∈C) (hy : y∈C) {i j : Fin 4}
    (hi : Apex (fun k => B.coord k x) i) (hj : Apex (fun k => B.coord k y) j)
    (hstrict : -B.coord i x < 1) : x=y := by
  have hIJ := h.apex_same_index hx hy hi hj
  subst j
  have hposX : 0 < -B.coord i x := by linarith [hi.1]
  have hposY : 0 < -B.coord i y := by linarith [hj.1]
  have ho (k : Fin 4) (hk : k≠i) : 0 < B.coord k x := by
    linarith [(hi.2.2 k hk).1]
  obtain ⟨hxy,hEq⟩ := coexistence_apex_height_eq B (S : Set E) h.anchors h.diameter
    x y (h.subset hx) (h.subset hy) (h.crossDistances x hx) i hposX hposY hi.2.1 ho
  have hstrictY : -B.coord i y < 1 := by linarith
  have hoY (k : Fin 4) (hk : k≠i) : 0 < B.coord k y := by
    linarith [(hj.2.2 k hk).1]
  obtain ⟨hyx,_⟩ := coexistence_apex_height_eq B (S : Set E) h.anchors h.diameter
    y x (h.subset hy) (h.subset hx) (h.crossDistances y hy) i hposY hposX hj.2.1 hoY
  exact hEq (le_antisymm hxy hyx) hstrict

/-- When no replacement coefficient is saturated, the omitted color
is a singleton. -/
theorem UnitOmittedFrame.card_eq_one_of_unsaturated (h : UnitOmittedFrame B S C)
    (hne : C.Nonempty) (hu : ∀ x∈C,∀ i,|B.coord i x|<1) : C.card=1 := by
  have hA (x : E) (hx : x∈C) : ∃ i,Apex (fun k => B.coord k x) i := by
    rcases h.territory hx with hA | ⟨i,j,hij⟩
    · exact hA
    · obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ :=
        TruthMines.FewDistances.FiniteRatio.SWFive.two_others i j hij.1
      have hr := hij.2.2.2.2 k hik.symm hjk.symm
      exact False.elim (by simpa [hr] using hu x hx k)
  have h1 : C.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,hi⟩ := hA x hx
    obtain ⟨j,hj⟩ := hA y hy
    exact h.strict_apex_unique hx hy hi hj (by linarith [(abs_lt.mp (hu x hx i)).1])
  have h0 : 0<C.card := Finset.card_pos.mpr hne
  omega

end TruthMines.FewDistances.ThreeDistance64
