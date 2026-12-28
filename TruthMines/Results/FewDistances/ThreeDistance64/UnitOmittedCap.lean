module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitOmittedFrame

/-! # A general omitted color has a bounded planar part and a line part -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators
open Classical
open TruthMines.FewDistances.FiniteRatio.SWFive (Apex Line distinct_fills_four two_others)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Line marks with a fixed negative pair lie on the direction of that
pair of anchors. -/
private theorem line_pair_difference (B : AffineBasis (Fin 4) ℝ E) {x y : E}
    {i j : Fin 4} (hx : Line (fun k => B.coord k x) i j) (hy : Line (fun k => B.coord k y) i j) :
    y-x=(B.coord i y-B.coord i x) • (B i-B j) := by
  classical
  obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ := two_others i j hx.1
  have hJ : B.coord j y-B.coord j x = -(B.coord i y-B.coord i x) := by
    linarith [hx.2.2.2.1,hy.2.2.2.1]
  have hsum : ∑ s,(B.coord s y-B.coord s x) • B s = y-x := by
    simp only [sub_smul,Finset.sum_sub_distrib,B.linear_combination_coord_eq_self]
  rw [← hsum, ← distinct_fills_four i j k l hx.1 hik hil hjk hjl hkl]
  rw [Finset.sum_insert (by simp [hx.1,hik,hil]),
    Finset.sum_insert (by simp [hjk,hjl]), Finset.sum_insert (by simp [hkl]), Finset.sum_singleton]
  simp only [hx.2.2.2.2 k hik.symm hjk.symm,hy.2.2.2.2 k hik.symm hjk.symm,
    hx.2.2.2.2 l hil.symm hjl.symm,hy.2.2.2.2 l hil.symm hjl.symm,
    sub_self,zero_smul,add_zero,hJ]
  module

variable {B : AffineBasis (Fin 4) ℝ E} {S C : Finset E}

/-- At most two omitted marks are of line type. -/
private theorem omitted_line_card_le_two (h : UnitOmittedFrame B S C) (hU : UltrametricMarks C) :
    (C.filter (fun x => ∃ i j,Line (fun k => B.coord k x) i j)).card ≤ 2 := by
  classical
  let L := C.filter (fun x => ∃ i j,Line (fun k => B.coord k x) i j)
  change L.card≤2
  by_cases hn : L.Nonempty
  · obtain ⟨p,hp⟩ := hn
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨i,j,hPi⟩ := hp'.2
    apply card_le_two_of_ultrametric_line (hU.restrict (Finset.filter_subset _ _)) (o := p)
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    obtain ⟨k,l,hyl⟩ := hy'.2
    have hYi := h.line_same_pair hp'.1 hy'.1 hPi hyl
    have hdiff := line_pair_difference B hPi hYi
    exact ⟨B.coord i y-B.coord i p,by rw [← hdiff]; abel⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

variable [FiniteDimensional ℝ E]

/-- Pure apices are either one strict apex or a planar saturated set. -/
private theorem omitted_apex_card_le_levels_add_three (h : UnitOmittedFrame B S C)
    (hdim : Module.finrank ℝ E=3) (D : Finset ℝ)
    (hD : ∀ x∈C,∀ y∈C,x≠y → ‖x-y‖∈D) (hU : UltrametricMarks C) :
    (C.filter (fun x => ∃ i,Apex (fun k => B.coord k x) i)).card ≤ D.card+3 := by
  classical
  let P := C.filter (fun x => ∃ i,Apex (fun k => B.coord k x) i)
  change P.card ≤ D.card+3
  have hsub : P ⊆ C := Finset.filter_subset _ _
  by_cases hstrict : ∃ x∈P, ∃ i,Apex (fun k => B.coord k x) i ∧ -B.coord i x<1
  · obtain ⟨x,hx,i,hi,his⟩ := hstrict
    have hsame (y : E) (hy : y∈P) : x=y := by
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hy).2
      exact h.strict_apex_unique (hsub hx) (hsub hy) hi hj his
    have h1 : P.card≤1 := Finset.card_le_one.mpr
      (fun y hy z hz => (hsame y hy).symm.trans (hsame z hz))
    omega
  · by_cases hn : P.Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hx).2
      have hlevel (y : E) (hy : y∈P) : B.coord i y = -1 := by
        obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hy).2
        have hIJ := h.apex_same_index (hsub hx) (hsub hy) hi hj
        subst j
        have hs : ¬ -B.coord i y < 1 := fun hsy => hstrict ⟨y,hy,i,hj,hsy⟩
        linarith [hj.2.1,le_of_not_gt hs]
      let f := (B.coord i).linear
      let L := f.ker
      obtain ⟨j,hji⟩ := exists_ne i
      have hf : f (B i-B j)=1 := by
        change (B.coord i).linear (B i -ᵥ B j) = 1
        rw [AffineMap.linear_apply_vsub,B.coord_apply_eq,B.coord_apply_ne hji.symm]
        change (1:ℝ)-0=1
        simp
      have hL : Module.finrank ℝ L ≤ 2 :=
        finrank_kernel_le_two_of_nonzero_witness hdim f _ (by rw [hf]; norm_num)
      apply ultrametric_affine_plane_card L hL P D _ (fun x hx y hy => hD x (hsub hx) y (hsub hy))
        (hU.restrict hsub)
      intro y hy z hz
      change (B.coord i).linear (y -ᵥ z) = 0
      rw [AffineMap.linear_apply_vsub,hlevel y hy,hlevel z hz,vsub_self]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- An omitted color has at most k+5 marks when it uses k positive labels.
In particular the safe ceiling for three labels is eight, already enough
to contradict sixty-five after two determinant-maximal omissions. -/
theorem UnitOmittedFrame.card_le_levels_add_five (h : UnitOmittedFrame B S C)
    (hdim : Module.finrank ℝ E=3) (D : Finset ℝ)
    (hD : ∀ x∈C,∀ y∈C,x≠y → ‖x-y‖∈D) (hU : UltrametricMarks C) :
    C.card ≤ D.card+5 := by
  classical
  let P := C.filter (fun x => ∃ i,Apex (fun k => B.coord k x) i)
  let L := C.filter (fun x => ∃ i j,Line (fun k => B.coord k x) i j)
  have hsub : C ⊆ P ∪ L := by
    intro x hx
    rcases h.territory hx with hp|hl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hp⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hl⟩))
  have hcp : P.card≤D.card+3 := omitted_apex_card_le_levels_add_three h hdim D hD hU
  have hcl : L.card≤2 := omitted_line_card_le_two h hU
  have he := (Finset.card_le_card hsub).trans (Finset.card_union_le P L)
  omega

end TruthMines.FewDistances.ThreeDistance64
