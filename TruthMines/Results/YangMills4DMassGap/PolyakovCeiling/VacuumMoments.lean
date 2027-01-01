module

public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.SpatialWinding

/-!
# Cylinder limits of the actual Polyakov words

Every limit is obtained from the adopted positive physical Wilson transfer
on the fixed spatial box, with an increasing integral time period.
No infinite-volume Gibbs measure or clustering hypothesis is imposed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open _root_.MeasureTheory Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Topology InnerProductSpace

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}

private theorem word_limit (hβ : 0 ≤ β) {i : (transfer 2 S hβ).Index}
    (hi : 0 < (transfer 2 S hβ).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 S hβ).value j < (transfer 2 S hβ).value i)
    (W : Word S 2) :
    Tendsto (fun k : ℕ => W.expectation β (k+2)) atTop
      (𝓝 (⟪(transfer 2 S hβ).basis i, W.op β ((transfer 2 S hβ).basis i)⟫_ℂ /
        ((transfer 2 S hβ).value i:ℂ)^W.width)) := by
  let T := transfer 2 S hβ
  refine ((T.mean_tendsto_vacuum hi hstrict W.width (W.op β)).comp
    (tendsto_add_atTop_nat 2)).congr' ?_
  filter_upwards [eventually_ge_atTop W.width] with k hk
  exact (W.mean_eq hβ (by omega : W.width < k+2))

private theorem initial_op (F : SliceObs S 2) :
    (initialWord F).op β = SliceObs.M F := by
  simp [initialWord, Word.op]

private theorem adjacent_op (F G : SliceObs S 2) :
    (adjacentWord F G).op β =
      SliceObs.M F * spatialPhysicalWilsonTransfer β * SliceObs.M G := by
  simp [adjacentWord, Word.op, SliceObs.steps]

private theorem winding_real_mean {n : ℕ} [NeZero n] (d : Fin 3) :
    (initialWord (spatialWinding (S := S) d)).expectation β n =
      (wilsonExpectation 2 (Fin.cons n S) β (windingTrace d.succ 0):ℂ) := by
  rw [initialWord_expectation, ← wilsonExpectationC_ofReal_eq]
  congr 1; funext U
  have hh := spatialWinding_at_time (S := S) U 0 d
  rw [insertTime_zero] at hh
  exact hh

private theorem winding_sq_mean {n : ℕ} [NeZero n] (d : Fin 3) :
    (initialWord ((spatialWinding (S := S) d)*(spatialWinding d))).expectation β n =
      (wilsonExpectation 2 (Fin.cons n S) β (fun U => (windingTrace d.succ 0 U)^2):ℂ) := by
  rw [initialWord_expectation, ← wilsonExpectationC_ofReal_eq]
  congr 1; funext U
  change (spatialWinding (S := S) d).1 (spatialSliceAt U 0) *
    (spatialWinding (S := S) d).1 (spatialSliceAt U 0) = _
  have hh := spatialWinding_at_time (S := S) U 0 d
  rw [insertTime_zero] at hh
  calc
    _ = (windingTrace d.succ 0 U:ℂ)*(windingTrace d.succ 0 U:ℂ) :=
      congrArg₂ (·*·) hh hh
    _ = _ := by push_cast; ring

private theorem winding_adjacent_mean {n : ℕ} [NeZero n] (hn : 2 ≤ n) (d : Fin 3) :
    (adjacentWord (spatialWinding (S := S) d) (spatialWinding d)).expectation β n =
      (wilsonExpectation 2 (Fin.cons n S) β
        (fun U => windingTrace d.succ 0 U*windingTrace d.succ (shiftSite 0 0) U):ℂ) := by
  rw [adjacentWord_expectation hn, ← wilsonExpectationC_ofReal_eq]
  congr 1; funext U
  have hh := spatialWinding_at_time (S := S) U 0 d
  have hh' := spatialWinding_at_time (S := S) U 1 d
  rw [insertTime_zero] at hh
  rw [insertTime_one] at hh'
  calc
    _ = (windingTrace d.succ 0 U:ℂ)*(windingTrace d.succ (shiftSite 0 0) U:ℂ) :=
      congrArg₂ (·*·) hh hh'
    _ = _ := (Complex.ofReal_mul _ _).symm

/-- The genuine centered Polyakov vector in the physical Hilbert space. -/
def windingVector (hβ : 0 ≤ β) (i : (transfer 2 S hβ).Index) (d : Fin 3) :
    gaugeFixed (S := S) (N := 2) :=
  SliceObs.M (spatialWinding d) ((transfer 2 S hβ).basis i)

theorem windingVector_orthogonal (hβ : 0 ≤ β) {i : (transfer 2 S hβ).Index}
    (hi : 0 < (transfer 2 S hβ).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 S hβ).value j < (transfer 2 S hβ).value i)
    (d : Fin 3) :
    ⟪(transfer 2 S hβ).basis i, windingVector hβ i d⟫_ℂ = 0 := by
  have h := word_limit hβ hi hstrict (initialWord (spatialWinding d))
  simp only [initialWord, Word.width, List.length_nil, pow_zero, div_one] at h
  change Tendsto (fun k : ℕ => (initialWord (spatialWinding (S := S) d)).expectation β (k+2))
    atTop (𝓝 (⟪(transfer 2 S hβ).basis i, windingVector hβ i d⟫_ℂ)) at h
  have h0 : (fun k : ℕ => (initialWord (spatialWinding (S := S) d)).expectation β (k+2)) =
      fun _ => (0:ℂ) := by
    funext k; rw [winding_real_mean, windingTrace_expectation_zero, Complex.ofReal_zero]
  rw [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem winding_square_limit (hβ : 0 ≤ β) {i : (transfer 2 S hβ).Index}
    (hi : 0 < (transfer 2 S hβ).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 S hβ).value j < (transfer 2 S hβ).value i)
    (d : Fin 3) :
    Tendsto (fun k : ℕ => wilsonExpectation 2 (Fin.cons (k+2) S) β
      (fun U => (windingTrace d.succ 0 U)^2)) atTop
      (𝓝 (‖windingVector hβ i d‖^2)) := by
  let F := spatialWinding (S := S) d
  let T := transfer 2 S hβ
  have h := word_limit hβ hi hstrict (initialWord (F*F))
  have hM : SliceObs.M (F*F) = star (SliceObs.M F) * SliceObs.M F := by
    rw [← SliceObs.M_star, ← SliceObs.M_mul, show star F = F from spatialWinding_star d]
  simp only [initialWord, Word.width, List.length_nil, pow_zero, div_one] at h
  have he : (initialWord (F*F)).op β = star (SliceObs.M F) * SliceObs.M F :=
    (initial_op (F*F)).trans hM
  change Tendsto _ atTop (𝓝 ⟪T.basis i, (initialWord (F*F)).op β (T.basis i)⟫_ℂ) at h
  rw [he, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at h
  have hh := (Complex.continuous_re.tendsto _).comp h
  change Tendsto (fun k : ℕ => ((initialWord (F*F)).expectation β (k+2)).re) atTop
    (𝓝 (⟪F.M (T.basis i), F.M (T.basis i)⟫_ℂ).re) at hh
  have hr : (⟪F.M (T.basis i), F.M (T.basis i)⟫_ℂ).re = ‖F.M (T.basis i)‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hr] at hh
  refine hh.congr fun k => ?_
  exact congrArg Complex.re (winding_sq_mean (S := S) (β := β) (n := k+2) d)

/-- The lower second moment survives the actual finite-cylinder projection. -/
theorem windingVector_norm_sq_ge (hβ : 0 ≤ β) {i : (transfer 2 S hβ).Index}
    (hi : 0 < (transfer 2 S hβ).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 S hβ).value j < (transfer 2 S hβ).value i)
    (d : Fin 3) {H : ℕ} (he : S d = 2*H) :
    (1/4:ℝ) ≤ ‖windingVector hβ i d‖^2 := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (winding_square_limit hβ hi hstrict d)
  exact Eventually.of_forall fun k => windingTrace_secondMoment_ge β d.succ he 0 rfl

theorem winding_pair_limit (hβ : 0 ≤ β) {i : (transfer 2 S hβ).Index}
    (hi : 0 < (transfer 2 S hβ).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 S hβ).value j < (transfer 2 S hβ).value i)
    (d : Fin 3) :
    Tendsto (fun k : ℕ => wilsonExpectation 2 (Fin.cons (k+2) S) β
      (fun U => windingTrace d.succ 0 U*windingTrace d.succ (shiftSite 0 0) U)) atTop
      (𝓝 ((⟪windingVector hβ i d, (transfer 2 S hβ).op (windingVector hβ i d)⟫_ℂ).re /
        (transfer 2 S hβ).value i)) := by
  let F := spatialWinding (S := S) d
  let T := transfer 2 S hβ
  have h := word_limit hβ hi hstrict (adjacentWord F F)
  have hM : SliceObs.M F = star (SliceObs.M F) := by
    rw [← SliceObs.M_star, show star F = F from spatialWinding_star d]
  simp only [adjacentWord, Word.width, List.length_cons, List.length_nil, zero_add, pow_one] at h
  have he : (adjacentWord F F).op β = star (SliceObs.M F) * T.op * SliceObs.M F := by
    rw [adjacent_op, op_eq]
    exact congrArg (fun A => A*spatialPhysicalWilsonTransfer β*F.M) hM
  change Tendsto _ atTop (𝓝 (⟪T.basis i, (adjacentWord F F).op β (T.basis i)⟫_ℂ /
    (T.value i:ℂ))) at h
  rw [he, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
  have hh := (Complex.continuous_re.tendsto _).comp h
  change Tendsto (fun k : ℕ => ((adjacentWord F F).expectation β (k+2)).re) atTop
    (𝓝 (⟪F.M (T.basis i), T.op (F.M (T.basis i))⟫_ℂ / (T.value i:ℂ)).re) at hh
  rw [Complex.div_ofReal_re] at hh
  refine hh.congr fun k => ?_
  exact congrArg Complex.re (winding_adjacent_mean (S := S) (β := β) (n := k+2) (by omega) d)

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling
