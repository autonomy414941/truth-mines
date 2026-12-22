module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FinitePlacePointCharts
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightFinitePlace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FunProp

/-!
# Analytic properties of the finite-place Néron function

Using the true affine coordinates in the formal-parameter point topology,
the logarithmic duplication correction is continuous and the bounded Tate
series converges uniformly. The smooth reduction formula gives the exact
logarithmic remainder at infinity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve LocalReduction TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open Set Filter TateKummer
open scoped Classical Padic Topology

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

variable (W : WeierstrassCurve v.place.Completion)
  [W.IsElliptic] [W.IsMinimal (integers v.place.Completion)]
local notation "G" => W.toAffine.Point

local instance gMetric : MetricSpace G := finitePlacePointMetric v W
local instance gAddTopology : IsTopologicalAddGroup G :=
  finitePlacePointMetric_topologicalGroup v W

private theorem xRep_continuousOn_affine (i : Fin 2) :
    ContinuousOn (fun P : G ↦ P.xRep i) ({0}ᶜ : Set G) := by
  have hPair := finitePlaceAffineCoordinates_continuousOn v W
  fin_cases i
  · refine hPair.fst.congr ?_
    intro P hP
    cases P with
    | zero => exact (hP rfl).elim
    | some => rfl
  · refine (continuousOn_const : ContinuousOn (fun _ : G ↦ (1 : K)) {0}ᶜ).congr ?_
    intro P hP
    cases P with
    | zero => exact (hP rfl).elim
    | some => rfl

private theorem radius_xRep_continuousOn_affine :
    ContinuousOn (fun P : G ↦ radius (NormedField.toAbsoluteValue K) P.xRep) {0}ᶜ := by
  have h₀ := xRep_continuousOn_affine v W 0
  have h₁ := xRep_continuousOn_affine v W 1
  simp_rw [radius_fin_two]
  change ContinuousOn (fun P : G ↦ max ‖P.xRep 0‖ ‖P.xRep 1‖) {0}ᶜ
  fun_prop

private theorem finitePlace_duplicationRatio_continuous :
    Continuous (logDuplicationRatio (NormedField.toAbsoluteValue K) W) := by
  let s : Set G := {0}ᶜ
  have h₀ := xRep_continuousOn_affine v W 0
  have h₁ := xRep_continuousOn_affine v W 1
  have hr := radius_xRep_continuousOn_affine v W
  have hD : ContinuousOn (fun P : G ↦
      radius (NormedField.toAbsoluteValue K) (duplicationLift W P.xRep)) s := by
    simp_rw [radius_fin_two, duplicationLift_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ContinuousOn (fun P : G ↦
      max ‖P.xRep 0 ^ 4 - W.b₄ * P.xRep 0 ^ 2 * P.xRep 1 ^ 2 -
          2 * W.b₆ * P.xRep 0 * P.xRep 1 ^ 3 - W.b₈ * P.xRep 1 ^ 4‖
        ‖4 * P.xRep 0 ^ 3 * P.xRep 1 + W.b₂ * P.xRep 0 ^ 2 * P.xRep 1 ^ 2 +
          2 * W.b₄ * P.xRep 0 * P.xRep 1 ^ 3 + W.b₆ * P.xRep 1 ^ 4‖) s
    fun_prop
  have hPos (P : G) : 0 < radius (NormedField.toAbsoluteValue K) (duplicationLift W P.xRep) := by
    have hne : duplicationLift W P.xRep ≠ 0 := by
      obtain ⟨a, ha, hEq⟩ := duplicationLift_eq_smul_xRep P
      rw [hEq]
      exact smul_ne_zero ha ((2 : ℕ) • P).xRep_ne_zero
    exact radius_pos _ hne
  have hLocal : ContinuousOn (logDuplicationRatio (NormedField.toAbsoluteValue K) W) s := by
    change ContinuousOn (fun P : G ↦ logDuplicationRatio (NormedField.toAbsoluteValue K) W P) s
    simp_rw [logDuplicationRatio_eq_log_radius_duplicationLift]
    exact (hD.log fun P _ ↦ (hPos P).ne').sub
      (continuousOn_const.mul (hr.log fun P _ ↦ (radius_pos _ P.xRep_ne_zero).ne'))
  refine continuous_iff_continuousAt.2 ?_
  intro P
  by_cases hP : P = 0
  · subst P
    refine (continuousAt_const : ContinuousAt (fun _ : G ↦ (0 : ℝ)) 0).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : G) one_pos] with Q hQ
    have hf : nativeProjectiveSpecializesInfinity W Q := by
      change Q ∈ (placeNativeFormalDisc v W : Set G)
      rwa [finitePlaceFormalDisc_eq_ball]
    exact (logDuplicationRatio_eq_zero_of_nativeSmoothSpecializes W Q ⟨0,
      (nativeSmoothSpecializes_zero_iff W Q).mpr hf⟩).symm
  · exact hLocal.continuousAt (isOpen_compl_singleton.mem_nhds hP)

private theorem finitePlaceTate_correction_continuous :
    Continuous (fun P : G ↦ ∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue K) W P n) := by
  have hδ := finitePlace_duplicationRatio_continuous v W
  obtain ⟨C, hC, hC'⟩ := logDuplicationRatio_bounded (NormedField.toAbsoluteValue K) W
  have hs : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1) * C) := by
    simpa only [pow_succ, mul_assoc] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_right ((1 / 4 : ℝ) * C)
  refine continuous_tsum ?_ hs (fun n P ↦ ?_)
  · intro n
    have hsmul : Continuous (fun P : G ↦ (2 ^ n : ℕ) • P) := continuous_const_smul _
    have hc : Continuous (fun P : G ↦ logDuplicationRatio (NormedField.toAbsoluteValue K) W
        ((2 ^ n : ℕ) • P)) := hδ.comp hsmul
    unfold localTateSeriesTerm
    fun_prop
  · rw [localTateSeriesTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC' _) (by positivity)


/-- Silverman C.18.1(i) for a minimal model at a finite place: the existing
normalized local height is continuous away from its logarithmic pole. -/
theorem finitePlaceNeronHeight_continuous :
    letI : MetricSpace G := finitePlacePointMetric v W
    Continuous (localNeronHeight (NormedField.toAbsoluteValue K) W) := by
  let a := NormedField.toAbsoluteValue K
  have hr := (radius_xRep_continuousOn_affine v W).log
    (fun P _ ↦ (radius_pos a P.xRep_ne_zero).ne')
  have hc := (finitePlaceTate_correction_continuous v W).continuousOn
    (s := ({0}ᶜ : Set G))
  have hh : ContinuousOn (fun P : G ↦
      (1 / 2 : ℝ) * (Real.log (radius a P.xRep) +
      ∑' n, localTateSeriesTerm a W P n) - Real.log (a W.Δ) / 12) {0}ᶜ :=
    (continuousOn_const.mul (hr.add hc)).sub continuousOn_const
  exact (continuousOn_iff_continuous_domRestrict.mp hh)

/-- The normalized logarithmic remainder in Silverman C.18.1(ii). The limit
is taken on the actual punctured point group, not along global points only. -/
theorem finitePlaceNeronHeight_logarithmic_remainder :
    letI : MetricSpace G := finitePlacePointMetric v W
    Tendsto (fun P : {P : G // P ≠ 0} ↦
      localNeronHeight (NormedField.toAbsoluteValue K) W P -
        (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
      (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0))
      (𝓝 (-Real.log ‖W.Δ‖ / 12)) := by
  have hBall : ∀ᶠ P : {P : G // P ≠ 0} in comap
      (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0), P.val ∈ Metric.ball (0 : G) 1 :=
    tendsto_comap.eventually (Metric.ball_mem_nhds (0 : G) one_pos)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hBall] with P hP
  have h₁ : P.val ∈ placeNativeFormalDisc v W := by
    change P.val ∈ (placeNativeFormalDisc v W : Set G)
    rwa [finitePlaceFormalDisc_eq_ball]
  obtain ⟨P, hp⟩ := P
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have h₀ := (placeNativeFormalDisc_inclusion v W ⟨_, h₁⟩).property
    have hInf : nativeProjectiveSpecializesInfinity W (Affine.Point.some x y h) := h₁
    have hv : 1 < ‖y‖ := (reduces_infinity_affine_iff.mp
      ((nativeProjectiveSpecializesInfinity_iff W _).mp hInf)).1
    have hx : 1 < ‖x‖ := by
      by_contra! hbad
      exact (not_lt_of_ge (norm_y_le_one_of_integral_x W (normIntegral_of_isIntegral W) h.1 hbad)) hv
    rw [localNeronHeight_eq_of_smoothSubgroup W (placeNativeSmoothReductionSubgroup v W)
      (fun _ hSmooth ↦ hSmooth) h h₀, max_eq_right hx.le]
    change -Real.log ‖W.Δ‖ / 12 = _ - (1 / 2 : ℝ) * Real.log ‖x‖
    ring

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
