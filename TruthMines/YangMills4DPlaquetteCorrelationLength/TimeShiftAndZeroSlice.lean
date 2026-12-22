module

public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeShift

/-!
# Zero-slice observables and connected slice correlations

The Euclidean time translations and dihedral relation are shared Core gauge theory.
This module keeps the zero-slice observables and connected two-point functions
needed by the plaquette-correlation proof.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 2: Zero-Slice Spatial Observables and Connected Two-Point Slice Correlators -/

/-- An observable `O : GaugeConfig N L → ℝ` is a zero-slice spatial observable if it depends only on
spatial links (`e.2 ≠ 0`) lying in the `x_0 = 0` Euclidean time slice. -/
def IsZeroSliceSpatialObservable {N : ℕ} {L : Fin 4 → ℕ}
    (O : GaugeConfig N L → ℝ) : Prop :=
  ∀ U₁ U₂ : GaugeConfig N L,
    (∀ e : Link4D L, e.2 ≠ 0 → e.1 0 = 0 → U₁ e = U₂ e) → O U₁ = O U₂

theorem IsZeroSliceSpatialObservable.sub_const {N : ℕ} {L : Fin 4 → ℕ}
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (c : ℝ) :
    IsZeroSliceSpatialObservable (fun U => O U - c) := by
  intro U₁ U₂ heq
  dsimp only
  rw [hO U₁ U₂ heq]

/-- Every zero-slice spatial observable is automatically invariant under `siteReflectConfig` on an
even-time 4D torus `L 0 = 2 * M`. -/
theorem IsZeroSliceSpatialObservable.siteReflectConfig_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (U : GaugeConfig N L) :
    O (siteReflectConfig U) = O U := by
  refine hO (siteReflectConfig U) U fun e hμ hx0 => ?_
  refine siteReflectConfig_eq_self_of_isBoundaryLink heven U ⟨hμ, Or.inl ?_⟩
  rw [hx0, ZMod.val_zero]

/-- Shifting a zero-slice spatial observable forward by `j ≤ M` (`L 0 = 2 * M`) produces an
observable supported on the closed positive-time half-torus `IsClosedPosHalfLink M`. -/
theorem IsZeroSliceSpatialObservable.shifted_congr_closedPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {j : ℕ} (hj : j ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (h_eq : ∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) :
    O (timeShiftConfig (j : ZMod (L 0)) U₁) =
      O (timeShiftConfig (j : ZMod (L 0)) U₂) := by
  have hM_pos : 1 ≤ M := by
    have hL0 : L 0 ≠ 0 := NeZero.ne (L 0)
    omega
  refine hO _ _ fun e hμ hx0 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at hμ hx0
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine h_eq (timeShiftSite (j : ZMod (L 0)) x, μ) ?_
  unfold IsClosedPosHalfLink
  simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
  have hj_lt : j < L 0 := by omega
  rw [ZMod.val_natCast_of_lt hj_lt]
  exact hj

/-- Connected two-point Euclidean time-slice correlator
`C_O(τ) := ⟨(O - ⟨O⟩) * (O ∘ timeShiftConfig τ - ⟨O⟩)⟩_{N, L, β}`. -/
noncomputable def sliceConnectedCorrelator (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (O : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  wilsonExpectation N L β (fun U =>
    (O U - wilsonExpectation N L β O) *
      (O (timeShiftConfig (τ : ZMod (L 0)) U) - wilsonExpectation N L β O))

theorem wilsonExpectation_add {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U + g U) =
      wilsonExpectation N L β f + wilsonExpectation N L β g := by
  unfold wilsonExpectation
  have hfi : Integrable (fun U => f U * boltzmannWeight β U) (configHaar N L) :=
    (hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun U => g U * boltzmannWeight β U) (configHaar N L) :=
    (hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun U => (f U + g U) * boltzmannWeight β U) =
      fun U => f U * boltzmannWeight β U + g U * boltzmannWeight β U := by
    funext U; ring
  rw [hpt, integral_add hfi hgi, add_div]

theorem wilsonExpectation_const_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (c : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => c * f U) = c * wilsonExpectation N L β f := by
  unfold wilsonExpectation
  have h : (fun U => (c * f U) * boltzmannWeight β U) =
      fun U => c * (f U * boltzmannWeight β U) := by
    funext U; ring
  rw [h, integral_const_mul, mul_div_assoc]

theorem wilsonExpectation_const {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (c : ℝ) :
    wilsonExpectation N L β (fun _ => c) = c := by
  have hZ : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
  unfold wilsonExpectation
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c hZ

/-- Exact covariance identity `C_O(τ) = ⟨O(0) O(τ)⟩_{N, L, β} - ⟨O⟩_{N, L, β}²`. -/
theorem sliceConnectedCorrelator_eq_sub_sq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) (τ : ℕ) :
    sliceConnectedCorrelator N L β O τ =
      wilsonExpectation N L β (fun U => O U * O (timeShiftConfig (τ : ZMod (L 0)) U)) -
        (wilsonExpectation N L β O) ^ 2 := by
  set μO := wilsonExpectation N L β O
  have hOt_cont : Continuous (fun U : GaugeConfig N L => O (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    hO_cont.comp (continuous_timeShiftConfig _)
  have hexpand : (fun U : GaugeConfig N L =>
      (O U - μO) * (O (timeShiftConfig (τ : ZMod (L 0)) U) - μO)) =
      fun U => (O U * O (timeShiftConfig (τ : ZMod (L 0)) U) + (-μO) * O U) +
        ((-μO) * O (timeShiftConfig (τ : ZMod (L 0)) U) + μO ^ 2) := by
    funext U; ring
  unfold sliceConnectedCorrelator
  change wilsonExpectation N L β (fun U =>
    (O U - μO) * (O (timeShiftConfig (τ : ZMod (L 0)) U) - μO)) = _
  rw [hexpand,
    wilsonExpectation_add β
      (f := fun U => O U * O (timeShiftConfig (τ : ZMod (L 0)) U) + (-μO) * O U)
      (g := fun U => (-μO) * O (timeShiftConfig (τ : ZMod (L 0)) U) + μO ^ 2)
      ((hO_cont.mul hOt_cont).add (continuous_const.mul hO_cont))
      ((continuous_const.mul hOt_cont).add continuous_const),
    wilsonExpectation_add β
      (f := fun U => O U * O (timeShiftConfig (τ : ZMod (L 0)) U))
      (g := fun U => (-μO) * O U)
      (hO_cont.mul hOt_cont) (continuous_const.mul hO_cont),
    wilsonExpectation_add β
      (f := fun U => (-μO) * O (timeShiftConfig (τ : ZMod (L 0)) U))
      (g := fun _ => μO ^ 2)
      (continuous_const.mul hOt_cont) continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const_mul,
    wilsonExpectation_const, wilsonExpectation_timeShiftConfig]
  change wilsonExpectation N L β (fun U => O U * O (timeShiftConfig (τ : ZMod (L 0)) U)) +
    (-μO * μO) + (-μO * μO + μO ^ 2) = _
  ring

theorem wilsonExpectationC_ofReal {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectationC N L β (fun U => (f U : ℂ)) = (wilsonExpectation N L β f : ℂ) := by
  unfold wilsonExpectationC wilsonExpectation
  have h : (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ) * (f U : ℂ)) =
      fun U => ((f U * boltzmannWeight β U : ℝ) : ℂ) := by
    funext U; push_cast; ring
  rw [h, integral_complex_ofReal, Complex.ofReal_div]

end TruthMines.YangMills4DPlaquetteCorrelationLength
