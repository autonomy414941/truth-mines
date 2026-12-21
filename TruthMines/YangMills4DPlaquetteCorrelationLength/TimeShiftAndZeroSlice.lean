module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.OSReflectionPositivity

/-!
# Euclidean Time Translations, Dihedral Reflection Commutation, and Zero-Slice Observables

Constructs measure- and action-preserving Euclidean time translations `timeShiftConfig τ` on 4D
`SU(N)` periodic tori and zero-slice spatial observables `IsZeroSliceSpatialObservable O`:
- `measurePreserving_timeShiftConfig`, `wilsonAction_timeShiftConfig`, and invariance of real
  Gibbs expectations (`wilsonExpectation_timeShiftConfig`);
- Exact dihedral commutation `siteReflectConfig (timeShiftConfig τ U) = timeShiftConfig (-τ) (siteReflectConfig U)`
  (`siteReflectConfig_timeShiftConfig`);
- Automatic reflection fixation `O (siteReflectConfig U) = O U` and positive-half support of
  forward-shifted zero-slice observables (`IsZeroSliceSpatialObservable.shifted_congr_closedPosHalf`),
  plus the connected slice two-point covariance identity `sliceConnectedCorrelator_eq_sub_sq`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Euclidean Time Shifts and Dihedral Reflection Relation -/

/-- Forward shift `x ↦ (x_0 + τ, x_1, x_2, x_3)` along Euclidean time axis `0`. -/
def timeShiftSite {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (x : Site4D L) : Site4D L :=
  Function.update x 0 (x 0 + τ)

theorem timeShiftSite_zero {L : Fin 4 → ℕ} (x : Site4D L) :
    timeShiftSite 0 x = x := by
  ext μ
  by_cases h : μ = 0
  · subst h; simp [timeShiftSite]
  · simp [timeShiftSite, Function.update_of_ne h]

theorem timeShiftSite_add {L : Fin 4 → ℕ} (τ₁ τ₂ : ZMod (L 0)) (x : Site4D L) :
    timeShiftSite τ₁ (timeShiftSite τ₂ x) = timeShiftSite (τ₁ + τ₂) x := by
  ext μ
  by_cases h : μ = 0
  · subst h
    simp only [timeShiftSite, Function.update_self]
    ring
  · simp [timeShiftSite, Function.update_of_ne h]

theorem timeShiftSite_shiftSite {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (x : Site4D L) (μ : Fin 4) :
    timeShiftSite τ (shiftSite x μ) = shiftSite (timeShiftSite τ x) μ := by
  ext ν
  by_cases hν0 : ν = 0
  · subst hν0
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [timeShiftSite, shiftSite, Function.update_self]
      ring
    · simp [timeShiftSite, shiftSite, Function.update_of_ne (Ne.symm hμ0)]
  · by_cases hνμ : ν = μ
    · subst hνμ
      simp [timeShiftSite, shiftSite, Function.update_of_ne hν0]
    · simp [timeShiftSite, shiftSite, Function.update_of_ne hν0, Function.update_of_ne hνμ]

/-- Link permutation induced by Euclidean time translation `τ : ZMod (L 0)`. -/
def timeShiftLinkEquiv (L : Fin 4 → ℕ) (τ : ZMod (L 0)) : Link4D L ≃ Link4D L where
  toFun e := (timeShiftSite τ e.1, e.2)
  invFun e := (timeShiftSite (-τ) e.1, e.2)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    simp [timeShiftSite_add, timeShiftSite_zero]
  right_inv e := by
    rcases e with ⟨x, μ⟩
    simp [timeShiftSite_add, timeShiftSite_zero]

/-- Measurable equivalence on `GaugeConfig N L` induced by Euclidean time shift `τ : ZMod (L 0)`. -/
noncomputable def timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} (τ : ZMod (L 0)) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (timeShiftLinkEquiv L τ).symm

theorem timeShiftConfig_apply {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) :
    timeShiftConfig τ U (x, μ) = U (timeShiftSite τ x, μ) := by
  simp only [timeShiftConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, timeShiftLinkEquiv, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]

theorem continuous_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} (τ : ZMod (L 0)) :
    Continuous (timeShiftConfig (N := N) (L := L) τ) := by
  refine continuous_pi fun e => ?_
  rcases e with ⟨x, μ⟩
  have h : (fun U : GaugeConfig N L => timeShiftConfig τ U (x, μ)) =
      fun U => U (timeShiftSite τ x, μ) := by
    funext U; exact timeShiftConfig_apply τ U x μ
  rw [h]
  exact continuous_apply (timeShiftSite τ x, μ)

theorem timeShiftConfig_zero {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    timeShiftConfig 0 U = U := by
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply, timeShiftSite_zero]

theorem timeShiftConfig_add {N : ℕ} {L : Fin 4 → ℕ}
    (τ₁ τ₂ : ZMod (L 0)) (U : GaugeConfig N L) :
    timeShiftConfig τ₁ (timeShiftConfig τ₂ U) = timeShiftConfig (τ₂ + τ₁) U := by
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply, timeShiftConfig_apply, timeShiftConfig_apply, timeShiftSite_add]

theorem measurePreserving_timeShiftConfig (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (τ : ZMod (L 0)) :
    MeasurePreserving (timeShiftConfig (N := N) (L := L) τ)
      (configHaar N L) (configHaar N L) :=
  measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) (timeShiftLinkEquiv L τ).symm

theorem wilsonAction_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    wilsonAction β (timeShiftConfig τ U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  let ePlaq : Plaquette4D L ≃ Plaquette4D L :=
    { toFun := fun p => ⟨(timeShiftSite τ p.1.1, p.1.2.1, p.1.2.2), p.2⟩
      invFun := fun p => ⟨(timeShiftSite (-τ) p.1.1, p.1.2.1, p.1.2.2), p.2⟩
      left_inv := fun p => by
        ext1; simp [timeShiftSite_add, timeShiftSite_zero]
      right_inv := fun p => by
        ext1; simp [timeShiftSite_add, timeShiftSite_zero] }
  have hp : ∀ p : Plaquette4D L,
      plaquetteHolonomy (timeShiftConfig τ U) p = plaquetteHolonomy U (ePlaq p) := by
    intro p
    unfold plaquetteHolonomy
    simp only [timeShiftConfig_apply, timeShiftSite_shiftSite]
    rfl
  simp_rw [hp]
  exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)

theorem wilsonExpectation_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (τ : ZMod (L 0)) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (timeShiftConfig τ U)) =
      wilsonExpectation N L β f := by
  unfold wilsonExpectation
  rw [← (measurePreserving_timeShiftConfig N L τ).integral_comp'
    (fun U => f U * boltzmannWeight β U)]
  have hpt : ∀ U : GaugeConfig N L,
      f (timeShiftConfig τ U) * boltzmannWeight β U =
        f (timeShiftConfig τ U) * boltzmannWeight β (timeShiftConfig τ U) := by
    intro U
    unfold boltzmannWeight
    rw [wilsonAction_timeShiftConfig]
  simp_rw [hpt]

/-- **Exact Dihedral Relation Between Time Reflection and Time Translation**:
`siteReflectConfig (timeShiftConfig τ U) = timeShiftConfig (-τ) (siteReflectConfig U)`. -/
theorem siteReflectConfig_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    siteReflectConfig (timeShiftConfig τ U) =
      timeShiftConfig (-τ) (siteReflectConfig U) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [siteReflectConfig, reflectPartnerLink, ↓reduceIte, timeShiftConfig_apply]
    apply congrArg Inv.inv
    apply congrArg U
    refine Prod.ext ?_ rfl
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [timeShiftSite, siteReflectShift, Function.update_self]
      ring
    · simp [timeShiftSite, siteReflectShift, Function.update_of_ne hν]
  · simp only [siteReflectConfig, reflectPartnerLink, hμ, ↓reduceIte, timeShiftConfig_apply]
    apply congrArg U
    refine Prod.ext ?_ rfl
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [timeShiftSite, siteReflect, Function.update_self]
      ring
    · simp [timeShiftSite, siteReflect, Function.update_of_ne hν]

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
