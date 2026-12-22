module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction

/-!
# Finite periodic Euclidean time shifts

The existing measure- and action-preserving time translations of the finite 4D
Wilson model and their exact dihedral relation to site reflection.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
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

end TruthMines.Core.MeasureTheory.GaugeTheory
