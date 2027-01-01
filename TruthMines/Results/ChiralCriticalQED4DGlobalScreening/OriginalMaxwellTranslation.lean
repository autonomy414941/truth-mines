/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalFermionFoldCS
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionTranslation

/-!
# Translation of the original noncompact Maxwell law

Site translation is a finite permutation of the actual Lebesgue
link coordinates, preserving the zero-mode domain, Maxwell action,
and covariant gauge-fixing action. Consequently it preserves the
restricted weighted law.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def siteTranslationEquiv (a : Site4D L) : Site4D L≃Site4D L where
  toFun x := x+a
  invFun x := x-a
  left_inv x := by simp
  right_inv x := by simp

def linkTranslationEquiv (a : Site4D L) : Link4D L≃Link4D L :=
  (siteTranslationEquiv a).prodCongr (Equiv.refl _)

def realLinkTranslationEquiv (a : Site4D L) : NoncompactGaugeConfig L≃ᵐNoncompactGaugeConfig L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L ↦ ℝ) (linkTranslationEquiv a).symm

omit [∀ μ, NeZero (L μ)] in
theorem realLinkTranslationEquiv_apply (a : Site4D L) (A : NoncompactGaugeConfig L) :
    realLinkTranslationEquiv a A=translateRealLinks a A := by
  funext p
  unfold realLinkTranslationEquiv
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Link4D L ↦ ℝ)
    (linkTranslationEquiv a).symm A (linkTranslationEquiv a p)
  rw [Equiv.symm_apply_apply] at h
  exact h

omit [∀ μ, NeZero (L μ)] in
theorem translateRealLinks_add (a : Site4D L) (A B : NoncompactGaugeConfig L) :
    translateRealLinks a (A+B)=translateRealLinks a A+translateRealLinks a B := rfl

omit [∀ μ, NeZero (L μ)] in
private theorem unshiftSite_translate (x a : Site4D L) (μ : Fin 4) :
    unshiftSite x μ + a = unshiftSite (x+a) μ := by
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp [unshiftSite,sub_eq_add_neg,add_assoc,add_comm (-(1:ZMod (L μ)))]
  · simp [unshiftSite,h]

omit [∀ μ, NeZero (L μ)] in
theorem gaugeDivergence_translateRealLinks (a : Site4D L) (A : NoncompactGaugeConfig L) (x : Site4D L) :
    gaugeDivergence (translateRealLinks a A) x=gaugeDivergence A (x+a) := by
  simp [gaugeDivergence,bwdDiff,translateRealLinks,unshiftSite_translate]

theorem maxwellAction_translateRealLinks (a : Site4D L) (A : NoncompactGaugeConfig L) :
    maxwellAction (translateRealLinks a A)=maxwellAction A := by
  unfold maxwellAction
  simp_rw [fieldStrength_translateRealLinks]
  congr 1
  exact (siteTranslationEquiv a).sum_comp (fun x ↦ ∑ μ : Fin 4, ∑ ν : Fin 4, (fieldStrength A μ ν x)^2)

theorem gaugeFixingAction_translateRealLinks (a : Site4D L) (A : NoncompactGaugeConfig L) (ξ : ℝ) :
    gaugeFixingAction ξ (translateRealLinks a A)=gaugeFixingAction ξ A := by
  unfold gaugeFixingAction
  simp_rw [gaugeDivergence_translateRealLinks]
  congr 1
  exact (siteTranslationEquiv a).sum_comp (fun x ↦ (gaugeDivergence A x)^2)

theorem zeroModeDomain_translateRealLinks (a : Site4D L) (A : NoncompactGaugeConfig L) (e₀ : ℝ) :
    translateRealLinks a A∈zeroModeDomain L e₀ ↔ A∈zeroModeDomain L e₀ := by
  change (∀ μ, (∑ x, A (x+a,μ))/(Fintype.card (Site4D L):ℝ) ∈ _) ↔ _
  have h (μ : Fin 4) : ∑ x : Site4D L, A (x+a,μ) = ∑ x : Site4D L, A (x,μ) :=
    (siteTranslationEquiv a).sum_comp (fun x ↦ A (x,μ))
  simp only [h,zeroModeDomain,Set.mem_ofPred_eq]

theorem originalMaxwellMeasure_translate (a : Site4D L) (e₀ ξ : ℝ) :
    MeasurePreserving (realLinkTranslationEquiv a)
      (originalMaxwellMeasure e₀ ξ) (originalMaxwellMeasure e₀ ξ) := by
  let T := realLinkTranslationEquiv a
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Link4D L ↦ ℝ) (linkTranslationEquiv a).symm
  have hD : T ⁻¹' zeroModeDomain L e₀=zeroModeDomain L e₀ := by
    ext A
    change T A ∈ zeroModeDomain L e₀ ↔ _
    rw [show T A = translateRealLinks a A from realLinkTranslationEquiv_apply a A]
    exact zeroModeDomain_translateRealLinks a A e₀
  let w (A : NoncompactGaugeConfig L) := ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)
  have hw : w∘T=w := by
    funext A
    change ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ (realLinkTranslationEquiv a A)) = _
    unfold w freeMaxwellBoltzmannWeight
    rw [realLinkTranslationEquiv_apply,maxwellAction_translateRealLinks,gaugeFixingAction_translateRealLinks]
  refine ⟨T.measurable,?_⟩
  change Measure.map T ((volume.restrict (zeroModeDomain L e₀)).withDensity w) =
    (volume.restrict (zeroModeDomain L e₀)).withDensity w
  calc
    _ = Measure.map T ((volume.restrict (T ⁻¹' zeroModeDomain L e₀)).withDensity (w∘T)) := by rw [hD,hw]
    _ = _ := by
      rw [map_restrict_withDensity_equiv T volume _ (zeroModeDomain_measurable e₀) w,hT.map_eq]

theorem originalMaxwell_integral_translate (a : Site4D L) (e₀ ξ : ℝ)
    (F : NoncompactGaugeConfig L→ℝ) :
    (∫ A, F (translateRealLinks a A) ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A, F A ∂originalMaxwellMeasure e₀ ξ := by
  simpa only [realLinkTranslationEquiv_apply] using (originalMaxwellMeasure_translate a e₀ ξ).integral_comp' F

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
