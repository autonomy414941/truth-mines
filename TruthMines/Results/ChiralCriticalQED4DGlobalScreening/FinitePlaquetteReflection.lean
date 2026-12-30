/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawTranslation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfCoulombLinkDependence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Reflection covariance of the original finite plaquette law

The half-open harmonic fundamental domain is not preserved by bare
reflection of the real link field. Reflection followed by one full
harmonic period in the reflected direction preserves that domain
up to its null boundary. Periodic fermion weights and plaquette
observables are insensitive to this correction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Matrix Finset Set Filter
open scoped ENNReal BoundedContinuousFunction Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def reflectionSiteEquiv (α : Fin 4) : Site4D L ≃ Site4D L :=
  Function.Involutive.toPerm (axisReflectSite α) (axisReflectSite_involutive α)

private def reflectionSiteUnshiftEquiv (α : Fin 4) : Site4D L ≃ Site4D L :=
  Function.Involutive.toPerm (fun x ↦ unshiftSite (axisReflectSite α x) α) (by
    intro x
    change unshiftSite (axisReflectSite α (unshiftSite (axisReflectSite α x) α)) α = x
    rw [axisReflectSite_unshift_axis, axisReflectSite_involutive, unshift_shiftSite])

private def reflectionPlaquetteSiteEquiv (α μ ν : Fin 4) : Site4D L ≃ Site4D L :=
  if α = μ ∨ α = ν then reflectionSiteUnshiftEquiv α else reflectionSiteEquiv α

omit [∀ μ, NeZero (L μ)] in
private theorem reflectionPlaquetteSiteEquiv_apply (α μ ν : Fin 4) (x : Site4D L) :
    reflectionPlaquetteSiteEquiv α μ ν x =
      if α = μ ∨ α = ν then unshiftSite (axisReflectSite α x) α else axisReflectSite α x := by
  unfold reflectionPlaquetteSiteEquiv
  split_ifs <;> rfl

omit [∀ μ, NeZero (L μ)] in
private theorem axisReflectSite_unshift_other (α μ : Fin 4) (h : μ ≠ α) (x : Site4D L) :
    axisReflectSite α (unshiftSite x μ) = unshiftSite (axisReflectSite α x) μ := by
  have h₁ := axisReflectSite_shift_other α μ h (unshiftSite x μ)
  rw [shift_unshiftSite] at h₁
  rw [h₁, unshift_shiftSite]

omit [∀ μ, NeZero (L μ)] in
theorem gaugeDivergence_axisReflectReal (α : Fin 4) (A : NoncompactGaugeConfig L) (x : Site4D L) :
    gaugeDivergence (axisReflectReal α A) x = gaugeDivergence A (axisReflectSite α x) := by
  unfold gaugeDivergence
  apply Finset.sum_congr rfl
  intro μ _
  by_cases h : μ = α
  · subst μ
    simp [bwdDiff, axisReflectReal, axisReflectPartner, axisReflectSite_unshift_axis, unshift_shiftSite]
    ring
  · simp [bwdDiff, axisReflectReal, axisReflectPartner, h, axisReflectSite_unshift_other α μ h]

private theorem sum_reflection_site_last (f : Site4D L → Fin 4 → Fin 4 → ℝ) :
    (∑ x, ∑ μ, ∑ ν, f x μ ν) = ∑ μ, ∑ ν, ∑ x, f x μ ν := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm

theorem maxwellAction_axisReflectReal (α : Fin 4) (A : NoncompactGaugeConfig L) :
    maxwellAction (axisReflectReal α A) = maxwellAction A := by
  unfold maxwellAction
  congr 1
  rw [sum_reflection_site_last (fun x μ ν ↦ (fieldStrength (axisReflectReal α A) μ ν x)^2),
      sum_reflection_site_last (fun x μ ν ↦ (fieldStrength A μ ν x)^2)]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  calc
    _ = ∑ x : Site4D L, (fieldStrength A μ ν (reflectionPlaquetteSiteEquiv α μ ν x))^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [fieldStrength_axisReflectReal, reflectionPlaquetteSiteEquiv_apply, mul_pow]
      by_cases h : α = μ ∨ α = ν <;> simp [reflectedPlaquetteSign, h]
    _ = _ := (reflectionPlaquetteSiteEquiv α μ ν).sum_comp (fun x ↦ (fieldStrength A μ ν x)^2)

theorem gaugeFixingAction_axisReflectReal (α : Fin 4) (A : NoncompactGaugeConfig L) (ξ : ℝ) :
    gaugeFixingAction ξ (axisReflectReal α A) = gaugeFixingAction ξ A := by
  unfold gaugeFixingAction
  simp_rw [gaugeDivergence_axisReflectReal]
  congr 1
  exact (reflectionSiteEquiv α).sum_comp (fun x ↦ (gaugeDivergence A x)^2)

theorem harmonicMean_axisReflectReal (α μ : Fin 4) (A : NoncompactGaugeConfig L) :
    harmonicMean L (axisReflectReal α A) μ =
      if μ = α then -harmonicMean L A μ else harmonicMean L A μ := by
  change (∑ x : Site4D L, axisReflectReal α A (x,μ))/(Fintype.card (Site4D L):ℝ) =
    if μ = α then -((∑ x : Site4D L, A (x,μ))/(Fintype.card (Site4D L):ℝ)) else _
  by_cases h : μ = α
  · subst μ
    simp only [axisReflectReal, axisReflectPartner, ite_true, Finset.sum_neg_distrib, neg_div]
    rw [show (∑ x : Site4D L, A (unshiftSite (axisReflectSite α x) α,α)) =
        ∑ x : Site4D L, A (x,α) from
      (reflectionSiteUnshiftEquiv α).sum_comp (fun x ↦ A (x,α))]
  · simp only [axisReflectReal, axisReflectPartner, h, ite_false]
    rw [show (∑ x : Site4D L, A (axisReflectSite α x,μ)) =
        ∑ x : Site4D L, A (x,μ) from (reflectionSiteEquiv α).sum_comp (fun x ↦ A (x,μ))]
    rfl

private def reflectionLinkEquiv (α : Fin 4) : Link4D L ≃ Link4D L :=
  Function.Involutive.toPerm (axisReflectPartner α) (axisReflectPartner_involutive α)

private def reflectionSigns (α : Fin 4) (p : Link4D L) : ℝ ≃ᵐ ℝ :=
  if p.2 = α then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

private def reflectionPermutation (α : Fin 4) : NoncompactGaugeConfig L ≃ᵐ NoncompactGaugeConfig L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L ↦ ℝ) (reflectionLinkEquiv α).symm

omit [∀ μ, NeZero (L μ)] in
private theorem reflectionPermutation_apply (α : Fin 4) (A : NoncompactGaugeConfig L) (p : Link4D L) :
    reflectionPermutation α A p = A (axisReflectPartner α p) := by
  unfold reflectionPermutation
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Link4D L ↦ ℝ)
    (reflectionLinkEquiv α).symm A (reflectionLinkEquiv α p)
  rw [Equiv.symm_apply_apply] at h
  exact h

def realLinkReflectionEquiv (α : Fin 4) : NoncompactGaugeConfig L ≃ᵐ NoncompactGaugeConfig L :=
  MeasurableEquiv.ofInvolutive (axisReflectReal α) (axisReflectReal_involutive α) (by
    apply measurable_pi_iff.mpr
    intro p
    by_cases h : p.2 = α
    · simp only [axisReflectReal,h,ite_true]
      exact measurable_neg.comp (measurable_pi_apply (axisReflectPartner α p))
    · simpa only [axisReflectReal,h,ite_true,ite_false] using
        (measurable_pi_apply (axisReflectPartner α p) :
          Measurable (fun A : NoncompactGaugeConfig L ↦ A (axisReflectPartner α p))))

omit [∀ μ, NeZero (L μ)] in
theorem realLinkReflectionEquiv_apply (α : Fin 4) (A : NoncompactGaugeConfig L) :
    realLinkReflectionEquiv α A = axisReflectReal α A := rfl

theorem realLinkReflectionEquiv_volume (α : Fin 4) :
    MeasurePreserving (realLinkReflectionEquiv (L := L) α) volume volume := by
  have hP : MeasurePreserving (reflectionPermutation (L := L) α) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Link4D L ↦ ℝ) (reflectionLinkEquiv α).symm
  have hS : ∀ p : Link4D L, MeasurePreserving (reflectionSigns α p) volume volume := by
    intro p
    by_cases h : p.2 = α
    · simpa [reflectionSigns, h] using (Measure.measurePreserving_neg (volume : Measure ℝ))
    · rw [reflectionSigns, ite_eq_right h]
      exact MeasurePreserving.id (volume : Measure ℝ)
  have hh : MeasurePreserving (MeasurableEquiv.piCongrRight (reflectionSigns (L := L) α)) volume volume :=
    volume_preserving_pi hS
  have heq : (realLinkReflectionEquiv (L := L) α :
      NoncompactGaugeConfig L → NoncompactGaugeConfig L) =
      (MeasurableEquiv.piCongrRight (reflectionSigns (L := L) α)) ∘ reflectionPermutation α := by
    funext A p
    change axisReflectReal α A p = reflectionSigns α p (reflectionPermutation α A p)
    rw [reflectionPermutation_apply]
    by_cases h : p.2 = α <;> simp [reflectionSigns, axisReflectReal, h, MeasurableEquiv.neg]
  rw [heq]
  exact hh.comp hP

/-- Corrected reflection in the original half-open harmonic fundamental
domain. The full-period correction changes neither field strengths nor
large-gauge-periodic fermion observables. -/
def fundamentalAxisReflect (α : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L :=
  axisReflectReal α A + harmonicAngleShift α e₀ (2*Real.pi)

def fundamentalAxisReflectEquiv (α : Fin 4) (e₀ : ℝ) :
    NoncompactGaugeConfig L ≃ᵐ NoncompactGaugeConfig L :=
  (realLinkReflectionEquiv α).trans (MeasurableEquiv.addRight (harmonicAngleShift α e₀ (2*Real.pi)))

omit [∀ μ, NeZero (L μ)] in
theorem fundamentalAxisReflectEquiv_apply (α : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    fundamentalAxisReflectEquiv α e₀ A = fundamentalAxisReflect α e₀ A := by
  change realLinkReflectionEquiv α A + harmonicAngleShift α e₀ (2*Real.pi) = _
  rw [realLinkReflectionEquiv_apply]
  rfl

theorem fundamentalAxisReflect_mean (α μ : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    harmonicMean L (fundamentalAxisReflect α e₀ A) μ =
      if μ = α then 2*Real.pi/(e₀*(L α:ℝ)) - harmonicMean L A μ else harmonicMean L A μ := by
  unfold fundamentalAxisReflect
  rw [harmonicAngleShift_eq_embedding, map_add, harmonicMean_embedding]
  simp only [Pi.add_apply, harmonicMean_axisReflectReal, harmonicCoordShift]
  by_cases h : μ = α
  · simp [h]; ring
  · simp [h]

private theorem harmonicMean_level_null (μ : Fin 4) (c : ℝ) :
    (volume : Measure (NoncompactGaugeConfig L)) {A | harmonicMean L A μ = c} = 0 := by
  let l : NoncompactGaugeConfig L →ₗ[ℝ] ℝ := (LinearMap.proj μ).comp (harmonicMean L)
  let v := harmonicEmbedding L (fun _ ↦ c)
  have hv : l v = c := by
    change harmonicMean L (harmonicEmbedding L (fun _ ↦ c)) μ = c
    rw [harmonicMean_embedding]
  have hne : l.ker ≠ ⊤ := by
    intro h
    have hm : harmonicEmbedding L (fun _ ↦ (1:ℝ)) ∈ l.ker := by rw [h]; trivial
    have hh : harmonicMean L (harmonicEmbedding L (fun _ ↦ (1:ℝ))) μ = 0 := hm
    rw [harmonicMean_embedding] at hh
    exact one_ne_zero hh
  have hmass := Measure.addHaar_submodule (volume : Measure (NoncompactGaugeConfig L)) l.ker hne
  have hset : {A : NoncompactGaugeConfig L | harmonicMean L A μ = c} =
      (fun A ↦ A + (-v)) ⁻¹' (l.ker : Set (NoncompactGaugeConfig L)) := by
    ext A
    change l A = c ↔ l (A+(-v)) = 0
    rw [map_add, map_neg, hv]
    constructor <;> intro h <;> linarith
  have hT := measurePreserving_add_right (volume : Measure (NoncompactGaugeConfig L)) (-v)
  rw [hset, ← Measure.map_apply hT.measurable (Submodule.closed_of_finiteDimensional l.ker).measurableSet,
    hT.map_eq]
  exact hmass

private theorem fundamentalAxisReflect_domain_ae (α : Fin 4) (e₀ : ℝ) :
    ((fundamentalAxisReflectEquiv (L := L) α e₀) ⁻¹' zeroModeDomain L e₀) =ᵐ[volume]
      zeroModeDomain L e₀ := by
  have h0 : ∀ᶠ A : NoncompactGaugeConfig L in ae volume, harmonicMean L A α ≠ 0 := by
    exact (ae_iff.mpr (by simpa using harmonicMean_level_null (L := L) α 0))
  have hP : ∀ᶠ A : NoncompactGaugeConfig L in ae volume,
      harmonicMean L A α ≠ 2*Real.pi/(e₀*(L α:ℝ)) := by
    apply ae_iff.mpr
    simpa using (harmonicMean_level_null (L := L) α (2*Real.pi/(e₀*(L α:ℝ))))
  filter_upwards [h0,hP] with A ha0 haP
  apply propext
  change fundamentalAxisReflectEquiv α e₀ A ∈ zeroModeDomain L e₀ ↔ A ∈ zeroModeDomain L e₀
  rw [fundamentalAxisReflectEquiv_apply, zeroModeDomain_iff_harmonicMean, zeroModeDomain_iff_harmonicMean]
  simp_rw [fundamentalAxisReflect_mean]
  constructor <;> intro h μ
  · specialize h μ
    by_cases hm : μ = α
    · subst μ
      simp only [ite_true, Set.mem_Ico] at h ⊢
      constructor
      · linarith [h.2]
      · exact lt_of_le_of_ne (by linarith [h.1]) haP
    · simpa [hm] using h
  · specialize h μ
    by_cases hm : μ = α
    · subst μ
      simp only [ite_true, Set.mem_Ico] at h ⊢
      have hap : 0 < harmonicMean L A α := lt_of_le_of_ne h.1 (Ne.symm ha0)
      constructor <;> linarith
    · simpa [hm] using h

theorem originalMaxwellMeasure_reflection (α : Fin 4) (e₀ ξ : ℝ) :
    MeasurePreserving (fundamentalAxisReflectEquiv (L := L) α e₀)
      (originalMaxwellMeasure e₀ ξ) (originalMaxwellMeasure e₀ ξ) := by
  let T := fundamentalAxisReflectEquiv (L := L) α e₀
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_add_right volume (harmonicAngleShift α e₀ (2*Real.pi))).comp
      (realLinkReflectionEquiv_volume α)
  have hD := Measure.restrict_congr_set (fundamentalAxisReflect_domain_ae (L := L) α e₀)
  let w (A : NoncompactGaugeConfig L) := ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)
  have hw : w ∘ T = w := by
    funext A
    change ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ (fundamentalAxisReflectEquiv α e₀ A)) = _
    unfold w freeMaxwellBoltzmannWeight
    rw [fundamentalAxisReflectEquiv_apply]
    have hF (x : Site4D L) (μ ν : Fin 4) : fieldStrength (fundamentalAxisReflect α e₀ A) μ ν x =
        fieldStrength (axisReflectReal α A) μ ν x := by
      unfold fundamentalAxisReflect
      rw [fieldStrength_add]
      exact add_eq_left.mpr (fieldStrength_harmonic (fun i ↦ if i = α then
        (2*Real.pi)/(e₀*(L α:ℝ)) else 0) μ ν x)
    have hG (x : Site4D L) : gaugeDivergence (fundamentalAxisReflect α e₀ A) x =
        gaugeDivergence (axisReflectReal α A) x := by
      unfold fundamentalAxisReflect
      rw [gaugeDivergence_add]
      exact add_eq_left.mpr (gaugeDivergence_harmonic (fun i ↦ if i = α then
        (2*Real.pi)/(e₀*(L α:ℝ)) else 0) x)
    have hM : maxwellAction (fundamentalAxisReflect α e₀ A) = maxwellAction (axisReflectReal α A) := by
      unfold maxwellAction
      simp_rw [hF]
    have hGF : gaugeFixingAction ξ (fundamentalAxisReflect α e₀ A) =
        gaugeFixingAction ξ (axisReflectReal α A) := by
      unfold gaugeFixingAction
      simp_rw [hG]
    rw [hM, hGF, maxwellAction_axisReflectReal, gaugeFixingAction_axisReflectReal]
  refine ⟨T.measurable, ?_⟩
  change Measure.map T ((volume.restrict (zeroModeDomain L e₀)).withDensity w) =
    (volume.restrict (zeroModeDomain L e₀)).withDensity w
  calc
    _ = Measure.map T ((volume.restrict (T ⁻¹' zeroModeDomain L e₀)).withDensity (w∘T)) := by
      rw [hD,hw]
    _ = _ := by
      rw [map_restrict_withDensity_equiv T volume _ (zeroModeDomain_measurable e₀) w,hT.map_eq]

theorem originalMaxwell_integral_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin 4) (e₀ ξ : ℝ) (F : NoncompactGaugeConfig L → E) :
    (∫ A, F (fundamentalAxisReflect α e₀ A) ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A, F A ∂originalMaxwellMeasure e₀ ξ := by
  simpa only [fundamentalAxisReflectEquiv_apply] using
    (originalMaxwellMeasure_reflection (L := L) α e₀ ξ).integral_comp' F

theorem originalMaxwell_integral_axisReflectReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin 4) (e₀ ξ : ℝ) (F : NoncompactGaugeConfig L → E)
    (hF : ∀ A, F (A+harmonicAngleShift α e₀ (2*Real.pi)) = F A) :
    (∫ A, F (axisReflectReal α A) ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A, F A ∂originalMaxwellMeasure e₀ ξ := by
  simpa only [fundamentalAxisReflect, hF] using originalMaxwell_integral_reflection α e₀ ξ F

private theorem det_reflection_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (e : ι ≃ ι) (u : ι → ℂ)
    (hu : ∀ i, star (u i) * u i = 1)
    (hB : ∀ i j, star (B j i) = star (u i) * A (e i) (e j) * u j) :
    B.det = star A.det := by
  have h := det_phase_conjugate (A.submatrix e e) Bᴴ u hu hB
  rw [Matrix.det_conjTranspose, Matrix.det_submatrix_equiv_self] at h
  simpa using congrArg star h

theorem wilsonLinkMatrix_det_reflection (α : Fin 4) (κ : ℝ) (U : Link4D L → ℂ) :
    (wilsonLinkMatrix κ (axisReflectLinks α U)).det = star (wilsonLinkMatrix κ U).det := by
  let e := (reflectionSiteEquiv (L := L) α).prodCongr (Equiv.refl (Fin 4))
  have h := det_reflection_of_entries (wilsonSpinMatrix (axisGamma α) κ U)
      (wilsonSpinMatrix (axisGamma α) κ (axisReflectLinks α U)) e
      (fun p ↦ negativeSpinPhase p.2)
      (fun p ↦ by rw [negativeSpinPhase_star, negativeSpinPhase_sq])
      (by rintro ⟨x,i⟩ ⟨y,j⟩; rw [negativeSpinPhase_star]; exact
        (wilsonSpinMatrix_reflect_entry α κ U x y i j).symm)
  simpa only [wilsonSpinMatrix_axis_det] using h

theorem staggeredLinkMatrix_det_reflection (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (m : ℝ) (U : Link4D L → ℂ) :
    (staggeredLinkMatrix m (axisReflectLinks α U)).det = star (staggeredLinkMatrix m U).det := by
  apply det_reflection_of_entries _ _ (reflectionSiteEquiv α) (fun x ↦ (staggeredEta x α : ℂ))
  · intro x
    rw [show star (staggeredEta x α : ℂ) = (staggeredEta x α : ℂ) from Complex.conj_ofReal _]
    exact_mod_cast staggeredEta_sq x α
  · intro x y
    change star (staggeredLinkMatrix m (axisReflectLinks α U) y x) =
      star (staggeredEta x α : ℂ) * staggeredLinkMatrix m U (axisReflectSite α x) (axisReflectSite α y) * (staggeredEta y α : ℂ)
    rw [show star (staggeredEta x α : ℂ) = (staggeredEta x α : ℂ) from Complex.conj_ofReal _]
    exact (staggeredLinkMatrix_reflect_entry hEven α m U x y).symm

omit [∀ μ, NeZero (L μ)] in
private theorem axisReflect_halfShift (α : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    axisReflectReal α A + harmonicAngleShift 0 e₀ Real.pi =
      if α = 0 then axisReflectReal α (A + harmonicAngleShift 0 e₀ Real.pi) +
        harmonicAngleShift 0 e₀ (2*Real.pi)
      else axisReflectReal α (A + harmonicAngleShift 0 e₀ Real.pi) := by
  rw [axisReflectReal_add]
  funext p
  have hd := axisReflectPartner_snd α p
  by_cases h : α = 0
  · subst α
    by_cases hp : p.2 = 0
    · simp [Pi.add_apply, axisReflectReal, harmonicAngleShift, hd, hp]; ring
    · simp [Pi.add_apply, axisReflectReal, harmonicAngleShift, hd, hp]
  · by_cases hp : p.2 = α
    · simp [h, hp, Pi.add_apply, axisReflectReal, harmonicAngleShift, hd]
    · simp [h, hp, Pi.add_apply, axisReflectReal, harmonicAngleShift, hd]

theorem wilsonDiracMatrix_det_axisReflectReal (h0 : 1 < L 0) (α : Fin 4) (κ e₀ : ℝ)
    (he : e₀ ≠ 0) (A : NoncompactGaugeConfig L) :
    (wilsonDiracMatrix L κ e₀ (axisReflectReal α A)).det =
      star (wilsonDiracMatrix L κ e₀ A).det := by
  rw [wilsonDiracMatrix_det_periodicHalfShift h0 _ _ he,
    wilsonDiracMatrix_det_periodicHalfShift h0 _ _ he, axisReflect_halfShift]
  by_cases h : α = 0
  · rw [ite_eq_left h, ← periodicLinks_fullPeriod 0 h0 e₀ he,
      wilsonLinkMatrix_det_phase _ _ (axisSitePhase_unit 0 _),
      ← axisReflectLinks_periodicLinks, wilsonLinkMatrix_det_reflection]
  · rw [ite_eq_right h, ← axisReflectLinks_periodicLinks, wilsonLinkMatrix_det_reflection]

theorem staggeredDiracMatrix_det_axisReflectReal (h0 : 1 < L 0) (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (m e₀ : ℝ) (he : e₀ ≠ 0) (A : NoncompactGaugeConfig L) :
    (staggeredDiracMatrix L m e₀ (axisReflectReal α A)).det =
      star (staggeredDiracMatrix L m e₀ A).det := by
  rw [staggeredDiracMatrix_det_periodicHalfShift h0 _ _ he,
    staggeredDiracMatrix_det_periodicHalfShift h0 _ _ he, axisReflect_halfShift]
  by_cases h : α = 0
  · rw [ite_eq_left h, ← periodicLinks_fullPeriod 0 h0 e₀ he,
      staggeredLinkMatrix_det_phase _ _ (axisSitePhase_unit 0 _),
      ← axisReflectLinks_periodicLinks, staggeredLinkMatrix_det_reflection hEven]
  · rw [ite_eq_right h, ← axisReflectLinks_periodicLinks, staggeredLinkMatrix_det_reflection hEven]

theorem wilsonFermionWeight_axisReflectReal (h0 : 1 < L 0) (α : Fin 4) (nf : ℕ)
    (κ e₀ : ℝ) (he : e₀ ≠ 0) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀ (axisReflectReal α A) = wilsonFermionWeight nf κ e₀ A := by
  unfold wilsonFermionWeight
  rw [wilsonDiracMatrix_det_axisReflectReal h0 α κ e₀ he, ← star_pow]
  rfl

theorem staggeredFermionWeight_axisReflectReal (h0 : 1 < L 0) (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (nf : ℕ) (m e₀ : ℝ) (he : e₀ ≠ 0) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀ (axisReflectReal α A) = staggeredFermionWeight nf m e₀ A := by
  unfold staggeredFermionWeight
  rw [staggeredDiracMatrix_det_axisReflectReal h0 hEven α m e₀ he, ← star_pow]
  rfl

theorem wilsonFermionWeight_fundamentalAxisReflect (hSize : ∀ i,1<L i)
    (α : Fin 4) (nf : ℕ) (κ e₀ : ℝ) (he : 0<e₀) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀ (fundamentalAxisReflect α e₀ A) = wilsonFermionWeight nf κ e₀ A := by
  unfold fundamentalAxisReflect
  rw [harmonicAngleShift_eq_embedding, wilsonFermionWeight_harmonicPeriod hSize nf κ e₀ he,
      wilsonFermionWeight_axisReflectReal (hSize 0) α nf κ e₀ he.ne']

theorem staggeredFermionWeight_fundamentalAxisReflect (hSize : ∀ i,1<L i)
    (hEven : ∀ i,2∣L i) (α : Fin 4) (nf : ℕ) (m e₀ : ℝ) (he : 0<e₀) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀ (fundamentalAxisReflect α e₀ A) = staggeredFermionWeight nf m e₀ A := by
  unfold fundamentalAxisReflect
  rw [harmonicAngleShift_eq_embedding, staggeredFermionWeight_harmonicPeriod hSize nf m e₀ he,
      staggeredFermionWeight_axisReflectReal (hSize 0) hEven α nf m e₀ he.ne']

theorem fermionWeightedExpectation_fundamentalAxisReflect (α : Fin 4) (e₀ ξ : ℝ)
    (W : NoncompactGaugeConfig L → ℝ) (hW : ∀ A,W (fundamentalAxisReflect α e₀ A)=W A)
    (F : NoncompactGaugeConfig L→ℝ) :
    fermionWeightedExpectation e₀ ξ W (fun A ↦ F (fundamentalAxisReflect α e₀ A)) =
      fermionWeightedExpectation e₀ ξ W F := by
  unfold fermionWeightedExpectation
  congr 1
  simp_rw [mul_assoc,← originalMaxwell_integral_real]
  have h := originalMaxwell_integral_reflection α e₀ ξ (fun A ↦ W A*F A)
  simpa only [hW] using h

/-- On large-gauge-periodic observables the harmonic-box correction is
invisible, yielding covariance for the bare reflected observable. -/
theorem fermionWeightedExpectation_axisReflectReal (α : Fin 4) (e₀ ξ : ℝ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : ∀ A,W (fundamentalAxisReflect α e₀ A)=W A)
    (F : NoncompactGaugeConfig L→ℝ)
    (hF : ∀ A,F (A+harmonicAngleShift α e₀ (2*Real.pi))=F A) :
    fermionWeightedExpectation e₀ ξ W (fun A ↦ F (axisReflectReal α A)) =
      fermionWeightedExpectation e₀ ξ W F := by
  have h := fermionWeightedExpectation_fundamentalAxisReflect α e₀ ξ W hW F
  simpa only [fundamentalAxisReflect,hF] using h

omit [∀ μ, NeZero (L μ)] in
private theorem torusSiteOfZ4_linkReflect (α : Fin 4) (x : SiteZ4) :
    torusSiteOfZ4 L (linkReflectSiteZ4 α x) = axisReflectSite α (torusSiteOfZ4 L x) := by
  funext i
  by_cases h : i = α
  · subst i; simp [torusSiteOfZ4, linkReflectSiteZ4, axisReflectSite]
  · simp [torusSiteOfZ4, linkReflectSiteZ4, axisReflectSite, h]

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_reflect (α : Fin 4) (A : NoncompactGaugeConfig L) :
    torusPlaquetteConfigZ4 (axisReflectReal α A) =
      reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A) := by
  funext x μ ν
  unfold torusPlaquetteConfigZ4 reflectPlaquetteConfigZ4
  rw [fieldStrength_axisReflectReal]
  unfold reflectedPlaquetteSiteZ4
  split_ifs <;> simp [torusSiteOfZ4_linkReflect, torusSiteOfZ4_unshift]

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_harmonicAngleShift (α : Fin 4) (e₀ θ : ℝ) (A : NoncompactGaugeConfig L) :
    torusPlaquetteConfigZ4 (A+harmonicAngleShift α e₀ θ) = torusPlaquetteConfigZ4 A := by
  funext x μ ν
  unfold torusPlaquetteConfigZ4
  rw [fieldStrength_add]
  exact add_eq_left.mpr (fieldStrength_harmonic (fun i ↦ if i = α then θ/(e₀*(L α:ℝ)) else 0) μ ν _)

theorem wilsonPlaquetteProbability_reflect (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (α : Fin 4) :
    Measure.map (reflectPlaquetteConfigZ4 α)
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4)=
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4) := by
  have hSize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  apply plaquetteProbability_map_eq_of_integrals _ _ (continuous_reflectPlaquetteConfigZ4 α)
  intro f
  change (∫ F,((f : PlaquetteConfigZ4→ℝ) ∘ reflectPlaquetteConfigZ4 α) F ∂(wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4))=_
  rw [integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _ (f.continuous.comp
      (continuous_reflectPlaquetteConfigZ4 α)),
    integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _ f.continuous]
  simp only [Function.comp_apply]
  simp_rw [← torusPlaquetteConfigZ4_reflect,← wilsonWeightedExpectation_eq]
  exact fermionWeightedExpectation_axisReflectReal α e₀ ξ _
    (wilsonFermionWeight_fundamentalAxisReflect hSize α _ κ e₀ he)
    (fun A ↦ f (torusPlaquetteConfigZ4 A)) (fun A ↦ by rw [torusPlaquetteConfigZ4_harmonicAngleShift])

theorem staggeredPlaquetteProbability_reflect (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) (α : Fin 4) :
    Measure.map (reflectPlaquetteConfigZ4 α)
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4)=
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4) := by
  have hSize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  apply plaquetteProbability_map_eq_of_integrals _ _ (continuous_reflectPlaquetteConfigZ4 α)
  intro f
  change (∫ F,((f : PlaquetteConfigZ4→ℝ) ∘ reflectPlaquetteConfigZ4 α) F ∂(staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4))=_
  rw [integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _ (f.continuous.comp
      (continuous_reflectPlaquetteConfigZ4 α)),
    integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _ f.continuous]
  simp only [Function.comp_apply]
  simp_rw [← torusPlaquetteConfigZ4_reflect,← staggeredWeightedExpectation_eq]
  exact fermionWeightedExpectation_axisReflectReal α e₀ ξ _
    (staggeredFermionWeight_fundamentalAxisReflect hSize hEven α _ m e₀ he)
    (fun A ↦ f (torusPlaquetteConfigZ4 A)) (fun A ↦ by rw [torusPlaquetteConfigZ4_harmonicAngleShift])

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
