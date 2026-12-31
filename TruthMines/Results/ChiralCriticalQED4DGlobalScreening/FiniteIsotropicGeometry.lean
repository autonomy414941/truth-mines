/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePlaquetteReflection
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Isotropic finite-lattice geometry and the harmonic seam correction

The coordinate permutation is the existing spacetime permutation
transport specialized to equal extents, on the actual noncompact link
coordinates. The Maxwell density and its harmonic fundamental box are
invariant under this permutation. Half-period seam relocations use a
piecewise translation within the true half-open harmonic fundamental
domain; bare harmonic translation is not asserted to preserve the
restricted measure.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Set
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem isotropicDim_eq (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j) :
    spacetimePermDim σ L = L :=
  funext (fun i ↦ hIso (σ.symm i) i)

omit [∀ μ, NeZero (L μ)] in
private theorem isotropicDim_constant (hIso : ∀ i j, L i=L j) :
    ∃ n : ℕ, L=(fun _ ↦ n) := ⟨L 0,funext (fun i ↦ hIso i 0)⟩

/-- Transport of the existing spacetime site equivalence back to the
same torus, using equality of all four extents. -/
def isotropicSiteEquiv (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j) :
    Site4D L ≃ Site4D L :=
  (spacetimePermSiteEquiv σ L).trans (Equiv.cast (congrArg Site4D (isotropicDim_eq σ hIso)))

/-- Genuine link-coordinate permutation, in the convention of the
frozen infinite-lattice plaquette action. -/
def isotropicLinkEquiv (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j) :
    Link4D L ≃ Link4D L :=
  (spacetimePermLinkEquiv σ L).trans (Equiv.cast (congrArg Link4D (isotropicDim_eq σ hIso)))

omit [∀ μ, NeZero (L μ)] in
theorem isotropicLinkEquiv_apply (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (x : Site4D L) (μ : Fin 4) :
    isotropicLinkEquiv σ hIso (x,μ) = (isotropicSiteEquiv σ hIso x,σ μ) := by
  obtain ⟨n,rfl⟩ := isotropicDim_constant hIso
  rfl

omit [∀ μ, NeZero (L μ)] in
theorem isotropicSiteEquiv_val (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (x : Site4D L) (i : Fin 4) :
    (isotropicSiteEquiv σ hIso x i).val = (x (σ.symm i)).val := by
  obtain ⟨n,rfl⟩ := isotropicDim_constant hIso
  rfl

omit [∀ μ, NeZero (L μ)] in
theorem isotropicSiteEquiv_shiftSite (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (x : Site4D L) (μ : Fin 4) :
    isotropicSiteEquiv σ hIso (shiftSite x μ) =
      shiftSite (isotropicSiteEquiv σ hIso x) (σ μ) := by
  obtain ⟨n,rfl⟩ := isotropicDim_constant hIso
  exact spacetimePermSiteEquiv_shiftSite σ x μ

omit [∀ μ, NeZero (L μ)] in
theorem isotropicSiteEquiv_unshiftSite (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (x : Site4D L) (μ : Fin 4) :
    isotropicSiteEquiv σ hIso (unshiftSite x μ) =
      unshiftSite (isotropicSiteEquiv σ hIso x) (σ μ) := by
  rw [← unshift_shiftSite (isotropicSiteEquiv σ hIso (unshiftSite x μ)) (σ μ),
    ← isotropicSiteEquiv_shiftSite,shift_unshiftSite]

omit [∀ μ, NeZero (L μ)] in
theorem isotropicSiteEquiv_torusSiteOfZ4 (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (x : SiteZ4) :
    isotropicSiteEquiv σ hIso (torusSiteOfZ4 L x) = torusSiteOfZ4 L (fun i ↦ x (σ.symm i)) := by
  obtain ⟨n,rfl⟩ := isotropicDim_constant hIso
  rfl

def realLinkPermEquiv (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j) :
    NoncompactGaugeConfig L ≃ᵐ NoncompactGaugeConfig L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L ↦ ℝ) (isotropicLinkEquiv σ hIso).symm

def permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) : NoncompactGaugeConfig L := realLinkPermEquiv σ hIso A

omit [∀ μ, NeZero (L μ)] in
theorem permRealLinks_apply (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) :
    permRealLinks σ hIso A (x,μ)=A (isotropicSiteEquiv σ hIso x,σ μ) := by
  unfold permRealLinks realLinkPermEquiv
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Link4D L ↦ ℝ)
    (isotropicLinkEquiv σ hIso).symm A (isotropicLinkEquiv σ hIso (x,μ))
  rw [Equiv.symm_apply_apply,isotropicLinkEquiv_apply] at h
  exact h

omit [∀ μ, NeZero (L μ)] in
theorem permRealLinks_add (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A B : NoncompactGaugeConfig L) :
    permRealLinks σ hIso (A+B) = permRealLinks σ hIso A+permRealLinks σ hIso B := by
  funext p
  rcases p with ⟨x,μ⟩
  simp only [permRealLinks_apply,Pi.add_apply]

omit [∀ μ, NeZero (L μ)] in
theorem periodicLinks_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    periodicLinks e₀ (permRealLinks σ hIso A)=
      fun p ↦ periodicLinks e₀ A (isotropicLinkEquiv σ hIso p) := by
  funext p
  rcases p with ⟨x,μ⟩
  rw [isotropicLinkEquiv_apply]
  simp only [periodicLinks,linkU1,permRealLinks_apply]

omit [∀ μ, NeZero (L μ)] in
theorem permRealLinks_harmonicAngleShift (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (α : Fin 4) (e₀ θ : ℝ) :
    permRealLinks σ hIso (harmonicAngleShift α e₀ θ)=harmonicAngleShift (σ.symm α) e₀ θ := by
  funext p
  rcases p with ⟨x,μ⟩
  rw [permRealLinks_apply]
  have h : σ μ=α ↔ μ=σ.symm α := by rw [Equiv.eq_symm_apply]
  simp only [harmonicAngleShift,h]
  rw [hIso α (σ.symm α)]

omit [∀ μ, NeZero (L μ)] in
theorem fieldStrength_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (permRealLinks σ hIso A) μ ν x =
      fieldStrength A (σ μ) (σ ν) (isotropicSiteEquiv σ hIso x) := by
  simp only [fieldStrength,fwdDiff,permRealLinks_apply,isotropicSiteEquiv_shiftSite]

omit [∀ μ, NeZero (L μ)] in
theorem gaugeDivergence_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) (x : Site4D L) :
    gaugeDivergence (permRealLinks σ hIso A) x=gaugeDivergence A (isotropicSiteEquiv σ hIso x) := by
  simp only [gaugeDivergence,bwdDiff,permRealLinks_apply,isotropicSiteEquiv_unshiftSite]
  exact Equiv.sum_comp σ (fun μ ↦ A (isotropicSiteEquiv σ hIso x,μ) -
    A (unshiftSite (isotropicSiteEquiv σ hIso x) μ,μ))

theorem maxwellAction_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) :
    maxwellAction (permRealLinks σ hIso A)=maxwellAction A := by
  unfold maxwellAction
  simp only [fieldStrength_permRealLinks]
  congr 1
  have hx (x : Site4D L) :
      (∑ μ : Fin 4,∑ ν : Fin 4,(fieldStrength A (σ μ) (σ ν) (isotropicSiteEquiv σ hIso x))^2) =
      ∑ μ : Fin 4,∑ ν : Fin 4,(fieldStrength A μ ν (isotropicSiteEquiv σ hIso x))^2 := by
    calc
      _ = ∑ μ : Fin 4,∑ ν : Fin 4,
          (fieldStrength A (σ μ) ν (isotropicSiteEquiv σ hIso x))^2 :=
        sum_congr rfl (fun μ _ ↦ Equiv.sum_comp σ _)
      _ = _ := Equiv.sum_comp σ (fun μ ↦ ∑ ν : Fin 4,
        (fieldStrength A μ ν (isotropicSiteEquiv σ hIso x))^2)
  simp_rw [hx]
  exact Equiv.sum_comp (isotropicSiteEquiv σ hIso) (fun x ↦ ∑ μ : Fin 4,∑ ν : Fin 4,
    (fieldStrength A μ ν x)^2)

theorem gaugeFixingAction_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (ξ : ℝ) (A : NoncompactGaugeConfig L) :
    gaugeFixingAction ξ (permRealLinks σ hIso A)=gaugeFixingAction ξ A := by
  unfold gaugeFixingAction
  simp only [gaugeDivergence_permRealLinks]
  congr 1
  exact Equiv.sum_comp (isotropicSiteEquiv σ hIso) (fun x ↦ (gaugeDivergence A x)^2)

theorem harmonicMean_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) (μ : Fin 4) :
    harmonicMean L (permRealLinks σ hIso A) μ=harmonicMean L A (σ μ) := by
  change (∑ x : Site4D L, permRealLinks σ hIso A (x,μ)) / _ =
    (∑ x : Site4D L, A (x,σ μ)) / _
  simp only [permRealLinks_apply]
  congr 1
  exact Equiv.sum_comp (isotropicSiteEquiv σ hIso) (fun x ↦ A (x,σ μ))

theorem zeroModeDomain_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j)
    (A : NoncompactGaugeConfig L) (e₀ : ℝ) :
    permRealLinks σ hIso A∈zeroModeDomain L e₀ ↔ A∈zeroModeDomain L e₀ := by
  simp only [zeroModeDomain_iff_harmonicMean,harmonicMean_permRealLinks]
  constructor
  · intro h i
    have hh := h (σ.symm i)
    rw [σ.apply_symm_apply,hIso (σ.symm i) i] at hh
    exact hh
  · intro h i
    have hh := h (σ i)
    rw [hIso (σ i) i] at hh
    exact hh

theorem realLinkPermEquiv_volume (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j, L i=L j) :
    MeasurePreserving (realLinkPermEquiv σ hIso) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Link4D L ↦ ℝ) (isotropicLinkEquiv σ hIso).symm

theorem originalMaxwellMeasure_permRealLinks (σ : Equiv.Perm (Fin 4))
    (hIso : ∀ i j, L i=L j) (e₀ ξ : ℝ) :
    MeasurePreserving (realLinkPermEquiv σ hIso) (originalMaxwellMeasure e₀ ξ)
      (originalMaxwellMeasure e₀ ξ) := by
  let T := realLinkPermEquiv σ hIso
  have hT := realLinkPermEquiv_volume σ hIso
  have hD : T ⁻¹' zeroModeDomain L e₀=zeroModeDomain L e₀ := by
    ext A
    exact zeroModeDomain_permRealLinks σ hIso A e₀
  let w (A : NoncompactGaugeConfig L) := ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)
  have hw : w∘T=w := by
    funext A
    change ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ (permRealLinks σ hIso A))=_
    unfold w freeMaxwellBoltzmannWeight
    rw [maxwellAction_permRealLinks,gaugeFixingAction_permRealLinks]
  refine ⟨T.measurable,?_⟩
  change Measure.map T ((volume.restrict (zeroModeDomain L e₀)).withDensity w)=
    (volume.restrict (zeroModeDomain L e₀)).withDensity w
  calc
    _ = Measure.map T ((volume.restrict (T ⁻¹' zeroModeDomain L e₀)).withDensity (w∘T)) := by rw [hD,hw]
    _ = _ := by rw [map_restrict_withDensity_equiv T volume _ (zeroModeDomain_measurable e₀) w,hT.map_eq]

theorem originalMaxwell_integral_permRealLinks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j,L i=L j) (e₀ ξ : ℝ)
    (F : NoncompactGaugeConfig L → E) :
    (∫ A, F (permRealLinks σ hIso A) ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A,F A ∂originalMaxwellMeasure e₀ ξ :=
  (originalMaxwellMeasure_permRealLinks σ hIso e₀ ξ).integral_comp' F

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_permRealLinks (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j,L i=L j)
    (A : NoncompactGaugeConfig L) :
    torusPlaquetteConfigZ4 (permRealLinks σ hIso A)=permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A) := by
  funext x μ ν
  simp only [torusPlaquetteConfigZ4,permPlaquetteConfigZ4,fieldStrength_permRealLinks,
    isotropicSiteEquiv_torusSiteOfZ4]

def halfHarmonicLower (α : Fin 4) (e₀ : ℝ) : Set (NoncompactGaugeConfig L) :=
  {A | harmonicMean L A α < Real.pi / (e₀*(L α:ℝ))}

private theorem halfHarmonicLower_measurable (α : Fin 4) (e₀ : ℝ) :
    MeasurableSet (halfHarmonicLower (L:=L) α e₀) :=
  measurableSet_lt
    (((continuous_apply α).comp (harmonicMean L).continuous_of_finiteDimensional).measurable)
    measurable_const

private theorem harmonicMean_add_angle (α i : Fin 4) (e₀ θ : ℝ)
    (A : NoncompactGaugeConfig L) :
    harmonicMean L (A+harmonicAngleShift α e₀ θ) i =
      harmonicMean L A i + (if i=α then θ/(e₀*(L α:ℝ)) else 0) := by
  rw [harmonicAngleShift_eq_embedding,map_add,harmonicMean_embedding]
  rfl

/-- Adding one half period takes the lower half-open half-box
bijectively onto the upper half-open half-box, with the midpoint
included only in the latter. This is an exact set identity. -/
private theorem halfHarmonic_add_upper_iff (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (A : NoncompactGaugeConfig L) :
    (A+harmonicAngleShift α e₀ Real.pi ∈ zeroModeDomain L e₀ ∧
       A+harmonicAngleShift α e₀ Real.pi ∉ halfHarmonicLower α e₀) ↔
      (A ∈ zeroModeDomain L e₀ ∧ A ∈ halfHarmonicLower α e₀) := by
  let t := Real.pi/(e₀*(L α:ℝ))
  have ht : 0<t := div_pos Real.pi_pos (mul_pos he (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (L α))))
  have hperiod : 2*Real.pi/(e₀*(L α:ℝ))=2*t := by dsimp [t]; ring
  simp only [zeroModeDomain_iff_harmonicMean,harmonicMean_add_angle,halfHarmonicLower,
    Set.mem_ofPred_eq,ite_true]
  change ((∀ i, harmonicMean L A i + (if i=α then t else 0) ∈
        Set.Ico 0 (2*Real.pi/(e₀*(L i:ℝ)))) ∧ ¬harmonicMean L A α+t<t) ↔
      ((∀ i, harmonicMean L A i ∈ Set.Ico 0 (2*Real.pi/(e₀*(L i:ℝ)))) ∧
        harmonicMean L A α<t)
  constructor
  · rintro ⟨h,hhi⟩
    have ha := h α
    simp only [ite_true,Set.mem_Ico,hperiod] at ha
    refine ⟨?_,by linarith [ha.2]⟩
    intro i
    by_cases hi : i=α
    · subst i
      rw [hperiod,Set.mem_Ico]
      constructor <;> linarith
    · simpa only [hi,ite_false,add_zero] using h i
  · rintro ⟨h,hlo⟩
    have ha := h α
    simp only [Set.mem_Ico,hperiod] at ha
    refine ⟨?_,by linarith [ha.1]⟩
    intro i
    by_cases hi : i=α
    · subst i
      rw [ite_eq_left rfl,hperiod,Set.mem_Ico]
      constructor <;> linarith
    · simpa only [hi,ite_false,add_zero] using h i

/-- True half-period translation in the fundamental harmonic box:
add the half-period in the lower half and subtract it in the upper
half. The ambient extension is the identity outside the box. -/
def fundamentalHarmonicHalfShift (α : Fin 4) (e₀ : ℝ)
    (A : NoncompactGaugeConfig L) : NoncompactGaugeConfig L := by
  classical
  exact if A ∈ zeroModeDomain L e₀ then
    if A ∈ halfHarmonicLower α e₀ then A+harmonicAngleShift α e₀ Real.pi
    else A-harmonicAngleShift α e₀ Real.pi
  else A

theorem fundamentalHarmonicHalfShift_involutive (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) :
    Function.Involutive (fundamentalHarmonicHalfShift (L:=L) α e₀) := by
  intro A
  by_cases hD : A ∈ zeroModeDomain L e₀
  · by_cases hlo : A ∈ halfHarmonicLower α e₀
    · obtain ⟨hD',hhi'⟩ := (halfHarmonic_add_upper_iff α e₀ he A).mpr ⟨hD,hlo⟩
      simp [fundamentalHarmonicHalfShift,hD,hlo,hD',hhi']
    · have hh := halfHarmonic_add_upper_iff α e₀ he (A-harmonicAngleShift α e₀ Real.pi)
      rw [sub_add_cancel] at hh
      obtain ⟨hD',hlo'⟩ := hh.mp ⟨hD,hlo⟩
      simp [fundamentalHarmonicHalfShift,hD,hlo,hD',hlo']
  · simp [fundamentalHarmonicHalfShift,hD]

theorem measurable_fundamentalHarmonicHalfShift (α : Fin 4) (e₀ : ℝ) :
    Measurable (fundamentalHarmonicHalfShift (L:=L) α e₀) := by
  classical
  unfold fundamentalHarmonicHalfShift
  exact Measurable.ite (zeroModeDomain_measurable (L:=L) e₀)
    (Measurable.ite (halfHarmonicLower_measurable (L:=L) α e₀)
      (measurable_id.add measurable_const) (measurable_id.sub measurable_const)) measurable_id

def fundamentalHarmonicHalfShiftEquiv (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) :
    NoncompactGaugeConfig L ≃ᵐ NoncompactGaugeConfig L :=
  MeasurableEquiv.ofInvolutive _ (fundamentalHarmonicHalfShift_involutive α e₀ he)
    (measurable_fundamentalHarmonicHalfShift α e₀)

theorem fundamentalHarmonicHalfShiftEquiv_apply (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (A : NoncompactGaugeConfig L) :
    fundamentalHarmonicHalfShiftEquiv α e₀ he A=fundamentalHarmonicHalfShift α e₀ A := rfl

private theorem freeMaxwellWeight_add_angle (α : Fin 4) (e₀ ξ θ : ℝ)
    (A : NoncompactGaugeConfig L) :
    freeMaxwellBoltzmannWeight L ξ (A+harmonicAngleShift α e₀ θ) =
      freeMaxwellBoltzmannWeight L ξ A := by
  have hF (μ ν : Fin 4) (x : Site4D L) :
      fieldStrength (A+harmonicAngleShift α e₀ θ) μ ν x=fieldStrength A μ ν x := by
    rw [fieldStrength_add]
    exact add_eq_left.mpr (fieldStrength_harmonic (fun i ↦ if i=α then θ/(e₀*(L α:ℝ)) else 0) μ ν x)
  have hG (x : Site4D L) :
      gaugeDivergence (A+harmonicAngleShift α e₀ θ) x=gaugeDivergence A x := by
    rw [gaugeDivergence_add]
    exact add_eq_left.mpr (gaugeDivergence_harmonic (fun i ↦ if i=α then θ/(e₀*(L α:ℝ)) else 0) x)
  simp only [freeMaxwellBoltzmannWeight,maxwellAction,gaugeFixingAction,hF,hG]

private theorem originalMaxwell_ae_domain (e₀ ξ : ℝ) :
    ∀ᵐ A ∂originalMaxwellMeasure (L:=L) e₀ ξ,A∈zeroModeDomain L e₀ := by
  unfold originalMaxwellMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (zeroModeDomain_measurable e₀))

/-- The exact corrected half-period map preserves the original weighted
Lebesgue measure, by exchanging the two half-open pieces of the
fundamental box with mutually inverse translations. -/
theorem originalMaxwellMeasure_harmonicHalfShift (α : Fin 4) (e₀ ξ : ℝ) (he : 0<e₀) :
    MeasurePreserving (fundamentalHarmonicHalfShiftEquiv (L:=L) α e₀ he)
      (originalMaxwellMeasure e₀ ξ) (originalMaxwellMeasure e₀ ξ) := by
  let T := fundamentalHarmonicHalfShiftEquiv (L:=L) α e₀ he
  let D := zeroModeDomain L e₀
  let S := halfHarmonicLower (L:=L) α e₀
  let μ := originalMaxwellMeasure (L:=L) e₀ ξ
  let h := harmonicAngleShift (L:=L) α e₀ Real.pi
  let P := MeasurableEquiv.addRight h
  let w (A : NoncompactGaugeConfig L) := ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)
  have hS : MeasurableSet S := halfHarmonicLower_measurable α e₀
  have hD : MeasurableSet D := zeroModeDomain_measurable e₀
  have hpre : P ⁻¹' (Sᶜ∩D) = S∩D := by
    ext A
    change (A+h∉S ∧ A+h∈D) ↔ (A∈S ∧ A∈D)
    exact (and_comm.trans ((halfHarmonic_add_upper_iff α e₀ he A).trans and_comm))
  have hw : w∘P=w := by
    funext A
    exact congrArg ENNReal.ofReal (freeMaxwellWeight_add_angle α e₀ ξ Real.pi A)
  have hP : MeasurePreserving P volume volume := measurePreserving_add_right volume h
  have hplus : Measure.map P (μ.restrict S)=μ.restrict Sᶜ := by
    change Measure.map P (((volume.restrict D).withDensity w).restrict S)=
      ((volume.restrict D).withDensity w).restrict Sᶜ
    rw [restrict_withDensity hS,restrict_withDensity hS.compl,Measure.restrict_restrict hS,
      Measure.restrict_restrict hS.compl]
    calc
      _ = Measure.map P ((volume.restrict (P ⁻¹' (Sᶜ∩D))).withDensity (w∘P)) := by rw [hpre,hw]
      _ = _ := by rw [map_restrict_withDensity_equiv P volume _ (hS.compl.inter hD) w,hP.map_eq]
  have hminus : Measure.map P.symm (μ.restrict Sᶜ)=μ.restrict S := by
    rw [← hplus,Measure.map_map P.symm.measurable P.measurable]
    rw [show (P.symm : _ → _) ∘ P=id from funext (fun A ↦ P.symm_apply_apply A),Measure.map_id]
  have hDa : ∀ᵐ A ∂μ,A∈D := originalMaxwell_ae_domain e₀ ξ
  have ha : (T : _ → _) =ᵐ[μ.restrict S] P := by
    filter_upwards [ae_restrict_of_ae hDa,ae_restrict_mem hS] with A hAD hAS
    change fundamentalHarmonicHalfShift α e₀ A=A+h
    change A∈zeroModeDomain L e₀ at hAD
    change A∈halfHarmonicLower α e₀ at hAS
    simp only [fundamentalHarmonicHalfShift,ite_eq_left hAD,ite_eq_left hAS,h]
  have hb : (T : _ → _) =ᵐ[μ.restrict Sᶜ] P.symm := by
    filter_upwards [ae_restrict_of_ae hDa,ae_restrict_mem hS.compl] with A hAD hAS
    change fundamentalHarmonicHalfShift α e₀ A=A+(-h)
    rw [← sub_eq_add_neg]
    change A∈zeroModeDomain L e₀ at hAD
    change A∉halfHarmonicLower α e₀ at hAS
    simp only [fundamentalHarmonicHalfShift,ite_eq_left hAD,ite_eq_right hAS,h]
  refine ⟨T.measurable,?_⟩
  change Measure.map T μ=μ
  calc
    _ = Measure.map T (μ.restrict S+μ.restrict Sᶜ) := by rw [Measure.restrict_add_restrict_compl hS]
    _ = Measure.map T (μ.restrict S)+Measure.map T (μ.restrict Sᶜ) :=
      Measure.map_add _ _ T.measurable
    _ = μ.restrict Sᶜ+μ.restrict S := by rw [Measure.map_congr ha,Measure.map_congr hb,hplus,hminus]
    _ = _ := Measure.restrict_compl_add_restrict hS

/-- The bare half-period shift can be used in an integral only after
the test has been identified under its full harmonic period. -/
theorem originalMaxwell_integral_harmonicHalfShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin 4) (e₀ ξ : ℝ) (he : 0<e₀) (F : NoncompactGaugeConfig L → E)
    (hF : ∀ A,F (A+harmonicAngleShift α e₀ (2*Real.pi))=F A) :
    (∫ A, F (A+harmonicAngleShift α e₀ Real.pi) ∂originalMaxwellMeasure e₀ ξ)=
      ∫ A,F A ∂originalMaxwellMeasure e₀ ξ := by
  let h := harmonicAngleShift (L:=L) α e₀ Real.pi
  have htwice : harmonicAngleShift α e₀ (2*Real.pi)=h+h := by
    funext p
    by_cases hp : p.2=α
    · simp [h,harmonicAngleShift,hp,Pi.add_apply]
      ring
    · simp [h,harmonicAngleShift,hp,Pi.add_apply]
  calc
    _ = ∫ A,F (fundamentalHarmonicHalfShift α e₀ A) ∂originalMaxwellMeasure e₀ ξ := by
      apply integral_congr_ae
      filter_upwards [originalMaxwell_ae_domain (L:=L) e₀ ξ] with A hAD
      change F (A+h)=F (fundamentalHarmonicHalfShift α e₀ A)
      by_cases hAS : A∈halfHarmonicLower α e₀
      · simp [fundamentalHarmonicHalfShift,hAD,hAS,h]
      · have hh := hF (A-h)
        rw [htwice,show A-h+(h+h)=A+h by abel] at hh
        simpa [fundamentalHarmonicHalfShift,hAD,hAS,h] using hh
    _ = _ := (originalMaxwellMeasure_harmonicHalfShift α e₀ ξ he).integral_comp' F

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
