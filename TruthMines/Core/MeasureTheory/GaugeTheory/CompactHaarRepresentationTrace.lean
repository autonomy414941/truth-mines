module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Haar projection and the trace of an averaged character

The inverse Haar average of a finite-dimensional continuous representation
projects onto its invariant subspace. Its trace is the dimension of that
subspace. For the Hom representation, the trace gives the dimension of the
actual space of intertwining maps.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.HaarRepresentation

variable {G V : Type*} [Group G] [TopologicalSpace G]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (R : Representation ℂ G V)

theorem continuous_clm_of_continuous_apply (h : ∀ x : V, Continuous (fun g => R g x)) :
    Continuous (fun g => (R g).toContinuousLinearMap) := by
  let b := Module.finBasis ℂ V
  let M (g : G) := LinearMap.toMatrix b b (R g)
  have hM : Continuous M := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have he (g : G) : M g i j = (b.coord i).toContinuousLinearMap (R g (b j)) := by
      rw [show M g = LinearMap.toMatrix b b (R g) from rfl, LinearMap.toMatrix_apply]
      rfl
    simp_rw [he]
    exact (b.coord i).toContinuousLinearMap.continuous.comp (h (b j))
  let C := (Matrix.toLin b b).trans LinearMap.toContinuousLinearMap
  have hh := C.toLinearMap.continuous_of_finiteDimensional.comp hM
  have he (g : G) : C (M g) = (R g).toContinuousLinearMap := by
    change LinearMap.toContinuousLinearMap (Matrix.toLin b b (LinearMap.toMatrix b b (R g))) = _
    rw [Matrix.toLin_toMatrix]
  change Continuous (fun g => C (M g)) at hh
  simpa only [he] using hh

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace V]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
variable (hR : ∀ x : V, Continuous (fun g => R g x))

def haarRepAverage : V →L[ℂ] V := ∫ g, (R (g⁻¹)).toContinuousLinearMap ∂μ

omit [Measure.IsMulRightInvariant μ] in
include hR in
theorem haarRepAverage_apply (x : V) :
    haarRepAverage R μ x = ∫ g, R (g⁻¹) x ∂μ := by
  let L := ContinuousLinearMap.apply ℂ V x
  have hi : Integrable (fun g => (R (g⁻¹)).toContinuousLinearMap) μ :=
    ((continuous_clm_of_continuous_apply R hR).comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change L (∫ g, (R (g⁻¹)).toContinuousLinearMap ∂μ) = _
  rw [← L.integral_comp_comm hi]
  rfl

include hR in
theorem haarRepAverage_mem (x : V) :
    haarRepAverage R μ x ∈ R.invariants := by
  rw [Representation.mem_invariants]
  intro s
  let L := (R s).toContinuousLinearMap
  rw [haarRepAverage_apply R μ hR]
  have hi : Integrable (fun g => R (g⁻¹) x) μ := ((hR x).comp continuous_inv).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change L (∫ g, R (g⁻¹) x ∂μ) = _
  rw [← L.integral_comp_comm hi]
  calc
    _ = ∫ g : G, R ((g*s⁻¹)⁻¹) x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun g => by
        change R s (R g⁻¹ x) = _
        simp only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply])
    _ = _ := by
      let e := MeasurableEquiv.mulRight s⁻¹
      have he : MeasurePreserving e μ μ := measurePreserving_mul_right μ s⁻¹
      exact he.integral_comp' (fun g : G => R g⁻¹ x)

include hR in
theorem haarRepAverage_isProj : LinearMap.IsProj R.invariants (haarRepAverage R μ).toLinearMap := by
  refine ⟨haarRepAverage_mem R μ hR, fun x hx => ?_⟩
  change haarRepAverage R μ x = x
  rw [haarRepAverage_apply R μ hR]
  have h := (Representation.mem_invariants R x).mp hx
  simp [h]

include hR in
theorem integral_invCharacter_eq_finrank :
    (∫ g, R.character (g⁻¹) ∂μ) = (finrank ℂ R.invariants : ℂ) := by
  let L₀ := (LinearMap.trace ℂ V) ∘ₗ
    (LinearMap.toContinuousLinearMap : (V →ₗ[ℂ] V) ≃ₗ[ℂ] (V →L[ℂ] V)).symm.toLinearMap
  let L := L₀.toContinuousLinearMap
  have hi : Integrable (fun g => (R (g⁻¹)).toContinuousLinearMap) μ :=
    ((continuous_clm_of_continuous_apply R hR).comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ g, L ((R (g⁻¹)).toContinuousLinearMap) ∂μ := rfl
    _ = L (haarRepAverage R μ) := L.integral_comp_comm hi
    _ = _ := (haarRepAverage_isProj R μ hR).trace


section Hom

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable (ρ : Representation ℂ G E) (σ : Representation ℂ G F)

private abbrev mapEquiv : (E →ₗ[ℂ] F) ≃ₗ[ℂ] (E →L[ℂ] F) :=
  LinearMap.toContinuousLinearMap

omit [TopologicalSpace G] in
def continuousLinHom : Representation ℂ G (E →L[ℂ] F) :=
  ((LinearMap.toContinuousLinearMap : (E →ₗ[ℂ] F) ≃ₗ[ℂ] (E →L[ℂ] F)).conjAlgEquiv ℂ).toMonoidHom.comp
    (ρ.linHom σ)

omit [TopologicalSpace G] [MeasurableSpace G] in
private theorem continuousLinHom_apply (g : G) (T : E →L[ℂ] F) :
    continuousLinHom ρ σ g T =
      (σ g).toContinuousLinearMap.comp (T.comp ((ρ g⁻¹).toContinuousLinearMap)) := by
  ext x
  rfl

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuousLinHom_continuousOrbits (hρ : ∀ x : E, Continuous (fun g => ρ g x))
    (hσ : ∀ y : F, Continuous (fun g => σ g y))
    (T : E →L[ℂ] F) : Continuous (fun g => continuousLinHom ρ σ g T) := by
  have h1 : Continuous (fun g => (ρ g⁻¹).toContinuousLinearMap) :=
    (continuous_clm_of_continuous_apply ρ hρ).comp continuous_inv
  have h2 : Continuous (fun g => (σ g).toContinuousLinearMap) :=
    continuous_clm_of_continuous_apply σ hσ
  have h3 : Continuous (fun g => T.comp (ρ g⁻¹).toContinuousLinearMap) :=
    ((ContinuousLinearMap.compL ℂ E E F) T).continuous.comp h1
  have h4 : Continuous (fun g => (ContinuousLinearMap.compL ℂ E F F) (σ g).toContinuousLinearMap) :=
    (ContinuousLinearMap.compL ℂ E F F).continuous.comp h2
  simpa only [continuousLinHom_apply, ContinuousLinearMap.compL_apply] using h4.clm_apply h3

omit [TopologicalSpace G] in
private def continuousLinHom_equiv : (ρ.linHom σ).Equiv (continuousLinHom ρ σ) :=
  Representation.Equiv.mk mapEquiv (fun g => by
    ext T x
    rfl)

omit [TopologicalSpace G] in
private def continuousLinHom_invariantsEquiv :
    (ρ.linHom σ).invariants ≃ₗ[ℂ] (continuousLinHom ρ σ).invariants := by
  let e : (E →ₗ[ℂ] F) ≃ₗ[ℂ] (E →L[ℂ] F) := mapEquiv
  have h (T : E →ₗ[ℂ] F) : e T ∈ (continuousLinHom ρ σ).invariants ↔
      T ∈ (ρ.linHom σ).invariants := by
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      apply e.injective
      exact h g
    · intro h g
      exact congrArg e (h g)
  exact e.ofSubmodules _ _ (by
    ext T
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h x).mpr hx
    · intro hx
      exact ⟨e.symm T, (h (e.symm T)).mp (by simpa only [e.apply_symm_apply] using hx), e.apply_symm_apply T⟩)

theorem integral_invLinHomCharacter_eq_finrank [CompleteSpace F]
    (hρ : ∀ x : E, Continuous (fun g => ρ g x))
    (hσ : ∀ y : F, Continuous (fun g => σ g y)) :
    (∫ g, (ρ.linHom σ).character (g⁻¹) ∂μ) = (finrank ℂ (ρ.IntertwiningMap σ) : ℂ) := by
  have hh := integral_invCharacter_eq_finrank (continuousLinHom ρ σ) μ
    (continuousLinHom_continuousOrbits ρ σ hρ hσ)
  rw [← Representation.char_iso (continuousLinHom_equiv ρ σ)] at hh
  have he := ((Representation.invariantsEquivIntertwiningMap ρ σ).symm.trans
    (continuousLinHom_invariantsEquiv ρ σ)).finrank_eq
  simpa only [he] using hh

end Hom

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.HaarRepresentation
