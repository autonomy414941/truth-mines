/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Exact rational fundamental domains and normalized semidirect Fubini

Part of the all-rank adelic cuspidal Whittaker reconstruction.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

section SemidirectRightIntegration

variable {A B G : Type*} [Group A] [Group B] [Group G]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G]
  [MeasurableMul A] [MeasurableMul B] [MeasurableMul G]
variable (e : (A × B) ≃ᵐ G) (twist : B → A → A)
variable (hMul : ∀ (a : A) (b : B) (a₀ : A) (b₀ : B),
  e (a,b) * e (a₀,b₀) = e (a*twist b a₀,b*b₀))
variable (μA : Measure A) (μB : Measure B) [SFinite μA] [SFinite μB]
  [IsMulRightInvariant μA] [IsMulRightInvariant μB]

include twist hMul

/-- Right translation of the product measure in genuine semidirect-product
coordinates. No invariance of the first Haar measure under the twisting
automorphisms is assumed or needed. -/
theorem lintegral_right_translate_semidirect_product
    (f : G → ℝ≥0∞) (hf : Measurable f) (y : G) :
    (∫⁻ x, f (x*y) ∂((μA.prod μB).map e)) = ∫⁻ x, f x ∂((μA.prod μB).map e) := by
  let a₀ := (e.symm y).1
  let b₀ := (e.symm y).2
  have hy : e (a₀,b₀) = y := by simpa only [a₀,b₀,Prod.eta] using e.apply_symm_apply y
  have hm : Measurable (fun g : G => f (g*y)) := hf.comp (measurable_mul_const y)
  rw [lintegral_map hm e.measurable,lintegral_map hf e.measurable]
  have h1 : AEMeasurable (fun z : A × B => f (e z*y)) (μA.prod μB) :=
    (hm.comp e.measurable).aemeasurable
  have h2 : AEMeasurable (fun z : A × B => f (e z)) (μA.prod μB) :=
    (hf.comp e.measurable).aemeasurable
  rw [lintegral_prod_symm _ h1,lintegral_prod_symm _ h2]
  change (∫⁻ b, ∫⁻ a, f (e (a,b)*y) ∂μA ∂μB) = ∫⁻ b, ∫⁻ a, f (e (a,b)) ∂μA ∂μB
  have he (a : A) (b : B) : e (a,b)*y = e (a*twist b a₀,b*b₀) :=
    (congrArg (fun z : G => e (a,b)*z) hy.symm).trans (hMul a b a₀ b₀)
  simp_rw [he]
  calc
    (∫⁻ b, ∫⁻ a, f (e (a*twist b a₀,b*b₀)) ∂μA ∂μB) =
        ∫⁻ b, ∫⁻ a, f (e (a,b*b₀)) ∂μA ∂μB := by
      apply lintegral_congr
      intro b
      exact lintegral_mul_right_eq_self (μ := μA) (fun a => f (e (a,b*b₀))) (twist b a₀)
    _ = _ := lintegral_mul_right_eq_self (μ := μB) (fun b => ∫⁻ a, f (e (a,b)) ∂μA) b₀

/-- The image of the two right Haar measures is right invariant. -/
theorem isMulRightInvariant_semidirect_product :
    ((μA.prod μB).map e).IsMulRightInvariant := by
  constructor
  intro y
  apply Measure.ext
  intro s hs
  let f := s.indicator (fun _ : G => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have h := lintegral_right_translate_semidirect_product e twist hMul μA μB f hf y
  rw [← lintegral_map hf (measurable_mul_const y)] at h
  simpa only [f,lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ,one_mul] using h


end SemidirectRightIntegration
section SemidirectFundamentalDomain

variable {A B G : Type*} [Group A] [Group B] [Group G]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G]
  [MeasurableMul A] [MeasurableMul B] [MeasurableMul G]
variable (e : (A × B) ≃ᵐ G) (twist : B → A → A)
variable (hMul : ∀ (a : A) (b : B) (a₀ : A) (b₀ : B),
  e (a,b) * e (a₀,b₀) = e (a*twist b a₀,b*b₀))
variable (HA : Subgroup A) (HB : Subgroup B) (H : Subgroup G)
  (hRational : ∀ a b, e (a,b) ∈ H ↔ a ∈ HA ∧ b ∈ HB)

omit [Group A] [Group B] [Group G] [MeasurableMul A] [MeasurableMul B] [MeasurableMul G] in
private theorem mem_image_semidirect_product (D : Set A) (E : Set B) (a : A) (b : B) :
    e (a,b) ∈ e '' (D ×ˢ E) ↔ a ∈ D ∧ b ∈ E := by
  constructor
  · rintro ⟨z,hz,he⟩
    rw [e.injective he] at hz
    exact hz
  · intro h
    exact ⟨(a,b),h,rfl⟩

include hMul hRational

omit [MeasurableMul A] [MeasurableMul B] [MeasurableMul G] in
/-- The product of two exact left fundamental domains is an exact domain
in genuine semidirect coordinates. This is an exact, not almost-everywhere,
statement about the rational subgroup. -/
theorem exactFundamentalDomain_semidirect_product
    (D : Set A) (E : Set B)
    (hD : ∀ x : A, ∃! a : HA, a.val*x ∈ D)
    (hE : ∀ x : B, ∃! b : HB, b.val*x ∈ E) :
    ∀ x : G, ∃! z : H, z.val*x ∈ e '' (D ×ˢ E) := by
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
  obtain ⟨b₀,hb,hbu⟩ := hE b
  obtain ⟨a₀,ha,hau⟩ := hD (twist b₀.val a)
  let z₀ : H := ⟨e (a₀.val,b₀.val), (hRational _ _).mpr ⟨a₀.property,b₀.property⟩⟩
  refine ⟨z₀,?_,?_⟩
  · change e (a₀.val,b₀.val)*e (a,b) ∈ _
    rw [hMul,mem_image_semidirect_product e D E]
    exact ⟨ha,hb⟩
  · intro z hz
    obtain ⟨⟨c,d⟩,hz₀⟩ := e.surjective z.val
    have hcd : c ∈ HA ∧ d ∈ HB := (hRational c d).mp (hz₀.symm ▸ z.property)
    change z.val*e (a,b) ∈ _ at hz
    rw [← hz₀,hMul,mem_image_semidirect_product e D E] at hz
    have hd : (⟨d,hcd.2⟩ : HB) = b₀ := hbu _ hz.2
    have hd' : d = b₀.val := congrArg Subtype.val hd
    rw [hd'] at hz
    have hc : (⟨c,hcd.1⟩ : HA) = a₀ := hau _ hz.1
    have hc' : c = a₀.val := congrArg Subtype.val hc
    apply Subtype.ext
    change z.val = e (a₀.val,b₀.val)
    rw [← hz₀,hc',hd']

end SemidirectFundamentalDomain

section SemidirectNormalization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Two right invariant measures finite on compact sets are identified by
the volume of a common unit-volume set, provided the reference is Haar.
Inversion turns the question into the standard left Haar uniqueness. -/
theorem rightHaar_eq_of_unitVolume (μ ν : Measure G)
    [IsFiniteMeasureOnCompacts μ] [IsMulRightInvariant μ]
    [IsHaarMeasure ν] [IsMulRightInvariant ν]
    {S : Set G} (hμ : μ S = 1) (hν : ν S = 1) :
    μ = ν := by
  let : IsHaarMeasure ν.inv := ⟨⟩
  let c := haarScalarFactor μ.inv ν.inv
  have hc : μ.inv = c • ν.inv := isMulLeftInvariant_eq_smul μ.inv ν.inv
  have h : μ = c • ν := by
    calc
      μ = μ.inv.inv := (Measure.inv_inv μ).symm
      _ = (c • ν.inv).inv := congrArg Measure.inv hc
      _ = c • ν := by
        change ((c • ν.inv).map Inv.inv) = c • ν
        rw [Measure.map_smul c measurable_inv.aemeasurable]
        change c • ν.inv.inv = c • ν
        rw [Measure.inv_inv]
  have hc1 : (c : ℝ≥0∞) = 1 := by
    have he := congrArg (fun m : Measure G => m S) h
    simpa [Measure.smul_apply,hμ,hν] using he.symm
  have hc' : c = 1 := by exact_mod_cast hc1
  rw [h,hc',one_smul]

variable {A B : Type*}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopologyEither A B]

/-- In genuine topological semidirect coordinates, unit normalization on
a measurable product domain recovers the canonical right Haar measure. -/
theorem map_prod_semidirect_eq_normalizedHaar
    (e : (A × B) ≃ₜ G) (twist : B → A → A)
    (hMul : ∀ (a : A) (b : B) (a₀ : A) (b₀ : B),
      e (a,b) * e (a₀,b₀) = e (a*twist b a₀,b*b₀))
    (μA : Measure A) (μB : Measure B) (ν : Measure G)
    [SFinite μA] [SFinite μB] [IsFiniteMeasureOnCompacts μA] [IsFiniteMeasureOnCompacts μB]
    [IsMulRightInvariant μA] [IsMulRightInvariant μB]
    [IsHaarMeasure ν] [IsMulRightInvariant ν]
    {D : Set A} {E : Set B}
    (hD : μA D = 1) (hE : μB E = 1) (hν : ν (e '' (D ×ˢ E)) = 1) :
    Measure.map e (μA.prod μB) = ν := by
  let : IsFiniteMeasureOnCompacts (Measure.map e (μA.prod μB)) :=
    IsFiniteMeasureOnCompacts.map (μA.prod μB) e
  let : IsMulRightInvariant (Measure.map e (μA.prod μB)) :=
    isMulRightInvariant_semidirect_product e.toMeasurableEquiv twist hMul μA μB
  apply rightHaar_eq_of_unitVolume _ _ (S := e '' (D ×ˢ E)) _ hν
  rw [← e.toMeasurableEquiv_coe,MeasurableEquiv.map_apply]
  have he : e.toMeasurableEquiv ⁻¹' (e.toMeasurableEquiv '' (D ×ˢ E)) = D ×ˢ E :=
    e.toMeasurableEquiv.injective.preimage_image _
  rw [he,Measure.prod_prod,hD,hE,mul_one]


omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group A] [IsTopologicalGroup A] [Group B] [IsTopologicalGroup B] in
/-- Actual ordered Fubini for periods over the product of rational domains.
Integrating in the first coordinate while fixing the second does not
identify two quotients by an adelic conjugation. -/
theorem setIntegral_semidirect_fubini
    (e : (A × B) ≃ₜ G) (μA : Measure A) (μB : Measure B) (ν : Measure G)
    [SFinite μA] [SFinite μB]
    (hν : Measure.map e (μA.prod μB) = ν)
    (D : Set A) (E : Set B) (f : G → ℂ)
    (hf : IntegrableOn (fun z : A × B => f (e z)) (D ×ˢ E) (μA.prod μB)) :
    (∫ g in e '' (D ×ˢ E), f g ∂ν) = ∫ b in E, ∫ a in D, f (e (a,b)) ∂μA ∂μB := by
  let em := e.toMeasurableEquiv
  have he : em ⁻¹' (e '' (D ×ˢ E)) = D ×ˢ E := e.injective.preimage_image _
  rw [← hν]
  change (∫ g, f g ∂((Measure.map em (μA.prod μB)).restrict (e '' (D ×ˢ E)))) = _
  rw [em.restrict_map,he,integral_map_equiv]
  change ∫ z, f (e z) ∂((μA.prod μB).restrict (D ×ˢ E)) = _
  rw [← Measure.prod_restrict D E]
  exact integral_prod_symm _ (by rwa [Measure.prod_restrict])


end SemidirectNormalization

/-- Continuity of an actual normalized period over the fixed measurable
rational domain. Compactness is used for a containing set, and the
measure restriction retains exactly the domain of integration. -/
theorem continuous_setIntegral_of_contained_compact
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} {D C : Set Y} (hDC : D ⊆ C) (hC : IsCompact C) (hD : μ D = 1)
    {f : X → Y → ℂ} (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y in D, f x y ∂μ) := by
  let : IsFiniteMeasure (μ.restrict D) := ⟨by rw [Measure.restrict_apply_univ,hD]; simp⟩
  have he : (μ.restrict D).restrict C = μ.restrict D := by
    rw [Measure.restrict_restrict hC.measurableSet, inter_eq_right.mpr hDC]
  have hc := continuous_parametric_integral_of_continuous (μ := μ.restrict D) hf hC
  change Continuous (fun x => ∫ y, f x y ∂((μ.restrict D).restrict C)) at hc
  rwa [he] at hc


end TruthMines.Core.NumberTheory.Automorphic.Global
