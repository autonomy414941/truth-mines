/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedCuspidalSmoothing
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.WhittakerGenericity

/-! # Genuine nonzero vectors for the bounded cuspidal representation

Construct a cofinite fixed nonzero genuine cusp seed by compact convolution.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.RepresentationTheory
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
local notation "H" => normOneGL n K
local notation "Q" => normOneAutomorphicQuotient n K
local notation "Γ" => MonoidHom.range (rationalNormOneGL n K)
local notation "π" => inverseCoset Γ
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
variable (hn : 0<n) (χ : Multiplicative ℝ→*Circle)

set_option maxHeartbeats 900000 in
/-- Bounded convolution realizes the same integrated Petersson action. -/
theorem boundedCuspConvolution_toPetersson (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) :
    boundedCuspToPetersson μ (boundedCuspConvolution μ T φ) =
      compactCuspTest μ hn T (boundedCuspToPetersson μ φ) := by
  apply Subtype.ext
  rw [compactCuspTest_val]
  change cuspToL2 μ (boundedCuspToSquareCusp μ (boundedCuspConvolution μ T φ)) =
    integratedCuspTest μ T (cuspToL2 μ (boundedCuspToSquareCusp μ φ))
  apply Lp.ext
  filter_upwards [cuspToL2_ae μ (boundedCuspToSquareCusp μ (boundedCuspConvolution μ T φ)),
    integratedCuspTest_ae μ T (cuspToL2 μ (boundedCuspToSquareCusp μ φ))] with q hq hq'
  have he : π q.out⁻¹=q := inverseCoset_out_inv Γ q
  have hc : cuspConvolution μ T φ.val q.out⁻¹.val =
      quotientConvolution μ T (cuspToL2 μ (boundedCuspToSquareCusp μ φ)) q := by
    conv_rhs => rw [←he]
    exact (quotientConvolution_cuspToL2 μ T (boundedCuspToSquareCusp μ φ) q.out⁻¹).symm
  exact hq.trans (hc.trans hq'.symm)

set_option maxHeartbeats 900000 in
private theorem compactCuspTest_mem_constituent (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S)
    (T : RestrictedGLTest n K) (x : cuspHilbert μ) (hx : x∈S) :
    compactCuspTest μ hn T x∈S := by
  let P := S.toSubmodule.starProjection
  apply (S.toSubmodule.starProjection_eq_self_iff).mp
  rw [compactCuspTest_apply μ hn T x,←P.integral_comp_comm (integrable_closedCuspTest μ T x)]
  apply integral_congr_ae
  filter_upwards [] with g
  apply (S.toSubmodule.starProjection_eq_self_iff).mpr
  apply S.toSubmodule.smul_mem
  rw [←cuspHilbertAction_normOne μ hn χ]
  exact hS g.val x hx

set_option maxHeartbeats 1000000 in
/-- Every nonzero invariant cuspidal summand has a nonzero bounded fixed-character representative. -/
theorem exists_boundedCusp_seed
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ φ : boundedCusp n K,φ∈boundedFixed χ ∧
      boundedCuspToPetersson μ φ∈S ∧ boundedCuspToPetersson μ φ≠0 := by
  obtain ⟨T,x,f,_,hmem,hne,hvector,hrest,_⟩ :=
    cuspConstituent_exists_rapidVector μ hn χ hχ S hS hS₀
  let b := cuspConvolutionBCF μ hn T x
  have hb (g : G) : ‖f.val.val.val g‖≤‖b‖ := by
    let p := normOneCenterHomeomorph (K:=K) hn g
    have hp : p.1.val*splitCenter n p.2=g :=
      (normOneCenterHomeomorph (K:=K) hn).symm_apply_apply g
    rw [←hp,f.property,norm_mul,Circle.norm_coe,one_mul,hrest]
    exact b.norm_coe_le_norm (π p.1)
  let φ : boundedCusp n K := ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    f.val.val.val f.val.val.property.continuous ‖b‖ hb,f.val.val.property⟩
  have he : boundedCuspToPetersson μ φ = cuspidalPeterssonVector χ μ f := by
    apply Subtype.ext
    apply congrArg (cuspToL2 μ)
    apply Subtype.ext
    apply Subtype.ext
    rfl
  exact ⟨φ,f.property,he.symm ▸ (hvector ▸ hmem),he.symm ▸ (hvector ▸ hne)⟩

/-- Nonzero strongly continuous bounded vectors in every nonzero actual constituent. -/
theorem exists_boundedConstituent_seed
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : boundedConstituent χ μ S,∃ T : RestrictedGLTest n K,
      ∃ φ : boundedCusp n K,
      f.val=boundedCuspConvolution μ T φ ∧ boundedCuspToPetersson μ f.val≠0 := by
  obtain ⟨φ,hfix,hmem,hne⟩ := exists_boundedCusp_seed μ hn χ hχ S hS hS₀
  obtain ⟨T,hT⟩ := compactCuspTest_separates μ hn (boundedCuspToPetersson μ φ) hne
  let F := boundedCuspConvolution μ T φ
  have hP := boundedCuspConvolution_toPetersson μ hn T φ
  have hF : F∈boundedConstituent χ μ S := by
    refine ⟨⟨boundedCuspConvolution_fixed μ χ T φ hfix,?_⟩,
      continuous_orbit_boundedCuspConvolution μ χ hn hχ T φ hfix⟩
    change boundedCuspToPetersson μ F∈S
    rw [show F=boundedCuspConvolution μ T φ from rfl,hP]
    exact compactCuspTest_mem_constituent μ hn χ S hS T _ hmem
  exact ⟨⟨F,hF⟩,T,φ,rfl,hP.symm ▸ hT⟩

/-- The Banach realization is genuinely generic and hyperspecial fixed
at almost every finite place. -/
theorem exists_boundedConstituent_cofiniteFixed_seed_with_convolution
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : boundedConstituent χ μ S,∃ T : RestrictedGLTest n K,∃ φ : boundedCusp n K,
      f.val=boundedCuspConvolution μ T φ ∧
      (∀ᶠ v : FinPlace K in cofinite,∀ k : finitePlaceIntegralSubgroup n v,
        boundedConstituentAction χ μ hn S hS (placeGLEmbed n (.fin v) k.val) f=f) ∧
      ∃ g,globalWhittakerCoeff f.val.val g≠0 := by
  obtain ⟨f,T,φ,he,hne⟩ := exists_boundedConstituent_seed μ hn χ hχ S hS hS₀
  have hF : (f.val.val : G→ℂ)≠0 := by
    intro hzero
    have h₀ : f.val=0 := by
      apply Subtype.ext
      ext x
      exact congrFun hzero x
    exact hne (by rw [h₀,map_zero])
  refine ⟨f,T,φ,he,?_,exists_globalWhittakerCoeff_ne_zero hn f.val.property hF⟩
  filter_upwards [boundedCuspConvolution_cofinite_fixed μ T φ] with v hv k
  apply Subtype.ext
  change boundedCuspRightAction n K (placeGLEmbed n (.fin v) k.val) f.val=f.val
  rw [he]
  exact hv k

/-- The same genuine generic seed, without the explicit smoothing witness. -/
theorem exists_boundedConstituent_cofiniteFixed_seed
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : boundedConstituent χ μ S,
      (∀ᶠ v : FinPlace K in cofinite,∀ k : finitePlaceIntegralSubgroup n v,
        boundedConstituentAction χ μ hn S hS (placeGLEmbed n (.fin v) k.val) f=f) ∧
      ∃ g,globalWhittakerCoeff f.val.val g≠0 := by
  obtain ⟨f,T,φ,he,hf,hnon⟩ :=
    exists_boundedConstituent_cofiniteFixed_seed_with_convolution μ hn χ hχ S hS hS₀
  exact ⟨f,hf,hnon⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
