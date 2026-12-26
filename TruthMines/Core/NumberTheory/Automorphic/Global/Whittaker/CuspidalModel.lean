/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.Injectivity
import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockQuotient

/-! # Global genericity of genuine cuspidal automorphic functions

The global Whittaker transform is the actual injective, right-equivariant
linear map on the existing cuspidal function space. This is the basic
global genericity theorem of Piatetski-Shapiro and Shalika, in all
positive ranks and over every number field.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix _root_.MeasureTheory Set NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem integrableOn_globalWhittaker_integrand
    {φ : AdelicGL n K→ℂ} (hφ : Continuous φ) (g : AdelicGL n K) :
    IntegrableOn (fun u : Gn.N n (Adele K)=>φ (u.val*g)*((globalGenericChar n K u)⁻¹ : ℂˣ).val)
      (PatternUnipotent.fundamentalDomain (Pattern.full n) K)
      (PatternUnipotent.adelicHaar (Pattern.full n) K) := by
  obtain ⟨C,hC,hDC⟩ := PatternUnipotent.fundamentalDomain_subset_compact
    (K:=K) (Pattern.full n)
  have hc : Continuous (fun u : Gn.N n (Adele K)=>
      φ (u.val*g)*((globalGenericChar n K u)⁻¹ : ℂˣ).val) :=
    (hφ.comp (continuous_subtype_val.mul continuous_const)).mul
      (Units.continuous_val.comp (continuous_globalGenericChar n K).inv)
  exact (hc.continuousOn.integrableOn_compact hC).mono_set hDC

theorem continuous_globalWhittakerCoeff {φ : AdelicGL n K→ℂ} (hφ : Continuous φ) :
    Continuous (globalWhittakerCoeff φ) := by
  let p := Pattern.full n
  obtain ⟨C,hC,hDC⟩ := PatternUnipotent.fundamentalDomain_subset_compact (K:=K) p
  have hD := PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hr : (PatternUnipotent.adelicHaar p K).real (PatternUnipotent.fundamentalDomain p K)=1 := by
    rw [measureReal_def,hD,ENNReal.toReal_one]
  exact continuous_setIntegral_of_compact_superset
    (PatternUnipotent.measurableSet_fundamentalDomain p K) (hD.trans_lt ENNReal.one_lt_top) hr hC hDC
    ((hφ.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).mul
      ((Units.continuous_val.comp (continuous_globalGenericChar n K).inv).comp continuous_fst))

/-- Continuous genuine Whittaker functions on the full adelic group,
transforming by the native specified generic character. No assumption
of factorization or Fourier-series summability is built into this space. -/
def globalWhittakerFunctionSubmodule (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Submodule ℂ (AdelicGL n K→ℂ) where
  carrier := {W | Continuous W ∧ ∀ (u : Gn.N n (Adele K)) (g : AdelicGL n K),
    W (u.val*g)=(globalGenericChar n K u : ℂ)*W g}
  zero_mem' := ⟨continuous_const,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨hf.add hg,fun u x=>?_⟩
    change f (u.val*x)+g (u.val*x)=_
    rw [hf',hg']
    simp only [Pi.add_apply,mul_add]
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    refine ⟨continuous_const.mul hf,fun u x=>?_⟩
    change c*f (u.val*x)= (globalGenericChar n K u : ℂ)*(c*f x)
    rw [hf']
    ring

/-- Right translation is a genuine representation on continuous
Whittaker functions, preserving their actual left generic covariance. -/
def globalWhittakerRightAction (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Representation ℂ (AdelicGL n K) (globalWhittakerFunctionSubmodule n K) where
  toFun h :=
    { toFun := fun W => ⟨fun g=>W.val (g*h),W.property.1.comp (continuous_id.mul continuous_const),
          fun u g=>by
            change W.val ((u.val*g)*h)= (globalGenericChar n K u : ℂ)*W.val (g*h)
            rw [mul_assoc]
            exact W.property.2 u (g*h)⟩
      map_add' := fun _ _=>Subtype.ext rfl
      map_smul' := fun _ _=>Subtype.ext rfl }
  map_one' := by
    apply LinearMap.ext
    intro W
    apply Subtype.ext
    funext g
    change W.val (g*1)=W.val g
    rw [mul_one]
  map_mul' h₁ h₂ := by
    apply LinearMap.ext
    intro W
    apply Subtype.ext
    funext g
    change W.val (g*(h₁*h₂))=W.val ((g*h₁)*h₂)
    rw [mul_assoc]

/-- The genuine global Whittaker transform, not an abstract choice of
nonzero coefficients or a factorization assumption. -/
def cuspidalWhittakerTransform (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    cuspidalFunctionSubmodule n K →ₗ[ℂ] globalWhittakerFunctionSubmodule n K where
  toFun f := ⟨globalWhittakerCoeff f.val,continuous_globalWhittakerCoeff f.property.continuous,
    fun u g=>globalWhittakerCoeff_unipotent_mul (fun z g=>f.property.left_invariant z.val g) u g⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change globalWhittakerCoeff (f.val+g.val) x=globalWhittakerCoeff f.val x+globalWhittakerCoeff g.val x
    unfold globalWhittakerCoeff
    simp only [Pi.add_apply,add_mul]
    exact integral_add (integrableOn_globalWhittaker_integrand f.property.continuous x)
      (integrableOn_globalWhittaker_integrand g.property.continuous x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change globalWhittakerCoeff (c • f.val) x=c*globalWhittakerCoeff f.val x
    unfold globalWhittakerCoeff
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

/-- Global genericity on the existing continuous cusp space: the actual
Whittaker transform is injective over every number field in positive rank. -/
theorem cuspidalWhittakerTransform_injective (hn : 0<n) :
    Function.Injective (cuspidalWhittakerTransform n K) := by
  intro f g h
  let d := f-g
  have hd : cuspidalWhittakerTransform n K d=0 := by
    simp only [d,map_sub,h,sub_self]
  have hz : ∀ x,globalWhittakerCoeff d.val x=0 := by
    intro x
    exact congrFun (congrArg Subtype.val hd) x
  have hd0 : d.val=0 := d.property.eq_zero_of_globalWhittakerCoeff_zero hn hz
  exact sub_eq_zero.mp (Subtype.ext hd0 : d=0)

/-- Intertwining of the actual native right translation on cusp functions
with right translation of their genuine Whittaker functions. -/
theorem cuspidalWhittakerTransform_rightAction (f : cuspidalFunctionSubmodule n K)
    (h g : AdelicGL n K) :
    (cuspidalWhittakerTransform n K (cuspidalRightAction n K h f)).val g =
      (cuspidalWhittakerTransform n K f).val (g*h) :=
  globalWhittakerCoeff_mulRight f.val h g

/-- Intertwining of the two actual right-translation representations. -/
theorem cuspidalWhittakerTransform_intertwines (f : cuspidalFunctionSubmodule n K)
    (h : AdelicGL n K) :
    cuspidalWhittakerTransform n K (cuspidalRightAction n K h f) =
      globalWhittakerRightAction n K h (cuspidalWhittakerTransform n K f) := by
  apply Subtype.ext
  funext g
  change (cuspidalWhittakerTransform n K (cuspidalRightAction n K h f)).val g =
    (cuspidalWhittakerTransform n K f).val (g*h)
  exact cuspidalWhittakerTransform_rightAction f h g

/-- The true Whittaker image is stable under every adelic right translation. -/
theorem cuspidalWhittakerRange_stable (h : AdelicGL n K)
    (W : globalWhittakerFunctionSubmodule n K)
    (hW : W∈LinearMap.range (cuspidalWhittakerTransform n K)) :
    globalWhittakerRightAction n K h W ∈ LinearMap.range (cuspidalWhittakerTransform n K) := by
  obtain ⟨f,rfl⟩ := hW
  exact ⟨cuspidalRightAction n K h f,cuspidalWhittakerTransform_intertwines f h⟩

/-- Right translation on the actual cuspidal Whittaker model. -/
def cuspidalWhittakerModelRightAction (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Representation ℂ (AdelicGL n K) (LinearMap.range (cuspidalWhittakerTransform n K)) where
  toFun h :=
    LinearMap.codRestrict _ ((globalWhittakerRightAction n K h).comp
      (LinearMap.range (cuspidalWhittakerTransform n K)).subtype)
      (fun W=>cuspidalWhittakerRange_stable h W.val W.property)
  map_one' := by
    apply LinearMap.ext
    intro W
    apply Subtype.ext
    change globalWhittakerRightAction n K 1 W.val=W.val
    rw [map_one]; rfl
  map_mul' h₁ h₂ := by
    apply LinearMap.ext
    intro W
    apply Subtype.ext
    change globalWhittakerRightAction n K (h₁*h₂) W.val =
      globalWhittakerRightAction n K h₁ (globalWhittakerRightAction n K h₂ W.val)
    rw [map_mul]; rfl

/-- Every nonzero cusp function has a nonzero actual Whittaker
coefficient. No additional analyticity, growth or admissibility premise. -/
theorem exists_globalWhittakerCoeff_ne_zero (hn : 0<n)
    {φ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ) (hne : φ≠0) :
    ∃ g, globalWhittakerCoeff φ g≠0 := by
  by_contra! h
  exact hne (hφ.eq_zero_of_globalWhittakerCoeff_zero hn h)

/-- The actual cusp-space model is linearly equivalent to the image of
the genuine Whittaker transform. -/
def cuspidalWhittakerModel (hn : 0<n) :
    cuspidalFunctionSubmodule n K ≃ₗ[ℂ] LinearMap.range (cuspidalWhittakerTransform n K) :=
  LinearEquiv.ofInjective _ (cuspidalWhittakerTransform_injective hn)

/-- The genuine image-model equivalence intertwines the actual actions. -/
theorem cuspidalWhittakerModel_intertwines (hn : 0<n)
    (f : cuspidalFunctionSubmodule n K) (h : AdelicGL n K) :
    cuspidalWhittakerModel hn (cuspidalRightAction n K h f)=
      cuspidalWhittakerModelRightAction n K h (cuspidalWhittakerModel hn f) := by
  apply Subtype.ext
  exact cuspidalWhittakerTransform_intertwines f h

end TruthMines.Core.NumberTheory.Automorphic.Global
end
