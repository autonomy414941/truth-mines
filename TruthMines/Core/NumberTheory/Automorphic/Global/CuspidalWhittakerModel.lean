/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerInjectivity

/-! # Global genericity of genuine cuspidal automorphic functions

The global Whittaker transform is the actual injective, right-equivariant
linear map on the existing cuspidal function space. This is the basic
global genericity theorem of Piatetski-Shapiro and Shalika, in all
positive ranks and over every number field.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory Set NumberField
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
  obtain ⟨C,hC,hDC⟩ := PatternSplit.exists_compact_fundamentalDomain_superset
    (K:=K) (Pattern.full n)
  have hc : Continuous (fun u : Gn.N n (Adele K)=>
      φ (u.val*g)*((globalGenericChar n K u)⁻¹ : ℂˣ).val) :=
    (hφ.comp (continuous_subtype_val.mul continuous_const)).mul
      (Units.continuous_val.comp (continuous_globalGenericChar n K).inv)
  exact (hc.continuousOn.integrableOn_compact hC).mono_set hDC

theorem continuous_globalWhittakerCoeff {φ : AdelicGL n K→ℂ} (hφ : Continuous φ) :
    Continuous (globalWhittakerCoeff φ) := by
  let p := Pattern.full n
  obtain ⟨C,hC,hDC⟩ := PatternSplit.exists_compact_fundamentalDomain_superset (K:=K) p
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

end TruthMines.Core.NumberTheory.Automorphic.Global
end
