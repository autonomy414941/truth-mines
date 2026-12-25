/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.DiscreteSpectrum
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Bounded cuspidal functions as a genuine Banach realization

The norm-one quotient has finite measure. The actual continuous bounded
cuspidal functions form a closed subspace in the supremum norm. Their
Whittaker transform is uniformly bounded because the genuine rational
unipotent period has mass one.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section Integral
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]

/-- Integrating bounded continuous functions against a finite measure. -/
def boundedIntegralCLM : (X→ᵇℂ)→L[ℂ]ℂ := by
  let f : (X→ᵇℂ)→ₗ[ℂ]ℂ := {
    toFun b:=∫ x,b x ∂ν
    map_add' b c:= by
      change (∫ x,b x+c x ∂ν)=_
      exact integral_add (b.integrable ν) (c.integrable ν)
    map_smul' r b:= by
      change (∫ x,r*b x ∂ν)=r*(∫ x,b x ∂ν)
      exact integral_const_mul r _ }
  exact f.mkContinuous (ν.real Set.univ) (fun b=>b.norm_integral_le_mul_norm ν)

end Integral

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
local notation "B" => G→ᵇℂ

/-- The actual conjugate parabolic period as a bounded linear functional
on bounded continuous functions. Its genuine domain has finite mass. -/
def boundedParabolicPeriod (p : Fin n→ℕ) (γ : Gn n K) (g : G) : B→L[ℂ]ℂ := by
  let r := Pattern.ofLT p
  let D := PatternUnipotent.fundamentalDomain r K
  let ν := (PatternUnipotent.adelicHaar r K).restrict D
  have hν : ν Set.univ=1 := by
    rw [show ν=(PatternUnipotent.adelicHaar r K).restrict D from rfl,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact PatternUnipotent.adelicHaar_fundamentalDomain_eq_one r
      (PatternUnipotent.isFundamentalDomain_fundamentalDomain r K)
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  let a := rationalGL n K γ
  let F : C(r.grp (Adele K),G) :=
    ⟨fun u=>a*u.val*a⁻¹*g,
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_const)⟩
  exact (boundedIntegralCLM ν).comp (BoundedContinuousFunction.compContinuousCLM ℂ ℂ F)

@[simp] theorem boundedParabolicPeriod_apply (p : Fin n→ℕ) (γ : Gn n K) (g : G) (f : B) :
    boundedParabolicPeriod p γ g f=
      ∫ u in PatternUnipotent.fundamentalDomain (Pattern.ofLT p) K,
        f (rationalGL n K γ*u.val*(rationalGL n K γ)⁻¹*g)
        ∂PatternUnipotent.adelicHaar (Pattern.ofLT p) K := rfl

/-- Genuine bounded continuous cusp functions form a complex subspace. -/
def boundedCuspSubmodule (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Submodule ℂ (AdelicGL n K→ᵇℂ) where
  carrier:={f | IsCuspidalAutomorphicFunction f}
  zero_mem':=isCuspidalAutomorphicFunction_zero n
  add_mem' hf hg:=hf.add hg
  smul_mem' c _ hf:=hf.smul c

theorem isClosed_boundedCuspSubmodule :
    IsClosed (boundedCuspSubmodule n K : Set B) := by
  have he : (boundedCuspSubmodule n K : Set B)=
      (⋂ (γ : Gn n K) (g : G),{f : B|f (rationalGL n K γ*g)=f g}) ∩
      (⋂ (p : Fin n→ℕ) (_ : IsProperParabolicBlockFn p)
        (γ : Gn n K) (g : G),{f : B|boundedParabolicPeriod p γ g f=0}) := by
    ext f
    constructor
    · intro h
      change IsCuspidalAutomorphicFunction f at h
      simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,boundedParabolicPeriod_apply]
      exact ⟨h.left_invariant,h.parabolic_constantTerm_zero⟩
    · intro h
      simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,boundedParabolicPeriod_apply] at h
      exact ⟨f.continuous,h.1,h.2⟩
  rw [he]
  refine IsClosed.inter (isClosed_iInter fun γ=>isClosed_iInter fun g=>?_)
    (isClosed_iInter fun p=>isClosed_iInter fun _=>isClosed_iInter fun γ=>isClosed_iInter fun g=>?_)
  · exact isClosed_eq (BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ (rationalGL n K γ*g)).continuous
      (BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ g).continuous
  · exact isClosed_eq (boundedParabolicPeriod p γ g).continuous continuous_const

/-- The actual bounded cusp space, complete in the supremum norm. -/
def boundedCusp (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    ClosedSubmodule ℂ (AdelicGL n K→ᵇℂ) :=
  ⟨boundedCuspSubmodule n K,isClosed_boundedCuspSubmodule⟩

/-- Forgetting the bound gives the existing genuine continuous cusp function. -/
def boundedCuspToCusp : boundedCusp n K→ₗ[ℂ] cuspidalFunctionSubmodule n K where
  toFun f:=⟨f.val,f.property⟩
  map_add' _ _:=Subtype.ext rfl
  map_smul' _ _:=Subtype.ext rfl

/-- Supremum-bounded functions stay bounded on the genuine quotient,
so its finite measure gives their square-integrable realization. -/
def boundedCuspToSquareCusp (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    boundedCusp n K→ₗ[ℂ] squareIntegrableCusp μ where
  toFun f:=⟨boundedCuspToCusp f,by
    apply MemLp.of_bound (continuous_descentCusp (boundedCuspToCusp f)).aestronglyMeasurable ‖f.val‖
    exact Eventually.of_forall fun q=>f.val.norm_coe_le_norm ((q.out⁻¹ : normOneGL n K).val)⟩
  map_add' _ _:=Subtype.ext rfl
  map_smul' _ _:=Subtype.ext rfl

/-- The continuous Petersson map: the supremum norm dominates the quotient
L² norm because the actual norm-one quotient has finite volume. -/
def boundedCuspToPetersson (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    boundedCusp n K→L[ℂ] cuspHilbert μ := by
  let T := (cuspToL2 μ).comp (boundedCuspToSquareCusp μ)
  let L : boundedCusp n K→ₗ[ℂ] cuspHilbert μ :=
    T.codRestrict _ (fun f=>Submodule.le_topologicalClosure _ ⟨boundedCuspToSquareCusp μ f,rfl⟩)
  refine L.mkContinuous (measureUnivNNReal (normOneAutomorphicMeasure n μ) ^ ((2:ℝ≥0∞).toReal⁻¹)) (fun f=>?_)
  change ‖T f‖≤_
  apply Lp.norm_le_of_ae_bound (norm_nonneg _)
  filter_upwards [cuspToL2_ae μ (boundedCuspToSquareCusp μ f)] with q hq
  rw [show T f q=descentCusp (boundedCuspToSquareCusp μ f).val q from hq]
  exact f.val.norm_coe_le_norm ((q.out⁻¹ : normOneGL n K).val)

/-- The genuine Whittaker coefficient of a bounded continuous cusp function
is bounded by its supremum norm at every adelic argument. -/
theorem boundedCusp_whittaker_norm_le (f : boundedCusp n K) (g : G) :
    ‖globalWhittakerCoeff f.val g‖≤‖f.val‖ := by
  let r := Pattern.full n
  let ν := (PatternUnipotent.adelicHaar r K).restrict (PatternUnipotent.fundamentalDomain r K)
  have hν : ν Set.univ=1 := by
    rw [show ν=(PatternUnipotent.adelicHaar r K).restrict (PatternUnipotent.fundamentalDomain r K) from rfl,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact PatternUnipotent.adelicHaar_fundamentalDomain_eq_one r
      (PatternUnipotent.isFundamentalDomain_fundamentalDomain r K)
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have hbound := norm_integral_le_of_norm_le_const (μ:=ν)
    (f:=fun u : r.grp (Adele K)=>f.val (u.val*g)*((globalGenericChar n K u)⁻¹:ℂˣ).val)
    (C:=‖f.val‖) (Eventually.of_forall fun u=>by
      rw [norm_mul,Units.val_inv_eq_inv_val,norm_inv,norm_globalGenericChar,inv_one,mul_one]
      exact f.val.norm_coe_le_norm _)
  simpa [globalWhittakerCoeff,ν,r,Measure.real,hν] using hbound


/-- The genuine bounded Whittaker transform is a contraction for the
supremum norm. Both the actual period and its global argument are preserved. -/
def boundedWhittakerTransform : boundedCusp n K→L[ℂ] B := by
  let L : boundedCusp n K→ₗ[ℂ] B := {
    toFun f:=BoundedContinuousFunction.ofNormedAddCommGroup
      (globalWhittakerCoeff f.val) (continuous_globalWhittakerCoeff f.val.continuous)
      ‖f.val‖ (boundedCusp_whittaker_norm_le f)
    map_add' f g:=by
      ext x
      exact congrFun (congrArg Subtype.val
        ((cuspidalWhittakerTransform n K).map_add (boundedCuspToCusp f) (boundedCuspToCusp g))) x
    map_smul' c f:=by
      ext x
      exact congrFun (congrArg Subtype.val
        ((cuspidalWhittakerTransform n K).map_smul c (boundedCuspToCusp f))) x }
  refine L.mkContinuous 1 (fun f=>?_ )
  rw [one_mul]
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _)
    (boundedCusp_whittaker_norm_le f)

@[simp] theorem boundedWhittakerTransform_apply (f : boundedCusp n K) (g : G) :
    boundedWhittakerTransform f g=globalWhittakerCoeff f.val g := rfl

/-- Actual right translation of bounded continuous functions, by
precomposition with the true group multiplication. -/
def boundedRightRegular (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGL n K→*((AdelicGL n K→ᵇℂ)→L[ℂ] (AdelicGL n K→ᵇℂ)) where
  toFun g:=BoundedContinuousFunction.compContinuousCLM ℂ ℂ
    ⟨fun h=>h*g,continuous_id.mul continuous_const⟩
  map_one' := by
    ext f x
    change f (x*1)=f x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f (x*(g*h))=f ((x*g)*h)
    rw [mul_assoc]

@[simp] theorem boundedRightRegular_apply (g : G) (f : B) (x : G) :
    boundedRightRegular n K g f x=f (x*g) := rfl

theorem norm_boundedRightRegular (g : G) (f : B) :
    ‖boundedRightRegular n K g f‖=‖f‖ := by
  have hle (h : G) (b : B) : ‖boundedRightRegular n K h b‖≤‖b‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      (fun x=>b.norm_coe_le_norm (x*h))
  refine le_antisymm (hle g f) ?_
  calc
    ‖f‖=‖boundedRightRegular n K g⁻¹ (boundedRightRegular n K g f)‖:=by
      rw [←ContinuousLinearMap.mul_apply,←map_mul,inv_mul_cancel,map_one]; rfl
    _≤‖boundedRightRegular n K g f‖:=hle g⁻¹ _

/-- Actual isometric right action on the closed bounded cusp subspace. -/
def boundedCuspRightAction (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGL n K→*(boundedCusp n K→L[ℂ] boundedCusp n K) where
  toFun g:=(boundedRightRegular n K g).restrict (p:=(boundedCusp n K).toSubmodule)
    (q:=(boundedCusp n K).toSubmodule) (fun f hf=>hf.mulRight g)
  map_one':=by
    ext f x
    change f.val (x*1)=f.val x
    rw [mul_one]
  map_mul' g h:=by
    ext f x
    change f.val (x*(g*h))=f.val ((x*g)*h)
    rw [mul_assoc]

@[simp] theorem boundedCuspRightAction_apply (g : G) (f : boundedCusp n K) (x : G) :
    (boundedCuspRightAction n K g f).val x=f.val (x*g) := rfl

theorem norm_boundedCuspRightAction (g : G) (f : boundedCusp n K) :
    ‖boundedCuspRightAction n K g f‖=‖f‖ :=
  norm_boundedRightRegular g f.val

end TruthMines.Core.NumberTheory.Automorphic.Global
end
