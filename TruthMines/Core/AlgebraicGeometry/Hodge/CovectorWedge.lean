module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Exterior products of real continuous covectors

The existing Mathlib-based wedge of complex-valued alternating covectors.
The construction uses only the real normed model space. Its historical
namespace lets existing torus results retain their public interface.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

open Module
open scoped ContDiff TensorProduct

noncomputable section

section TopologicalCovectors

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The algebraic shuffle product of two continuous alternating covectors. -/
def wedgeAlt {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ) :
    E [⋀^Fin (k+l)]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap
    ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domDomCongr finSumFinEquiv)

/-- The ordinary exterior product of covectors, using the Mathlib shuffle product. -/
def wedgeCovector {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ) : E [⋀^Fin (k+l)]→L[ℝ] ℂ :=
  { (wedgeAlt a b) with
    cont := by
      classical
      change Continuous (fun v => wedgeAlt a b v)
      simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
        AlternatingMap.domCoprod_apply, sum_apply, map_sum]
      apply continuous_finsetSum
      intro q _
      induction q using Quotient.inductionOn' with
      | _ σ =>
        simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
          LinearMap.mul'_apply, Function.comp_apply]
        refine Continuous.const_smul ?_ _
        apply Continuous.mul
        · exact a.cont.comp (continuous_pi fun _ => continuous_apply _)
        · exact b.cont.comp (continuous_pi fun _ => continuous_apply _) }


/-- The exterior product of continuous covectors is natural under pullback
by any continuous real-linear map. -/
theorem wedgeCovector_compContinuousLinearMap
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ)
    (L : F →L[ℝ] E) :
    (wedgeCovector a b).compContinuousLinearMap L =
      wedgeCovector (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  classical
  refine ContinuousAlternatingMap.ext (fun v => ?_)
  change wedgeAlt a b (fun i => L (v i)) = wedgeAlt
    (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  refine Quotient.inductionOn q ?_
  intro sigma
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, map_zsmul_unit, Function.comp_apply]
  rfl

private def wedgeAltTensor (k l : ℕ) :
    (E [⋀^Fin k]→ₗ[ℝ] ℂ) ⊗[ℝ] (E [⋀^Fin l]→ₗ[ℝ] ℂ) →ₗ[ℝ]
      (E [⋀^Fin (k + l)]→ₗ[ℝ] ℂ) :=
  (LinearMap.compAlternatingMapₗ ℝ (LinearMap.mul' ℝ ℂ)).comp
    ((AlternatingMap.domDomCongrₗ ℝ finSumFinEquiv).toLinearMap.comp AlternatingMap.domCoprod')

private theorem wedgeAltTensor_apply {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeAltTensor k l (a.toAlternatingMap ⊗ₜ[ℝ] b.toAlternatingMap) = wedgeAlt a b :=
  rfl

private theorem wedgeCovector_alg {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) :
    (wedgeCovector a b).toAlternatingMap = wedgeAlt a b :=
  rfl


/-- Additivity of the exterior product in its first argument. -/
theorem wedgeCovector_add_left {k l : ℕ} (a a' : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector (a + a') b = wedgeCovector a b + wedgeCovector a' b := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  simp only [wedgeCovector_alg, ← wedgeAltTensor_apply, ContinuousAlternatingMap.toAlternatingMap_add,
    TensorProduct.add_tmul, map_add]

/-- Real homogeneity of the exterior product in its first argument. -/
theorem wedgeCovector_smul_left {k l : ℕ} (r : ℝ) (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector (r • a) b = r • wedgeCovector a b := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  simp only [wedgeCovector_alg, ← wedgeAltTensor_apply, ContinuousAlternatingMap.toAlternatingMap_smul,
    ← TensorProduct.smul_tmul', map_smul]

/-- Additivity of the exterior product in its second argument. -/
theorem wedgeCovector_add_right {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b b' : E [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector a (b + b') = wedgeCovector a b + wedgeCovector a b' := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  simp only [wedgeCovector_alg, ← wedgeAltTensor_apply, ContinuousAlternatingMap.toAlternatingMap_add,
    TensorProduct.tmul_add, map_add]

/-- Real homogeneity of the exterior product in its second argument. -/
theorem wedgeCovector_smul_right {k l : ℕ} (r : ℝ) (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector a (r • b) = r • wedgeCovector a b := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  simp only [wedgeCovector_alg, ← wedgeAltTensor_apply, ContinuousAlternatingMap.toAlternatingMap_smul,
    TensorProduct.tmul_smul, map_smul]

private theorem wedgeAlt_eval_congr_smul {W : Type*} [TopologicalSpace W] [AddCommGroup W]
    [Module ℝ W] {k l : ℕ} (z : ℂ)
    (a' a : W [⋀^Fin k]→L[ℝ] ℂ) (b' b : W [⋀^Fin l]→L[ℝ] ℂ)
    (h : ∀ (u : Fin k → W) (w : Fin l → W), a' u * b' w = z * (a u * b w)) :
    wedgeCovector a' b' = z • wedgeCovector a b := by
  classical
  ext v
  change wedgeAlt a' b' v = z * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change (Equiv.Perm.sign σ : ℤ) •
        (a' (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b' (fun i => v (finSumFinEquiv (σ (Sum.inr i))))) =
      z * ((Equiv.Perm.sign σ : ℤ) •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    rw [h]
    simp only [zsmul_eq_mul]
    ring

theorem wedgeCovector_csmul_left {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {k l : ℕ} (c : ℂ) (a : W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector (c • a) b = c • wedgeCovector a b :=
  wedgeAlt_eval_congr_smul c (c • a) a b b fun u w => by
    change (c * a u) * b w = c * (a u * b w)
    exact mul_assoc c (a u) (b w)

theorem wedgeCovector_csmul_right {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {k l : ℕ} (c : ℂ) (a : W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector a (c • b) = c • wedgeCovector a b :=
  wedgeAlt_eval_congr_smul c a a (c • b) b fun u w => by
    change a u * (c * b w) = c * (a u * b w)
    exact mul_left_comm (a u) c (b w)

/-- The native covector wedge, bundled as a real-bilinear operation. -/
def wedgeCovectorBilinear (k l : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] (E [⋀^Fin l]→L[ℝ] ℂ) →ₗ[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] ℂ) :=
  LinearMap.mk₂ ℝ wedgeCovector wedgeCovector_add_left wedgeCovector_smul_left
    wedgeCovector_add_right wedgeCovector_smul_right

theorem covector_cast_add {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (a b : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (a + b) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a +
        cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) b := by
  subst h; rfl

theorem covector_cast_csmul {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (c : ℂ) (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (c • a) =
      c • cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a := by
  subst h; rfl

theorem covector_cast_zero {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (0 : W [⋀^Fin m₁]→L[ℝ] ℂ) = 0 := by
  subst h; rfl

theorem covector_cast_sum {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : Finset ι) (f : ι → W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (∑ i ∈ s, f i) =
      ∑ i ∈ s, cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (f i) := by
  subst h; rfl

theorem covector_cast_cast {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h₂)
      (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h₁) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (h₁.trans h₂)) a := by
  subst h₁; subst h₂; rfl

theorem covector_cast_self {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m : ℕ} (h : m = m) (a : W [⋀^Fin m]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a = a := rfl

end TopologicalCovectors

section FiniteNormedCovectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous covectors of each degree are finite-dimensional. -/
theorem finiteCovectors (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℂ) := by
  let f : (E [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin k => E) ℂ :=
    { toFun := fun a => a.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f (fun _ _ h =>
    ContinuousAlternatingMap.ext (fun v => congrArg (fun g => g v) h))


attribute [local instance] finiteCovectors

/-- Exterior multiplication is smooth on the product of finite-dimensional
spaces of continuous covectors, by expanding the first input in a basis. -/
theorem contDiff_wedgeCovector (k l : ℕ) :
    ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] ℂ) × (E [⋀^Fin l]→L[ℝ] ℂ) =>
      wedgeCovector p.1 p.2) := by
  let A := E [⋀^Fin k]→L[ℝ] ℂ
  let B := E [⋀^Fin l]→L[ℝ] ℂ
  let C := E [⋀^Fin (k + l)]→L[ℝ] ℂ
  let b := Module.finBasis ℝ A
  let c (i : Fin (Module.finrank ℝ A)) : A →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (b.coord i)
  let W (i : Fin (Module.finrank ℝ A)) : B →L[ℝ] C :=
    LinearMap.toContinuousLinearMap (wedgeCovectorBilinear k l (b i))
  let g : A × B → C := fun p => ∑ i, (c i p.1) • W i p.2
  have hg : ContDiff ℝ ∞ g := by
    apply ContDiff.sum
    intro i _
    exact ((c i).contDiff.comp contDiff_fst).smul ((W i).contDiff.comp contDiff_snd)
  have he : (fun p : A × B => wedgeCovector p.1 p.2) = g := by
    funext p
    let L := wedgeCovectorBilinear (E := E) k l
    change L p.1 p.2 = ∑ i, ((b.coord i) p.1) • L (b i) p.2
    calc
      L p.1 p.2 = L (∑ i, ((b.coord i) p.1) • b i) p.2 := by
        rw [show (∑ i, ((b.coord i) p.1) • b i) = p.1 from b.sum_repr p.1]
      _ = ∑ i, ((b.coord i) p.1) • L (b i) p.2 := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [he]
  exact hg

end FiniteNormedCovectors

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

end
