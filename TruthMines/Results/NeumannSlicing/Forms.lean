module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gram forms of families of square integrable functions
-/

open MeasureTheory ComplexConjugate Module
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A linear family of square integrable functions as a map into `L²`. -/
def lpMap (T : V →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) : V →ₗ[ℂ] Lp ℂ 2 μ where
  toFun v := (hT v).toLp
  map_add' v w := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by simp)
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by simp)

/-- Hermitian form of a family of functions. -/
def gram (T : V →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => ⟪lpMap T hT v, lpMap T hT w⟫_ℂ)
    (fun v w x => by rw [map_add, inner_add_left])
    (fun c v w => by rw [map_smul, inner_smul_left, smul_eq_mul])
    (fun v w x => by rw [map_add, inner_add_right])
    (fun c v w => by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul])

theorem gram_apply (T : V →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) (v w : V) :
    gram T hT v w = ⟪lpMap T hT v, lpMap T hT w⟫_ℂ := rfl

theorem gram_conj (T : V →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) (v w : V) :
    conj (gram T hT v w) = gram T hT w v := by
  rw [gram_apply, gram_apply]
  exact inner_conj_symm _ _

theorem gram_self (T : V →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) (v : V) :
    (gram T hT v v).re = ∫ x, ‖T v x‖^2 ∂μ := by
  rw [gram_apply, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(hT v).coeFn_toLp] with x hx
  have hx' : lpMap T hT v x = T v x := hx
  rw [hx', inner_self_eq_norm_sq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The operator representing a Gram form on a finite dimensional space. -/
def gramOp (T : E →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) : E →ₗ[ℂ] E :=
  haveI := FiniteDimensional.complete ℂ E
  let L := LinearMap.toContinuousLinearMap (lpMap T hT)
  (ContinuousLinearMap.adjoint L ∘L L : E →L[ℂ] E)

theorem gramOp_inner (T : E →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) (v w : E) :
    ⟪v, gramOp T hT w⟫_ℂ = gram T hT v w := by
  have := FiniteDimensional.complete ℂ E
  exact ContinuousLinearMap.adjoint_inner_right
    (LinearMap.toContinuousLinearMap (lpMap T hT)) v (lpMap T hT w)

theorem gramOp_symm (T : E →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) :
    (gramOp T hT).IsSymmetric := by
  intro v w
  rw [gramOp_inner, ← gram_conj, ← gramOp_inner, inner_conj_symm]

/-- For a symmetric operator a bound on the quadratic form bounds the operator. -/
theorem norm_le_of_form {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {c : ℝ}
    (hc : ∀ v, |(⟪v, T v⟫_ℂ).re| ≤ c * ‖v‖^2) (v : E) : ‖T v‖ ≤ c * ‖v‖ := by
  let u := hT.eigenvectorBasis rfl
  have hl (i) : |hT.eigenvalues rfl i| ≤ c := by
    have h := hc (u i)
    rw [hT.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      u.norm_eq_one] at h
    simpa using h
  by_cases h0 : v = 0
  · simp [h0]
  have hc0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (hc v)
    have hv : 0 < ‖v‖^2 := by positivity
    nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← u.sum_sq_norm_inner_right, ← u.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ⟪u i, T v⟫_ℂ = (hT.eigenvalues rfl i : ℂ) * ⟪u i, v⟫_ℂ := by
    rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left]
    simp [u]
  rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hl i) 2) (sq_nonneg _)

end TruthMines.Results.NeumannSlicing
