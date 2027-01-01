module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.NormNum

/-!
# Parity of a graded algebra

Parity is determined by the integer grading. In particular the use of
a sign automorphism in the Chern–Simons calculation costs no additional
hypotheses on a curved differential graded algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open DirectSum

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- A criterion for the underlying direct sum, useful for forms,
endomorphisms and images of projectors. -/
theorem internal_of_components (G : ℤ → Submodule K R) (p : ℤ → R →ₗ[K] R)
    (same : ∀ i, ∀ x ∈ G i, p i x = x)
    (diff : ∀ i j, j ≠ i → ∀ x ∈ G j, p i x = 0)
    (total : ∀ x : R, x ∈ ⨆ i, G i) : IsInternal G := by
  rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
  refine ⟨fun i => Submodule.disjoint_def.mpr ?_, top_unique fun x _ => total x⟩
  have h : (⨆ j, ⨆ (_ : j ≠ i), G j) ≤ LinearMap.ker (p i) :=
    iSup_le fun j => iSup_le fun h x hx => diff i j h x hx
  intro x hx hy
  exact (same i x hx).symm.trans (h hy)

variable (G : ℤ → Submodule K R) [GradedAlgebra G]

private def signLinear : R →ₗ[K] R :=
  (DirectSum.toModule K ℤ R fun i => if Even i then (G i).subtype else -(G i).subtype).comp
    (decomposeLinearEquiv G).toLinearMap

private theorem signLinear_apply {i : ℤ} {x : R} (hx : x ∈ G i) :
    signLinear G x = if Even i then x else -x := by
  let f : (i : ℤ) → G i →ₗ[K] R :=
    fun i => if Even i then (G i).subtype else -(G i).subtype
  change (DirectSum.toModule K ℤ R f) (decompose G x) = _
  rw [decompose_of_mem G hx]
  change (DirectSum.toModule K ℤ R f) (DirectSum.lof K ℤ (fun j => ↥(G j)) i ⟨x, hx⟩) = _
  rw [DirectSum.toModule_lof]
  unfold f
  split <;> rfl

private theorem signLinear_mul (x y : R) :
    signLinear G (x * y) = signLinear G x * signLinear G y := by
  induction x using Decomposition.inductionOn G with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
  | @homogeneous i x =>
    induction y using Decomposition.inductionOn G with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
    | @homogeneous j y =>
      rw [signLinear_apply G (SetLike.mul_mem_graded x.property y.property),
        signLinear_apply G x.property, signLinear_apply G y.property]
      by_cases hi : Even i <;> by_cases hj : Even j <;> simp [Int.even_add, hi, hj]

/-- Multiplication by the Koszul sign on each summand. -/
@[no_expose] def gradedSign : R →ₐ[K] R :=
  AlgHom.ofLinearMap (signLinear G) (by
    simpa using signLinear_apply G (SetLike.one_mem_graded G)) (signLinear_mul G)

theorem gradedSign_apply {i : ℤ} {x : R} (hx : x ∈ G i) :
    gradedSign G x = if Even i then x else -x :=
  signLinear_apply G hx

theorem gradedSign_involutive (x : R) : gradedSign G (gradedSign G x) = x := by
  induction x using Decomposition.inductionOn G with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous i x =>
    rw [gradedSign_apply G x.property]
    by_cases hi : Even i <;> simp [hi, gradedSign_apply G x.property]

theorem gradedSign_odd (D : R →ₗ[K] R)
    (h : ∀ n, ∀ x ∈ G n, D x ∈ G (n+1)) (x : R) :
    D (gradedSign G x) = -gradedSign G (D x) := by
  induction x using Decomposition.inductionOn G with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, neg_add]
  | @homogeneous i x =>
    rw [gradedSign_apply G x.property, gradedSign_apply G (h _ _ x.property)]
    by_cases hi : Even i
    · rw [ite_eq_left hi, ite_eq_right (fun h => Int.even_add_one.mp h hi), neg_neg]
    · rw [ite_eq_right hi, ite_eq_left (Int.even_add_one.mpr hi), map_neg]

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
