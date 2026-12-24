module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Suspension

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Bott periodicity `K₀(A) ≃+ K₁(SA)` for C*-algebras

Following the elementary Laurent-polynomial / spectral-idempotent proof (Rørdam–Larsen–Laustsen
Ch. 11, Atiyah–Bott), this module proves Bott periodicity for all complex (possibly non-unital)
C*-algebras.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 11 (Sections 11.1–11.3, incl. Theorem 11.1.2).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. IV (§9).
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 9.
-/

@[expose] public section

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

open scoped ComplexOrder Matrix
open Complex MeasureTheory Filter Topology Metric

namespace Bott

-- Prefer ContinuousMap.instRing.toSemiring to avoid whnf diamond with K1Unital / unitaryDiagSum.
local instance (priority := 2000) instSemiringLoop {X B : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [Ring B] [IsTopologicalRing B] : Semiring C(X, B) :=
  ContinuousMap.instRing.toSemiring

open scoped CStarAlgebra in
local instance instNonnegSpecCStarMat {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {n : ℕ} : NonnegSpectrumClass ℝ (CStarMatrix (Fin n) (Fin n) B) :=
  CStarAlgebra.instNonnegSpectrumClass'

local instance instNUCFCCStarMat {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {n : ℕ} :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix (Fin n) (Fin n) B) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance instCFCCStarMat {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {n : ℕ} :
    ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin n) (Fin n) B) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma circle_coe_norm_one (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  Circle.norm_coe z

lemma circle_coe_ne_zero (z : Circle) : (z : ℂ) ≠ 0 := fun h => by
  have := circle_coe_norm_one z; rw [h, norm_zero] at this; norm_num at this

private lemma circle_exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  change Complex.exp (↑(Complex.arg (z : ℂ)) * I) = (z : ℂ)
  simpa [circle_coe_norm_one z] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-! ### Section 1: The Bott map `K₀(A) →+ K₁(C(Circle, A))` -/

section BottMap

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Constant-loop inclusion `A →⋆ₐ[ℂ] C(Circle, A)`. -/
noncomputable def circleConst (A : Type*) [CStarAlgebra A] : A →⋆ₐ[ℂ] C(Circle, A) where
  toFun a := ContinuousMap.const Circle a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

/-- The Bott loop `z ↦ (1 - p) + z • p = 1 + (z - 1) • p` in `U_n(C(Circle, A))`. -/
noncomputable def bottLoop {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    unitary (Mat n C(Circle, A)) :=
  let m : Mat n C(Circle, A) := Matrix.of fun i j =>
    { toFun := fun z => (1 - p) i j + (z : ℂ) • p i j
      continuous_toFun := continuous_const.add (continuous_subtype_val.smul continuous_const) }
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have h1p2 : (1 - p) * (1 - p) = 1 - p := (IsStarProjection.one_sub hp).isIdempotentElem.eq
  have h1ps : star (1 - p) = 1 - p := (IsStarProjection.one_sub hp).isSelfAdjoint.star_eq
  have hprod : ∀ z : Circle, ((1 - p) + star (z : ℂ) • p) * ((1 - p) + (z : ℂ) • p) = 1 :=
    fun z => by
      have hzz : star (z : ℂ) * (z : ℂ) = 1 := by
        rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          circle_coe_norm_one z]
        norm_num
      rw [mul_add, add_mul, add_mul, h1p2, mul_smul_comm, smul_mul_assoc,
        hp.one_sub_mul_self, hp.mul_one_sub_self, smul_zero, smul_zero,
        smul_mul_smul_comm, hp2, hzz, one_smul]
      abel
  have hprod' : ∀ z : Circle, ((1 - p) + (z : ℂ) • p) * ((1 - p) + star (z : ℂ) • p) = 1 :=
    fun z => by
      have h := hprod z⁻¹
      have hinv : ((z⁻¹ : Circle) : ℂ) = star (z : ℂ) := by
        change (z : ℂ)⁻¹ = star (z : ℂ)
        rw [star_def, ← Complex.inv_eq_conj (circle_coe_norm_one z)]
      rw [hinv, star_star] at h
      exact h
  have h1eval : ∀ (i j : Fin n) (z : Circle), (1 : Mat n C(Circle, A)) i j z = (1 : Mat n A) i j :=
    fun i j z => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hstar_eval : ∀ (r c : Fin n) (z : Circle),
      (star m r c) z = ((1 - p) + star (z : ℂ) • p) r c := fun r c z => by
    change star (m c r z) = ((1 - p) + star (z : ℂ) • p) r c
    change star ((1 - p) c r + (z : ℂ) • p c r) = (1 - p) r c + star (z : ℂ) • p r c
    rw [star_add, star_smul]
    have h1 : star ((1 - p) c r) = (1 - p) r c := by
      have := congrFun (congrFun h1ps r) c; simpa [Matrix.star_eq_conjTranspose] using this
    have h2 : star (p c r) = p r c := by
      have := congrFun (congrFun hps r) c; simpa [Matrix.star_eq_conjTranspose] using this
    rw [h1, h2]
  ⟨m, Unitary.mem_iff.mpr ⟨by
    ext i j z
    rw [h1eval, Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    have h := congrFun (congrFun (hprod z) i) j
    rw [Matrix.mul_apply] at h
    convert h using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMap.coe_mul, Pi.mul_apply, hstar_eval]
    rfl, by
    ext i j z
    rw [h1eval, Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    have h := congrFun (congrFun (hprod' z) i) j
    rw [Matrix.mul_apply] at h
    convert h using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMap.coe_mul, Pi.mul_apply, hstar_eval]
    rfl⟩⟩

lemma bottLoop_apply {n : ℕ} (p : Mat n A) (hp : IsStarProjection p)
    (i j : Fin n) (z : Circle) :
    (bottLoop p hp).1 i j z = (1 - p) i j + (z : ℂ) • p i j := rfl

lemma bottLoop_evalOne {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    unitaryMapMat (Suspension.circleEvalOne A) (bottLoop p hp) = 1 := by
  apply Subtype.ext; ext i j
  change (1 - p) i j + (1 : ℂ) • p i j = (1 : Mat n A) i j
  simp [Matrix.sub_apply]

lemma bottLoop_diagSum {m n : ℕ} (p : Mat m A) (hp : IsStarProjection p)
    (q : Mat n A) (hq : IsStarProjection q) :
    bottLoop (diagSum p q) (isStarProjection_diagSum hp hq) =
      unitaryDiagSum (bottLoop p hp) (bottLoop q hq) := by
  apply Subtype.ext; ext i j z
  obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
  cases si <;> cases sj <;>
    simp [bottLoop_apply, Matrix.sub_apply, Matrix.one_apply,
      diagSum_apply_castAdd, diagSum_apply_natAdd,
      diagSum_apply_castAdd_natAdd, diagSum_apply_natAdd_castAdd,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      unitaryDiagSum] <;>
    (intro h; have := congrArg Fin.val h; simp at this; omega)

lemma bottLoop_zero (n : ℕ) :
    bottLoop (0 : Mat n A) (IsStarProjection.zero _) = 1 := by
  apply Subtype.ext; ext i j z
  by_cases h : i = j <;> simp [bottLoop_apply, h]

lemma bottLoop_map {n : ℕ} (f : A →⋆ₐ[ℂ] B) (p : Mat n A) (hp : IsStarProjection p) :
    unitaryMapMat (Suspension.circleMap f) (bottLoop p hp) =
      bottLoop (mapMat n f p) (IsStarProjection.map hp (mapMat n f)) := by
  apply Subtype.ext; ext i j z
  change f ((1 - p) i j + (z : ℂ) • p i j) =
    (1 - mapMat n f p) i j + (z : ℂ) • mapMat n f p i j
  by_cases h : i = j <;> simp [Matrix.sub_apply, mapMat_apply, h]

lemma bottLoop_conj {n : ℕ} (u : unitary (Mat n A)) (p : Mat n A) (hp : IsStarProjection p) :
    bottLoop (u.1 * p * star u.1) (isStarProjection_conj_unitary hp u) =
      unitaryMapMat (circleConst A) u * bottLoop p hp * star (unitaryMapMat (circleConst A) u) := by
  apply Subtype.ext; ext i j z
  have hu : u.1 * star u.1 = 1 := (Unitary.mem_iff.mp u.2).2
  have h1 : (1 - u.1 * p * star u.1) + (z : ℂ) • (u.1 * p * star u.1) =
      u.1 * ((1 - p) + (z : ℂ) • p) * star u.1 := by
    rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, hu, mul_smul_comm, smul_mul_assoc]
  have h := congrFun (congrFun h1 i) j
  rw [bottLoop_apply]
  have hrhs : ((unitaryMapMat (circleConst A) u * bottLoop p hp *
      star (unitaryMapMat (circleConst A) u)).1 i j) z =
      (u.1 * ((1 - p) + (z : ℂ) • p) * star u.1) i j := by
    change ((unitaryMapMat (circleConst A) u).1 * (bottLoop p hp).1 *
      star (unitaryMapMat (circleConst A) u).1) i j z = _
    simp only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_mul, Pi.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, ContinuousMap.star_apply, bottLoop_apply]
    rfl
  rw [hrhs, ← h]; rfl

lemma bottLoop_classOf_eq_of_projZeroEq {p q : ProjInf A} (h : ProjZeroEq p q) :
    K1Unital.classOf (bottLoop p.2.1 p.2.2) = K1Unital.classOf (bottLoop q.2.1 q.2.2) := by
  obtain ⟨v, hv1, hv2⟩ := h
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hps : p.2.1ᴴ = p.2.1 := by rw [← Matrix.star_eq_conjTranspose, p.2.2.isSelfAdjoint.star_eq]
  have hqs : q.2.1ᴴ = q.2.1 := by rw [← Matrix.star_eq_conjTranspose, q.2.2.isSelfAdjoint.star_eq]
  have h1ps : (1 - p.2.1)ᴴ = 1 - p.2.1 := by
    rw [← Matrix.star_eq_conjTranspose, (IsStarProjection.one_sub p.2.2).isSelfAdjoint.star_eq]
  have h1qs : (1 - q.2.1)ᴴ = 1 - q.2.1 := by
    rw [← Matrix.star_eq_conjTranspose, (IsStarProjection.one_sub q.2.2).isSelfAdjoint.star_eq]
  have hre_ct : ∀ {m n : ℕ} (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) A),
      (Matrix.reindex finSumFinEquiv finSumFinEquiv M)ᴴ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv Mᴴ := fun M => by
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1p_v : v * (1 - p.2.1) = 0 := by
    let Bmat := Matrix.fromBlocks (0 : Mat q.1 A) (v * (1 - p.2.1)) 0 (0 : Mat p.1 A)
    let S : CStarMatrix (Fin (q.1 + p.1)) (Fin (q.1 + p.1)) A :=
      CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv Bmat)
    have hbl : (v * (1 - p.2.1))ᴴ * (v * (1 - p.2.1)) = 0 := by
      rw [Matrix.conjTranspose_mul, h1ps]
      calc (1 - p.2.1) * vᴴ * (v * (1 - p.2.1))
          = (1 - p.2.1) * (vᴴ * v) * (1 - p.2.1) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hv1, p.2.2.one_sub_mul_self, Matrix.zero_mul]
    have hSS : star S * S = 0 := by
      apply CStarMatrix.ext; intro a b
      change ((Matrix.reindex finSumFinEquiv finSumFinEquiv Bmat)ᴴ *
        Matrix.reindex finSumFinEquiv finSumFinEquiv Bmat) a b = 0
      rw [hre_ct]; change ((Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Bmatᴴ *
        (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Bmat) a b = 0
      rw [← map_mul]; change Matrix.reindex finSumFinEquiv finSumFinEquiv (Bmatᴴ * Bmat) a b = 0
      have hBB : Bmatᴴ * Bmat = 0 := by
        rw [show Bmatᴴ = Matrix.fromBlocks 0 0 ((v * (1 - p.2.1))ᴴ) 0 by
          simp [Bmat, Matrix.fromBlocks_conjTranspose]]
        rw [Matrix.fromBlocks_multiply]
        ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
        case inr.inr a b =>
          have h := congrFun (congrFun hbl a) b
          rw [Matrix.conjTranspose_mul, h1ps] at h
          simpa [hps] using h
      rw [hBB]; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hS0 : S = 0 := by
      rw [← norm_eq_zero]
      have := CStarRing.norm_star_mul_self (x := S)
      rw [hSS, norm_zero] at this; nlinarith [norm_nonneg S]
    ext a b
    have := congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hS0)
      (finSumFinEquiv (Sum.inl a))) (finSumFinEquiv (Sum.inr b))
    simpa [S, Bmat, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have h1q_v : (1 - q.2.1) * v = 0 := by
    let Bmat := Matrix.fromBlocks (0 : Mat q.1 A) ((1 - q.2.1) * v) 0 (0 : Mat p.1 A)
    let S : CStarMatrix (Fin (q.1 + p.1)) (Fin (q.1 + p.1)) A :=
      CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv Bmat)
    have hbl : ((1 - q.2.1) * v) * ((1 - q.2.1) * v)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, h1qs]
      calc (1 - q.2.1) * v * (vᴴ * (1 - q.2.1))
          = (1 - q.2.1) * (v * vᴴ) * (1 - q.2.1) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hv2, q.2.2.one_sub_mul_self, Matrix.zero_mul]
    have hSS : S * star S = 0 := by
      apply CStarMatrix.ext; intro a b
      change (Matrix.reindex finSumFinEquiv finSumFinEquiv Bmat *
        (Matrix.reindex finSumFinEquiv finSumFinEquiv Bmat)ᴴ) a b = 0
      rw [hre_ct]; change ((Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Bmat *
        (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Bmatᴴ) a b = 0
      rw [← map_mul]; change Matrix.reindex finSumFinEquiv finSumFinEquiv (Bmat * Bmatᴴ) a b = 0
      have hBB : Bmat * Bmatᴴ = 0 := by
        rw [show Bmatᴴ = Matrix.fromBlocks 0 0 (((1 - q.2.1) * v)ᴴ) 0 by
          simp [Bmat, Matrix.fromBlocks_conjTranspose]]
        rw [Matrix.fromBlocks_multiply]
        ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
        case inl.inl a b =>
          have h := congrFun (congrFun hbl a) b
          rw [Matrix.conjTranspose_mul, h1qs] at h
          simpa [hqs] using h
      rw [hBB]; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hS0 : S = 0 := by
      rw [← norm_eq_zero]
      have := CStarRing.norm_self_mul_star (x := S)
      rw [hSS, norm_zero] at this; nlinarith [norm_nonneg S]
    ext a b
    have := congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hS0)
      (finSumFinEquiv (Sum.inl a))) (finSumFinEquiv (Sum.inr b))
    simpa [S, Bmat, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hvp_eq : v * p.2.1 = v := by
    rw [Matrix.mul_sub, Matrix.mul_one] at h1p_v; exact (sub_eq_zero.mp h1p_v).symm
  have hqv_eq : q.2.1 * v = v := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h1q_v; exact (sub_eq_zero.mp h1q_v).symm
  have hv_1q : vᴴ * (1 - q.2.1) = 0 := by
    simpa [Matrix.conjTranspose_mul, h1qs] using congrArg Matrix.conjTranspose h1q_v
  have h1p_vh : (1 - p.2.1) * vᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul, h1ps] using congrArg Matrix.conjTranspose h1p_v
  let Ublk : Matrix (Fin q.1 ⊕ Fin p.1) (Fin q.1 ⊕ Fin p.1) A :=
    Matrix.fromBlocks (1 - q.2.1) v vᴴ (1 - p.2.1)
  have hU_sa : Ublkᴴ = Ublk := by
    rw [Matrix.fromBlocks_conjTranspose, h1qs, h1ps, Matrix.conjTranspose_conjTranspose]
  have hU_sq : Ublk * Ublk = 1 := by
    rw [Matrix.fromBlocks_multiply]
    have h1 : (1 - q.2.1) * (1 - q.2.1) + v * vᴴ = 1 := by
      rw [(IsStarProjection.one_sub q.2.2).isIdempotentElem.eq, hv2]; abel
    have h2 : (1 - p.2.1) * (1 - p.2.1) + vᴴ * v = 1 := by
      rw [(IsStarProjection.one_sub p.2.2).isIdempotentElem.eq, hv1]; abel
    rw [h1, h1q_v, h1p_v, zero_add, hv_1q, h1p_vh, add_zero,
      add_comm (vᴴ * v), h2]
    exact Matrix.fromBlocks_one
  let Umat : Mat (q.1 + p.1) A := Matrix.reindex finSumFinEquiv finSumFinEquiv Ublk
  have hU_mul : Umat * Umat = 1 := by
    change (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Ublk *
      (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Ublk = 1
    rw [← map_mul, hU_sq, map_one]
  have hU_star : star Umat = Umat := by
    rw [Matrix.star_eq_conjTranspose, hre_ct, hU_sa]
  let U : unitary (Mat (q.1 + p.1) A) :=
    ⟨Umat, Unitary.mem_iff.mpr ⟨by rw [hU_star, hU_mul], by rw [hU_star, hU_mul]⟩⟩
  have hconj : U.1 * diagSum (0 : Mat q.1 A) p.2.1 * star U.1 =
      diagSum q.2.1 (0 : Mat p.1 A) := by
    have hpvh : p.2.1 * vᴴ = vᴴ := by
      simpa [Matrix.conjTranspose_mul, hps] using congrArg Matrix.conjTranspose hvp_eq
    change (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Ublk *
      (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) (Matrix.fromBlocks 0 0 0 p.2.1) *
      (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) Ublkᴴ =
      (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv) (Matrix.fromBlocks q.2.1 0 0 0)
    rw [hU_sa, ← map_mul, ← map_mul]; congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hvp_eq, hv2, h1p_v, p.2.2.one_sub_mul_self]
  have hcls : K1Unital.classOf (bottLoop (diagSum q.2.1 (0 : Mat p.1 A))
        (isStarProjection_diagSum q.2.2 (IsStarProjection.zero _))) =
      K1Unital.classOf (bottLoop (diagSum (0 : Mat q.1 A) p.2.1)
        (isStarProjection_diagSum (IsStarProjection.zero _) p.2.2)) := by
    have hb : bottLoop (diagSum q.2.1 (0 : Mat p.1 A))
          (isStarProjection_diagSum q.2.2 (IsStarProjection.zero _)) =
        unitaryMapMat (circleConst A) U *
          bottLoop (diagSum (0 : Mat q.1 A) p.2.1)
            (isStarProjection_diagSum (IsStarProjection.zero _) p.2.2) *
          star (unitaryMapMat (circleConst A) U) := by
      convert bottLoop_conj U (diagSum (0 : Mat q.1 A) p.2.1)
        (isStarProjection_diagSum (IsStarProjection.zero _) p.2.2) using 2
      exact hconj.symm
    rw [hb, K1Unital.classOf_mul, K1Unital.classOf_mul]
    change K1Unital.classOf (unitaryMapMat (circleConst A) U) +
      K1Unital.classOf (bottLoop (diagSum (0 : Mat q.1 A) p.2.1) _) +
      (-K1Unital.classOf (unitaryMapMat (circleConst A) U)) = _
    abel
  rw [bottLoop_diagSum q.2.1 q.2.2 (0 : Mat p.1 A) (IsStarProjection.zero _),
    bottLoop_diagSum (0 : Mat q.1 A) (IsStarProjection.zero _) p.2.1 p.2.2,
    bottLoop_zero, bottLoop_zero,
    K1Unital.classOf_diagSum_one_right] at hcls
  have hswap : K1Unital.classOf (unitaryDiagSum (1 : unitary (Mat q.1 C(Circle, A)))
        (bottLoop p.2.1 p.2.2)) =
      K1Unital.classOf (bottLoop p.2.1 p.2.2) := by
    change K1Unital.classOf (1 : unitary (Mat q.1 C(Circle, A))) +
      K1Unital.classOf (bottLoop p.2.1 p.2.2) = _
    rw [K1Unital.classOf_one, zero_add]
  exact (hcls.trans hswap).symm

/-- Monoid homomorphism `VMonoid A →+ K1Unital C(Circle, A)` sending `[p] ↦ [z ↦ (1 - p) + z p]`. -/
noncomputable def bottVHom (A : Type*) [CStarAlgebra A] : VMonoid A →+ K1Unital C(Circle, A) where
  toFun := Quotient.lift (fun p => K1Unital.classOf (bottLoop p.2.1 p.2.2))
    fun _ _ h => bottLoop_classOf_eq_of_projZeroEq h
  map_zero' := by
    change K1Unital.classOf (bottLoop (0 : Mat 0 A) (IsStarProjection.zero _)) = 0
    rw [bottLoop_zero, K1Unital.classOf_one]
  map_add' x y := Quotient.inductionOn₂ x y fun p q => by
    change K1Unital.classOf (bottLoop (diagSum p.2.1 q.2.1) (isStarProjection_diagSum p.2.2 q.2.2)) =
      K1Unital.classOf (bottLoop p.2.1 p.2.2) + K1Unital.classOf (bottLoop q.2.1 q.2.2)
    rw [bottLoop_diagSum p.2.1 p.2.2 q.2.1 q.2.2]; rfl

/-- The Bott homomorphism `β_A : K₀(A) →+ K₁(C(Circle, A))` (Rørdam Section 11.1). -/
noncomputable def bottMapUnital (A : Type*) [CStarAlgebra A] :
    K0Unital A →+ K1Unital C(Circle, A) :=
  K0Unital.lift (bottVHom A)

@[simp]
lemma bottMapUnital_classOf {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    bottMapUnital A (K0Unital.classOf p hp) = K1Unital.classOf (bottLoop p hp) := by
  unfold bottMapUnital K0Unital.classOf
  rw [K0Unital.lift_of]
  rfl

lemma evalOne_bottMapUnital (x : K0Unital A) :
    K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))
      (bottMapUnital A x) = 0 := by
  have hcomp : (K1Unital.map (Suspension.circleEvalOne A)
      (continuous_eval_const (1 : Circle))).comp (bottMapUnital A) = 0 := by
    apply K0Unital.lift.symm.injective; ext y
    refine Quotient.inductionOn y fun ⟨n, p, hp⟩ => ?_
    change K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))
      (bottMapUnital A (K0Unital.classOf p hp)) = 0
    rw [bottMapUnital_classOf]
    change K1Unital.classOf (unitaryMapMat (Suspension.circleEvalOne A) (bottLoop p hp)) = 0
    rw [bottLoop_evalOne, K1Unital.classOf_one]
  exact congrFun (congrArg DFunLike.coe hcomp) x

open scoped CStarAlgebra in
lemma bottMapUnital_naturality (f : A →⋆ₐ[ℂ] B) :
    (K1Unital.map (Suspension.circleMap f)
      (ContinuousMap.continuous_postcomp (⟨f, map_continuous f⟩ : C(A, B)))).comp
      (bottMapUnital A) =
      (bottMapUnital B).comp (K0Unital.map f) := by
  apply K0Unital.lift.symm.injective; ext y
  refine Quotient.inductionOn y fun ⟨n, p, hp⟩ => ?_
  change K1Unital.map (Suspension.circleMap f)
      (ContinuousMap.continuous_postcomp (⟨f, map_continuous f⟩ : C(A, B)))
      (bottMapUnital A (K0Unital.classOf p hp)) =
    bottMapUnital B (K0Unital.map f (K0Unital.classOf p hp))
  rw [bottMapUnital_classOf, K0Unital.map_classOf, bottMapUnital_classOf]
  change K1Unital.classOf (unitaryMapMat (Suspension.circleMap f) (bottLoop p hp)) = _
  rw [bottLoop_map]

end BottMap

/-! ### Section 2: Polar retraction and invertible matrix homotopy -/

section Polar

/-- Invertible line segment when `‖y - x‖ < ‖x⁻¹‖⁻¹`. -/
lemma isUnit_segment_of_norm_lt {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (x : Rˣ) (y : R) (h : ‖y - (x : R)‖ < ‖(↑x⁻¹ : R)‖⁻¹) (t : unitInterval) :
    IsUnit ((1 - (t.1 : ℝ)) • (x : R) + (t.1 : ℝ) • y) := by
  have hdiff : ‖((1 - (t.1 : ℝ)) • (x : R) + (t.1 : ℝ) • y) - (x : R)‖ < ‖(↑x⁻¹ : R)‖⁻¹ := by
    have heq : ((1 - (t.1 : ℝ)) • (x : R) + (t.1 : ℝ) • y) - (x : R) =
        (t.1 : ℝ) • (y - (x : R)) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) h
  exact (Units.ofNearby x _ hdiff).isUnit

variable {B : Type*} [CStarAlgebra B]

/-- Polar retraction `g ↦ g (g* g)^{-1/2}` on invertible `CStarMatrix` elements. -/
noncomputable def polarCStar [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (g : (CStarMatrix (Fin n) (Fin n) B)ˣ) :
    unitary (CStarMatrix (Fin n) (Fin n) B) := by
  have hpos : 0 ≤ star (g : CStarMatrix (Fin n) (Fin n) B) * (g : _) := star_mul_self_nonneg _
  let s : CStarMatrix (Fin n) (Fin n) B := CFC.sqrt (star (g : _) * (g : _))
  have hs_sa : star s = s := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hs_sq : s * s = star (g : _) * (g : _) := CFC.sqrt_mul_sqrt_self _ hpos
  have hs_unit : IsUnit s :=
    (CFC.isUnit_sqrt_iff _ hpos).mpr ((IsUnit.star g.isUnit).mul g.isUnit)
  let si : (CStarMatrix (Fin n) (Fin n) B)ˣ := hs_unit.unit⁻¹
  have hsi_sa : star (si : CStarMatrix (Fin n) (Fin n) B) = (si : _) := by
    apply hs_unit.mul_left_cancel
    have h1 : s * (si : _) = 1 := hs_unit.unit.mul_inv
    calc s * star (si : _) = star s * star (si : _) := by rw [hs_sa]
      _ = star ((si : _) * s) := (star_mul _ _).symm
      _ = star 1 := by rw [show (si : _) * s = 1 from hs_unit.unit.inv_mul]
      _ = 1 := star_one _
      _ = s * (si : _) := h1.symm
  let u : CStarMatrix (Fin n) (Fin n) B := (g : _) * (si : _)
  have hleft : star u * u = 1 := by
    have hg_u : (g : CStarMatrix (Fin n) (Fin n) B) = g.val := rfl
    have hsi_u : (si : CStarMatrix (Fin n) (Fin n) B) = si.val := rfl
    calc star u * u = star si.val * (star g.val * g.val) * si.val := by
            simp only [u, star_mul, mul_assoc]
      _ = si.val * (s * s) * si.val := by
            rw [hsi_sa]; exact congrArg (fun x => si.val * x * si.val) hs_sq.symm
      _ = (si.val * s) * (s * si.val) := by simp only [mul_assoc]
      _ = 1 := by
            have h1 : si.val * s = 1 := hs_unit.unit.inv_mul
            have h2 : s * si.val = 1 := hs_unit.unit.mul_inv
            rw [h1, h2, mul_one]
  have hu_unit : IsUnit u := g.isUnit.mul si.isUnit
  have hright : u * star u = 1 := by
    have hinv : star u = ((hu_unit.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) :
        CStarMatrix (Fin n) (Fin n) B) := by
      apply hu_unit.mul_right_cancel
      rw [hleft]; exact (hu_unit.unit.inv_mul).symm
    rw [hinv]; exact hu_unit.unit.mul_inv
  exact ⟨u, Unitary.mem_iff.mpr ⟨hleft, hright⟩⟩

lemma polarCStar_of_unitary [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) B)) :
    polarCStar (Units.mk u.1 (star u.1) (Unitary.mem_iff.mp u.2).2 (Unitary.mem_iff.mp u.2).1) = u := by
  apply Subtype.ext
  have hgg : star u.1 * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
  have hsqrt : CFC.sqrt (star u.1 * u.1) = (1 : CStarMatrix (Fin n) (Fin n) B) := by
    rw [hgg, CFC.sqrt_one]
  have hu_unit : IsUnit (u.1 : CStarMatrix (Fin n) (Fin n) B) :=
    isUnit_iff_exists.mpr ⟨star u.1, (Unitary.mem_iff.mp u.2).2, hgg⟩
  have hs_unit : IsUnit (CFC.sqrt (star u.1 * u.1)) := by rw [hsqrt]; exact isUnit_one
  have hsi : ((hs_unit.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) :
      CStarMatrix (Fin n) (Fin n) B) = 1 := by
    have h1 : (hs_unit.unit : CStarMatrix (Fin n) (Fin n) B) *
        ((hs_unit.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) : CStarMatrix (Fin n) (Fin n) B) = 1 :=
      hs_unit.unit.mul_inv
    rw [show (hs_unit.unit : CStarMatrix (Fin n) (Fin n) B) = 1 from hsqrt, one_mul] at h1
    exact h1
  change u.1 * (((CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg u.1)).mpr
    ((IsUnit.star hu_unit).mul hu_unit)).unit⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ).val = u.1
  have hEq : ((CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg u.1)).mpr
      ((IsUnit.star hu_unit).mul hu_unit)).unit = hs_unit.unit := Units.ext rfl
  rw [hEq, hsi, mul_one]

lemma continuous_polarCStar [PartialOrder B] [StarOrderedRing B] {n : ℕ} :
    Continuous (polarCStar (B := B) (n := n)) := by
  have hpos_cont : Continuous (fun g : (CStarMatrix (Fin n) (Fin n) B)ˣ =>
      star (g : CStarMatrix (Fin n) (Fin n) B) * (g : _)) :=
    (continuous_star.comp Units.continuous_val).mul Units.continuous_val
  have hsqrt_cont : Continuous (fun g : (CStarMatrix (Fin n) (Fin n) B)ˣ =>
      CFC.sqrt (star (g : CStarMatrix (Fin n) (Fin n) B) * (g : _))) :=
    CFC.continuousOn_sqrt.comp_continuous hpos_cont fun g =>
      show 0 ≤ star (g : CStarMatrix (Fin n) (Fin n) B) * (g : _) from star_mul_self_nonneg _
  have hunit_cont : Continuous (fun g : (CStarMatrix (Fin n) (Fin n) B)ˣ =>
      ((CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg (g : CStarMatrix (Fin n) (Fin n) B))).mpr
        ((IsUnit.star g.isUnit).mul g.isUnit)).unit) :=
    Units.isOpenEmbedding_val.continuous_iff.mpr hsqrt_cont
  exact (Units.continuous_val.mul (Units.continuous_val.comp hunit_cont.inv)).subtype_mk _

/-- Polar retraction onto `unitary (Mat n B)`. -/
noncomputable def polarMat [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (g : Mat n B) (hg : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g)) :
    unitary (Mat n B) :=
  let u := polarCStar hg.unit
  ⟨CStarMatrix.ofMatrixStarAlgEquiv.symm u.1,
    Unitary.mem_iff.mpr ⟨by
      rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one], by
      rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2, map_one]⟩⟩

lemma polarMat_of_unitary [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (u : unitary (Mat n B)) (hu : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv u.1)) :
    polarMat u.1 hu = u := by
  let uM : unitary (CStarMatrix (Fin n) (Fin n) B) :=
    ⟨CStarMatrix.ofMatrixStarAlgEquiv u.1,
      Unitary.mem_iff.mpr ⟨by
        rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one], by
        rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2, map_one]⟩⟩
  apply Subtype.ext
  have heq : hu.unit = Units.mk uM.1 (star uM.1)
      (Unitary.mem_iff.mp uM.2).2 (Unitary.mem_iff.mp uM.2).1 := Units.ext rfl
  change CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hu.unit).1 = u.1
  rw [heq, polarCStar_of_unitary]
  exact StarAlgEquiv.symm_apply_apply _ u.1

lemma joined_polarMat_of_path [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (γ : C(unitInterval, Mat n B))
    (hγ : ∀ t, IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (γ t))) :
    Joined (polarMat (γ 0) (hγ 0)) (polarMat (γ 1) (hγ 1)) := by
  have hunit_cont : Continuous (fun t : unitInterval => (hγ t).unit) :=
    Units.isOpenEmbedding_val.continuous_iff.mpr
      (continuous_id.comp (CStarMatrix.ofMatrixL.continuous.comp γ.continuous))
  have hcont : Continuous (fun t : unitInterval => polarMat (γ t) (hγ t)) :=
    (CStarMatrix.ofMatrixL.symm.continuous.comp
      (continuous_id.comp (continuous_subtype_val.comp (continuous_polarCStar.comp hunit_cont)))).subtype_mk _
  exact ⟨⟨⟨fun t => polarMat (γ t) (hγ t), hcont⟩, rfl, rfl⟩⟩

lemma norm_unitary_inv_le_one [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) B)) :
    ‖star u.1‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := u.1)
  rw [(Unitary.mem_iff.mp u.2).1] at h
  have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) B)‖ ≤ 1 := by
    by_cases hnt : Nontrivial (CStarMatrix (Fin n) (Fin n) B)
    · exact (norm_one (α := CStarMatrix (Fin n) (Fin n) B)).le
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (1 : CStarMatrix (Fin n) (Fin n) B) 0, norm_zero]; norm_num
  rw [norm_star]; nlinarith [norm_nonneg u.1]

/-- Proximity lemma: if `g` is within distance `1` of a unitary `u` in `CStarMatrix`,
then `g` is invertible and `u` is joined to `polarMat g`. -/
lemma joined_polarMat_of_norm_lt_one [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (u : unitary (Mat n B)) (g : Mat n B)
    (hdist : ‖CStarMatrix.ofMatrixStarAlgEquiv g - CStarMatrix.ofMatrixStarAlgEquiv u.1‖ < 1) :
    ∃ hg : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g), Joined u (polarMat g hg) := by
  let uM : unitary (CStarMatrix (Fin n) (Fin n) B) :=
    ⟨CStarMatrix.ofMatrixStarAlgEquiv u.1,
      Unitary.mem_iff.mpr ⟨by
        rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one], by
        rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2, map_one]⟩⟩
  let uU : (CStarMatrix (Fin n) (Fin n) B)ˣ :=
    Units.mk uM.1 (star uM.1) (Unitary.mem_iff.mp uM.2).2 (Unitary.mem_iff.mp uM.2).1
  by_cases h0 : ‖((uU⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) : CStarMatrix (Fin n) (Fin n) B)‖ = 0
  · have hst : star uM.1 = 0 := norm_eq_zero.mp h0
    have hu0 : uM.1 = 0 := by simpa using congrArg star hst
    have hsubC : Subsingleton (CStarMatrix (Fin n) (Fin n) B) :=
      subsingleton_of_zero_eq_one
        (by have h := (Unitary.mem_iff.mp uM.2).1; rw [hu0, star_zero, mul_zero] at h; exact h)
    have : Subsingleton (Mat n B) := CStarMatrix.ofMatrixStarAlgEquiv.injective.subsingleton
    have hg : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g) := by
      rw [Subsingleton.elim (CStarMatrix.ofMatrixStarAlgEquiv g) 1]; exact isUnit_one
    exact ⟨hg, by rw [Subsingleton.elim u (polarMat g hg)]⟩
  have hlt : ‖CStarMatrix.ofMatrixStarAlgEquiv g - (uU : CStarMatrix (Fin n) (Fin n) B)‖ <
      ‖((uU⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) : CStarMatrix (Fin n) (Fin n) B)‖⁻¹ := by
    have hle : ‖((uU⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) : CStarMatrix (Fin n) (Fin n) B)‖ ≤ 1 :=
      norm_unitary_inv_le_one uM
    have hpos : 0 < ‖((uU⁻¹ : (CStarMatrix (Fin n) (Fin n) B)ˣ) : CStarMatrix (Fin n) (Fin n) B)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact lt_of_lt_of_le hdist ((one_le_inv₀ hpos).mpr hle)
  have hseg : ∀ t : unitInterval,
      IsUnit (CStarMatrix.ofMatrixStarAlgEquiv ((1 - (t.1 : ℝ)) • u.1 + (t.1 : ℝ) • g)) :=
    fun t => by
      have heq : CStarMatrix.ofMatrixStarAlgEquiv ((1 - (t.1 : ℝ)) • u.1 + (t.1 : ℝ) • g) =
          (1 - (t.1 : ℝ)) • (uU : CStarMatrix (Fin n) (Fin n) B) +
            (t.1 : ℝ) • CStarMatrix.ofMatrixStarAlgEquiv g := by
        apply CStarMatrix.ext; intro i j
        simp [uU, uM]; rfl
      rw [heq]; exact isUnit_segment_of_norm_lt uU _ hlt t
  let γ : C(unitInterval, Mat n B) :=
    { toFun := fun t => (1 - (t.1 : ℝ)) • u.1 + (t.1 : ℝ) • g
      continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const) }
  have h0 : γ 0 = u.1 := by simp [γ]
  have h1 : γ 1 = g := by simp [γ]
  have hjoin := joined_polarMat_of_path γ hseg
  have hg : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g) := h1 ▸ hseg 1
  refine ⟨hg, ?_⟩
  have heq0 : polarMat (γ 0) (hseg 0) = u := by
    have : polarMat (γ 0) (hseg 0) = polarMat u.1 (h0 ▸ hseg 0) := by
      apply Subtype.ext; simp [polarMat, h0]
    rw [this, polarMat_of_unitary]
  have heq1 : polarMat (γ 1) (hseg 1) = polarMat g hg := by
    apply Subtype.ext; simp [polarMat, h1]
  rwa [heq0, heq1] at hjoin

/-- Evaluation of a loop matrix at `z : Circle`. -/
noncomputable def evalMat {n : ℕ} (z : Circle) : Mat n C(Circle, B) →⋆ₐ[ℂ] Mat n B :=
  mapMat n { toFun := fun f => f z
             map_one' := rfl
             map_mul' := fun _ _ => rfl
             map_zero' := rfl
             map_add' := fun _ _ => rfl
             map_star' := fun _ => rfl
             commutes' := fun _ => rfl }

lemma isUnit_circleMat_iff [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    (g : Mat n C(Circle, B)) :
    IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g) ↔
      ∀ z : Circle, IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (evalMat z g)) := by
  let _ : PartialOrder C(Circle, B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(Circle, B) := CStarAlgebra.spectralOrderedRing _
  constructor
  · intro hg z
    have hmap : CStarMatrix.ofMatrixStarAlgEquiv (evalMat z g) =
        (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
          ((evalMat z).comp CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom))
          (CStarMatrix.ofMatrixStarAlgEquiv g) := by simp
    rw [hmap]; exact hg.map _
  · intro hall
    let hinv : Circle → Mat n B := fun z =>
      CStarMatrix.ofMatrixStarAlgEquiv.symm (↑(hall z).unit⁻¹)
    have hcont : Continuous hinv := by
      have hu : Continuous (fun z : Circle => (hall z).unit) :=
        Units.isOpenEmbedding_val.continuous_iff.mpr <|
          continuous_id.comp <| CStarMatrix.ofMatrixL.continuous.comp <|
            continuous_pi fun i => continuous_pi fun j => (g i j).continuous
      exact CStarMatrix.ofMatrixL.symm.continuous.comp
        (continuous_id.comp (Units.continuous_val.comp hu.inv))
    let ginv : Mat n C(Circle, B) := Matrix.of fun i j =>
      { toFun := fun z => hinv z i j
        continuous_toFun := (continuous_apply j).comp ((continuous_apply i).comp hcont) }
    refine isUnit_iff_exists.mpr ⟨CStarMatrix.ofMatrixStarAlgEquiv ginv, ?_, ?_⟩
    · rw [← map_mul, ← map_one CStarMatrix.ofMatrixStarAlgEquiv]; congr 1
      ext i j z
      have h1 : (evalMat z g * hinv z) i j = (1 : Mat n B) i j := by
        have := congrArg CStarMatrix.ofMatrixStarAlgEquiv.symm (hall z).unit.mul_inv
        rw [map_mul, map_one] at this
        exact congrFun (congrFun this i) j
      have h2 : ((1 : Mat n C(Circle, B)) i j) z = (1 : Mat n B) i j := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [h2, ← h1, Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousMap.coe_mul, Pi.mul_apply]; rfl
    · rw [← map_mul, ← map_one CStarMatrix.ofMatrixStarAlgEquiv]; congr 1
      ext i j z
      have h1 : (hinv z * evalMat z g) i j = (1 : Mat n B) i j := by
        have := congrArg CStarMatrix.ofMatrixStarAlgEquiv.symm (hall z).unit.inv_mul
        rw [map_mul, map_one] at this
        exact congrFun (congrFun this i) j
      have h2 : ((1 : Mat n C(Circle, B)) i j) z = (1 : Mat n B) i j := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [h2, ← h1, Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousMap.coe_mul, Pi.mul_apply]; rfl

end Polar

/-! ### Section 3: Fejér kernel and uniform Laurent polynomial approximation -/

section Fejer

/-- The `N`-th Fejér kernel `K_N(t) = (N + 1)⁻¹ |∑_{j=0}^N e^{ijt}|²`. -/
noncomputable def fejerKernel (N : ℕ) (t : ℝ) : ℝ :=
  (N + 1 : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (t : ℂ) * I)‖ ^ 2

lemma fejerKernel_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerKernel N t := by
  unfold fejerKernel; positivity

lemma continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  refine continuous_const.mul ((continuous_finsetSum _ fun j _ => ?_).norm.pow 2)
  exact Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

lemma fejerKernel_eq_sum (N : ℕ) (t : ℝ) :
    (fejerKernel N t : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * I) := by
  have hN : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hsq : ((‖∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (t : ℂ) * I)) *
      (∑ l ∈ Finset.range (N + 1), Complex.exp (-(l : ℂ) * (t : ℂ) * I)) := by
    have hconj : starRingEnd ℂ (∑ l ∈ Finset.range (N + 1), Complex.exp ((l : ℂ) * (t : ℂ) * I)) =
        ∑ l ∈ Finset.range (N + 1), Complex.exp (-(l : ℂ) * (t : ℂ) * I) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Complex.exp_conj]; congr 1
      simp [map_mul, Complex.conj_ofReal]
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [fejerKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    show ((N + 1 : ℝ) : ℂ) = (N + 1 : ℂ) by push_cast; rfl, hsq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Complex.exp_add]
  have hpair : ∀ j l : ℕ, (j : ℂ) * (t : ℂ) * I + -(l : ℂ) * (t : ℂ) * I =
      (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ) * I := fun j l => by push_cast; ring
  simp_rw [hpair]
  have hsum_eq :
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Complex.exp ((((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ) * I) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((N + 1 - k.natAbs : ℕ) : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * I) := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
      intro ⟨j, l⟩ hjl
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hjl ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
    rw [Finset.sum_const, nsmul_eq_mul]; congr 1
    simp only [Finset.mem_Icc] at hk
    have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = N + 1 - k.natAbs := by
      by_cases hkn : 0 ≤ k
      · have hbi : Finset.image (fun l : ℕ => (l + k.toNat, l))
            (Finset.range (N + 1 - k.toNat)) =
            (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k) := by
          ext ⟨j, l⟩
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product, Prod.mk.injEq]
          exact ⟨fun ⟨m, hm, h1, h2⟩ => by subst h1 h2; omega,
                 fun ⟨⟨hj, hl⟩, hsub⟩ => ⟨l, by omega, by omega, rfl⟩⟩
        rw [← hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_range]; omega
      · have hbi : Finset.image (fun j : ℕ => (j, j + (-k).toNat))
            (Finset.range (N + 1 - (-k).toNat)) =
            (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k) := by
          ext ⟨j, l⟩
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product, Prod.mk.injEq]
          exact ⟨fun ⟨m, hm, h1, h2⟩ => by subst h1 h2; omega,
                 fun ⟨⟨hj, hl⟩, hsub⟩ => ⟨j, by omega, rfl, by omega⟩⟩
        rw [← hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_range]; omega
    exact_mod_cast hcard
  simp_rw [← Finset.mul_sum]
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  have hcast : (N + 1 : ℂ)⁻¹ * ((N + 1 - k.natAbs : ℕ) : ℂ) =
      (1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) := by
    have hnat : ((N + 1 - k.natAbs : ℕ) : ℂ) = (N + 1 : ℂ) - ((|k| : ℝ) : ℂ) := by
      rw [Nat.cast_sub (by omega : k.natAbs ≤ N + 1)]
      push_cast; congr 1
      rw [show ((|k| : ℝ) : ℂ) = ((k.natAbs : ℕ) : ℂ) by
        have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact_mod_cast habs]
    rw [hnat, mul_sub, inv_mul_cancel₀ hN, div_eq_inv_mul]; push_cast; ring
  have hcast' : (N + 1 : ℂ)⁻¹ * ((N + 1 - k.natAbs : ℕ) : ℂ) =
      (1 - ((|k| : ℝ) : ℂ) / ((N : ℂ) + 1)) := by
    rw [hcast]; push_cast; rfl
  rw [← mul_assoc, hcast']

lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (t : ℂ) * I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have heq : (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * I)) =
        fun t : ℝ => Complex.exp (((k : ℂ) * I) * (t : ℂ)) := by ext t; congr 1; ring
    rw [heq, integral_exp_mul_complex hc]
    have hdiff : Complex.exp ((k : ℂ) * I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨k, by push_cast; ring⟩
    rw [hdiff, sub_self, zero_div]

lemma integral_fejerKernel (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, fejerKernel N t = 1 := by
  suffices h : ∫ t in (-Real.pi)..Real.pi, (fejerKernel N t : ℂ) = (2 * Real.pi : ℂ) by
    have hre := congrArg Complex.re h
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre
    have hre2 : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    rw [hre2] at hre
    rw [hre, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  simp_rw [fejerKernel_eq_sum]
  have hsum_int : ∫ t in (-Real.pi)..Real.pi,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) *
        Complex.exp ((k : ℂ) * (t : ℂ) * I) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∫ t in (-Real.pi)..Real.pi,
        (1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * I) :=
    intervalIntegral.integral_finsetSum fun k _ =>
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  rw [hsum_int]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (by simp : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N) h

lemma fejerKernel_tail_le (N : ℕ) {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht_lo : δ ≤ |t|) (ht_hi : |t| ≤ Real.pi) :
    fejerKernel N t ≤ (N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2 := by
  unfold fejerKernel
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : ∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (t : ℂ) * I) =
      ∑ j ∈ Finset.range (N + 1), (Complex.exp ((t : ℂ) * I)) ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [← Complex.exp_nat_mul]; congr 1; ring
  have hnorm_sub : ‖1 - Complex.exp ((t : ℂ) * I)‖ = 2 * |Real.sin (t / 2)| := by
    have heq : 1 - Complex.exp ((t : ℂ) * I) =
        Complex.exp (((t / 2 : ℝ) : ℂ) * I) *
        (Complex.exp (((-(t / 2) : ℝ) : ℂ) * I) - Complex.exp (((t / 2 : ℝ) : ℂ) * I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · rw [show ((t / 2 : ℝ) : ℂ) * I + ((-(t / 2) : ℝ) : ℂ) * I = 0 by push_cast; ring,
          Complex.exp_zero]
      · congr 1; push_cast; ring
    rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp (((-(t / 2) : ℝ) : ℂ) * I) -
        Complex.exp (((t / 2 : ℝ) : ℂ) * I) = (-2 * I) * (Real.sin (t / 2) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : ((-(t / 2) : ℝ) : ℂ) * I = -((t / 2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [h1, show ((t / 2 : ℝ) : ℂ) * I = -(-((t / 2 : ℝ) : ℂ) * I) by ring]
      field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring
    rw [hsin, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_ge : Real.sin (δ / 2) ≤ |Real.sin (t / 2)| := by
    have habs : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h ▸ ht_hi]))]
      · rw [abs_of_neg h, show t / 2 = -((-t) / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_of_neg h ▸ ht_hi]))]
    rw [habs]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hne1 : Complex.exp ((t : ℂ) * I) ≠ 1 := fun h => by
    have : ‖1 - Complex.exp ((t : ℂ) * I)‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hnorm_sub] at this; linarith
  rw [hsum, geom_sum_eq hne1, norm_div]
  have hnum : ‖Complex.exp ((t : ℂ) * I) ^ (N + 1) - 1‖ ≤ 2 := by
    calc ‖Complex.exp ((t : ℂ) * I) ^ (N + 1) - 1‖
        ≤ ‖Complex.exp ((t : ℂ) * I) ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : Real.sin (δ / 2) ≤ ‖Complex.exp ((t : ℂ) * I) - 1‖ := by
    rw [norm_sub_rev, hnorm_sub]; linarith
  exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (by norm_num) hnum hsin_pos hden) 2

/-- The `k`-th Fourier coefficient of `f : C(Circle, A)`. -/
noncomputable def fourierCoeff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (k : ℤ) (f : C(Circle, A)) : A :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(k : ℂ) * (θ : ℂ) * I) • f (Circle.exp θ)

/-- The `N`-th Fejér (Cesàro) trigonometric polynomial approximating `f : C(Circle, A)`. -/
noncomputable def fejerApprox {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (N : ℕ) (f : C(Circle, A)) : C(Circle, A) where
  toFun z := ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    ((1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * (z : ℂ) ^ k) • fourierCoeff k f
  continuous_toFun := continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_subtype_val.zpow₀ k fun z =>
      Or.inl (circle_coe_ne_zero z))).smul continuous_const

lemma fejerApprox_conv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (N : ℕ) (f : C(Circle, A)) (θ : ℝ) :
    fejerApprox N f (Circle.exp θ) =
      (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi,
        fejerKernel N t • f (Circle.exp (θ - t)) := by
  let g : ℝ → A := fun s => f (Circle.exp s)
  have hg_cont : Continuous g := f.continuous.comp Circle.exp.continuous
  have hg_per : Function.Periodic g (2 * Real.pi) := fun s => by simp [g, Circle.periodic_exp s]
  have hshift : ∀ k : ℤ,
      ((Circle.exp θ : ℂ) ^ k) • fourierCoeff k f =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
          ∫ t in (-Real.pi)..Real.pi,
            Complex.exp ((k : ℂ) * (t : ℂ) * I) • g (θ - t) := fun k => by
    unfold fourierCoeff
    rw [smul_smul, mul_comm ((Circle.exp θ : ℂ) ^ k), ← smul_smul]
    congr 1
    have hexp_eq : ∀ s : ℝ, (Circle.exp θ : ℂ) ^ k * Complex.exp (-(k : ℂ) * (s : ℂ) * I) =
        Complex.exp ((k : ℂ) * ((θ - s : ℝ) : ℂ) * I) := fun s => by
      change (Complex.exp ((θ : ℂ) * I)) ^ k * Complex.exp (-(k : ℂ) * (s : ℂ) * I) = _
      rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← intervalIntegral.integral_smul]
    simp_rw [smul_smul, hexp_eq]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * I) • g (θ - t))
      (a := -Real.pi) (b := Real.pi) θ
    have hsimp : (fun s : ℝ => Complex.exp ((k : ℂ) * (((θ - s : ℝ) : ℂ)) * I) • g (θ - (θ - s))) =
        fun s : ℝ => Complex.exp ((k : ℂ) * (((θ - s : ℝ) : ℂ)) * I) • g s := by
      ext s; congr 2; ring
    rw [← hsimp, hcomp]
    have hper : Function.Periodic
        (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * I) • g (θ - t)) (2 * Real.pi) := fun t => by
      have h1 : Complex.exp ((k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * I) =
          Complex.exp ((k : ℂ) * (t : ℂ) * I) := by
        rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨k, by push_cast; ring⟩
      have h2 : g (θ - (t + 2 * Real.pi)) = g (θ - t) := by
        rw [show θ - (t + 2 * Real.pi) = (θ - t) - 2 * Real.pi by ring]
        exact hg_per.sub_eq (θ - t)
      dsimp only; rw [h1, h2]
    have heq_int := hper.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
    rw [show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at heq_int
    rw [show θ - -Real.pi = θ + Real.pi by ring]
    exact heq_int
  simp only [fejerApprox, ContinuousMap.coe_mk]
  have hstep : ∀ k : ℤ,
      ((1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * (Circle.exp θ : ℂ) ^ k) • fourierCoeff k f =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
          ((1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) •
            ∫ t in (-Real.pi)..Real.pi,
              Complex.exp ((k : ℂ) * (t : ℂ) * I) • g (θ - t)) := fun k => by
    rw [mul_smul, hshift k, smul_comm]
  rw [show (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * (Circle.exp θ : ℂ) ^ k) • fourierCoeff k f) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) •
          ∫ t in (-Real.pi)..Real.pi,
            Complex.exp ((k : ℂ) * (t : ℂ) * I) • g (θ - t) by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => hstep k]
  rw [show ((2 * Real.pi : ℝ)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul]
  congr 1
  simp_rw [← intervalIntegral.integral_smul, smul_smul]
  have hsum_int : ∫ t in (-Real.pi)..Real.pi,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * I)) • g (θ - t) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∫ t in (-Real.pi)..Real.pi,
        ((1 - (|k| : ℝ) / (N + 1 : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * I)) • g (θ - t) :=
    intervalIntegral.integral_finsetSum fun k _ =>
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).smul
        (hg_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [← hsum_int]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← Finset.sum_smul, ← fejerKernel_eq_sum, Complex.coe_smul]

/-- Uniform approximation of any `f : C(Circle, A)` by Fejér trigonometric polynomials. -/
theorem exists_fejerApprox_norm_lt {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (f : C(Circle, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ‖fejerApprox N f - f‖ < ε := by
  have hg_cont : Continuous (fun s : ℝ => f (Circle.exp s)) :=
    f.continuous.comp Circle.exp.continuous
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg_cont.continuousOn (s := Set.Icc (-(2 * Real.pi)) (2 * Real.pi)))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hdist⟩ := huc (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδπ : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M * (2 / Real.sin (δ / 2)) ^ 2) / (ε / 2))
  refine ⟨N, (ContinuousMap.norm_lt_iff _ hε).mpr fun z => ?_⟩
  rw [← circle_exp_arg z]
  set θ := Complex.arg (z : ℂ)
  have hθ_mem := Complex.arg_mem_Ioc (z : ℂ)
  have hsub : fejerApprox N f (Circle.exp θ) - f (Circle.exp θ) =
      (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi,
        fejerKernel N t • (f (Circle.exp (θ - t)) - f (Circle.exp θ)) := by
    have h1 : (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi,
        fejerKernel N t • f (Circle.exp θ) = f (Circle.exp θ) := by
      rw [intervalIntegral.integral_smul_const, smul_smul, integral_fejerKernel, one_smul]
    have hci1 : IntervalIntegrable (fun t => fejerKernel N t • f (Circle.exp (θ - t)))
        volume (-Real.pi) Real.pi :=
      ((continuous_fejerKernel N).smul (hg_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hci2 : IntervalIntegrable (fun t => fejerKernel N t • f (Circle.exp θ))
        volume (-Real.pi) Real.pi :=
      ((continuous_fejerKernel N).smul continuous_const).intervalIntegrable _ _
    rw [fejerApprox_conv]
    conv_lhs => rw [← h1]
    rw [← smul_sub, ← intervalIntegral.integral_sub hci1 hci2]
    congr 1; exact intervalIntegral.integral_congr fun t _ => (smul_sub _ _ _).symm
  rw [ContinuousMap.sub_apply, hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hbd : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      ‖fejerKernel N t • (f (Circle.exp (θ - t)) - f (Circle.exp θ))‖ ≤
        (ε / 2) * fejerKernel N t + 2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2) :=
    fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg (fejerKernel_nonneg N t)]
      by_cases hsmall : |t| < δ
      · have hθ_in : θ ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi) :=
          ⟨by linarith [hθ_mem.1, Real.pi_pos], by linarith [hθ_mem.2, Real.pi_pos]⟩
        have hθt_in : θ - t ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi) :=
          ⟨by linarith [hθ_mem.1, (abs_lt.mp hsmall).2, hδπ],
           by linarith [hθ_mem.2, (abs_lt.mp hsmall).1, hδπ]⟩
        have hf_lt : ‖f (Circle.exp (θ - t)) - f (Circle.exp θ)‖ ≤ ε / 2 := by
          have := hdist (θ - t) hθt_in θ hθ_in
            (by simpa [Real.dist_eq] using lt_of_lt_of_le hsmall (min_le_left _ _))
          rw [dist_eq_norm] at this; exact this.le
        have h1 : fejerKernel N t * ‖f (Circle.exp (θ - t)) - f (Circle.exp θ)‖ ≤
            (ε / 2) * fejerKernel N t := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf_lt (fejerKernel_nonneg N t)
        have h2 : 0 ≤ 2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2) := by positivity
        linarith
      · push Not at hsmall
        have hht : |t| ≤ Real.pi := abs_le.mpr ht
        have hf_bd : ‖f (Circle.exp (θ - t)) - f (Circle.exp θ)‖ ≤ 2 * M := by
          calc ‖f (Circle.exp (θ - t)) - f (Circle.exp θ)‖
              ≤ ‖f (Circle.exp (θ - t))‖ + ‖f (Circle.exp θ)‖ := norm_sub_le _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (ContinuousMap.norm_coe_le_norm f _)
                (ContinuousMap.norm_coe_le_norm f _)
            _ ≤ 2 * M := by linarith
        have hK_bd := fejerKernel_tail_le N hδ hδπ hsmall hht
        have h2 : fejerKernel N t * ‖f (Circle.exp (θ - t)) - f (Circle.exp θ)‖ ≤
            2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2) := by
          calc fejerKernel N t * ‖f (Circle.exp (θ - t)) - f (Circle.exp θ)‖
              ≤ ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2) * (2 * M) :=
                mul_le_mul hK_bd hf_bd (norm_nonneg _) (by positivity)
            _ = _ := mul_comm _ _
        have h1 : 0 ≤ (ε / 2) * fejerKernel N t :=
          mul_nonneg (half_pos hε).le (fejerKernel_nonneg N t)
        linarith
  have hint_le : ‖∫ t in (-Real.pi)..Real.pi,
      fejerKernel N t • (f (Circle.exp (θ - t)) - f (Circle.exp θ))‖ ≤
      ∫ t in (-Real.pi)..Real.pi,
        ((ε / 2) * fejerKernel N t + 2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2)) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (Eventually.of_forall fun t ht => hbd t ⟨ht.1.le, ht.2⟩)
      (((continuous_const.mul (continuous_fejerKernel N)).add continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add
      (f := fun t => (ε / 2) * fejerKernel N t)
      (g := fun _ => 2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2))
      ((continuous_const.mul (continuous_fejerKernel N)).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∫ t in (-Real.pi)..Real.pi,
        fejerKernel N t • (f (Circle.exp (θ - t)) - f (Circle.exp θ))‖
      ≤ (2 * Real.pi)⁻¹ * (((ε / 2) * ∫ t in (-Real.pi)..Real.pi, fejerKernel N t) +
          (Real.pi - -Real.pi) * (2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ε / 2 + 2 * M * ((N + 1 : ℝ)⁻¹ * (2 / Real.sin (δ / 2)) ^ 2) := by
        rw [mul_add, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (ε / 2), mul_assoc,
          integral_fejerKernel, mul_one]
        congr 1
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc,
          inv_mul_cancel₀ hpi_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by
        gcongr
        have hN1 : (2 * M * (2 / Real.sin (δ / 2)) ^ 2) / (ε / 2) < (N + 1 : ℝ) := by linarith
        have hposN : 0 < (N + 1 : ℝ) := by positivity
        have := (div_lt_iff₀ (half_pos hε)).mp hN1
        rw [mul_left_comm, ← div_eq_inv_mul, div_lt_iff₀ hposN]; linarith
    _ = ε := add_halves ε

/-- Evaluate a polynomial `∑_{m=0}^d z^m a_m` at `z : ℂ`. -/
def polyEval {A : Type*} [Ring A] [Algebra ℂ A] {n d : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : Mat n A :=
  ∑ m : Fin (d + 1), (z ^ m.val) • a m

/-- Evaluate a Laurent polynomial `∑_{m=0}^{2d} z^{m - d} a_m` as a loop `Mat n C(Circle, A)`. -/
noncomputable def laurentLoop {A : Type*} [CStarAlgebra A] {n d : ℕ}
    (a : Fin (2 * d + 1) → Mat n A) : Mat n C(Circle, A) :=
  Matrix.of fun i j =>
    { toFun := fun z => ∑ m : Fin (2 * d + 1), ((z : ℂ) ^ ((m.val : ℤ) - d)) • a m i j
      continuous_toFun := continuous_finsetSum _ fun m _ =>
        (continuous_subtype_val.zpow₀ ((m.val : ℤ) - d) fun z =>
          Or.inl (circle_coe_ne_zero z)).smul continuous_const }

lemma polyEval_eq_zpow_mul_laurentLoop {A : Type*} [CStarAlgebra A] {n d : ℕ}
    (a : Fin (2 * d + 1) → Mat n A) (z : Circle) :
    polyEval (n := n) a (z : ℂ) = ((z : ℂ) ^ d) • evalMat z (laurentLoop a) := by
  ext i j
  simp only [polyEval, Matrix.sum_apply, Matrix.smul_apply, evalMat, mapMat_apply]
  change ∑ m : Fin (2 * d + 1), (z : ℂ) ^ m.val • a m i j =
    (z : ℂ) ^ d • ∑ m : Fin (2 * d + 1), ((z : ℂ) ^ ((m.val : ℤ) - d)) • a m i j
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul]; congr 1
  rw [← zpow_natCast (z : ℂ) d, ← zpow_add₀ (circle_coe_ne_zero z), ← zpow_natCast (z : ℂ) m.val]
  congr 1; omega

/-- Pad a Laurent polynomial of degree `d` with zeros to any larger degree `D ≥ d`. -/
def padLaurent {A : Type*} [Zero A] {n d D : ℕ} (h : d ≤ D)
    (a : Fin (2 * d + 1) → Mat n A) : Fin (2 * D + 1) → Mat n A :=
  fun m =>
    if hm : D - d ≤ m.val ∧ m.val ≤ D + d then
      a ⟨m.val - (D - d), by omega⟩
    else 0

lemma laurentLoop_padLaurent {A : Type*} [CStarAlgebra A] {n d D : ℕ} (h : d ≤ D)
    (a : Fin (2 * d + 1) → Mat n A) :
    laurentLoop (padLaurent h a) = laurentLoop a := by
  ext i j z
  simp only [laurentLoop, Matrix.of_apply, ContinuousMap.coe_mk]
  let emb : Fin (2 * d + 1) → Fin (2 * D + 1) := fun m => ⟨m.val + (D - d), by omega⟩
  have hzero : ∀ m' : Fin (2 * D + 1), m' ∉ Finset.univ.image emb →
      ((z : ℂ) ^ ((m'.val : ℤ) - D)) • padLaurent h a m' i j = 0 := fun m' hm' => by
    have hnot : ¬(D - d ≤ m'.val ∧ m'.val ≤ D + d) := fun ⟨h1, h2⟩ =>
      hm' (Finset.mem_image.mpr ⟨⟨m'.val - (D - d), by omega⟩, Finset.mem_univ _,
        Fin.ext (show m'.val - (D - d) + (D - d) = m'.val by omega)⟩)
    dsimp only [padLaurent]; rw [dite_eq_right hnot, Matrix.zero_apply, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun m' _ hm' => hzero m' hm'),
    Finset.sum_image (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [emb] at this; omega))]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmem : D - d ≤ (emb m).val ∧ (emb m).val ≤ D + d := by dsimp [emb]; omega
  have h1 : ((m.val + (D - d) : ℕ) : ℤ) - D = (m.val : ℤ) - d := by omega
  have hfin : (⟨m.val + (D - d) - (D - d), by omega⟩ : Fin (2 * d + 1)) = m :=
    Fin.ext (by dsimp only; omega)
  have hpad : padLaurent h a (emb m) = a m := by
    dsimp only [padLaurent]; rw [dite_eq_left hmem]; exact congrArg a hfin
  rw [hpad]; dsimp only [emb]; rw [h1]

/-- Entrywise Fejér approximation yields a Laurent polynomial close in every entry. -/
theorem exists_laurent_approx {A : Type*} [CStarAlgebra A]
    {n : ℕ} (g : Mat n C(Circle, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (a : Fin (2 * d + 1) → Mat n A),
      ∀ i j, ‖laurentLoop a i j - g i j‖ < ε := by
  choose N hN using fun (p : Fin n × Fin n) => exists_fejerApprox_norm_lt (g p.1 p.2) hε
  let d : ℕ := Finset.univ.sup N
  let a : Fin (2 * d + 1) → Mat n A := fun m => Matrix.of fun i j =>
    let k : ℤ := (m.val : ℤ) - d
    if k ∈ Finset.Icc (-(N (i, j) : ℤ)) (N (i, j)) then
      (1 - (|k| : ℝ) / (N (i, j) + 1 : ℝ) : ℂ) • fourierCoeff k (g i j)
    else 0
  have hlaur : laurentLoop a = Matrix.of fun i j => fejerApprox (N (i, j)) (g i j) := by
    ext i j z
    simp only [laurentLoop, Matrix.of_apply, ContinuousMap.coe_mk, fejerApprox]
    have hle : N (i, j) ≤ d := Finset.le_sup (Finset.mem_univ (i, j))
    let T : Finset ℤ := Finset.Icc (-(N (i, j) : ℤ)) (N (i, j))
    let emb : ℤ → Fin (2 * d + 1) := fun k =>
      if hk : k ∈ T then ⟨(k + d).toNat, by have := Finset.mem_Icc.mp hk; omega⟩
      else ⟨0, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ (T.image emb)) (fun m _ hm => by
      have hnot : ((m.val : ℤ) - d) ∉ T := fun hmem =>
        hm (Finset.mem_image.mpr ⟨(m.val : ℤ) - d, hmem, by
          have hmem' := Finset.mem_Icc.mp hmem
          show emb ((m.val : ℤ) - d) = m
          rw [show emb ((m.val : ℤ) - d) = ⟨(((m.val : ℤ) - d) + d).toNat, by omega⟩ from
            dite_eq_left hmem]
          exact Fin.ext (by dsimp only; omega)⟩)
      dsimp only [a, Matrix.of_apply]; rw [ite_eq_right hnot, smul_zero])]
    rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => by
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      have hv1 : (emb k₁).val = (k₁ + d).toNat := by
        rw [show emb k₁ = ⟨(k₁ + d).toNat, by omega⟩ from dite_eq_left hk₁]
      have hv2 : (emb k₂).val = (k₂ + d).toNat := by
        rw [show emb k₂ = ⟨(k₂ + d).toNat, by omega⟩ from dite_eq_left hk₂]
      have := congrArg Fin.val heq
      omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_b := Finset.mem_Icc.mp hk
    have hemb : emb k = ⟨(k + d).toNat, by omega⟩ := dite_eq_left hk
    rw [hemb]
    have hk_val : (((k + d).toNat : ℤ) - d) = k := by omega
    dsimp only [a, Matrix.of_apply]
    rw [hk_val, ite_eq_left hk, smul_smul, mul_comm]
  refine ⟨d, a, fun i j => ?_⟩
  rw [hlaur, Matrix.of_apply]; exact hN (i, j)

end Fejer

/-! ### Section 4: Companion linearization of matrix polynomials -/

section Linearization

/-- Block matrix of `(d + 1) × (d + 1)` blocks of size `n × n`. -/
abbrev BMat (d n : ℕ) (A : Type*) := Matrix (Fin (d + 1)) (Fin (d + 1)) (Mat n A)

/-- Flatten a `(d + 1) × (d + 1)` block matrix of `n × n` matrices to `Mat ((d + 1) * n) A`. -/
def unblock {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {d n : ℕ} :
    BMat d n A →⋆ₐ[ℂ] Mat ((d + 1) * n) A where
  toFun M := Matrix.of fun p q =>
    let rp := finProdFinEquiv.symm p
    let rq := finProdFinEquiv.symm q
    M rp.1 rq.1 rp.2 rq.2
  map_one' := by
    ext p q
    simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
        fun he => h (finProdFinEquiv.symm.injective he)
      by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
      · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
          fun he => hne (Prod.ext h1 he)
        rw [ite_eq_right h, ite_eq_left h1, Matrix.one_apply_ne h2]
      · rw [ite_eq_right h, ite_eq_right h1]; rfl
  map_mul' M N := by
    ext p q
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp]
    rw [Fintype.sum_prod_type]
    simp [Matrix.sum_apply, Matrix.mul_apply]
  map_zero' := by ext p q; rfl
  map_add' _ _ := by ext p q; rfl
  map_star' M := by
    ext p q; rfl
  commutes' c := by
    ext p q
    simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
        fun he => h (finProdFinEquiv.symm.injective he)
      by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
      · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
          fun he => hne (Prod.ext h1 he)
        rw [ite_eq_right h, ite_eq_left h1, Matrix.one_apply_ne h2]
      · rw [ite_eq_right h, ite_eq_right h1, Matrix.zero_apply]

/-- Unflatten a matrix in `Mat ((d + 1) * n) A` back to `BMat d n A`. -/
def reblock {A : Type*} {d n : ℕ} (M : Mat ((d + 1) * n) A) : BMat d n A :=
  Matrix.of fun r c => Matrix.of fun i j => M (finProdFinEquiv (r, i)) (finProdFinEquiv (c, j))

lemma unblock_reblock {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {d n : ℕ}
    (M : Mat ((d + 1) * n) A) : unblock (reblock M) = M := by
  ext p q
  change M (finProdFinEquiv (finProdFinEquiv.symm p)) (finProdFinEquiv (finProdFinEquiv.symm q)) = M p q
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `unblock` as a `StarAlgEquiv`. -/
def unblockEquiv {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {d n : ℕ} :
    BMat d n A ≃⋆ₐ[ℂ] Mat ((d + 1) * n) A :=
  { unblock with
    invFun := reblock
    left_inv := fun M => by ext r c i j; dsimp [unblock, reblock]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    right_inv := unblock_reblock
    map_smul' := fun c M => by ext p q; rfl }

lemma continuous_unblock {A : Type*} [CStarAlgebra A] {d n : ℕ} :
    Continuous (unblock (A := A) (d := d) (n := n)) := by
  change Continuous fun (M : BMat d n A) (p : Fin ((d + 1) * n)) (q : Fin ((d + 1) * n)) =>
    M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
  refine continuous_pi fun p => continuous_pi fun q => ?_
  exact (continuous_apply _).comp ((continuous_apply _).comp
    ((continuous_apply _).comp (continuous_apply _)))

/-- The block-diagonal matrix `diag(p, q)` inside `BMat d n A`. -/
def linDiagBlock {A : Type*} [Ring A] (d n : ℕ) (p : Mat n A) (q : Mat n A) : BMat d n A :=
  Matrix.of fun r c =>
    if r.val = 0 ∧ c.val = 0 then p
    else if 1 ≤ r.val ∧ r = c then q
    else 0

lemma unblock_linDiagBlock_one {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {d n : ℕ} (p : Mat n A) :
    unblock (linDiagBlock d n p 1) =
      castMat (show n + d * n = (d + 1) * n by ring) (diagSum p (1 : Mat (d * n) A)) := by
  ext x y
  set rx := finProdFinEquiv.symm x
  set ry := finProdFinEquiv.symm y
  have hsum : (d + 1) * n = n + d * n := by ring
  have hx : x.val = rx.1.val * n + rx.2.val := by
    change x.val = (x.val / n) * n + x.val % n
    rw [mul_comm (x.val / n) n, Nat.div_add_mod]
  have hy : y.val = ry.1.val * n + ry.2.val := by
    change y.val = (y.val / n) * n + y.val % n
    rw [mul_comm (y.val / n) n, Nat.div_add_mod]
  have hL_eq : unblock (linDiagBlock d n p 1) x y = linDiagBlock d n p 1 rx.1 ry.1 rx.2 ry.2 := rfl
  rw [hL_eq, castMat_apply]
  by_cases hrx : rx.1.val = 0 <;> by_cases hry : ry.1.val = 0
  · have hcx : finCongr hsum x = Fin.castAdd (d * n) rx.2 := by
      apply Fin.ext; change x.val = rx.2.val; rw [hx, hrx, zero_mul, zero_add]
    have hcy : finCongr hsum y = Fin.castAdd (d * n) ry.2 := by
      apply Fin.ext; change y.val = ry.2.val; rw [hy, hry, zero_mul, zero_add]
    rw [hcx, hcy, diagSum_apply_castAdd]
    simp [linDiagBlock, show rx.1 = 0 from Fin.ext hrx, show ry.1 = 0 from Fin.ext hry]
  · have hcx : finCongr hsum x = Fin.castAdd (d * n) rx.2 := by
      apply Fin.ext; change x.val = rx.2.val; rw [hx, hrx, zero_mul, zero_add]
    have hny : n ≤ y.val := by rw [hy]; nlinarith [Nat.pos_of_ne_zero hry]
    have hylt : y.val < n + d * n := hsum ▸ y.isLt
    have hcy : finCongr hsum y = Fin.natAdd n ⟨y.val - n, by omega⟩ := by
      apply Fin.ext; change y.val = n + (y.val - n); omega
    rw [hcx, hcy, diagSum_apply_castAdd_natAdd]
    simp [linDiagBlock, show rx.1 = 0 from Fin.ext hrx,
      show ry.1 ≠ 0 from fun h => hry (by rw [h]; rfl)]
  · have hnx : n ≤ x.val := by rw [hx]; nlinarith [Nat.pos_of_ne_zero hrx]
    have hxlt : x.val < n + d * n := hsum ▸ x.isLt
    have hcx : finCongr hsum x = Fin.natAdd n ⟨x.val - n, by omega⟩ := by
      apply Fin.ext; change x.val = n + (x.val - n); omega
    have hcy : finCongr hsum y = Fin.castAdd (d * n) ry.2 := by
      apply Fin.ext; change y.val = ry.2.val; rw [hy, hry, zero_mul, zero_add]
    rw [hcx, hcy, diagSum_apply_natAdd_castAdd]
    simp [linDiagBlock, show rx.1 ≠ 0 from fun h => hrx (by rw [h]; rfl),
      show ry.1 = 0 from Fin.ext hry]
  · have hnx : n ≤ x.val := by rw [hx]; nlinarith [Nat.pos_of_ne_zero hrx]
    have hny : n ≤ y.val := by rw [hy]; nlinarith [Nat.pos_of_ne_zero hry]
    have hxlt : x.val < n + d * n := hsum ▸ x.isLt
    have hylt : y.val < n + d * n := hsum ▸ y.isLt
    have hcx : finCongr hsum x = Fin.natAdd n ⟨x.val - n, by omega⟩ := by
      apply Fin.ext; change x.val = n + (x.val - n); omega
    have hcy : finCongr hsum y = Fin.natAdd n ⟨y.val - n, by omega⟩ := by
      apply Fin.ext; change y.val = n + (y.val - n); omega
    rw [hcx, hcy, diagSum_apply_natAdd]
    have hiff : (x.val - n = y.val - n) ↔ (rx.1 = ry.1 ∧ rx.2 = ry.2) := by
      constructor
      · intro h
        have hxy : x = y := Fin.ext (by omega)
        have hsym := congrArg finProdFinEquiv.symm hxy
        exact ⟨congrArg Prod.fst hsym, congrArg Prod.snd hsym⟩
      · rintro ⟨h1, h2⟩
        have hxy : x = y := finProdFinEquiv.symm.injective (Prod.ext h1 h2)
        rw [hxy]
    simp only [linDiagBlock, Matrix.of_apply, hrx, false_and, ↓reduceIte,
      show 1 ≤ rx.1.val by omega, true_and, Matrix.one_apply, Fin.ext_iff]
    by_cases h1 : rx.1 = ry.1 <;> by_cases h2 : rx.2 = ry.2
    · rw [ite_eq_left (congrArg Fin.val h1), Matrix.one_apply, ite_eq_left h2,
        ite_eq_left (hiff.mpr ⟨h1, h2⟩)]
    · rw [ite_eq_left (congrArg Fin.val h1), Matrix.one_apply, ite_eq_right h2,
        ite_eq_right (fun h => h2 (hiff.mp h).2)]
    · rw [ite_eq_right (fun hv => h1 (Fin.ext hv)), Matrix.zero_apply,
        ite_eq_right (fun h => h1 (hiff.mp h).1)]
    · rw [ite_eq_right (fun hv => h1 (Fin.ext hv)), Matrix.zero_apply,
        ite_eq_right (fun h => h1 (hiff.mp h).1)]

/-- Constant part `A` of the companion pencil `L(a)(z) = A + z B`. -/
def linA {A : Type*} [Ring A] {d n : ℕ} (a : Fin (d + 1) → Mat n A) : BMat d n A :=
  Matrix.of fun r c =>
    if r.val = 0 then a c
    else if r = c then 1 else 0

/-- Linear coefficient `B` of the companion pencil `L(a)(z) = A + z B`. -/
def linB {A : Type*} [Ring A] (d n : ℕ) : BMat d n A :=
  Matrix.of fun r c =>
    if r.val ≠ 0 ∧ c.val + 1 = r.val then -(1 : Mat n A) else 0

/-- Companion linear pencil `linPolyB a z = linA a + z • linB d n`. -/
def linPolyB {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : BMat d n A :=
  linA a + z • linB d n

/-- Loop matrix `z ↦ unblock (linPolyB a z)` in `Mat ((d + 1) * n) C(Circle, A)`. -/
noncomputable def linPolyLoop {A : Type*} [CStarAlgebra A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) : Mat ((d + 1) * n) C(Circle, A) :=
  Matrix.of fun p q =>
    { toFun := fun z => unblock (linPolyB a (z : ℂ)) p q
      continuous_toFun := by
        have h : Continuous fun z : Circle => linPolyB a (z : ℂ) :=
          continuous_const.add (continuous_subtype_val.smul continuous_const)
        exact (continuous_apply q).comp ((continuous_apply p).comp (continuous_unblock.comp h)) }

/-- Polynomial matrix as a loop in `Mat n C(Circle, A)`. -/
noncomputable def polyLoop {A : Type*} [CStarAlgebra A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) : Mat n C(Circle, A) :=
  Matrix.of fun i j =>
    { toFun := fun z => polyEval a (z : ℂ) i j
      continuous_toFun := by
        have h : Continuous fun z : Circle => polyEval a (z : ℂ) :=
          continuous_finsetSum _ fun m _ =>
            (continuous_subtype_val.pow m.val).smul continuous_const
        exact (continuous_apply j).comp ((continuous_apply i).comp h) }

/-- Tail polynomial `p_k(z) = ∑_{j=k}^d z^{j-k} a_j`. -/
def polyTail {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (k : Fin (d + 1)) (z : ℂ) : Mat n A :=
  ∑ j : Fin (d + 1), if k.val ≤ j.val then (z ^ (j.val - k.val)) • a j else 0

lemma polyTail_zero {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : polyTail a 0 z = polyEval a z := by
  simp [polyTail, polyEval]

lemma polyTail_last {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : polyTail a ⟨d, by omega⟩ z = a ⟨d, by omega⟩ := by
  unfold polyTail
  rw [Finset.sum_eq_single ⟨d, by omega⟩]
  · simp
  · intro j _ hj
    have hlt : j.val < d := by have := j.isLt; have : j.val ≠ d := fun h => hj (Fin.ext h); omega
    simp [Nat.not_le_of_lt hlt]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma polyTail_step {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (k : Fin (d + 1)) (hk : k.val < d) (z : ℂ) :
    polyTail a k z = a k + z • polyTail a ⟨k.val + 1, by omega⟩ z := by
  unfold polyTail
  rw [Finset.smul_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h1 : (if k.val ≤ k.val then z ^ (k.val - k.val) • a k else 0) = a k := by simp
  have h2 : z • (if k.val + 1 ≤ k.val then z ^ (k.val - (k.val + 1)) • a k else 0) = 0 := by simp
  rw [h1, h2, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
  by_cases hkj : k.val ≤ j.val
  · have hkj1 : k.val + 1 ≤ j.val := by
      have : j.val ≠ k.val := fun h => hne (Fin.ext h); omega
    rw [ite_eq_left hkj, ite_eq_left hkj1, smul_smul, ← pow_succ']
    congr 2; dsimp only; omega
  · have hkj1 : ¬(k.val + 1 ≤ j.val) := by omega
    rw [ite_eq_right hkj, ite_eq_right hkj1, smul_zero]

/-- Strictly upper row-0 nilpotent matrix `N₁` with `N₁² = 0`. -/
def linN1 {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : BMat d n A :=
  Matrix.of fun r c => if r.val = 0 ∧ 1 ≤ c.val then -polyTail a c z else 0

lemma linN1_mul_self {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : linN1 a z * linN1 a z = 0 := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val = 0
  · simp [linN1, hk]
  · have hkz : k ≠ 0 := fun h => hk (by rw [h]; rfl)
    simp [linN1, hkz]

/-- Strictly lower col-0 nilpotent matrix `N_R` with `N_R² = 0`. -/
def linNR {A : Type*} [Ring A] [Algebra ℂ A] (d n : ℕ) (z : ℂ) : BMat d n A :=
  Matrix.of fun r c => if c.val = 0 ∧ 1 ≤ r.val then (z ^ r.val) • (1 : Mat n A) else 0

lemma linNR_mul_self {A : Type*} [Ring A] [Algebra ℂ A] (d n : ℕ) (z : ℂ) :
    linNR (A := A) d n z * linNR d n z = 0 := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val = 0
  · simp [linNR, hk]
  · have hkz : k ≠ 0 := fun h => hk (by rw [h]; rfl)
    simp [linNR, hkz]

/-- Subdiagonal shift `S` on blocks `1..d`. -/
def linS {A : Type*} [Ring A] (d n : ℕ) : BMat d n A :=
  Matrix.of fun r c => if 1 ≤ c.val ∧ c.val + 1 = r.val then (1 : Mat n A) else 0

lemma linS_pow_zero_of_lt {A : Type*} [Ring A] (d n : ℕ) :
    ∀ k : ℕ, ∀ r c : Fin (d + 1), r.val < c.val + k → (linS (A := A) d n ^ k) r c = 0
  | 0, r, c, h => by
      simp only [pow_zero, Matrix.one_apply]
      rw [ite_eq_right (fun he => by subst he; omega)]
  | k + 1, r, c, h => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : 1 ≤ c.val ∧ c.val + 1 = m.val
      · have hzero := linS_pow_zero_of_lt (A := A) d n k r m (by omega)
        rw [hzero, zero_mul]
      · simp [linS, hm]

lemma linS_pow_succ_d {A : Type*} [Ring A] (d n : ℕ) :
    linS (A := A) d n ^ (d + 1) = 0 :=
  Matrix.ext fun r c => linS_pow_zero_of_lt d n (d + 1) r c (by have := r.isLt; omega)

lemma isUnit_one_sub_smul_linS {A : Type*} [Ring A] [Algebra ℂ A] (d n : ℕ) (w : ℂ) :
    IsUnit ((1 : BMat d n A) - w • linS d n) := by
  let S : BMat d n A := linS d n
  let inv : BMat d n A := ∑ k ∈ Finset.range (d + 1), (w ^ k) • S ^ k
  have hsmul_pow : ∀ m : ℕ, (w • S) ^ m = (w ^ m) • S ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, pow_succ, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm w (w ^ m),
          ← pow_succ, ← pow_succ]
  have hpow : (w • S) ^ (d + 1) = 0 := by
    rw [hsmul_pow, linS_pow_succ_d, smul_zero]
  have htel : ∀ m : ℕ, ((1 : BMat d n A) - w • S) *
      (∑ k ∈ Finset.range m, (w ^ k) • S ^ k) = 1 - (w • S) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, ← hsmul_pow, sub_mul, one_mul, pow_succ']
        abel
  have htel' : ∀ m : ℕ, (∑ k ∈ Finset.range m, (w ^ k) • S ^ k) *
      ((1 : BMat d n A) - w • S) = 1 - (w • S) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, ← hsmul_pow, mul_sub, mul_one, pow_succ]
        abel
  exact isUnit_iff_exists.mpr ⟨inv, by rw [htel, hpow, sub_zero], by rw [htel', hpow, sub_zero]⟩

lemma linE1_mul_linPolyB_mul_linR {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) :
    ((1 : BMat d n A) + linN1 a z) * linPolyB a z * ((1 : BMat d n A) + linNR d n z) =
      linDiagBlock d n (polyEval a z) 1 - z • linS d n := by
  have hL : ∀ r c : Fin (d + 1), linPolyB a z r c =
      if r.val = 0 then a c
      else if r = c then 1
      else if c.val + 1 = r.val then -(z • (1 : Mat n A))
      else 0 := fun r c => by
    simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
    by_cases hr : r.val = 0
    · simp [hr]
    · by_cases hrc : r = c
      · simp [hrc]
      · by_cases hsub : c.val + 1 = r.val
        · simp [hr, hrc, hsub]
        · simp [hr, hrc, hsub]
  have hE1L : ∀ r c : Fin (d + 1), (((1 : BMat d n A) + linN1 a z) * linPolyB a z) r c =
      if r.val = 0 then if c.val = 0 then polyEval a z else 0
      else linPolyB a z r c := fun r c => by
    rw [Matrix.mul_apply]
    by_cases hr : r.val = 0
    · have hrb : r = 0 := Fin.ext hr
      subst hrb
      simp only [Fin.val_zero, ↓reduceIte]
      have hterm : ∀ k : Fin (d + 1),
          ((1 : BMat d n A) + linN1 a z) 0 k * linPolyB a z k c =
            (if k = 0 then linPolyB a z k c else 0) +
            (if 1 ≤ k.val then (-polyTail a k z) * linPolyB a z k c else 0) := fun k => by
        simp [Matrix.add_apply, Matrix.one_apply, linN1, add_mul, eq_comm]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (d + 1)),
        ite_eq_left (Finset.mem_univ _), hL 0 c]
      simp only [Fin.val_zero, ↓reduceIte]
      by_cases hc : c.val = 0
      · have hcb : c = 0 := Fin.ext hc; subst hcb
        simp only [Fin.val_zero, ↓reduceIte]
        by_cases hd : d = 0
        · subst hd
          have hsum0 : (∑ k : Fin 1, if 1 ≤ k.val then (-polyTail a k z) * linPolyB a z k 0 else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp
          rw [hsum0, add_zero, polyEval, Fin.sum_univ_one]; simp
        · let k1 : Fin (d + 1) := ⟨1, by omega⟩
          rw [Finset.sum_eq_single k1]
          · simp only [k1, show 1 ≤ 1 by omega, ↓reduceIte]
            rw [hL k1 0, ite_eq_right (by simp [k1]),
              ite_eq_right (fun h => by have := congrArg Fin.val h; simp [k1] at this),
              ite_eq_left (by simp [k1]), neg_mul_neg, mul_smul_comm, mul_one,
              ← polyTail_zero, polyTail_step a 0 (by omega) z]; rfl
          · intro k _ hk
            by_cases hk1 : 1 ≤ k.val
            · rw [ite_eq_left hk1, hL k 0, ite_eq_right (by omega),
                ite_eq_right (fun h => by have := congrArg Fin.val h; simp at this; omega),
                ite_eq_right (fun h => hk (Fin.ext (by simp [k1]; omega))), mul_zero]
            · simp [hk1]
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hc]
        by_cases hcd : c.val = d
        · rw [Finset.sum_eq_single c]
          · rw [ite_eq_left (by omega), hL c c, ite_eq_right hc, ite_eq_left rfl, mul_one]
            have : polyTail a c z = a c := by
              have hceq : c = ⟨d, by omega⟩ := Fin.ext hcd
              rw [hceq]; exact polyTail_last a z
            rw [this, add_neg_cancel]
          · intro k _ hk
            by_cases hk1 : 1 ≤ k.val
            · have hne_sub : c.val + 1 ≠ k.val := by have := k.isLt; omega
              rw [ite_eq_left hk1, hL k c, ite_eq_right (by omega), ite_eq_right hk,
                ite_eq_right hne_sub, mul_zero]
            · simp [hk1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hclt : c.val < d := by have := c.isLt; omega
          let c1 : Fin (d + 1) := ⟨c.val + 1, by omega⟩
          have hpair : (∑ k : Fin (d + 1), if 1 ≤ k.val then (-polyTail a k z) * linPolyB a z k c else 0) =
              (-polyTail a c z) * linPolyB a z c c + (-polyTail a c1 z) * linPolyB a z c1 c := by
            rw [← Finset.sum_subset (s₁ := {c, c1}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp [c1] at this)]
              rw [ite_eq_left (by omega), ite_eq_left (by simp [c1])]
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              by_cases hk1 : 1 ≤ k.val
              · rw [ite_eq_left hk1, hL k c, ite_eq_right (by omega), ite_eq_right hk.1,
                  ite_eq_right (fun h => hk.2 (Fin.ext (by simp [c1]; omega))), mul_zero]
              · simp [hk1]
          rw [hpair, hL c c, ite_eq_right hc, ite_eq_left rfl, mul_one,
            hL c1 c, ite_eq_right (by simp [c1]),
            ite_eq_right (fun h => by have := congrArg Fin.val h; simp [c1] at this),
            ite_eq_left (by simp [c1]), neg_mul_neg, mul_smul_comm, mul_one, polyTail_step a c hclt z]
          abel
    · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
      rw [ite_eq_right hr, Finset.sum_eq_single r]
      · simp [Matrix.add_apply, linN1, hrz]
      · intro k _ hk; simp [Matrix.add_apply, linN1, hrz, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply]
  by_cases hc : c.val = 0
  · have hcb : c = 0 := Fin.ext hc; subst hcb
    by_cases hr : r.val = 0
    · have hrb : r = 0 := Fin.ext hr; subst hrb
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · rw [hE1L 0 0]; simp only [Fin.val_zero, ↓reduceIte]
        simp [Matrix.add_apply, linNR, linDiagBlock, linS]
      · intro k _ hk
        rw [hE1L 0 k]; simp only [Fin.val_zero, ↓reduceIte,
          show k.val ≠ 0 from fun h => hk (Fin.ext h), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
      let rprev : Fin (d + 1) := ⟨r.val - 1, by have := r.isLt; omega⟩
      have hpair : (∑ k : Fin (d + 1), (((1 : BMat d n A) + linN1 a z) * linPolyB a z) r k *
            ((1 : BMat d n A) + linNR (A := A) d n z) k 0) =
          linPolyB a z r r * ((z ^ r.val) • 1) +
          linPolyB a z r rprev * ((z ^ rprev.val) • 1) := by
        have hne_rr : r ≠ rprev := fun h => by have := congrArg Fin.val h; simp [rprev] at this; omega
        rw [← Finset.sum_subset (s₁ := {r, rprev}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne_rr, hE1L r r, ite_eq_right hr, hE1L r rprev, ite_eq_right hr]
          have hkr : ((1 : BMat d n A) + linNR (A := A) d n z) r 0 = (z ^ r.val) • 1 := by
            simp [Matrix.add_apply, linNR, hrz, show 1 ≤ r.val by omega]
          have hkrp : ((1 : BMat d n A) + linNR (A := A) d n z) rprev 0 = (z ^ rprev.val) • 1 := by
            by_cases hr1 : r.val = 1
            · have : rprev = 0 := Fin.ext (by simp [rprev, hr1])
              simp [Matrix.add_apply, linNR, this, rprev, hr1]
            · have : rprev ≠ 0 := fun h => by have := congrArg Fin.val h; simp [rprev] at this; omega
              simp [Matrix.add_apply, linNR, this, show 1 ≤ rprev.val by simp [rprev]; omega]
          rw [hkr, hkrp]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hE1L r k, ite_eq_right hr, hL r k, ite_eq_right hr, ite_eq_right (Ne.symm hk.1),
            ite_eq_right (fun h => hk.2 (Fin.ext (by simp [rprev]; omega))), zero_mul]
      rw [hpair, hL r r, ite_eq_right hr, ite_eq_left rfl, one_mul,
        hL r rprev, ite_eq_right hr, ite_eq_right (fun h => by have := congrArg Fin.val h; simp [rprev] at this; omega),
        ite_eq_left (by simp [rprev]; omega), neg_mul, smul_mul_smul_comm, one_mul, ← pow_succ']
      rw [show rprev.val + 1 = r.val by simp [rprev]; omega, add_neg_cancel]
      simp [linDiagBlock, hrz, linS]
  · have hcz : c ≠ 0 := fun h => hc (by rw [h]; rfl)
    rw [Finset.sum_eq_single c]
    · simp only [Matrix.add_apply, Matrix.one_apply, linNR, Matrix.of_apply, hc, false_and,
        ↓reduceIte, add_zero, mul_one]
      rw [hE1L r c]
      by_cases hr : r.val = 0
      · have hrb : r = 0 := Fin.ext hr; subst hrb
        simp [linDiagBlock, linS, hcz]
      · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
        rw [ite_eq_right hr, hL r c, ite_eq_right hr]
        by_cases hrc : r = c
        · subst hrc; simp [linDiagBlock, linS, hrz, show 1 ≤ r.val by omega]
        · by_cases hsub : c.val + 1 = r.val
          · simp [linDiagBlock, hrz, hrc, linS, hsub, show 1 ≤ c.val by omega]
          · simp [linDiagBlock, hrz, hrc, linS, hsub]
    · intro k _ hk
      simp [Matrix.add_apply, linNR, hcz, hk]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma isUnit_linPolyB_iff {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) :
    IsUnit (linPolyB a z) ↔ IsUnit (polyEval a z) := by
  have hE1 : IsUnit ((1 : BMat d n A) + linN1 a z) :=
    isUnit_iff_exists.mpr ⟨1 - linN1 a z,
      by simp only [mul_sub, add_mul, one_mul, mul_one, linN1_mul_self, add_zero, add_sub_cancel_right],
      by simp only [sub_mul, mul_add, one_mul, mul_one, linN1_mul_self, sub_zero, sub_add_cancel]⟩
  have hR : IsUnit ((1 : BMat d n A) + linNR d n z) :=
    isUnit_iff_exists.mpr ⟨1 - linNR d n z,
      by simp only [mul_sub, add_mul, one_mul, mul_one, linNR_mul_self, add_zero, add_sub_cancel_right],
      by simp only [sub_mul, mul_add, one_mul, mul_one, linNR_mul_self, sub_zero, sub_add_cancel]⟩
  have hS : IsUnit ((1 : BMat d n A) - z • linS d n) := isUnit_one_sub_smul_linS d n z
  have hfac : ((1 : BMat d n A) + linN1 a z) * linPolyB a z * ((1 : BMat d n A) + linNR d n z) =
      linDiagBlock d n (polyEval a z) 1 * ((1 : BMat d n A) - z • linS d n) := by
    rw [linE1_mul_linPolyB_mul_linR]
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply]
    by_cases hr : r.val = 0
    · have hrb : r = 0 := Fin.ext hr; subst hrb
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp [linDiagBlock, linS, Matrix.one_apply, eq_comm]
      · intro k _ hk; simp [linDiagBlock, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
      rw [Finset.sum_eq_single r]
      · simp [linDiagBlock, hrz, show 1 ≤ r.val by omega, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      · intro k _ hk; simp [linDiagBlock, hrz, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdiag_iff : IsUnit (linDiagBlock d n (polyEval a z) 1) ↔ IsUnit (polyEval a z) := by
    constructor
    · intro h
      obtain ⟨M, hM1, hM2⟩ := isUnit_iff_exists.mp h
      refine isUnit_iff_exists.mpr ⟨M 0 0, ?_, ?_⟩
      · have := congrFun (congrFun hM1 0) 0
        rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (d + 1))] at this
        · simpa [linDiagBlock] using this
        · intro k _ hk; simp [linDiagBlock, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have := congrFun (congrFun hM2 0) 0
        rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (d + 1))] at this
        · simpa [linDiagBlock] using this
        · intro k _ hk; simp [linDiagBlock, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro h
      obtain ⟨v, hv1, hv2⟩ := isUnit_iff_exists.mp h
      refine isUnit_iff_exists.mpr ⟨linDiagBlock d n v 1, ?_, ?_⟩
      · refine Matrix.ext fun r c => ?_; rw [Matrix.mul_apply]
        by_cases hr : r.val = 0
        · have hrb : r = 0 := Fin.ext hr; subst hrb
          rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · simp [linDiagBlock, hv1, Matrix.one_apply, eq_comm]
          · intro k _ hk; simp [linDiagBlock, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
          rw [Finset.sum_eq_single r]
          · simp [linDiagBlock, hrz, show 1 ≤ r.val by omega, Matrix.one_apply]
          · intro k _ hk; simp [linDiagBlock, hrz, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
      · refine Matrix.ext fun r c => ?_; rw [Matrix.mul_apply]
        by_cases hr : r.val = 0
        · have hrb : r = 0 := Fin.ext hr; subst hrb
          rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · simp [linDiagBlock, hv2, Matrix.one_apply, eq_comm]
          · intro k _ hk; simp [linDiagBlock, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
          rw [Finset.sum_eq_single r]
          · simp [linDiagBlock, hrz, show 1 ≤ r.val by omega, Matrix.one_apply]
          · intro k _ hk; simp [linDiagBlock, hrz, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hdiag_iff]
  constructor
  · intro h
    have hprod : IsUnit (linDiagBlock d n (polyEval a z) 1 * ((1 : BMat d n A) - z • linS d n)) :=
      hfac ▸ (hE1.mul h).mul hR
    have hEq : linDiagBlock d n (polyEval a z) 1 =
        (linDiagBlock d n (polyEval a z) 1 * ((1 : BMat d n A) - z • linS d n)) *
          (hS.unit⁻¹ : (BMat d n A)ˣ).val := by
      rw [mul_assoc]
      have : ((1 : BMat d n A) - z • linS d n) * (hS.unit⁻¹ : (BMat d n A)ˣ).val = 1 :=
        hS.unit.mul_inv
      rw [this, mul_one]
    rw [hEq]; exact hprod.mul hS.unit⁻¹.isUnit
  · intro h
    have hprod : IsUnit (((1 : BMat d n A) + linN1 a z) * linPolyB a z * ((1 : BMat d n A) + linNR d n z)) :=
      hfac.symm ▸ h.mul hS
    have hEq : linPolyB a z = (hE1.unit⁻¹ : (BMat d n A)ˣ).val *
        (((1 : BMat d n A) + linN1 a z) * linPolyB a z * ((1 : BMat d n A) + linNR d n z)) *
        (hR.unit⁻¹ : (BMat d n A)ˣ).val := by
      simp only [mul_assoc]
      have hRi : ((1 : BMat d n A) + linNR d n z) * (hR.unit⁻¹ : (BMat d n A)ˣ).val = 1 :=
        hR.unit.mul_inv
      have hEi : (hE1.unit⁻¹ : (BMat d n A)ˣ).val * ((1 : BMat d n A) + linN1 a z) = 1 :=
        hE1.unit.inv_mul
      rw [hRi, mul_one, ← mul_assoc, hEi, one_mul]
    rw [hEq]; exact (hE1.unit⁻¹.isUnit.mul hprod).mul hR.unit⁻¹.isUnit

end Linearization

/-! ### Section 5: Cauchy spectral idempotent and linearization homotopy -/

section SpectralIdempotent

private lemma circleIntegrable_of_cont {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → R} (hf : ContinuousOn f (sphere c r)) :
    CircleIntegrable f c r :=
  (show ContinuousOn f (sphere c |r|) by rwa [abs_of_nonneg hr]).circleIntegrable'

private lemma circleIntegral_const_mul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {c : ℂ} {r : ℝ} (a : R) {f : ℂ → R} (hf : CircleIntegrable f c r) :
    (∮ z in C(c, r), a * f z) = a * ∮ z in C(c, r), f z := by
  let L : R →L[ℂ] R := ContinuousLinearMap.mulLeftRight ℂ R a 1
  have hL : ∀ x : R, L x = a * x := fun x => by simp [L]
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral, L.map_smul, hL] at h ⊢
  exact h

private lemma circleIntegral_mul_const {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {c : ℂ} {r : ℝ} (b : R) {f : ℂ → R} (hf : CircleIntegrable f c r) :
    (∮ z in C(c, r), f z * b) = (∮ z in C(c, r), f z) * b := by
  let L : R →L[ℂ] R := ContinuousLinearMap.mulLeftRight ℂ R 1 b
  have hL : ∀ x : R, L x = x * b := fun x => by simp [L]
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral, L.map_smul, hL] at h ⊢
  exact h

private lemma circleIntegral_map_clm {R S : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (L : R →L[ℂ] S) {c : ℂ} {r : ℝ} {f : ℂ → R} (hf : CircleIntegrable f c r) :
    L (∮ z in C(c, r), f z) = ∮ z in C(c, r), L (f z) := by
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral, L.map_smul] at h ⊢
  exact h.symm

private lemma circleIntegral_eq_zero_of_eq_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (f : ℂ → R) (h : ∀ z ∈ sphere c r, f z = 0) :
    (∮ z in C(c, r), f z) = 0 := by
  rw [circleIntegral.integral_congr hr h]; simp [circleIntegral]

private lemma circleIntegral_inv_sub_smul_const {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {c w : ℂ} {r : ℝ} (hw : w ∈ ball c r) (a : R) :
    (∮ z in C(c, r), (z - w)⁻¹ • a) = (2 * Real.pi * I : ℂ) • a := by
  rw [circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball hw]

private lemma circleIntegral_const_unit {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (a : R) :
    (∮ _ in C(0, 1), a) = 0 := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ (fun _ : ℂ => a) z :=
    fun _ _ => differentiableAt_const a
  exact circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
    Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ball_subset_closedBall hz.1))

private lemma continuousOn_circleIntegral_of_compact {X R : Type*}
    [PseudoMetricSpace X] [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {K : Set X} (hK : IsCompact K) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {F : X → ℂ → R} (hF : ContinuousOn (Function.uncurry F) (K ×ˢ sphere c r)) :
    ContinuousOn (fun x => ∮ z in C(c, r), F x z) K := by
  have huc : UniformContinuousOn (Function.uncurry F) (K ×ˢ sphere c r) :=
    (hK.prod (isCompact_sphere c r)).uniformContinuousOn_of_continuous hF
  refine Metric.continuousOn_iff.mpr fun x₀ hx₀ ε hε => ?_
  have hden : 0 < 2 * Real.pi * r + 1 := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * Real.pi * r + 1))
    (div_pos hε hden)
  refine ⟨δ, hδ, fun x hx hdist => ?_⟩
  have hcx : CircleIntegrable (F x) c r :=
    circleIntegrable_of_cont hr (hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz => ⟨hx, hz⟩)
  have hcx₀ : CircleIntegrable (F x₀) c r :=
    circleIntegrable_of_cont hr (hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz => ⟨hx₀, hz⟩)
  rw [dist_eq_norm, ← circleIntegral.integral_sub hcx hcx₀]
  have hbound : ∀ z ∈ sphere c r, ‖F x z - F x₀ z‖ ≤ ε / (2 * Real.pi * r + 1) := fun z hz => by
    have hd : dist (x, z) (x₀, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    rw [← dist_eq_norm]; exact (hδF (x, z) ⟨hx, hz⟩ (x₀, z) ⟨hx₀, hz⟩ hd).le
  calc ‖∮ z in C(c, r), (F x z - F x₀ z)‖
      ≤ 2 * Real.pi * r * (ε / (2 * Real.pi * r + 1)) :=
        circleIntegral.norm_integral_le_of_norm_le_const hr hbound
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith

private lemma circleIntegral_swap {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {F : ℂ → ℂ → R}
    (hF : ContinuousOn (Function.uncurry F) (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :
    (∮ z in C(c₁, r₁), ∮ ζ in C(c₂, r₂), F z ζ) =
      ∮ ζ in C(c₂, r₂), ∮ z in C(c₁, r₁), F z ζ := by
  unfold circleIntegral
  have hcont_g : Continuous fun p : ℝ × ℝ =>
      deriv (circleMap c₁ r₁) p.1 • deriv (circleMap c₂ r₂) p.2 •
        F (circleMap c₁ r₁ p.1) (circleMap c₂ r₂ p.2) := by
    have hd1 : Continuous fun θ : ℝ => deriv (circleMap c₁ r₁) θ := by
      have : ∀ θ, deriv (circleMap c₁ r₁) θ = circleMap 0 r₁ θ * I := deriv_circleMap c₁ r₁
      simp_rw [this]; exact (continuous_circleMap 0 r₁).mul continuous_const
    have hd2 : Continuous fun φ : ℝ => deriv (circleMap c₂ r₂) φ := by
      have : ∀ φ, deriv (circleMap c₂ r₂) φ = circleMap 0 r₂ φ * I := deriv_circleMap c₂ r₂
      simp_rw [this]; exact (continuous_circleMap 0 r₂).mul continuous_const
    have hf_comp : Continuous fun p : ℝ × ℝ => F (circleMap c₁ r₁ p.1) (circleMap c₂ r₂ p.2) :=
      hF.comp_continuous
        (((continuous_circleMap c₁ r₁).comp continuous_fst).prodMk
          ((continuous_circleMap c₂ r₂).comp continuous_snd))
        fun p => ⟨circleMap_mem_sphere c₁ hr₁ p.1, circleMap_mem_sphere c₂ hr₂ p.2⟩
    exact (hd1.comp continuous_fst).smul ((hd2.comp continuous_snd).smul hf_comp)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint : Integrable (Function.uncurry fun θ φ : ℝ =>
      deriv (circleMap c₁ r₁) θ • deriv (circleMap c₂ r₂) φ •
        F (circleMap c₁ r₁ θ) (circleMap c₂ r₂ φ))
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.uIoc 0 (2 * Real.pi)))) := by
    have hcomp : IsCompact (Set.uIcc 0 (2 * Real.pi) ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      isCompact_uIcc.prod isCompact_uIcc
    have hon : IntegrableOn (Function.uncurry fun θ φ : ℝ =>
        deriv (circleMap c₁ r₁) θ • deriv (circleMap c₂ r₂) φ •
          F (circleMap c₁ r₁ θ) (circleMap c₂ r₂ φ))
        (Set.uIcc 0 (2 * Real.pi) ×ˢ Set.uIcc 0 (2 * Real.pi)) (volume.prod volume) :=
      hcont_g.continuousOn.integrableOn_compact hcomp
    rw [IntegrableOn, ← Measure.prod_restrict] at hon
    exact hon.mono_measure (Measure.prod_mono
      (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
      (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl))
  calc
    ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c₁ r₁) θ •
        ∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c₂ r₂) φ •
          F (circleMap c₁ r₁ θ) (circleMap c₂ r₂ φ)
      = ∫ θ in (0 : ℝ)..2 * Real.pi,
          ∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c₁ r₁) θ •
            deriv (circleMap c₂ r₂) φ • F (circleMap c₁ r₁ θ) (circleMap c₂ r₂ φ) :=
          intervalIntegral.integral_congr fun θ _ => (intervalIntegral.integral_smul _ _).symm
    _ = ∫ φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c₁ r₁) θ •
            deriv (circleMap c₂ r₂) φ • F (circleMap c₁ r₁ θ) (circleMap c₂ r₂ φ) := by
          have hswap := intervalIntegral_integral_swap hint
          simp only [← intervalIntegral.integral_of_le h2pi, Set.uIoc_of_le h2pi] at hswap
          simpa only [Set.uIoc_of_le h2pi, ← intervalIntegral.integral_of_le h2pi] using hswap
    _ = ∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c₂ r₂) φ •
          ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c₁ r₁) θ •
            F (circleMap c₁ r₁ θ) (circleMap c₂ r₂ φ) := by
          refine intervalIntegral.integral_congr fun φ _ => ?_
          rw [← intervalIntegral.integral_smul]
          exact intervalIntegral.integral_congr fun θ _ => smul_comm _ _ _

/-- Resolvent `R(z) = (a + z • b)⁻¹` of a linear pencil in a Banach algebra. -/
noncomputable def pencilRes {R : Type*} [Ring R] [Algebra ℂ R] (a b : R) (z : ℂ) : R :=
  Ring.inverse (a + z • b)

/-- Cauchy spectral idempotent `P = (2πi)⁻¹ ∮_{|z|=1} (a + z b)⁻¹ b dz`. -/
noncomputable def pencilProj {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (a b : R) : R :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), pencilRes a b z * b

/-- Dual Cauchy spectral idempotent `Q = (2πi)⁻¹ ∮_{|z|=1} b (a + z b)⁻¹ dz`. -/
noncomputable def pencilQ {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (a b : R) : R :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), b * pencilRes a b z

private lemma isUnit_inv_val_eq_ringInverse {R : Type*} [MonoidWithZero R] {x : R} (hx : IsUnit x) :
    (hx.unit⁻¹ : Rˣ).val = Ring.inverse x := by
  have h : Ring.inverse (hx.unit : R) = (hx.unit⁻¹ : Rˣ).val := Ring.inverse_unit hx.unit
  rw [hx.unit_spec] at h
  exact h.symm

private lemma isUnit_mul_inv_val {R : Type*} [MonoidWithZero R] {x : R} (hx : IsUnit x) :
    x * (hx.unit⁻¹ : Rˣ).val = 1 := by
  simpa only [hx.unit_spec] using hx.unit.mul_inv

private lemma isUnit_inv_val_mul {R : Type*} [MonoidWithZero R] {x : R} (hx : IsUnit x) :
    (hx.unit⁻¹ : Rˣ).val * x = 1 := by
  simpa only [hx.unit_spec] using hx.unit.inv_mul

lemma hasDerivAt_pencilRes {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} {z : ℂ} (hz : IsUnit (a + z • b)) :
    HasDerivAt (pencilRes a b) (-(pencilRes a b z * b * pencilRes a b z)) z := by
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ R (hz.unit⁻¹ : Rˣ) (hz.unit⁻¹ : Rˣ))
      (a + z • b) := hasFDerivAt_ringInverse hz.unit
  have hg : HasDerivAt (fun w : ℂ => a + w • b) b z := by
    simpa using ((hasDerivAt_id z).smul_const b).const_add a
  have hcomp := hf.comp_hasDerivAt z hg
  have hinv : (hz.unit⁻¹ : Rˣ).val = pencilRes a b z := isUnit_inv_val_eq_ringInverse hz
  refine hcomp.congr_deriv ?_
  change -((hz.unit⁻¹ : Rˣ).val * b * (hz.unit⁻¹ : Rˣ).val) = -(pencilRes a b z * b * pencilRes a b z)
  rw [hinv]

lemma differentiableAt_pencilRes {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} {z : ℂ} (hz : IsUnit (a + z • b)) : DifferentiableAt ℂ (pencilRes a b) z :=
  (hasDerivAt_pencilRes hz).differentiableAt

lemma exists_annulus_isUnit {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b) := by
  have hopen : IsOpen {z : ℂ | IsUnit (a + z • b)} :=
    Units.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hsub : sphere (0 : ℂ) 1 ⊆ {z : ℂ | IsUnit (a + z • b)} :=
    fun z hz => h z (by simpa [mem_sphere] using hz)
  obtain ⟨ε, hεpos, hε⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hopen hsub
  refine ⟨min ε (1 / 4), lt_min hεpos (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun z hlo hhi => ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith [min_le_right ε (1 / 4)]
  let w : ℂ := ((‖z‖ : ℝ)⁻¹ : ℂ) * z
  have hw_mem : w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [w, norm_inv, Complex.norm_real, inv_mul_cancel₀ hz_pos.ne']
  have hdist : dist z w ≤ ε := by
    rw [dist_eq_norm]
    have hzw : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by simp [w, sub_mul]
    rw [hzw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖ - 1| := by
      rw [← abs_of_pos hz_pos, ← abs_mul, sub_mul, one_mul, abs_of_pos hz_pos,
        inv_mul_cancel₀ hz_pos.ne']
    rw [this]
    have hle : |‖z‖ - 1| ≤ min ε (1 / 4) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact hle.trans (min_le_left _ _)
  exact hε (mem_cthickening_of_dist_le z w ε (sphere (0 : ℂ) 1) hw_mem hdist)

lemma pencilRes_mul_pencil {R : Type*} [Ring R] [Algebra ℂ R]
    {a b : R} {z : ℂ} (hz : IsUnit (a + z • b)) :
    pencilRes a b z * (a + z • b) = 1 ∧ (a + z • b) * pencilRes a b z = 1 := by
  have hinv : pencilRes a b z = (hz.unit⁻¹ : Rˣ).val := (isUnit_inv_val_eq_ringInverse hz).symm
  rw [hinv]
  exact ⟨isUnit_inv_val_mul hz, isUnit_mul_inv_val hz⟩

lemma pencilRes_mul_b_mul_pencilRes {R : Type*} [Ring R] [Algebra ℂ R]
    {a b : R} {z ζ : ℂ} (hz : IsUnit (a + z • b)) (hζ : IsUnit (a + ζ • b)) (hne : ζ ≠ z) :
    pencilRes a b z * b * pencilRes a b ζ = (ζ - z)⁻¹ • (pencilRes a b z - pencilRes a b ζ) := by
  have hdiff : (a + ζ • b) - (a + z • b) = (ζ - z) • b := by rw [sub_smul]; abel
  have hmul : pencilRes a b z - pencilRes a b ζ =
      (ζ - z) • (pencilRes a b z * b * pencilRes a b ζ) := by
    have h1 := (pencilRes_mul_pencil hz).1
    have h2 := (pencilRes_mul_pencil hζ).2
    calc pencilRes a b z - pencilRes a b ζ
        = pencilRes a b z * ((a + ζ • b) * pencilRes a b ζ) -
            (pencilRes a b z * (a + z • b)) * pencilRes a b ζ := by rw [h1, h2, mul_one, one_mul]
      _ = pencilRes a b z * ((a + ζ • b) - (a + z • b)) * pencilRes a b ζ := by
            simp only [mul_sub, sub_mul, mul_assoc]
      _ = pencilRes a b z * ((ζ - z) • b) * pencilRes a b ζ := by rw [hdiff]
      _ = (ζ - z) • (pencilRes a b z * b * pencilRes a b ζ) := by
            rw [mul_smul_comm, smul_mul_assoc]
  rw [hmul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private lemma circleIntegral_pencilRes_radius {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {a b : R} {δ r₁ r₂ : ℝ} (hδ : δ < 1 / 2)
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b))
    (hr1 : 1 - δ ≤ r₁) (hle : r₁ ≤ r₂) (hr2 : r₂ ≤ 1 + δ) :
    (∮ z in C(0, r₂), pencilRes a b z * b) = ∮ z in C(0, r₁), pencilRes a b z * b := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁,
      DifferentiableAt ℂ (fun w => pencilRes a b w * b) z := fun z hz => by
    have hnorm_le : ‖z‖ ≤ r₂ := by simpa [mem_closedBall] using hz.1
    have hnorm_ge : r₁ ≤ ‖z‖ := by simpa [mem_ball, not_lt] using hz.2
    exact (differentiableAt_pencilRes (hunit z (hr1.trans hnorm_ge) (hnorm_le.trans hr2))).mul_const b
  exact circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) hle
    Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z ⟨ball_subset_closedBall hz.1.1, fun hb => hz.1.2 (ball_subset_closedBall hb)⟩)

private lemma circleIntegral_b_pencilRes_radius {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {a b : R} {δ r₁ r₂ : ℝ} (hδ : δ < 1 / 2)
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b))
    (hr1 : 1 - δ ≤ r₁) (hle : r₁ ≤ r₂) (hr2 : r₂ ≤ 1 + δ) :
    (∮ z in C(0, r₂), b * pencilRes a b z) = ∮ z in C(0, r₁), b * pencilRes a b z := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁,
      DifferentiableAt ℂ (fun w => b * pencilRes a b w) z := fun z hz => by
    have hnorm_le : ‖z‖ ≤ r₂ := by simpa [mem_closedBall] using hz.1
    have hnorm_ge : r₁ ≤ ‖z‖ := by simpa [mem_ball, not_lt] using hz.2
    exact (differentiableAt_pencilRes (hunit z (hr1.trans hnorm_ge) (hnorm_le.trans hr2))).const_mul b
  exact circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) hle
    Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z ⟨ball_subset_closedBall hz.1.1, fun hb => hz.1.2 (ball_subset_closedBall hb)⟩)

private lemma continuousOn_pencilRes_sphere {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {a b : R} {δ r : ℝ}
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b))
    (h1 : 1 - δ ≤ r) (h2 : r ≤ 1 + δ) : ContinuousOn (pencilRes a b) (sphere (0 : ℂ) r) :=
  fun z hz => by
    have hn : ‖z‖ = r := by simpa [mem_sphere] using hz
    exact (differentiableAt_pencilRes (hunit z (hn ▸ h1) (hn ▸ h2))).continuousAt.continuousWithinAt

private lemma pencil_idem_aux {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b))
    (f : ℂ → R)
    (hres : ∀ z ζ : ℂ, IsUnit (a + z • b) → IsUnit (a + ζ • b) → ζ ≠ z →
      f z * f ζ = (ζ - z)⁻¹ • (f z - f ζ))
    (hcont : ∀ r δ : ℝ, (∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b)) →
      1 - δ ≤ r → r ≤ 1 + δ → ContinuousOn f (sphere (0 : ℂ) r))
    (hrad : ∀ δ r₁ r₂ : ℝ, δ < 1 / 2 →
      (∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b)) →
      1 - δ ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 + δ →
      (∮ z in C(0, r₂), f z) = ∮ z in C(0, r₁), f z) :
    ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), f z) *
      ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), f z) =
    (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), f z := by
  obtain ⟨δ, hδpos, hδlt, hunit⟩ := exists_annulus_isUnit h
  set r₂ : ℝ := 1 + δ / 2 with hr₂
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hcont1 : ContinuousOn f (sphere (0 : ℂ) 1) := hcont 1 δ hunit (by linarith) (by linarith)
  have hcont2 : ContinuousOn f (sphere (0 : ℂ) r₂) := hcont r₂ δ hunit (by linarith) (by linarith)
  have hrad' : (∮ ζ in C(0, r₂), f ζ) = ∮ ζ in C(0, 1), f ζ :=
    hrad δ 1 r₂ hδlt hunit (by linarith) (by linarith) (by linarith)
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, ∀ ζ ∈ sphere (0 : ℂ) r₂, ζ - z ≠ 0 := fun z hz ζ hζ h0 => by
    have h1 : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have h2 : ‖ζ‖ = r₂ := by simpa [mem_sphere] using hζ
    have := sub_eq_zero.mp h0; subst this; linarith
  have hpair_cont1 : ContinuousOn (Function.uncurry fun z ζ : ℂ => (ζ - z)⁻¹ • f z)
      (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) r₂) :=
    ((continuousOn_snd.sub continuousOn_fst).inv₀ fun p hp => hne p.1 hp.1 p.2 hp.2).smul
      (hcont1.comp continuousOn_fst fun p hp => hp.1)
  have hpair_cont2 : ContinuousOn (Function.uncurry fun z ζ : ℂ => (ζ - z)⁻¹ • f ζ)
      (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) r₂) :=
    ((continuousOn_snd.sub continuousOn_fst).inv₀ fun p hp => hne p.1 hp.1 p.2 hp.2).smul
      (hcont2.comp continuousOn_snd fun p hp => hp.2)
  have ho1 : CircleIntegrable (fun z => ∮ ζ in C(0, r₂), (ζ - z)⁻¹ • f z) 0 1 :=
    circleIntegrable_of_cont (by norm_num)
      (continuousOn_circleIntegral_of_compact (isCompact_sphere 0 1) (by linarith) hpair_cont1)
  have ho2 : CircleIntegrable (fun z => ∮ ζ in C(0, r₂), (ζ - z)⁻¹ • f ζ) 0 1 :=
    circleIntegrable_of_cont (by norm_num)
      (continuousOn_circleIntegral_of_compact (isCompact_sphere 0 1) (by linarith) hpair_cont2)
  have hdbl : (∮ z in C(0, 1), f z) * (∮ ζ in C(0, r₂), f ζ) =
      (2 * Real.pi * I : ℂ) • ∮ z in C(0, 1), f z := by
    rw [← circleIntegral_mul_const _ (circleIntegrable_of_cont (by norm_num) hcont1)]
    calc
      (∮ z in C(0, 1), f z * ∮ ζ in C(0, r₂), f ζ)
        = ∮ z in C(0, 1), ∮ ζ in C(0, r₂), f z * f ζ :=
            circleIntegral.integral_congr (by norm_num) fun z _ =>
              (circleIntegral_const_mul (f z) (circleIntegrable_of_cont (by linarith) hcont2)).symm
      _ = ∮ z in C(0, 1), ∮ ζ in C(0, r₂), ((ζ - z)⁻¹ • f z - (ζ - z)⁻¹ • f ζ) := by
            refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
            refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
            have h1 : ‖z‖ = 1 := by simpa [mem_sphere] using hz
            have h2 : ‖ζ‖ = r₂ := by simpa [mem_sphere] using hζ
            rw [hres z ζ (hunit z (by linarith) (by linarith))
              (hunit ζ (by linarith) (by linarith)) (sub_ne_zero.mp (hne z hz ζ hζ)), smul_sub]
      _ = (∮ z in C(0, 1), ∮ ζ in C(0, r₂), (ζ - z)⁻¹ • f z) -
          (∮ z in C(0, 1), ∮ ζ in C(0, r₂), (ζ - z)⁻¹ • f ζ) := by
            rw [← circleIntegral.integral_sub ho1 ho2]
            refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
            exact circleIntegral.integral_sub
              (circleIntegrable_of_cont (by linarith)
                (hpair_cont1.comp (continuousOn_const.prodMk continuousOn_id) fun ζ hζ => ⟨hz, hζ⟩))
              (circleIntegrable_of_cont (by linarith)
                (hpair_cont2.comp (continuousOn_const.prodMk continuousOn_id) fun ζ hζ => ⟨hz, hζ⟩))
      _ = (2 * Real.pi * I : ℂ) • ∮ z in C(0, 1), f z := by
            have hT1 : (∮ z in C(0, 1), ∮ ζ in C(0, r₂), (ζ - z)⁻¹ • f z) =
                (2 * Real.pi * I : ℂ) • ∮ z in C(0, 1), f z := by
              rw [← circleIntegral.integral_smul]
              refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
              have h1 : ‖z‖ = 1 := by simpa [mem_sphere] using hz
              have hmem : z ∈ ball (0 : ℂ) r₂ := by rw [mem_ball_zero_iff]; linarith
              exact circleIntegral_inv_sub_smul_const hmem (f z)
            have hT2 : (∮ z in C(0, 1), ∮ ζ in C(0, r₂), (ζ - z)⁻¹ • f ζ) = 0 := by
              rw [circleIntegral_swap (by norm_num) (by linarith) hpair_cont2]
              refine circleIntegral_eq_zero_of_eq_zero (by linarith) _ fun ζ hζ => ?_
              have h2 : ‖ζ‖ = r₂ := by simpa [mem_sphere] using hζ
              have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
                  DifferentiableAt ℂ (fun w => (ζ - w)⁻¹ • f ζ) z := fun z hz => by
                have h1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
                have hnz : ζ - z ≠ 0 := fun h0 => by
                  have := sub_eq_zero.mp h0; subst this; linarith
                exact (((differentiableAt_const ζ).sub differentiableAt_id).inv hnz).smul_const (f ζ)
              exact circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
                Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
                (fun z hz => hd z (ball_subset_closedBall hz.1))
            rw [hT1, hT2, sub_zero]
  have hmul_eq : ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), f z) *
      ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), f z) =
      ((2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹) •
        ((∮ z in C(0, 1), f z) * ∮ ζ in C(0, r₂), f ζ) := by
    rw [hrad', smul_mul_smul_comm]
  rw [hmul_eq, hdbl, smul_smul]
  have : (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I : ℂ) =
      (2 * Real.pi * I : ℂ)⁻¹ := by field_simp [h2pi]
  rw [this]

lemma pencilProj_idem {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b)) :
    pencilProj a b * pencilProj a b = pencilProj a b :=
  pencil_idem_aux h (fun z => pencilRes a b z * b)
    (fun z ζ hz hζ hne => by
      calc (pencilRes a b z * b) * (pencilRes a b ζ * b)
          = (pencilRes a b z * b * pencilRes a b ζ) * b := by simp only [mul_assoc]
        _ = (ζ - z)⁻¹ • (pencilRes a b z - pencilRes a b ζ) * b := by
              rw [pencilRes_mul_b_mul_pencilRes hz hζ hne]
        _ = (ζ - z)⁻¹ • (pencilRes a b z * b - pencilRes a b ζ * b) := by
              rw [smul_mul_assoc, sub_mul])
    (fun _ _ hu h1 h2 => (continuousOn_pencilRes_sphere hu h1 h2).mul continuousOn_const)
    (fun _ _ _ hδ hu h1 hle h2 => circleIntegral_pencilRes_radius hδ hu h1 hle h2)

lemma pencilQ_idem {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b)) :
    pencilQ a b * pencilQ a b = pencilQ a b :=
  pencil_idem_aux h (fun z => b * pencilRes a b z)
    (fun z ζ hz hζ hne => by
      calc (b * pencilRes a b z) * (b * pencilRes a b ζ)
          = b * (pencilRes a b z * b * pencilRes a b ζ) := by simp only [mul_assoc]
        _ = b * ((ζ - z)⁻¹ • (pencilRes a b z - pencilRes a b ζ)) := by
              rw [pencilRes_mul_b_mul_pencilRes hz hζ hne]
        _ = (ζ - z)⁻¹ • (b * pencilRes a b z - b * pencilRes a b ζ) := by
              rw [mul_smul_comm, mul_sub])
    (fun _ _ hu h1 h2 => continuousOn_const.mul (continuousOn_pencilRes_sphere hu h1 h2))
    (fun _ _ _ hδ hu h1 hle h2 => circleIntegral_b_pencilRes_radius hδ hu h1 hle h2)

lemma b_mul_pencilProj {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b)) :
    b * pencilProj a b = pencilQ a b * b := by
  obtain ⟨δ, hδpos, _, hunit⟩ := exists_annulus_isUnit h
  have hcont : ContinuousOn (pencilRes a b) (sphere (0 : ℂ) 1) :=
    continuousOn_pencilRes_sphere hunit (by linarith) (by linarith)
  simp only [pencilProj, pencilQ, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [← circleIntegral_const_mul b (f := fun z => pencilRes a b z * b)
      (circleIntegrable_of_cont (by norm_num) (hcont.mul continuousOn_const)),
    ← circleIntegral_mul_const b (f := fun z => b * pencilRes a b z)
      (circleIntegrable_of_cont (by norm_num) (continuousOn_const.mul hcont))]
  exact circleIntegral.integral_congr (by norm_num) fun z _ => by simp only [mul_assoc]

lemma a_mul_pencilProj {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b)) :
    a * pencilProj a b = pencilQ a b * a := by
  obtain ⟨δ, hδpos, _, hunit⟩ := exists_annulus_isUnit h
  have hcont : ContinuousOn (pencilRes a b) (sphere (0 : ℂ) 1) :=
    continuousOn_pencilRes_sphere hunit (by linarith) (by linarith)
  simp only [pencilProj, pencilQ, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [← circleIntegral_const_mul a (f := fun z => pencilRes a b z * b)
      (circleIntegrable_of_cont (by norm_num) (hcont.mul continuousOn_const)),
    ← circleIntegral_mul_const a (f := fun z => b * pencilRes a b z)
      (circleIntegrable_of_cont (by norm_num) (continuousOn_const.mul hcont))]
  refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
  have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hu := hunit z (by linarith) (by linarith)
  have ⟨h1, h2⟩ := pencilRes_mul_pencil hu
  have ha1 : a * pencilRes a b z = 1 - z • (b * pencilRes a b z) := by
    have := congrArg (fun x => x - z • (b * pencilRes a b z)) h2
    simp only [add_mul, smul_mul_assoc, add_sub_cancel_right] at this
    exact this
  have ha2 : pencilRes a b z * a = 1 - z • (pencilRes a b z * b) := by
    have := congrArg (fun x => x - z • (pencilRes a b z * b)) h1
    simp only [mul_add, mul_smul_comm, add_sub_cancel_right] at this
    exact this
  calc a * (pencilRes a b z * b) = (a * pencilRes a b z) * b := (mul_assoc _ _ _).symm
    _ = (1 - z • (b * pencilRes a b z)) * b := by rw [ha1]
    _ = b * (1 - z • (pencilRes a b z * b)) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = b * (pencilRes a b z * a) := by rw [← ha2]
    _ = b * pencilRes a b z * a := (mul_assoc _ _ _).symm

/-- Outer Cauchy kernel `S₋(w) = (2πi)⁻¹ ∮_{|ζ|=r₂} (ζ - w)⁻¹ R(ζ) dζ`. -/
noncomputable def pencilSMinus {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (a b : R) (r₂ : ℝ) (w : ℂ) : R :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(0, r₂), (ζ - w)⁻¹ • pencilRes a b ζ

/-- Inner Cauchy kernel `T₊(t, z) = (2πi)⁻¹ ∮_{|ζ|=r₀} (z - t ζ)⁻¹ R(ζ) dζ`. -/
noncomputable def pencilTPlus {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (a b : R) (r₀ : ℝ) (t : ℝ) (z : ℂ) : R :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(0, r₀), (z - (t : ℂ) * ζ)⁻¹ • pencilRes a b ζ

lemma pencilSMinus_mul_pencil {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < 1 / 2)
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b))
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    pencilSMinus a b (1 + δ / 2) w * (a + w • b) = 1 - pencilProj a b ∧
    (a + w • b) * pencilSMinus a b (1 + δ / 2) w = 1 - pencilQ a b := by
  set r₂ : ℝ := 1 + δ / 2 with hr₂
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hc2 := continuousOn_pencilRes_sphere hunit (r := r₂) (by linarith) (by linarith)
  have hnw : ∀ ζ ∈ sphere (0 : ℂ) r₂, ζ - w ≠ 0 := fun ζ hζ h0 => by
    have : ‖ζ‖ = r₂ := by simpa [mem_sphere] using hζ
    have := sub_eq_zero.mp h0; subst this; linarith
  have hcS : ContinuousOn (fun ζ => (ζ - w)⁻¹ • pencilRes a b ζ) (sphere (0 : ℂ) r₂) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hnw).smul hc2
  have hball : w ∈ ball (0 : ℂ) r₂ := by rw [mem_ball_zero_iff]; linarith
  have hc_inv : ContinuousOn (fun ζ => (ζ - w)⁻¹ • (1 : R)) (sphere (0 : ℂ) r₂) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hnw).smul continuousOn_const
  constructor
  · have hrad := circleIntegral_pencilRes_radius hδlt hunit (r₁ := 1) (r₂ := r₂)
      (by linarith) (by linarith) (by linarith)
    simp only [pencilSMinus, pencilProj, smul_mul_assoc, ← hrad]
    rw [← circleIntegral_mul_const (a + w • b) (f := fun ζ => (ζ - w)⁻¹ • pencilRes a b ζ) (circleIntegrable_of_cont (by linarith) hcS)]
    have hEq : (∮ ζ in C(0, r₂), (ζ - w)⁻¹ • pencilRes a b ζ * (a + w • b)) =
        (∮ ζ in C(0, r₂), (ζ - w)⁻¹ • (1 : R)) - ∮ ζ in C(0, r₂), pencilRes a b ζ * b := by
      rw [← circleIntegral.integral_sub (g := fun ζ => pencilRes a b ζ * b)
        (circleIntegrable_of_cont (by linarith) hc_inv)
        (circleIntegrable_of_cont (by linarith) (hc2.mul continuousOn_const))]
      refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
      have hn : ‖ζ‖ = r₂ := by simpa [mem_sphere] using hζ
      have hu := hunit ζ (by linarith) (by linarith)
      have hdecomp : a + w • b = (a + ζ • b) - (ζ - w) • b := by rw [sub_smul]; abel
      rw [hdecomp, smul_mul_assoc, mul_sub, (pencilRes_mul_pencil hu).1, mul_smul_comm,
        smul_sub, smul_smul, inv_mul_cancel₀ (hnw ζ hζ), one_smul]
    rw [hEq, smul_sub, circleIntegral_inv_sub_smul_const hball (1 : R), smul_smul,
      inv_mul_cancel₀ h2pi, one_smul]
  · have hrad := circleIntegral_b_pencilRes_radius hδlt hunit (r₁ := 1) (r₂ := r₂)
      (by linarith) (by linarith) (by linarith)
    simp only [pencilSMinus, pencilQ, mul_smul_comm, ← hrad]
    rw [← circleIntegral_const_mul (a + w • b) (f := fun ζ => (ζ - w)⁻¹ • pencilRes a b ζ) (circleIntegrable_of_cont (by linarith) hcS)]
    have hEq : (∮ ζ in C(0, r₂), (a + w • b) * ((ζ - w)⁻¹ • pencilRes a b ζ)) =
        (∮ ζ in C(0, r₂), (ζ - w)⁻¹ • (1 : R)) - ∮ ζ in C(0, r₂), b * pencilRes a b ζ := by
      rw [← circleIntegral.integral_sub (g := fun ζ => b * pencilRes a b ζ)
        (circleIntegrable_of_cont (by linarith) hc_inv)
        (circleIntegrable_of_cont (by linarith) (continuousOn_const.mul hc2))]
      refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
      have hn : ‖ζ‖ = r₂ := by simpa [mem_sphere] using hζ
      have hu := hunit ζ (by linarith) (by linarith)
      have hdecomp : a + w • b = (a + ζ • b) - (ζ - w) • b := by rw [sub_smul]; abel
      rw [hdecomp, mul_smul_comm, sub_mul, (pencilRes_mul_pencil hu).2, smul_mul_assoc,
        smul_sub, smul_smul, inv_mul_cancel₀ (hnw ζ hζ), one_smul]
    rw [hEq, smul_sub, circleIntegral_inv_sub_smul_const hball (1 : R), smul_smul,
      inv_mul_cancel₀ h2pi, one_smul]

lemma pencilTPlus_mul_pencil {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < 1 / 2)
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    pencilTPlus a b (1 - δ / 2) t z * ((t : ℂ) • a + z • b) = pencilProj a b ∧
    ((t : ℂ) • a + z • b) * pencilTPlus a b (1 - δ / 2) t z = pencilQ a b := by
  set r₀ : ℝ := 1 - δ / 2 with hr₀
  have hc0 := continuousOn_pencilRes_sphere hunit (r := r₀) (by linarith) (by linarith)
  have hnz_ball : ∀ ζ ∈ closedBall (0 : ℂ) r₀, z - (t : ℂ) * ζ ≠ 0 := fun ζ hζ h0 => by
    have hζn : ‖ζ‖ ≤ r₀ := by simpa [mem_closedBall] using hζ
    have heq : z = (t : ℂ) * ζ := sub_eq_zero.mp h0
    have : ‖(t : ℂ) * ζ‖ = t * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [← heq, hz] at this
    nlinarith
  have hnz : ∀ ζ ∈ sphere (0 : ℂ) r₀, z - (t : ℂ) * ζ ≠ 0 :=
    fun ζ hζ => hnz_ball ζ (sphere_subset_closedBall hζ)
  have hcT : ContinuousOn (fun ζ => (z - (t : ℂ) * ζ)⁻¹ • pencilRes a b ζ) (sphere (0 : ℂ) r₀) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀ hnz).smul hc0
  have hzero_int : (∮ ζ in C(0, r₀), ((z - (t : ℂ) * ζ)⁻¹ * (t : ℂ)) • (1 : R)) = 0 := by
    have hd : ∀ ζ ∈ closedBall (0 : ℂ) r₀,
        DifferentiableAt ℂ (fun w => ((z - (t : ℂ) * w)⁻¹ * (t : ℂ)) • (1 : R)) ζ := fun ζ hζ =>
      ((((differentiableAt_const z).sub ((differentiableAt_const (t : ℂ)).mul differentiableAt_id)).inv
        (hnz_ball ζ hζ)).mul_const (t : ℂ)).smul_const (1 : R)
    exact circleIntegral_eq_zero_of_differentiable_on_off_countable (by linarith)
      Set.countable_empty (fun ζ hζ => (hd ζ hζ).continuousAt.continuousWithinAt)
      (fun ζ hζ => hd ζ (ball_subset_closedBall hζ.1))
  have hc_first : ContinuousOn (fun ζ => ((z - (t : ℂ) * ζ)⁻¹ * (t : ℂ)) • (1 : R)) (sphere (0 : ℂ) r₀) :=
    (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀ hnz).mul
      continuousOn_const).smul continuousOn_const
  constructor
  · have hrad := circleIntegral_pencilRes_radius hδlt hunit (r₁ := r₀) (r₂ := 1)
      (by linarith) (by linarith) (by linarith)
    simp only [pencilTPlus, pencilProj, smul_mul_assoc, hrad]
    rw [← circleIntegral_mul_const ((t : ℂ) • a + z • b) (f := fun ζ => (z - (t : ℂ) * ζ)⁻¹ • pencilRes a b ζ) (circleIntegrable_of_cont (by linarith) hcT)]
    congr 1
    have hEq : (∮ ζ in C(0, r₀), (z - (t : ℂ) * ζ)⁻¹ • pencilRes a b ζ * ((t : ℂ) • a + z • b)) =
        (∮ ζ in C(0, r₀), ((z - (t : ℂ) * ζ)⁻¹ * (t : ℂ)) • (1 : R)) +
          ∮ ζ in C(0, r₀), pencilRes a b ζ * b := by
      rw [← circleIntegral.integral_add (g := fun ζ => pencilRes a b ζ * b)
        (circleIntegrable_of_cont (by linarith) hc_first)
        (circleIntegrable_of_cont (by linarith) (hc0.mul continuousOn_const))]
      refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
      have hn : ‖ζ‖ = r₀ := by simpa [mem_sphere] using hζ
      have hu := hunit ζ (by linarith) (by linarith)
      have hdecomp : (t : ℂ) • a + z • b = (t : ℂ) • (a + ζ • b) + (z - (t : ℂ) * ζ) • b := by
        rw [smul_add, smul_smul, sub_smul]; abel
      rw [hdecomp, smul_mul_assoc, mul_add, mul_smul_comm, (pencilRes_mul_pencil hu).1,
        mul_smul_comm, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (hnz ζ hζ), one_smul]
    rw [hEq, hzero_int, zero_add]
  · have hrad := circleIntegral_b_pencilRes_radius hδlt hunit (r₁ := r₀) (r₂ := 1)
      (by linarith) (by linarith) (by linarith)
    simp only [pencilTPlus, pencilQ, mul_smul_comm, hrad]
    rw [← circleIntegral_const_mul ((t : ℂ) • a + z • b) (f := fun ζ => (z - (t : ℂ) * ζ)⁻¹ • pencilRes a b ζ) (circleIntegrable_of_cont (by linarith) hcT)]
    congr 1
    have hEq : (∮ ζ in C(0, r₀), ((t : ℂ) • a + z • b) * ((z - (t : ℂ) * ζ)⁻¹ • pencilRes a b ζ)) =
        (∮ ζ in C(0, r₀), ((z - (t : ℂ) * ζ)⁻¹ * (t : ℂ)) • (1 : R)) +
          ∮ ζ in C(0, r₀), b * pencilRes a b ζ := by
      rw [← circleIntegral.integral_add (g := fun ζ => b * pencilRes a b ζ)
        (circleIntegrable_of_cont (by linarith) hc_first)
        (circleIntegrable_of_cont (by linarith) (continuousOn_const.mul hc0))]
      refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
      have hn : ‖ζ‖ = r₀ := by simpa [mem_sphere] using hζ
      have hu := hunit ζ (by linarith) (by linarith)
      have hdecomp : (t : ℂ) • a + z • b = (t : ℂ) • (a + ζ • b) + (z - (t : ℂ) * ζ) • b := by
        rw [smul_add, smul_smul, sub_smul]; abel
      rw [hdecomp, mul_smul_comm, add_mul, smul_mul_assoc, (pencilRes_mul_pencil hu).2,
        smul_mul_assoc, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (hnz ζ hζ), one_smul]
    rw [hEq, hzero_int, zero_add]

/-- Homotopy `h_t(z) = (a + t z b)(1 - P) + (t a + z b) P` from `a + z b` to
`(a(1 - P) + b P)(1 - P + z P)`. -/
noncomputable def pencilHomotopyVal {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (a b : R) (t : unitInterval) (z : Circle) : R :=
  let P := pencilProj a b
  (a + ((t.1 : ℂ) * (z : ℂ)) • b) * (1 - P) + ((t.1 : ℂ) • a + (z : ℂ) • b) * P

/-- Inverse homotopy `g_t(z) = (1 - P) S₋(t z) (1 - Q) + P T₊(t, z) Q`. -/
noncomputable def pencilHomotopyInvVal {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (a b : R) (δ : ℝ) (t : unitInterval) (z : Circle) : R :=
  let P := pencilProj a b
  let Q := pencilQ a b
  (1 - P) * pencilSMinus a b (1 + δ / 2) ((t.1 : ℂ) * (z : ℂ)) * (1 - Q) +
    P * pencilTPlus a b (1 - δ / 2) t.1 (z : ℂ) * Q

lemma pencilHomotopy_mul_inv {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < 1 / 2)
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b))
    (t : unitInterval) (z : Circle) :
    pencilHomotopyVal a b t z * pencilHomotopyInvVal a b δ t z = 1 ∧
    pencilHomotopyInvVal a b δ t z * pencilHomotopyVal a b t z = 1 := by
  have hun : ∀ u : ℂ, ‖u‖ = 1 → IsUnit (a + u • b) := fun u hu => hunit u (by linarith) (by linarith)
  set P := pencilProj a b
  set Q := pencilQ a b
  set S := pencilSMinus a b (1 + δ / 2) ((t.1 : ℂ) * (z : ℂ))
  set T := pencilTPlus a b (1 - δ / 2) t.1 (z : ℂ)
  set X := a + ((t.1 : ℂ) * (z : ℂ)) • b
  set Y := (t.1 : ℂ) • a + (z : ℂ) • b
  have hP2 : P * P = P := pencilProj_idem hun
  have hQ2 : Q * Q = Q := pencilQ_idem hun
  have hP1 : (1 - P) * (1 - P) = 1 - P := by simp [mul_sub, sub_mul, hP2]
  have hQ1 : (1 - Q) * (1 - Q) = 1 - Q := by simp [mul_sub, sub_mul, hQ2]
  have hP0L : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
  have hP0R : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP2, sub_self]
  have haP : a * P = Q * a := a_mul_pencilProj hun
  have hbP : b * P = Q * b := b_mul_pencilProj hun
  have hXP : X * P = Q * X := by
    simp only [X, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, haP, hbP]
  have hYP : Y * P = Q * Y := by
    simp only [Y, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, haP, hbP]
  have hX1P : X * (1 - P) = (1 - Q) * X := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hXP]
  have hY1P : Y * (1 - P) = (1 - Q) * Y := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hYP]
  have hw : ‖(t.1 : ℂ) * (z : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1, circle_coe_norm_one, mul_one]
    exact t.2.2
  have ⟨hSX, hXS⟩ := pencilSMinus_mul_pencil hδpos hδlt hunit hw
  have ⟨hTY, hYT⟩ := pencilTPlus_mul_pencil hδpos hδlt hunit t.2.1 t.2.2 (circle_coe_norm_one z)
  have hQ_S_0 : (1 - P) * S * (1 - Q) * (Y * P) = 0 := by
    calc (1 - P) * S * (1 - Q) * (Y * P)
        = (1 - P) * S * ((1 - Q) * Y) * P := by simp only [mul_assoc]
      _ = (1 - P) * S * Y * ((1 - P) * P) := by rw [← hY1P]; simp only [mul_assoc]
      _ = 0 := by rw [hP0R, mul_zero]
  have hP_T_0 : P * T * Q * (X * (1 - P)) = 0 := by
    calc P * T * Q * (X * (1 - P))
        = P * T * (Q * X) * (1 - P) := by simp only [mul_assoc]
      _ = P * T * X * (P * (1 - P)) := by rw [← hXP]; simp only [mul_assoc]
      _ = 0 := by rw [hP0L, mul_zero]
  have hX_T_0 : X * (1 - P) * (P * T * Q) = 0 := by
    calc X * (1 - P) * (P * T * Q)
        = X * ((1 - P) * P) * (T * Q) := by simp only [mul_assoc]
      _ = 0 := by rw [hP0R, mul_zero, zero_mul]
  have hY_S_0 : Y * P * ((1 - P) * S * (1 - Q)) = 0 := by
    calc Y * P * ((1 - P) * S * (1 - Q))
        = Y * (P * (1 - P)) * (S * (1 - Q)) := by simp only [mul_assoc]
      _ = 0 := by rw [hP0L, mul_zero, zero_mul]
  constructor
  · change (X * (1 - P) + Y * P) * ((1 - P) * S * (1 - Q) + P * T * Q) = 1
    rw [add_mul, mul_add, mul_add, hX_T_0, hY_S_0, add_zero, zero_add]
    have h1 : X * (1 - P) * ((1 - P) * S * (1 - Q)) = 1 - Q := by
      calc X * (1 - P) * ((1 - P) * S * (1 - Q))
          = X * ((1 - P) * (1 - P)) * S * (1 - Q) := by simp only [mul_assoc]
        _ = (1 - Q) * X * S * (1 - Q) := by rw [hP1, hX1P]
        _ = (1 - Q) * (X * S) * (1 - Q) := by simp only [mul_assoc]
        _ = (1 - Q) * (1 - Q) * (1 - Q) := by rw [hXS]
        _ = 1 - Q := by rw [hQ1, hQ1]
    have h2 : Y * P * (P * T * Q) = Q := by
      calc Y * P * (P * T * Q)
          = Y * (P * P) * T * Q := by simp only [mul_assoc]
        _ = Q * Y * T * Q := by rw [hP2, hYP]
        _ = Q * (Y * T) * Q := by simp only [mul_assoc]
        _ = Q * Q * Q := by rw [hYT]
        _ = Q := by rw [hQ2, hQ2]
    rw [h1, h2, sub_add_cancel]
  · change ((1 - P) * S * (1 - Q) + P * T * Q) * (X * (1 - P) + Y * P) = 1
    rw [add_mul, mul_add, mul_add, hQ_S_0, hP_T_0, add_zero, zero_add]
    have h1 : (1 - P) * S * (1 - Q) * (X * (1 - P)) = 1 - P := by
      calc (1 - P) * S * (1 - Q) * (X * (1 - P))
          = (1 - P) * S * ((1 - Q) * X) * (1 - P) := by simp only [mul_assoc]
        _ = (1 - P) * (S * X) * ((1 - P) * (1 - P)) := by rw [← hX1P]; simp only [mul_assoc]
        _ = (1 - P) * (1 - P) * (1 - P) := by rw [hSX, hP1]
        _ = 1 - P := by rw [hP1, hP1]
    have h2 : P * T * Q * (Y * P) = P := by
      calc P * T * Q * (Y * P)
          = P * T * (Q * Y) * P := by simp only [mul_assoc]
        _ = P * (T * Y) * (P * P) := by rw [← hYP]; simp only [mul_assoc]
        _ = P * P * P := by rw [hTY, hP2]
        _ = P := by rw [hP2, hP2]
    rw [h1, h2, sub_add_cancel]

private lemma loop_idem_mul_inv {R : Type*} [Ring R] [Algebra ℂ R]
    {e : R} (he : e * e = e) {z : ℂ} (hz0 : z ≠ 0) :
    ((1 - e) + z • e) * ((1 - e) + z⁻¹ • e) = 1 ∧
    ((1 - e) + z⁻¹ • e) * ((1 - e) + z • e) = 1 := by
  have h1 : (1 - e) * (1 - e) = 1 - e := by simp [mul_sub, sub_mul, he]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h3 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  constructor
  · rw [add_mul, mul_add, mul_add, h1, mul_smul_comm, h2, smul_zero, add_zero,
      smul_mul_assoc, h3, smul_zero, zero_add, smul_mul_smul_comm, mul_inv_cancel₀ hz0,
      one_smul, he, sub_add_cancel]
  · rw [add_mul, mul_add, mul_add, h1, mul_smul_comm, h2, smul_zero, add_zero,
      smul_mul_assoc, h3, smul_zero, zero_add, smul_mul_smul_comm, inv_mul_cancel₀ hz0,
      one_smul, he, sub_add_cancel]

private lemma continuous_pencilHomotopyVal {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (a b : R) : Continuous fun p : unitInterval × Circle => pencilHomotopyVal a b p.1 p.2 := by
  have ht : Continuous fun p : unitInterval × Circle => ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous fun p : unitInterval × Circle => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.add ((ht.mul hz).smul continuous_const)).mul continuous_const).add
    (((ht.smul continuous_const).add (hz.smul continuous_const)).mul continuous_const)

private lemma continuous_pencilHomotopyInvVal {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {a b : R} {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < 1 / 2)
    (hunit : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → IsUnit (a + z • b)) :
    Continuous fun p : unitInterval × Circle => pencilHomotopyInvVal a b δ p.1 p.2 := by
  have hc_res2 := continuousOn_pencilRes_sphere hunit (r := 1 + δ / 2) (by linarith) (by linarith)
  have hc_res0 := continuousOn_pencilRes_sphere hunit (r := 1 - δ / 2) (by linarith) (by linarith)
  have ht : ContinuousOn (fun q : (unitInterval × Circle) × ℂ => ((q.1.1 : ℝ) : ℂ))
      (Set.univ ×ˢ sphere (0 : ℂ) (1 + δ / 2)) :=
    (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).continuousOn
  have hz : ContinuousOn (fun q : (unitInterval × Circle) × ℂ => (q.1.2 : ℂ))
      (Set.univ ×ˢ sphere (0 : ℂ) (1 + δ / 2)) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousOn
  have hcont_S : Continuous fun p : unitInterval × Circle =>
      pencilSMinus a b (1 + δ / 2) (((p.1 : ℝ) : ℂ) * (p.2 : ℂ)) := by
    have hF : ContinuousOn (Function.uncurry fun (p : unitInterval × Circle) (ζ : ℂ) =>
        (ζ - ((p.1 : ℝ) : ℂ) * (p.2 : ℂ))⁻¹ • pencilRes a b ζ)
        (Set.univ ×ˢ sphere (0 : ℂ) (1 + δ / 2)) := by
      have hnz : ∀ q ∈ (Set.univ : Set (unitInterval × Circle)) ×ˢ sphere (0 : ℂ) (1 + δ / 2),
          q.2 - ((q.1.1 : ℝ) : ℂ) * (q.1.2 : ℂ) ≠ 0 := fun q hq h0 => by
        have hζ : ‖q.2‖ = 1 + δ / 2 := by simpa [mem_sphere] using hq.2
        have hw : ‖((q.1.1 : ℝ) : ℂ) * (q.1.2 : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q.1.1.2.1,
            circle_coe_norm_one, mul_one]; exact q.1.1.2.2
        have hzeq := sub_eq_zero.mp h0; rw [hzeq] at hζ; linarith
      exact ((continuousOn_snd.sub (ht.mul hz)).inv₀ hnz).smul
        (hc_res2.comp continuousOn_snd fun _ hq => hq.2)
    exact (continuousOn_univ.mp
      (continuousOn_circleIntegral_of_compact isCompact_univ (by linarith) hF)).const_smul _
  have hcont_T : Continuous fun p : unitInterval × Circle =>
      pencilTPlus a b (1 - δ / 2) (p.1 : ℝ) (p.2 : ℂ) := by
    have ht0 : ContinuousOn (fun q : (unitInterval × Circle) × ℂ => ((q.1.1 : ℝ) : ℂ))
        (Set.univ ×ˢ sphere (0 : ℂ) (1 - δ / 2)) :=
      (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).continuousOn
    have hz0 : ContinuousOn (fun q : (unitInterval × Circle) × ℂ => (q.1.2 : ℂ))
        (Set.univ ×ˢ sphere (0 : ℂ) (1 - δ / 2)) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousOn
    have hF : ContinuousOn (Function.uncurry fun (p : unitInterval × Circle) (ζ : ℂ) =>
        ((p.2 : ℂ) - ((p.1 : ℝ) : ℂ) * ζ)⁻¹ • pencilRes a b ζ)
        (Set.univ ×ˢ sphere (0 : ℂ) (1 - δ / 2)) := by
      have hnz : ∀ q ∈ (Set.univ : Set (unitInterval × Circle)) ×ˢ sphere (0 : ℂ) (1 - δ / 2),
          (q.1.2 : ℂ) - ((q.1.1 : ℝ) : ℂ) * q.2 ≠ 0 := fun q hq h0 => by
        have hζ : ‖q.2‖ = 1 - δ / 2 := by simpa [mem_sphere] using hq.2
        have heq := sub_eq_zero.mp h0
        have : ‖((q.1.1 : ℝ) : ℂ) * q.2‖ = (q.1.1 : ℝ) * (1 - δ / 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q.1.1.2.1, hζ]
        rw [← heq, circle_coe_norm_one] at this
        nlinarith [q.1.1.2.2]
      exact ((hz0.sub (ht0.mul continuousOn_snd)).inv₀ hnz).smul
        (hc_res0.comp continuousOn_snd fun _ hq => hq.2)
    exact (continuousOn_univ.mp
      (continuousOn_circleIntegral_of_compact isCompact_univ (by linarith) hF)).const_smul _
  exact ((continuous_const.mul hcont_S).mul continuous_const).add
    ((continuous_const.mul hcont_T).mul continuous_const)

lemma joined_pencil_to_proj_loop {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : R} (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a + z • b))
    (u0 : (C(Circle, R))ˣ) (hu0 : ∀ z : Circle, u0.val z = a + (z : ℂ) • b) :
    let P := pencilProj a b
    ∃ (_ : IsUnit (a * (1 - P) + b * P)) (_ : P * P = P) (u1 : (C(Circle, R))ˣ),
      (∀ z : Circle, u1.val z = (a * (1 - P) + b * P) * ((1 - P) + (z : ℂ) • P)) ∧
      Joined u0 u1 := by
  obtain ⟨δ, hδpos, hδlt, hunit⟩ := exists_annulus_isUnit h
  have hP : pencilProj a b * pencilProj a b = pencilProj a b := pencilProj_idem h
  have hc_inv := pencilHomotopy_mul_inv hδpos hδlt hunit 0 1
  have hval01 : pencilHomotopyVal a b 0 1 = a * (1 - pencilProj a b) + b * pencilProj a b := by
    simp [pencilHomotopyVal]
  have hc : IsUnit (a * (1 - pencilProj a b) + b * pencilProj a b) :=
    isUnit_iff_exists.mpr ⟨pencilHomotopyInvVal a b δ 0 1, hval01 ▸ hc_inv.1, hval01 ▸ hc_inv.2⟩
  let P := pencilProj a b
  let u1 : (C(Circle, R))ˣ :=
    { val := ⟨fun z => (a * (1 - P) + b * P) * ((1 - P) + (z : ℂ) • P),
        continuous_const.mul (continuous_const.add (continuous_subtype_val.smul continuous_const))⟩
      inv := ⟨fun z => ((1 - P) + (z : ℂ)⁻¹ • P) * (hc.unit⁻¹ : Rˣ).val,
        (continuous_const.add ((continuous_subtype_val.inv₀ circle_coe_ne_zero).smul continuous_const)).mul
          continuous_const⟩
      val_inv := ContinuousMap.ext fun z => by
        change ((a * (1 - P) + b * P) * ((1 - P) + (z : ℂ) • P)) *
          (((1 - P) + (z : ℂ)⁻¹ • P) * (hc.unit⁻¹ : Rˣ).val) = 1
        rw [mul_assoc (a * (1 - P) + b * P), ← mul_assoc ((1 - P) + (z : ℂ) • P),
          (loop_idem_mul_inv hP (circle_coe_ne_zero z)).1, one_mul, isUnit_mul_inv_val hc]
      inv_val := ContinuousMap.ext fun z => by
        change (((1 - P) + (z : ℂ)⁻¹ • P) * (hc.unit⁻¹ : Rˣ).val) *
          ((a * (1 - P) + b * P) * ((1 - P) + (z : ℂ) • P)) = 1
        rw [mul_assoc ((1 - P) + (z : ℂ)⁻¹ • P), ← mul_assoc (hc.unit⁻¹ : Rˣ).val,
          isUnit_inv_val_mul hc, one_mul, (loop_idem_mul_inv hP (circle_coe_ne_zero z)).2] }
  refine ⟨hc, hP, u1, fun _ => rfl, ?_⟩
  let symmProd : C(unitInterval × Circle, unitInterval × Circle) :=
    ⟨fun p => (unitInterval.symm p.1, p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  let Hmap0 : C(unitInterval × Circle, R) :=
    ⟨fun p => pencilHomotopyVal a b p.1 p.2, continuous_pencilHomotopyVal a b⟩
  let Gmap0 : C(unitInterval × Circle, R) :=
    ⟨fun p => pencilHomotopyInvVal a b δ p.1 p.2, continuous_pencilHomotopyInvVal hδpos hδlt hunit⟩
  let Hmap : C(unitInterval × Circle, R) := Hmap0.comp symmProd
  let Gmap : C(unitInterval × Circle, R) := Gmap0.comp symmProd
  let fH : C(unitInterval, C(Circle, R)) := ContinuousMap.curry Hmap
  let fG : C(unitInterval, C(Circle, R)) := ContinuousMap.curry Gmap
  let γ : unitInterval → (C(Circle, R))ˣ := fun t =>
    { val := fH t
      inv := fG t
      val_inv := ContinuousMap.ext fun z => (pencilHomotopy_mul_inv hδpos hδlt hunit _ z).1
      inv_val := ContinuousMap.ext fun z => (pencilHomotopy_mul_inv hδpos hδlt hunit _ z).2 }
  have hγ_cont : Continuous γ := Units.continuous_iff.mpr ⟨fH.continuous, fG.continuous⟩
  have h0 : γ 0 = u0 := Units.ext <| ContinuousMap.ext fun z => by
    change pencilHomotopyVal a b (unitInterval.symm 0) z = u0.val z
    rw [hu0 z]
    simp only [unitInterval.symm_zero, Set.Icc.coe_one, Complex.ofReal_one, one_mul, one_smul,
      pencilHomotopyVal]
    rw [mul_sub, mul_one, sub_add_cancel]
  have h1 : γ 1 = u1 := Units.ext <| ContinuousMap.ext fun z => by
    change pencilHomotopyVal a b (unitInterval.symm 1) z = (a * (1 - P) + b * P) * ((1 - P) + (z : ℂ) • P)
    simp only [unitInterval.symm_one, Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, zero_smul,
      add_zero, zero_add, pencilHomotopyVal]
    rw [add_mul, mul_add, mul_add]
    have hP' : P * P = P := hP
    have hP1 : (1 - P) * (1 - P) = 1 - P := by simp [mul_sub, sub_mul, hP']
    have hP0L : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP', sub_self]
    have hP0R : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP', sub_self]
    simp [mul_assoc, hP1, hP0L, hP0R]
    simp only [P, hP]
  exact ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := h0, target' := h1 }⟩

lemma isUnit_one_add_star_mul_self {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (x : R) : IsUnit ((1 : R) + star x * x) := by
  by_cases hnt : Nontrivial R
  · have hns : (-1 : ℝ) ∉ spectrum ℝ (star x * x) := fun hmem => by
      have hnn : 0 ≤ (-1 : ℝ) := spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) hmem
      linarith
    rw [spectrum.mem_iff, not_not] at hns
    have heq : (algebraMap ℝ R (-1) - star x * x) = -((1 : R) + star x * x) := by
      simp [map_neg, map_one]; abel
    rw [heq] at hns
    simpa only [neg_neg] using hns.neg
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isUnit_of_subsingleton _

/-- Self-adjoint projection associated to an idempotent in a unital C*-algebra
(Blackadar Ch. II, Proposition 4.6.2): `p = e e* (1 + (e - e*)(e* - e))⁻¹`. -/
noncomputable def idemToProj {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (e : R) : R :=
  e * star e * Ring.inverse ((1 : R) + star (e - star e) * (e - star e))

lemma idemToProj_props {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {e : R} (he : e * e = e) :
    let p := idemToProj e
    IsStarProjection p ∧ p * e = e ∧ e * p = p := by
  set z : R := (1 : R) + star (e - star e) * (e - star e)
  have hz_unit : IsUnit z := isUnit_one_add_star_mul_self (e - star e)
  have hz_star : star z = z := by simp [z, star_add, star_mul]
  have hse : star e * star e = star e := by rw [← star_mul, he]
  have hz_eq : z = 1 + (e * star e - e - star e + star e * e) := by
    simp only [z, star_sub, star_star, mul_sub, sub_mul, he, hse]; abel
  have hez : e * z = e * star e * e := by
    rw [hz_eq, mul_add, mul_one, mul_add, mul_sub, mul_sub, ← mul_assoc, he, ← mul_assoc e (star e) e]; abel
  have hze : z * e = e * star e * e := by
    rw [hz_eq, add_mul, one_mul, add_mul, sub_mul, sub_mul, mul_assoc, mul_assoc, he,
      show e * (star e * e) = e * star e * e from (mul_assoc _ _ _).symm]
    abel
  have hcomm_e : e * z = z * e := hez.trans hze.symm
  have hzi : z * Ring.inverse z = 1 := by
    rw [← hz_unit.unit_spec, Ring.inverse_unit]; exact hz_unit.unit.mul_inv
  have hiz : Ring.inverse z * z = 1 := by
    rw [← hz_unit.unit_spec, Ring.inverse_unit]; exact hz_unit.unit.inv_mul
  have hsi : star (Ring.inverse z) = Ring.inverse z := by
    have h1 : star (Ring.inverse z) * z = 1 := by
      have := congrArg star hzi
      simpa only [star_mul, star_one, hz_star] using this
    calc star (Ring.inverse z) = star (Ring.inverse z) * (z * Ring.inverse z) := by rw [hzi, mul_one]
      _ = (star (Ring.inverse z) * z) * Ring.inverse z := (mul_assoc _ _ _).symm
      _ = Ring.inverse z := by rw [h1, one_mul]
  have hinv_comm_e : e * Ring.inverse z = Ring.inverse z * e := by
    calc e * Ring.inverse z = (Ring.inverse z * z) * e * Ring.inverse z := by rw [hiz, one_mul]
      _ = Ring.inverse z * (z * e) * Ring.inverse z := by rw [mul_assoc (Ring.inverse z) z e]
      _ = Ring.inverse z * (e * z) * Ring.inverse z := by rw [hcomm_e]
      _ = Ring.inverse z * e * (z * Ring.inverse z) := by simp only [mul_assoc]
      _ = Ring.inverse z * e := by rw [hzi, mul_one]
  have hinv_comm_se : star e * Ring.inverse z = Ring.inverse z * star e := by
    have := congrArg star hinv_comm_e
    simpa [star_mul, hsi] using this.symm
  have hpe : idemToProj e * e = e := by
    change e * star e * Ring.inverse z * e = e
    calc e * star e * Ring.inverse z * e
        = e * star e * (e * Ring.inverse z) := by rw [mul_assoc, ← hinv_comm_e]
      _ = e * star e * e * Ring.inverse z := by rw [← mul_assoc]
      _ = e * z * Ring.inverse z := by rw [← hez]
      _ = e * (z * Ring.inverse z) := by rw [mul_assoc]
      _ = e := by rw [hzi, mul_one]
  have hep : e * idemToProj e = idemToProj e := by
    change e * (e * star e * Ring.inverse z) = e * star e * Ring.inverse z
    rw [← mul_assoc, ← mul_assoc, he]
  have hpp : idemToProj e * idemToProj e = idemToProj e := by
    change idemToProj e * (e * star e * Ring.inverse z) = e * star e * Ring.inverse z
    rw [← mul_assoc, ← mul_assoc, hpe]
  have hps : star (idemToProj e) = idemToProj e := by
    change star (e * star e * Ring.inverse z) = e * star e * Ring.inverse z
    rw [star_mul, star_mul, star_star, hsi, ← mul_assoc, ← hinv_comm_e, mul_assoc,
      ← hinv_comm_se, ← mul_assoc]
  exact ⟨⟨hpp, hps⟩, hpe, hep⟩

lemma idemToProj_of_isStarProjection {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {p : R} (hp : IsStarProjection p) : idemToProj p = p := by
  simp [idemToProj, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

lemma continuous_idemToProj {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Continuous (idemToProj (R := R)) := by
  have hz : Continuous fun e : R => (1 : R) + star (e - star e) * (e - star e) :=
    continuous_const.add
      (((continuous_id.sub continuous_star).star).mul (continuous_id.sub continuous_star))
  have hinv : Continuous fun e : R => Ring.inverse ((1 : R) + star (e - star e) * (e - star e)) :=
    continuous_iff_continuousAt.mpr fun e =>
      ContinuousAt.comp (g := Ring.inverse)
        (differentiableAt_inverse (𝕜 := ℂ) (isUnit_one_add_star_mul_self (e - star e))).continuousAt
        hz.continuousAt
  exact (continuous_id.mul continuous_star).mul hinv

lemma joined_idem_to_proj_loop {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {e : R} (he : e * e = e) :
    let p := idemToProj e
    let u_e : (C(Circle, R))ˣ :=
      { val := ⟨fun z => (1 - e) + (z : ℂ) • e,
          continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
        inv := ⟨fun z => (1 - e) + (z : ℂ)⁻¹ • e,
          continuous_const.add ((continuous_subtype_val.inv₀ circle_coe_ne_zero).smul continuous_const)⟩
        val_inv := by ext z; exact (loop_idem_mul_inv he (circle_coe_ne_zero z)).1
        inv_val := by ext z; exact (loop_idem_mul_inv he (circle_coe_ne_zero z)).2 }
    let u_p : (C(Circle, R))ˣ :=
      { val := ⟨fun z => (1 - p) + (z : ℂ) • p,
          continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
        inv := ⟨fun z => (1 - p) + (z : ℂ)⁻¹ • p,
          continuous_const.add ((continuous_subtype_val.inv₀ circle_coe_ne_zero).smul continuous_const)⟩
        val_inv := by
          ext z; exact (loop_idem_mul_inv (idemToProj_props he).1.isIdempotentElem.eq (circle_coe_ne_zero z)).1
        inv_val := by
          ext z; exact (loop_idem_mul_inv (idemToProj_props he).1.isIdempotentElem.eq (circle_coe_ne_zero z)).2 }
    Joined u_e u_p := by
  intro p u_e u_p
  obtain ⟨hp, hpe, hep⟩ := idemToProj_props he
  let et : unitInterval → R := fun t => ((1 - t.1 : ℝ) : ℂ) • e + (t.1 : ℂ) • p
  have het_idem : ∀ t : unitInterval, et t * et t = et t := fun t => by
    change (((1 - t.1 : ℝ) : ℂ) • e + (t.1 : ℂ) • p) * (((1 - t.1 : ℝ) : ℂ) • e + (t.1 : ℂ) • p) = _
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, he, hpe, hep, hp.isIdempotentElem.eq]
    change (((1 - t.1 : ℝ) : ℂ) * ((1 - t.1 : ℝ) : ℂ)) • e +
        (((1 - t.1 : ℝ) : ℂ) * (t.1 : ℂ)) • p +
        (((t.1 : ℂ) * ((1 - t.1 : ℝ) : ℂ)) • e + ((t.1 : ℂ) * (t.1 : ℂ)) • p) =
      ((1 - t.1 : ℝ) : ℂ) • e + (t.1 : ℂ) • p
    calc (((1 - t.1 : ℝ) : ℂ) * ((1 - t.1 : ℝ) : ℂ)) • e +
            (((1 - t.1 : ℝ) : ℂ) * (t.1 : ℂ)) • p +
            (((t.1 : ℂ) * ((1 - t.1 : ℝ) : ℂ)) • e + ((t.1 : ℂ) * (t.1 : ℂ)) • p)
        = ((((1 - t.1 : ℝ) : ℂ) * ((1 - t.1 : ℝ) : ℂ) + (t.1 : ℂ) * ((1 - t.1 : ℝ) : ℂ)) • e) +
            ((((1 - t.1 : ℝ) : ℂ) * (t.1 : ℂ) + (t.1 : ℂ) * (t.1 : ℂ)) • p) := by
              rw [add_smul, add_smul]; abel
      _ = ((1 - t.1 : ℝ) : ℂ) • e + (t.1 : ℂ) • p := by
              congr 2 <;> push_cast <;> ring
  have het_cont : Continuous et :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  let γ : unitInterval → (C(Circle, R))ˣ := fun t =>
    { val := ⟨fun z => (1 - et t) + (z : ℂ) • et t,
        continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
      inv := ⟨fun z => (1 - et t) + (z : ℂ)⁻¹ • et t,
        continuous_const.add ((continuous_subtype_val.inv₀ circle_coe_ne_zero).smul continuous_const)⟩
      val_inv := by ext z; exact (loop_idem_mul_inv (het_idem t) (circle_coe_ne_zero z)).1
      inv_val := by ext z; exact (loop_idem_mul_inv (het_idem t) (circle_coe_ne_zero z)).2 }
  have hγ_cont : Continuous γ :=
    Units.continuous_iff.mpr
      ⟨ContinuousMap.continuous_of_continuous_uncurry _
          ((continuous_const.sub (het_cont.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_snd).smul (het_cont.comp continuous_fst))),
       ContinuousMap.continuous_of_continuous_uncurry _
          ((continuous_const.sub (het_cont.comp continuous_fst)).add
            (((continuous_subtype_val.comp continuous_snd).inv₀ fun q => circle_coe_ne_zero q.2).smul
              (het_cont.comp continuous_fst)))⟩
  exact ⟨⟨⟨γ, hγ_cont⟩, by ext z; simp [γ, et, u_e], by ext z; simp [γ, et, u_p, p]⟩⟩

lemma continuous_pencilProj_of_path {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (a b : unitInterval → R) (ha : Continuous a) (hb : Continuous b)
    (hu : ∀ t : unitInterval, ∀ z : ℂ, ‖z‖ = 1 → IsUnit (a t + z • b t)) :
    Continuous fun t : unitInterval => pencilProj (a t) (b t) := by
  have hres_cont : ContinuousOn (Function.uncurry fun (t : unitInterval) (z : ℂ) =>
      pencilRes (a t) (b t) z * b t) (Set.univ ×ˢ sphere (0 : ℂ) 1) := by
    intro q hq
    have hz1 : ‖q.2‖ = 1 := by simpa [mem_sphere] using hq.2
    have hsum_cont : Continuous fun r : unitInterval × ℂ => a r.1 + r.2 • b r.1 :=
      (ha.comp continuous_fst).add (continuous_snd.smul (hb.comp continuous_fst))
    have hinv_at : ContinuousAt (fun r : unitInterval × ℂ => pencilRes (a r.1) (b r.1) r.2) q :=
      ContinuousAt.comp (g := Ring.inverse)
        (differentiableAt_inverse (𝕜 := ℂ) (hu q.1 q.2 hz1)).continuousAt
        hsum_cont.continuousAt
    exact (hinv_at.mul (hb.comp continuous_fst).continuousAt).continuousWithinAt
  exact (continuousOn_univ.mp
    (continuousOn_circleIntegral_of_compact isCompact_univ (by norm_num) hres_cont)).const_smul _

/-- Append a zero top-degree coefficient to raise polynomial degree by 1. -/
def zeroAppend {A : Type*} [Ring A] {d n : ℕ} (a : Fin (d + 1) → Mat n A) :
    Fin (d + 2) → Mat n A :=
  fun k => if h : k.val < d + 1 then a ⟨k.val, h⟩ else 0

lemma polyEval_zeroAppend {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) :
    polyEval (zeroAppend a) z = polyEval a z := by
  unfold polyEval zeroAppend
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]

/-- Prepend a zero constant coefficient to multiply a polynomial by `z`. -/
def shiftAppend {A : Type*} [Ring A] {d n : ℕ} (a : Fin (d + 1) → Mat n A) :
    Fin (d + 2) → Mat n A :=
  fun k => if h : k.val = 0 then 0 else a ⟨k.val - 1, by have := k.isLt; omega⟩

lemma polyEval_shiftAppend {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) :
    polyEval (shiftAppend a) z = z • polyEval a z := by
  unfold polyEval shiftAppend
  rw [Fin.sum_univ_succ, Finset.smul_sum]
  simp only [Fin.val_zero, ↓reduceDIte, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, smul_smul, pow_succ']

/-- Linear coefficients `(1 - p, p)` for the Bott loop `1 - p + z p`. -/
def bottCoeffs {A : Type*} [Ring A] {n : ℕ} (p : Mat n A) : Fin 2 → Mat n A :=
  fun k => if k.val = 0 then 1 - p else p

lemma polyEval_bottCoeffs {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
    (p : Mat n A) (z : ℂ) :
    polyEval (bottCoeffs p) z = (1 - p) + z • p := by
  rw [polyEval, Fin.sum_univ_two]; simp [bottCoeffs]

private lemma ring_inverse_bmat_eq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A) (z : ℂ) :
    CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilRes (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB d n))) z) =
    unblock (Ring.inverse (linPolyB a z)) := by
  let e : BMat d n A ≃⋆ₐ[ℂ] CStarMatrix (Fin ((d + 1) * n)) (Fin ((d + 1) * n)) A :=
    unblockEquiv.trans CStarMatrix.ofMatrixStarAlgEquiv
  have hsum : CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)) +
      z • CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB d n)) = e (linPolyB a z) := by
    change e (linA a) + z • e (linB d n) = e (linA a + z • linB d n)
    rw [map_add, map_smul]
  rw [pencilRes, hsum]
  by_cases hu : IsUnit (linPolyB a z)
  · have heu : IsUnit (e (linPolyB a z)) := hu.map e
    rw [← isUnit_inv_val_eq_ringInverse heu, ← isUnit_inv_val_eq_ringInverse hu]
    have hmul : e (linPolyB a z) * e (hu.unit⁻¹ : (BMat d n A)ˣ).val = 1 := by
      rw [← map_mul, isUnit_mul_inv_val hu, map_one]
    have hinv : (heu.unit⁻¹ : (CStarMatrix (Fin ((d + 1) * n)) (Fin ((d + 1) * n)) A)ˣ).val =
        e (hu.unit⁻¹ : (BMat d n A)ˣ).val := by
      have h1 := congrArg (fun x => (heu.unit⁻¹ : _ˣ).val * x) hmul
      rw [← mul_assoc, isUnit_inv_val_mul heu, one_mul, mul_one] at h1
      exact h1.symm
    rw [hinv]
    exact CStarMatrix.ofMatrixStarAlgEquiv.symm_apply_apply (unblock _)
  · have hneu : ¬IsUnit (e (linPolyB a z)) := fun h => hu (by simpa using h.map e.symm)
    rw [Ring.inverse_non_unit _ hneu, Ring.inverse_non_unit _ hu, map_zero, map_zero]

private noncomputable def cstarMat_entry_clm {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (i j : Fin m) : CStarMatrix (Fin m) (Fin m) A →L[ℂ] A := by
  refine LinearMap.mkContinuous
    { toFun := fun M => CStarMatrix.ofMatrixL.symm M i j
      map_add' := fun M N => by simp
      map_smul' := fun c M => by simp } 1 fun M => ?_
  rw [one_mul]
  exact CStarMatrix.norm_entry_le_norm (M := M) (i := i) (j := j)

private noncomputable def bmatResMul {A : Type*} [Ring A] [Algebra ℂ A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (z : ℂ) : BMat d n A :=
  Ring.inverse (linPolyB a z) * linB d n

private lemma pencilProj_cstarMat_entry {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z))
    (r c : Fin (d + 1)) (i j : Fin n) :
    reblock (CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB d n))))) r c i j =
    (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1),
      bmatResMul a z r c i j := by
  let aC := CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a))
  let bC := CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (A := A) d n))
  have huC : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (aC + z • bC) := fun z hz => by
    have hsum : aC + z • bC = CStarMatrix.ofMatrixStarAlgEquiv (unblock (linPolyB a z)) := by
      simp [aC, bC, linPolyB, map_add, map_smul]
    rw [hsum]
    exact ((isUnit_linPolyB_iff a z).mpr (hu z hz)).map
      (unblockEquiv.trans CStarMatrix.ofMatrixStarAlgEquiv)
  obtain ⟨δ, hδpos, _, hunit⟩ := exists_annulus_isUnit huC
  have hcont : CircleIntegrable (fun z => pencilRes aC bC z * bC) 0 1 :=
    circleIntegrable_of_cont (by norm_num)
      ((continuousOn_pencilRes_sphere hunit (by linarith) (by linarith)).mul continuousOn_const)
  let L := cstarMat_entry_clm (A := A) (finProdFinEquiv (r, i)) (finProdFinEquiv (c, j))
  change L (pencilProj aC bC) = _
  rw [pencilProj, L.map_smul, circleIntegral_map_clm L hcont]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z _ => ?_
  change (CStarMatrix.ofMatrixStarAlgEquiv.symm (pencilRes aC bC z * bC))
      (finProdFinEquiv (r, i)) (finProdFinEquiv (c, j)) = _
  rw [map_mul, ring_inverse_bmat_eq a z,
    show CStarMatrix.ofMatrixStarAlgEquiv.symm bC = unblock (linB d n) by simp [bC], ← map_mul]
  change bmatResMul a z (finProdFinEquiv.symm (finProdFinEquiv (r, i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (c, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (r, i))).2
    (finProdFinEquiv.symm (finProdFinEquiv (c, j))).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Zero-append identity on spectral idempotent: `P(zeroAppend a) = [[P(a), 0], [Y, 0]]`. -/
lemma pencilProj_zeroAppend_blocks {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) :
    let P' := reblock (CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA (zeroAppend a))))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (d + 1) n)))))
    let P := reblock (CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB d n)))))
    (∀ (r c : Fin (d + 1)), P' r.castSucc c.castSucc = P r c) ∧
    (∀ (r : Fin (d + 2)), P' r (Fin.last (d + 1)) = 0) := by
  have hu' : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (zeroAppend a) z) :=
    fun z hz => by rw [polyEval_zeroAppend]; exact hu z hz
  have hmat : ∀ z : ℂ, ‖z‖ = 1 → ∀ r c : Fin (d + 2),
      bmatResMul (zeroAppend a) z r c =
        if hr : r.val < d + 1 then
          if hc : c.val < d + 1 then
            bmatResMul a z ⟨r.val, hr⟩ ⟨c.val, hc⟩
          else 0
        else
          if hc : c.val < d + 1 then
            z • bmatResMul a z ⟨d, by omega⟩ ⟨c.val, hc⟩ -
              (if c.val = d then 1 else 0)
          else 0 := fun z hz => by
    set R := Ring.inverse (linPolyB a z)
    set M := R * linB d n
    have hRu := (isUnit_linPolyB_iff a z).mpr (hu z hz)
    have hR'u := (isUnit_linPolyB_iff (zeroAppend a) z).mpr (hu' z hz)
    have hmul : linPolyB a z * M = linB d n := by
      rw [← mul_assoc, show linPolyB a z * R = 1 from by
        change linPolyB a z * Ring.inverse (linPolyB a z) = 1
        rw [← isUnit_inv_val_eq_ringInverse hRu]; exact isUnit_mul_inv_val hRu, one_mul]
    let cand : BMat (d + 1) n A := Matrix.of fun r c =>
      if hr : r.val < d + 1 then
        if hc : c.val < d + 1 then M ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < d + 1 then
          z • M ⟨d, by omega⟩ ⟨c.val, hc⟩ - (if c.val = d then 1 else 0)
        else 0
    have hcheck : linPolyB (zeroAppend a) z * cand = linB (d + 1) n := by
      refine Matrix.ext fun r c => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      by_cases hr : r.val < d + 1
      · have hLlast : linPolyB (zeroAppend a) z r (Fin.last (d + 1)) = 0 := by
          simp only [linPolyB, linA, linB, zeroAppend, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          have hne : r ≠ Fin.last (d + 1) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [hne, show ¬((d + 1 : ℕ) + 1 = r.val) by omega]
        rw [hLlast, zero_mul, add_zero]
        have hLk : ∀ k : Fin (d + 1), linPolyB (zeroAppend a) z r k.castSucc =
            linPolyB a z ⟨r.val, hr⟩ k := fun k => by
          simp only [linPolyB, linA, linB, zeroAppend, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Fin.val_castSucc, k.isLt, ↓reduceDIte]
          have heq : (r = k.castSucc) ↔ (⟨r.val, hr⟩ = k) := by simp [Fin.ext_iff]
          simp [heq]
        simp_rw [hLk]
        by_cases hc : c.val < d + 1
        · have : (∑ k : Fin (d + 1), linPolyB a z ⟨r.val, hr⟩ k * cand k.castSucc c) =
              (linPolyB a z * M) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun k _ => by
              simp only [cand, Matrix.of_apply, Fin.val_castSucc, k.isLt, ↓reduceDIte, hc]
          rw [this, hmul]
          simp only [linB, Matrix.of_apply, ne_eq]
        · have : (∑ k : Fin (d + 1), linPolyB a z ⟨r.val, hr⟩ k * cand k.castSucc c) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              simp only [cand, Matrix.of_apply, Fin.val_castSucc, k.isLt, ↓reduceDIte, hc, mul_zero]
          rw [this]; simp only [linB, Matrix.of_apply, show ¬(c.val + 1 = r.val) by omega, and_false, ↓reduceIte]
      · have hreq : r = Fin.last (d + 1) := Fin.ext (by have := r.isLt; simp; omega)
        subst hreq
        have hLlast : linPolyB (zeroAppend a) z (Fin.last (d + 1)) (Fin.last (d + 1)) = 1 := by
          simp [linPolyB, linA, linB]
        have hsum_d : (∑ k : Fin (d + 1), linPolyB (zeroAppend a) z (Fin.last (d + 1)) k.castSucc *
            cand k.castSucc c) = -(z • cand (Fin.last d).castSucc c) := by
          rw [Finset.sum_eq_single (Fin.last d)]
          · simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
              show Fin.last (d + 1) ≠ (Fin.last d).castSucc from fun h => by
                have := congrArg Fin.val h; simp at this,
              Fin.val_last, Fin.val_castSucc, ne_eq, Nat.succ_ne_zero, not_false_eq_true,
              true_and, ↓reduceIte, zero_add, smul_neg, neg_mul]
            rw [smul_mul_assoc, one_mul]
          · intro k _ hk
            have hklt : k.val < d := by have := k.isLt; have : k.val ≠ d := fun h => hk (Fin.ext h); omega
            simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
              show Fin.last (d + 1) ≠ k.castSucc from fun h => by
                have := congrArg Fin.val h; simp at this; omega,
              Fin.val_last, Fin.val_castSucc, show k.val + 1 ≠ d + 1 by omega,
              Nat.succ_ne_zero, and_false, ↓reduceIte, smul_zero, add_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_d, hLlast, one_mul]
        by_cases hc : c.val < d + 1
        · simp only [cand, Matrix.of_apply, Fin.val_castSucc, Fin.val_last,
            show d < d + 1 by omega, ↓reduceDIte, lt_self_iff_false, hc, linB,
            Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and]
          by_cases hcd : c.val = d
          · simp [hcd]; abel
          · simp [hcd]
        · have hceq : c.val = d + 1 := by have := c.isLt; omega
          simp only [cand, Matrix.of_apply, Fin.val_castSucc, Fin.val_last,
            show d < d + 1 by omega, ↓reduceDIte, lt_self_iff_false, linB,
            hceq, show ¬(d + 1 + 1 = d + 1) by omega, and_false, ↓reduceIte, smul_zero, neg_zero, add_zero]
    have hEq := congrArg (fun x => Ring.inverse (linPolyB (zeroAppend a) z) * x) hcheck
    have hinv : Ring.inverse (linPolyB (zeroAppend a) z) * linPolyB (zeroAppend a) z = 1 := by
      rw [← isUnit_inv_val_eq_ringInverse hR'u]; exact isUnit_inv_val_mul hR'u
    rw [← mul_assoc, hinv, one_mul] at hEq
    intro r c; exact congrFun (congrFun hEq.symm r) c
  constructor
  · intro r c; ext i j
    rw [pencilProj_cstarMat_entry (zeroAppend a) hu', pencilProj_cstarMat_entry a hu]
    congr 1
    exact circleIntegral.integral_congr (by norm_num) fun z hz => by
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      rw [hmat z hn r.castSucc c.castSucc]; simp [r.isLt, c.isLt]
  · intro r; ext i j
    rw [pencilProj_cstarMat_entry (zeroAppend a) hu']
    have h0 : (∮ z in C(0, 1), bmatResMul (zeroAppend a) z
        r (Fin.last (d + 1)) i j) = 0 :=
      circleIntegral_eq_zero_of_eq_zero (by norm_num) _ fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn r (Fin.last (d + 1))]
        by_cases hr : r.val < d + 1 <;> simp [hr]
    rw [h0, smul_zero]; rfl

/-- Shift-append identity on spectral idempotent:
`P(shiftAppend a) = [[1, X], [0, P(a)]]`. -/
lemma pencilProj_shiftAppend_blocks {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) :
    let P'' := reblock (CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA (shiftAppend a))))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (d + 1) n)))))
    let P := reblock (CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB d n)))))
    P'' 0 0 = 1 ∧
    (∀ r : Fin (d + 1), P'' r.succ 0 = 0) ∧
    (∀ r c : Fin (d + 1), P'' r.succ c.succ = P r c) := by
  have hu'' : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (shiftAppend a) z) := fun z hz => by
    rw [polyEval_shiftAppend]
    have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    have hzu : IsUnit (z • (1 : Mat n A)) :=
      isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hzn, one_smul, mul_one],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hzn, one_smul, mul_one]⟩
    rw [show z • polyEval a z = (z • (1 : Mat n A)) * polyEval a z by rw [smul_mul_assoc, one_mul]]
    exact hzu.mul (hu z hz)
  have hmat : ∀ z : ℂ, ‖z‖ = 1 → ∀ r c : Fin (d + 2),
      bmatResMul (shiftAppend a) z r c =
        if hr : r.val = 0 then
          if hc : c.val = 0 then z⁻¹ • (1 : Mat n A)
          else z⁻¹ • bmatResMul a z 0 ⟨c.val - 1, by have := c.isLt; omega⟩
        else
          if hc : c.val = 0 then 0
          else bmatResMul a z
            ⟨r.val - 1, by have := r.isLt; omega⟩ ⟨c.val - 1, by have := c.isLt; omega⟩ :=
    fun z hz => by
      have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
      set R := Ring.inverse (linPolyB a z)
      set M := R * linB d n
      have hRu := (isUnit_linPolyB_iff a z).mpr (hu z hz)
      have hR''u := (isUnit_linPolyB_iff (shiftAppend a) z).mpr (hu'' z hz)
      have hmul : linPolyB a z * M = linB d n := by
        rw [← mul_assoc, show linPolyB a z * R = 1 from by
          change linPolyB a z * Ring.inverse (linPolyB a z) = 1
          rw [← isUnit_inv_val_eq_ringInverse hRu]; exact isUnit_mul_inv_val hRu, one_mul]
      let cand : BMat (d + 1) n A := Matrix.of fun r c =>
        if hr : r.val = 0 then
          if hc : c.val = 0 then z⁻¹ • (1 : Mat n A)
          else z⁻¹ • M 0 ⟨c.val - 1, by have := c.isLt; omega⟩
        else
          if hc : c.val = 0 then 0
          else M ⟨r.val - 1, by have := r.isLt; omega⟩ ⟨c.val - 1, by have := c.isLt; omega⟩
      have hcheck : linPolyB (shiftAppend a) z * cand = linB (d + 1) n := by
        refine Matrix.ext fun r c => ?_
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        by_cases hr : r.val = 0
        · have hrb : r = 0 := Fin.ext hr; subst hrb
          simp only [linPolyB, linA, linB, shiftAppend, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Fin.val_zero, ↓reduceIte, ↓reduceDIte, ne_eq, not_true_eq_false,
            false_and, smul_zero, zero_mul, zero_add, add_zero, Fin.val_succ, Nat.succ_ne_zero,
            Nat.add_sub_cancel]
          by_cases hc : c.val = 0
          · have hcb : c = 0 := Fin.ext hc; subst hcb; simp [cand]
          · have : (∑ k : Fin (d + 1), a k * cand k.succ c) =
                (linPolyB a z * M) 0 ⟨c.val - 1, by have := c.isLt; omega⟩ := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [cand, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, hc,
                Nat.add_sub_cancel, linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply,
                Fin.val_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, smul_zero, add_zero]
            rw [this, hmul]
            simp only [linB, Matrix.of_apply, Fin.val_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        · have hrz : r ≠ 0 := fun h => hr (by rw [h]; rfl)
          by_cases hr1 : r.val = 1
          · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hreq]
            have hsum0 : (∑ k : Fin (d + 1), linPolyB (shiftAppend a) z ⟨1, by omega⟩ k.succ *
                cand k.succ c) = cand (0 : Fin (d + 1)).succ c := by
              rw [Finset.sum_eq_single (0 : Fin (d + 1))]
              · simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply,
                  Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_zero,
                  show ¬(1 = 0) by omega, show ¬(0 + 1 + 1 = 1) by omega,
                  and_false, ↓reduceIte, smul_zero, add_zero, one_mul]
              · intro k _ hk
                have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
                simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply,
                  Matrix.of_apply, Fin.ext_iff, Fin.val_succ,
                  show ¬(1 = 0) by omega, show ¬(1 = k.val + 1) by omega,
                  show ¬(k.val + 1 + 1 = 1) by omega,
                  and_false, ↓reduceIte, smul_zero, add_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum0]
            have hL10 : linPolyB (shiftAppend a) z ⟨1, by omega⟩ 0 = -(z • (1 : Mat n A)) := by
              simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply,
                Matrix.of_apply, Fin.ext_iff, Fin.val_zero,
                show ¬(1 = 0) by omega, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                zero_add, smul_neg]
            rw [hL10]
            by_cases hc : c.val = 0
            · have hcb : c = 0 := Fin.ext hc; subst hcb
              simp only [cand, Matrix.of_apply, Fin.val_zero, Fin.val_succ, ↓reduceDIte,
                zero_add, linB, show ¬(1 = 0) by omega,
                ne_eq, not_false_eq_true, and_self, ↓reduceIte, neg_mul, smul_mul_assoc, one_mul,
                smul_smul, mul_inv_cancel₀ hzn, one_smul, add_zero]
            · simp only [cand, Matrix.of_apply, Fin.val_zero, Fin.val_succ, ↓reduceDIte,
                hc, linB,
                show ¬(1 = 0) by omega, show ¬(c.val + 1 = 1) by omega,
                and_false, ↓reduceIte, neg_mul, smul_mul_assoc, one_mul,
                smul_smul, mul_inv_cancel₀ hzn, one_smul]
              exact neg_add_cancel _
          · have hL0 : linPolyB (shiftAppend a) z r 0 = 0 := by
              simp [linPolyB, linA, linB, hrz, show (0 : ℕ) + 1 ≠ r.val by omega]
            rw [hL0, zero_mul, zero_add]
            by_cases hc : c.val = 0
            · have hcb : c = 0 := Fin.ext hc; subst hcb
              have : (∑ k : Fin (d + 1), linPolyB (shiftAppend a) z r k.succ * cand k.succ 0) = 0 :=
                Finset.sum_eq_zero fun k _ => by simp [cand]
              rw [this]; simp [linB, hrz, show (0 : ℕ) + 1 ≠ r.val by omega]
            · have : (∑ k : Fin (d + 1), linPolyB (shiftAppend a) z r k.succ * cand k.succ c) =
                  (linPolyB a z * M) ⟨r.val - 1, by have := r.isLt; omega⟩
                    ⟨c.val - 1, by have := c.isLt; omega⟩ := by
                rw [Matrix.mul_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [cand, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
                  hc, Nat.add_sub_cancel]
                congr 1
                simp only [linPolyB, linA, linB, Matrix.add_apply, Matrix.smul_apply,
                  Matrix.of_apply, hr, ↓reduceIte, show r.val - 1 ≠ 0 by omega, Fin.ext_iff,
                  Fin.val_succ, ne_eq, not_false_eq_true, true_and]
                have h1 : (r.val = k.val + 1) ↔ (r.val - 1 = k.val) := by omega
                have h2 : (k.val + 1 + 1 = r.val) ↔ (k.val + 1 = r.val - 1) := by omega
                simp [h1, h2]
              rw [this, hmul]
              simp only [linB, Matrix.of_apply, ne_eq, hr,
                show r.val - 1 ≠ 0 by omega, not_false_eq_true, true_and]
              have h2 : (c.val + 1 = r.val) ↔ (c.val - 1 + 1 = r.val - 1) := by omega
              simp [h2]
      have hEq := congrArg (fun x => Ring.inverse (linPolyB (shiftAppend a) z) * x) hcheck
      have hinv : Ring.inverse (linPolyB (shiftAppend a) z) * linPolyB (shiftAppend a) z = 1 := by
        rw [← isUnit_inv_val_eq_ringInverse hR''u]; exact isUnit_inv_val_mul hR''u
      rw [← mul_assoc, hinv, one_mul] at hEq
      intro r c; exact congrFun (congrFun hEq.symm r) c
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [pencilProj_cstarMat_entry (shiftAppend a) hu'']
    have hEq : (∮ z in C(0, 1), bmatResMul (shiftAppend a) z
        0 0 i j) = ∮ z in C(0, 1), (z - 0)⁻¹ • (1 : Mat n A) i j :=
      circleIntegral.integral_congr (by norm_num) fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn 0 0]; simp
    rw [hEq, circleIntegral_inv_sub_smul_const (mem_ball_self zero_lt_one) ((1 : Mat n A) i j),
      smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  · intro r; ext i j
    rw [pencilProj_cstarMat_entry (shiftAppend a) hu'']
    have h0 : (∮ z in C(0, 1), bmatResMul (shiftAppend a) z
        r.succ 0 i j) = 0 :=
      circleIntegral_eq_zero_of_eq_zero (by norm_num) _ fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn r.succ 0]; simp
    rw [h0, smul_zero]; rfl
  · intro r c; ext i j
    rw [pencilProj_cstarMat_entry (shiftAppend a) hu'', pencilProj_cstarMat_entry a hu]
    congr 1
    exact circleIntegral.integral_congr (by norm_num) fun z hz => by
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      rw [hmat z hn r.succ c.succ]; simp

/-- Linear Bott-loop identity on spectral idempotent:
`P(bottCoeffs p) = diag(p, 0)`. -/
lemma pencilProj_bottCoeffs_eq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    CStarMatrix.ofMatrixStarAlgEquiv.symm
      (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA (bottCoeffs p))))
        (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB 1 n)))) =
    unblock (linDiagBlock 1 n p 0) := by
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (bottCoeffs p) z) := fun z hz => by
    have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    rw [polyEval_bottCoeffs]
    exact isUnit_iff_exists.mpr ⟨(1 - p) + z⁻¹ • p,
      (loop_idem_mul_inv hp2 hzn).1, (loop_idem_mul_inv hp2 hzn).2⟩
  have hmat : ∀ z : ℂ, ‖z‖ = 1 → ∀ r c : Fin 2,
      bmatResMul (bottCoeffs p) z r c =
        if r = 0 ∧ c = 0 then z⁻¹ • p
        else if r = 1 ∧ c = 0 then -(1 - p)
        else 0 := fun z hz => by
    have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    have hRu := (isUnit_linPolyB_iff (bottCoeffs p) z).mpr (hu z hz)
    let cand : BMat 1 n A := Matrix.of fun r c =>
      if r = 0 ∧ c = 0 then z⁻¹ • p
      else if r = 1 ∧ c = 0 then -(1 - p)
      else 0
    have hcheck : linPolyB (bottCoeffs p) z * cand = linB 1 n := by
      refine Matrix.ext fun r c => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c
      · simp [linPolyB, linA, linB, bottCoeffs, cand, mul_sub, sub_mul, hp2]
      · simp [linPolyB, linA, linB, bottCoeffs, cand]
      · simp [linPolyB, linA, linB, bottCoeffs, cand, smul_smul, inv_mul_cancel₀ hzn]; abel
      · simp [linPolyB, linA, linB, bottCoeffs, cand]
    have hEq := congrArg (fun x => Ring.inverse (linPolyB (bottCoeffs p) z) * x) hcheck
    have hinv : Ring.inverse (linPolyB (bottCoeffs p) z) * linPolyB (bottCoeffs p) z = 1 := by
      rw [← isUnit_inv_val_eq_ringInverse hRu]; exact isUnit_inv_val_mul hRu
    rw [← mul_assoc, hinv, one_mul] at hEq
    intro r c; exact congrFun (congrFun hEq.symm r) c
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← unblock_reblock (CStarMatrix.ofMatrixStarAlgEquiv.symm
    (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA (bottCoeffs p))))
      (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB 1 n)))))]
  congr 1
  refine Matrix.ext fun r c => Matrix.ext fun i j => ?_
  rw [pencilProj_cstarMat_entry (bottCoeffs p) hu]
  fin_cases r <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hEq : (∮ z in C(0, 1), bmatResMul (bottCoeffs p) z 0 0 i j) =
        ∮ z in C(0, 1), (z - 0)⁻¹ • p i j :=
      circleIntegral.integral_congr (by norm_num) fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn 0 0]; simp
    rw [hEq, circleIntegral_inv_sub_smul_const (mem_ball_self zero_lt_one) (p i j),
      smul_smul, inv_mul_cancel₀ h2pi, one_smul]
    simp [linDiagBlock]
  · have h0 : (∮ z in C(0, 1), bmatResMul (bottCoeffs p) z 0 1 i j) = 0 :=
      circleIntegral_eq_zero_of_eq_zero (by norm_num) _ fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn 0 1]; simp
    rw [h0, smul_zero]; simp [linDiagBlock]
  · have hEq : (∮ z in C(0, 1), bmatResMul (bottCoeffs p) z 1 0 i j) =
        ∮ z in C(0, 1), (-(1 - p) : Mat n A) i j :=
      circleIntegral.integral_congr (by norm_num) fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn 1 0]; simp
    rw [hEq, circleIntegral_const_unit, smul_zero]; simp [linDiagBlock]
  · have h0 : (∮ z in C(0, 1), bmatResMul (bottCoeffs p) z 1 1 i j) = 0 :=
      circleIntegral_eq_zero_of_eq_zero (by norm_num) _ fun z hz => by
        have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
        rw [hmat z hn 1 1]; simp
    rw [h0, smul_zero]; simp [linDiagBlock]

end SpectralIdempotent

/-! ### Section 6: Bott periodicity isomorphism (Rørdam Chapter 11) -/

section BottPeriodicity

open scoped CStarAlgebra

/-- Unital `⋆`-algebra equivalence `C(Circle, Mat n A) ≃⋆ₐ[ℂ] Mat n C(Circle, A)`. -/
def circleMatEquiv (A : Type*) [CStarAlgebra A] (n : ℕ) :
    C(Circle, Mat n A) ≃⋆ₐ[ℂ] Mat n C(Circle, A) where
  toFun f := Matrix.of fun i j =>
    ⟨fun z => f z i j, (continuous_apply j).comp ((continuous_apply i).comp f.continuous)⟩
  invFun M :=
    ⟨fun z => Matrix.of fun i j => M i j z,
      continuous_pi fun i => continuous_pi fun j => (M i j).continuous⟩
  left_inv f := by ext z i j; rfl
  right_inv M := by ext i j z; rfl
  map_mul' f g := by
    ext i j z; simp [Matrix.mul_apply, Finset.sum_apply]
  map_add' f g := by ext i j z; rfl
  map_star' f := by ext i j z; rfl
  map_smul' c f := by ext i j z; rfl

private lemma continuous_circleMatEquiv {A : Type*} [CStarAlgebra A] (n : ℕ) :
    Continuous (circleMatEquiv A n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_eval))

/-- Block-diagonal unital `⋆`-algebra homomorphism `Mat m A × Mat n A →⋆ₐ[ℂ] Mat (m + n) A`. -/
private def diagSumHom (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] (m n : ℕ) :
    Mat m A × Mat n A →⋆ₐ[ℂ] Mat (m + n) A where
  toFun p := diagSum p.1 p.2
  map_one' := diagSum_one
  map_mul' p q := diagSum_mul p.1 q.1 p.2 q.2
  map_zero' := by
    ext i j
    change rectDiagSum (0 : Mat m A) (0 : Mat n A) i j = 0
    simp only [rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_add' p q := by
    ext i j
    change rectDiagSum (p.1 + q.1) (p.2 + q.2) i j = rectDiagSum p.1 p.2 i j + rectDiagSum q.1 q.2 i j
    simp only [rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    change diagSum (c • (1 : Mat m A)) (c • (1 : Mat n A)) = c • (1 : Mat (m + n) A)
    ext i j
    change rectDiagSum (c • (1 : Mat m A)) (c • (1 : Mat n A)) i j = c • (1 : Mat (m + n) A) i j
    have h1 := congrFun (congrFun (diagSum_one (A := A) (m := m) (n := n)) i) j
    change rectDiagSum (1 : Mat m A) (1 : Mat n A) i j = (1 : Mat (m + n) A) i j at h1
    rw [← h1]
    simp only [rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_star' p := by
    change diagSum (star p.1) (star p.2) = star (diagSum p.1 p.2)
    exact (diagSum_star p.1 p.2).symm

private lemma starAlgHom_map_ringInverse {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [Ring S] [StarRing S] [Algebra ℂ S] (φ : R →⋆ₐ[ℂ] S) {x : R} (hx : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) := by
  have hφx : IsUnit (φ x) := hx.map φ
  rw [← isUnit_inv_val_eq_ringInverse hx, ← isUnit_inv_val_eq_ringInverse hφx]
  have hmul : φ x * φ (hx.unit⁻¹ : Rˣ).val = 1 := by
    rw [← map_mul, isUnit_mul_inv_val hx, map_one]
  have h1 := congrArg (fun y => (hφx.unit⁻¹ : Sˣ).val * y) hmul
  rw [← mul_assoc, isUnit_inv_val_mul hφx, one_mul, mul_one] at h1
  exact h1

private lemma idemToProj_map_starAlgHom {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) (e : R) :
    φ (idemToProj e) = idemToProj (φ e) := by
  simp only [idemToProj, map_mul, map_star]
  rw [starAlgHom_map_ringInverse φ (isUnit_one_add_star_mul_self (e - star e))]
  simp only [map_add, map_one, map_mul, map_star, map_sub]

private lemma idemToProj_diagSum {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m n : ℕ} (p : Mat m A) (q : Mat n A) :
    idemToProj (CStarMatrix.ofMatrixStarAlgEquiv (diagSum p q)) =
      CStarMatrix.ofMatrixStarAlgEquiv
        (diagSum (CStarMatrix.ofMatrixStarAlgEquiv.symm (idemToProj (CStarMatrix.ofMatrixStarAlgEquiv p)))
                 (CStarMatrix.ofMatrixStarAlgEquiv.symm (idemToProj (CStarMatrix.ofMatrixStarAlgEquiv q)))) := by
  let ιC : CStarMatrix (Fin m) (Fin m) A × CStarMatrix (Fin n) (Fin n) A →⋆ₐ[ℂ]
      CStarMatrix (Fin (m + n)) (Fin (m + n)) A :=
    { toFun := fun x => CStarMatrix.ofMatrixStarAlgEquiv
        (diagSum (CStarMatrix.ofMatrixStarAlgEquiv.symm x.1) (CStarMatrix.ofMatrixStarAlgEquiv.symm x.2))
      map_one' := by simp [diagSum_one]
      map_mul' := fun x y => by simp [map_mul, diagSum_mul]
      map_zero' := by simp [show diagSum (0 : Mat m A) (0 : Mat n A) = 0 from (diagSumHom A m n).map_zero]
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        exact (congrArg CStarMatrix.ofMatrixStarAlgEquiv ((diagSumHom A m n).map_add _ _)).trans (map_add _ _ _)
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
          Prod.snd_one, map_smul, map_one]
        change CStarMatrix.ofMatrixStarAlgEquiv (diagSum (c • (1 : Mat m A)) (c • (1 : Mat n A))) = _
        have hc : diagSum (c • (1 : Mat m A)) (c • (1 : Mat n A)) = c • (1 : Mat (m + n) A) := by
          have h := (diagSumHom A m n).commutes c
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
          exact h
        rw [hc, map_smul, map_one]
      map_star' := fun x => by
        simp only [Prod.fst_star, Prod.snd_star, map_star]
        rw [← diagSum_star, map_star] }
  have hι := idemToProj_map_starAlgHom ιC
    (CStarMatrix.ofMatrixStarAlgEquiv p, CStarMatrix.ofMatrixStarAlgEquiv q)
  have hprod : idemToProj (CStarMatrix.ofMatrixStarAlgEquiv p, CStarMatrix.ofMatrixStarAlgEquiv q) =
      (idemToProj (CStarMatrix.ofMatrixStarAlgEquiv p), idemToProj (CStarMatrix.ofMatrixStarAlgEquiv q)) := by
    let xp := CStarMatrix.ofMatrixStarAlgEquiv p
    let xq := CStarMatrix.ofMatrixStarAlgEquiv q
    have hup := isUnit_one_add_star_mul_self (xp - star xp)
    have huq := isUnit_one_add_star_mul_self (xq - star xq)
    let uprod : (CStarMatrix (Fin m) (Fin m) A × CStarMatrix (Fin n) (Fin n) A)ˣ :=
      ⟨(1 + star (xp - star xp) * (xp - star xp), 1 + star (xq - star xq) * (xq - star xq)),
       ((hup.unit⁻¹ : _).val, (huq.unit⁻¹ : _).val),
       Prod.ext (isUnit_mul_inv_val hup) (isUnit_mul_inv_val huq),
       Prod.ext (isUnit_inv_val_mul hup) (isUnit_inv_val_mul huq)⟩
    have hinv : Ring.inverse (1 + star ((xp, xq) - star (xp, xq)) * ((xp, xq) - star (xp, xq))) =
        (Ring.inverse (1 + star (xp - star xp) * (xp - star xp)),
         Ring.inverse (1 + star (xq - star xq) * (xq - star xq))) := by
      change Ring.inverse uprod.val = _
      rw [Ring.inverse_unit uprod, ← isUnit_inv_val_eq_ringInverse hup, ← isUnit_inv_val_eq_ringInverse huq]
      rfl
    change (xp, xq) * star (xp, xq) * Ring.inverse (1 + star ((xp, xq) - star (xp, xq)) * ((xp, xq) - star (xp, xq))) =
      (xp * star xp * Ring.inverse (1 + star (xp - star xp) * (xp - star xp)),
       xq * star xq * Ring.inverse (1 + star (xq - star xq) * (xq - star xq)))
    rw [hinv]; rfl
  rw [hprod] at hι
  simpa [ιC] using hι.symm

/-- Self-adjoint projection associated to an idempotent matrix `e ∈ Mat n A`. -/
private noncomputable def idemToProjMat {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (e : Mat n A) : Mat n A :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm (idemToProj (CStarMatrix.ofMatrixStarAlgEquiv e))

private lemma idemToProjMat_isStarProj {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {e : Mat n A} (he : e * e = e) :
    IsStarProjection (idemToProjMat e) := by
  have heC : CStarMatrix.ofMatrixStarAlgEquiv e * CStarMatrix.ofMatrixStarAlgEquiv e =
      CStarMatrix.ofMatrixStarAlgEquiv e := by rw [← map_mul, he]
  have hp := (idemToProj_props heC).1
  exact ⟨by change idemToProjMat e * idemToProjMat e = idemToProjMat e
            simp only [idemToProjMat, ← map_mul, hp.isIdempotentElem.eq],
         by change star (idemToProjMat e) = idemToProjMat e
            simp only [idemToProjMat, ← map_star, hp.isSelfAdjoint.star_eq]⟩

private lemma idemToProjMat_of_isStarProj {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {p : Mat n A} (hp : IsStarProjection p) :
    idemToProjMat p = p := by
  have hpC : IsStarProjection (CStarMatrix.ofMatrixStarAlgEquiv p) :=
    ⟨by change _ * _ = _; rw [← map_mul, hp.isIdempotentElem.eq],
     by change star _ = _; rw [← map_star, hp.isSelfAdjoint.star_eq]⟩
  simp [idemToProjMat, idemToProj_of_isStarProjection hpC]

private lemma idemToProjMat_diagSum {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m n : ℕ} (p : Mat m A) (q : Mat n A) :
    idemToProjMat (diagSum p q) = diagSum (idemToProjMat p) (idemToProjMat q) := by
  simp only [idemToProjMat, idemToProj_diagSum, StarAlgEquiv.symm_apply_apply]

private lemma idemToProjMat_castMat {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m n : ℕ} (h : m = n) (e : Mat m A) :
    idemToProjMat (castMat h e) = castMat h (idemToProjMat e) := by
  subst h
  have : ∀ M : Mat m A, castMat rfl M = M := fun M => by ext i j; rfl
  simp [this]

private lemma classOf_idemToProjMat_eq_of_path {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (et : unitInterval → Mat n A) (hcont : Continuous et)
    (hidem : ∀ t, et t * et t = et t) :
    K0Unital.classOf (idemToProjMat (et 0)) (idemToProjMat_isStarProj (hidem 0)) =
      K0Unital.classOf (idemToProjMat (et 1)) (idemToProjMat_isStarProj (hidem 1)) := by
  have hpc : Continuous fun t : unitInterval => idemToProjMat (et t) :=
    CStarMatrix.ofMatrixL.symm.continuous.comp
      (continuous_idemToProj.comp (CStarMatrix.ofMatrixL.continuous.comp hcont))
  have hph : ProjHomotopic (idemToProjMat (et 0)) (idemToProjMat (et 1)) :=
    ⟨{ toFun := fun t => idemToProjMat (et t), continuous_toFun := hpc, source' := rfl, target' := rfl },
     fun t => idemToProjMat_isStarProj (hidem t)⟩
  have hv : (VMonoid.mk (idemToProjMat (et 0)) (idemToProjMat_isStarProj (hidem 0)) : VMonoid A) =
      VMonoid.mk (idemToProjMat (et 1)) (idemToProjMat_isStarProj (hidem 1)) :=
    Quotient.sound (ProjZeroEq.of_projHomotopic
      (idemToProjMat_isStarProj (hidem 0)) (idemToProjMat_isStarProj (hidem 1)) hph)
  exact congrArg (fun v : VMonoid A => (Quotient.mk _ (v, 0) : K0Unital A)) hv

private lemma classOf_castMat {A : Type*} [CStarAlgebra A] {m n : ℕ} (h : m = n)
    (p : Mat m A) (hp : IsStarProjection p) :
    K0Unital.classOf (castMat h p) (isStarProjection_castMat h hp) = K0Unital.classOf p hp := by
  subst h
  have hEq : castMat rfl p = p := by ext i j; rfl
  congr 1

/-- The flattened spectral idempotent `P(a) ∈ Mat ((d + 1) * n) A` of a polynomial `a`. -/
private noncomputable def linProjMat {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A) : Mat ((d + 1) * n) A :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm
    (pencilProj (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)))
      (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (A := A) d n))))

private lemma linProjMat_idem {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) :
    linProjMat a * linProjMat a = linProjMat a := by
  have huC : ∀ z : ℂ, ‖z‖ = 1 →
      IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)) +
        z • CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (A := A) d n))) := fun z hz => by
    have hsum : CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a)) +
        z • CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (A := A) d n)) =
        CStarMatrix.ofMatrixStarAlgEquiv (unblock (linPolyB a z)) := by
      simp [linPolyB, map_add, map_smul]
    rw [hsum]
    exact ((isUnit_linPolyB_iff a z).mpr (hu z hz)).map
      (unblockEquiv.trans CStarMatrix.ofMatrixStarAlgEquiv)
  simp only [linProjMat, ← map_mul, pencilProj_idem huC]

/-- Associated K₀-class `[idemToProj (P(a))]_0 ∈ K0Unital A`. -/
private noncomputable def polyK0 {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) : K0Unital A :=
  K0Unital.classOf (idemToProjMat (linProjMat a))
    (idemToProjMat_isStarProj (linProjMat_idem a hu))

private lemma polyK0_congr {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} {a b : Fin (d + 1) → Mat n A} (h : a = b)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval b z)) :
    polyK0 a ha = polyK0 b hb := by
  subst h; rfl

private lemma polyK0_zeroAppend {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) :
    polyK0 (zeroAppend a) (fun z hz => by rw [polyEval_zeroAppend]; exact hu z hz) =
      polyK0 a hu := by
  have hu' : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (zeroAppend a) z) :=
    fun z hz => by rw [polyEval_zeroAppend]; exact hu z hz
  set P' : BMat (d + 1) n A := reblock (linProjMat (zeroAppend a))
  set P : BMat d n A := reblock (linProjMat a)
  obtain ⟨hUL, hcol⟩ := pencilProj_zeroAppend_blocks a hu
  change ∀ (r c : Fin (d + 1)), P' r.castSucc c.castSucc = P r c at hUL
  change ∀ (r : Fin (d + 1 + 1)), P' r (Fin.last (d + 1)) = 0 at hcol
  have hP'2 : P' * P' = P' := by
    have h := congrArg reblock (linProjMat_idem (zeroAppend a) hu')
    have : reblock (linProjMat (zeroAppend a) * linProjMat (zeroAppend a)) = P' * P' := by
      change unblockEquiv.symm (linProjMat (zeroAppend a) * linProjMat (zeroAppend a)) = _
      exact map_mul unblockEquiv.symm _ _
    rwa [this] at h
  have hP2 : P * P = P := by
    have h := congrArg reblock (linProjMat_idem a hu)
    have : reblock (linProjMat a * linProjMat a) = P * P := by
      change unblockEquiv.symm (linProjMat a * linProjMat a) = _
      exact map_mul unblockEquiv.symm _ _
    rwa [this] at h
  let bt : unitInterval → BMat (d + 1) n A := fun t =>
    Matrix.of fun r c =>
      if hr : r.val < d + 1 then
        if hc : c.val < d + 1 then P ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < d + 1 then (t.1 : ℂ) • P' (Fin.last (d + 1)) c else 0
  have hbt_idem : ∀ t : unitInterval, bt t * bt t = bt t := fun t => by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hr : r.val < d + 1
    · simp only [bt, Matrix.of_apply, hr, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_mul, add_zero]
      by_cases hc : c.val < d + 1
      · simp only [hc, ↓reduceDIte]
        have := congrFun (congrFun hP2 ⟨r.val, hr⟩) ⟨c.val, hc⟩
        rw [Matrix.mul_apply] at this
        simpa only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte] using this
      · simp only [hc, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ => by simp [k.isLt]
    · have hreq : r = Fin.last (d + 1) := Fin.ext (by have := r.isLt; simp; omega)
      subst hreq
      simp only [bt, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_mul, add_zero]
      by_cases hc : c.val < d + 1
      · simp only [hc, ↓reduceDIte]
        have hrel := congrFun (congrFun hP'2 (Fin.last (d + 1))) c
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hcol, zero_mul, add_zero] at hrel
        simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte]
        calc ∑ k : Fin (d + 1), (t.1 : ℂ) • P' (Fin.last (d + 1)) k.castSucc * P k ⟨c.val, hc⟩
            = (t.1 : ℂ) • ∑ k : Fin (d + 1), P' (Fin.last (d + 1)) k.castSucc * P' k.castSucc c := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [smul_mul_assoc, ← hUL k ⟨c.val, hc⟩]; rfl
          _ = (t.1 : ℂ) • P' (Fin.last (d + 1)) c := by rw [hrel]
      · simp only [hc, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ => by simp [k.isLt]
  have hbt_cont : Continuous bt := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    by_cases hr : r.val < d + 1 <;> by_cases hc : c.val < d + 1 <;> simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
    · exact continuous_const
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const
    · exact continuous_const
  let et : unitInterval → Mat ((d + 1 + 1) * n) A := fun t => unblock (bt t)
  have het_cont : Continuous et := continuous_unblock.comp hbt_cont
  have het_idem : ∀ t, et t * et t = et t := fun t => by
    change unblock (bt t) * unblock (bt t) = unblock (bt t)
    rw [← map_mul, hbt_idem t]
  have he1 : et 1 = linProjMat (zeroAppend a) := by
    rw [← unblock_reblock (linProjMat (zeroAppend a))]
    refine congrArg unblock (Matrix.ext fun r c => ?_)
    change bt 1 r c = P' r c
    by_cases hr : r.val < d + 1 <;> by_cases hc : c.val < d + 1
    · simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      exact (hUL ⟨r.val, hr⟩ ⟨c.val, hc⟩).symm
    · have hceq : c = Fin.last (d + 1) := Fin.ext (by have := c.isLt; simp; omega)
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      exact (hceq ▸ hcol r).symm
    · have hreq : r = Fin.last (d + 1) := Fin.ext (by have := r.isLt; simp; omega)
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, Complex.ofReal_one, one_smul, hreq]
    · have hceq : c = Fin.last (d + 1) := Fin.ext (by have := c.isLt; simp; omega)
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      exact (hceq ▸ hcol r).symm
  have hcast : (d + 1) * n + n = (d + 1 + 1) * n := by ring
  have he0 : et 0 = castMat hcast (diagSum (linProjMat a) (0 : Mat n A)) := by
    ext x y
    set rx := finProdFinEquiv.symm x
    set ry := finProdFinEquiv.symm y
    have hx : x.val = rx.1.val * n + rx.2.val := by
      change x.val = (x.val / n) * n + x.val % n
      rw [mul_comm (x.val / n) n, Nat.div_add_mod]
    have hy : y.val = ry.1.val * n + ry.2.val := by
      change y.val = (y.val / n) * n + y.val % n
      rw [mul_comm (y.val / n) n, Nat.div_add_mod]
    change bt 0 rx.1 ry.1 rx.2 ry.2 = _
    rw [castMat_apply]
    have hlt_iff : ∀ (r : Fin (d + 1 + 1)) (i : Fin n),
        r.val * n + i.val < (d + 1) * n ↔ r.val < d + 1 := fun r i => by
      constructor
      · intro h; by_contra hc; push Not at hc
        have : (d + 1) * n ≤ r.val * n := Nat.mul_le_mul_right n hc
        omega
      · intro h
        have h1 : r.val + 1 ≤ d + 1 := h
        have h2 : (r.val + 1) * n ≤ (d + 1) * n := Nat.mul_le_mul_right n h1
        rw [Nat.add_mul, one_mul] at h2; omega
    by_cases hrx : rx.1.val < d + 1
    · have hxlt : x.val < (d + 1) * n := hx ▸ (hlt_iff rx.1 rx.2).mpr hrx
      have hcx : finCongr hcast.symm x = Fin.castAdd n ⟨x.val, hxlt⟩ := Fin.ext rfl
      by_cases hry : ry.1.val < d + 1
      · have hylt : y.val < (d + 1) * n := hy ▸ (hlt_iff ry.1 ry.2).mpr hry
        have hcy : finCongr hcast.symm y = Fin.castAdd n ⟨y.val, hylt⟩ := Fin.ext rfl
        rw [hcx, hcy, diagSum_apply_castAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte]
        change linProjMat a (finProdFinEquiv (⟨rx.1.val, hrx⟩, rx.2)) (finProdFinEquiv (⟨ry.1.val, hry⟩, ry.2)) =
          linProjMat a ⟨x.val, hxlt⟩ ⟨y.val, hylt⟩
        congr 1
        · exact Fin.ext (by change rx.2.val + n * rx.1.val = x.val; linarith)
        · exact Fin.ext (by change ry.2.val + n * ry.1.val = y.val; linarith)
      · have hylt : ¬y.val < (d + 1) * n := fun h => hry ((hlt_iff ry.1 ry.2).mp (hy ▸ h))
        have hcy : finCongr hcast.symm y = Fin.natAdd ((d + 1) * n) ⟨y.val - (d + 1) * n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hcx, hcy, diagSum_apply_castAdd_natAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte, Matrix.zero_apply]
    · have hxlt : ¬x.val < (d + 1) * n := fun h => hrx ((hlt_iff rx.1 rx.2).mp (hx ▸ h))
      have hcx : finCongr hcast.symm x = Fin.natAdd ((d + 1) * n) ⟨x.val - (d + 1) * n, by omega⟩ :=
        Fin.ext (by simp; omega)
      by_cases hry : ry.1.val < d + 1
      · have hylt : y.val < (d + 1) * n := hy ▸ (hlt_iff ry.1 ry.2).mpr hry
        have hcy : finCongr hcast.symm y = Fin.castAdd n ⟨y.val, hylt⟩ := Fin.ext rfl
        rw [hcx, hcy, diagSum_apply_natAdd_castAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, Complex.ofReal_zero, zero_smul]
        rfl
      · have hylt : ¬y.val < (d + 1) * n := fun h => hry ((hlt_iff ry.1 ry.2).mp (hy ▸ h))
        have hcy : finCongr hcast.symm y = Fin.natAdd ((d + 1) * n) ⟨y.val - (d + 1) * n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hcx, hcy, diagSum_apply_natAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte, Matrix.zero_apply]
  have hpath := classOf_idemToProjMat_eq_of_path et het_cont het_idem
  have h1 : K0Unital.classOf (idemToProjMat (et 1)) (idemToProjMat_isStarProj (het_idem 1)) =
      polyK0 (zeroAppend a) hu' := by
    simp only [polyK0, he1]
  have h0 : K0Unital.classOf (idemToProjMat (et 0)) (idemToProjMat_isStarProj (het_idem 0)) =
      polyK0 a hu := by
    have hEq_mat : idemToProjMat (et 0) =
        castMat hcast (diagSum (idemToProjMat (linProjMat a)) (0 : Mat n A)) := by
      rw [he0, idemToProjMat_castMat, idemToProjMat_diagSum,
        idemToProjMat_of_isStarProj (p := (0 : Mat n A)) (IsStarProjection.zero _)]
    calc K0Unital.classOf (idemToProjMat (et 0)) (idemToProjMat_isStarProj (het_idem 0))
        = K0Unital.classOf (castMat hcast (diagSum (idemToProjMat (linProjMat a)) (0 : Mat n A)))
            (isStarProjection_castMat hcast
              (isStarProjection_diagSum (idemToProjMat_isStarProj (linProjMat_idem a hu)) (IsStarProjection.zero _))) := by
            congr 1
      _ = K0Unital.classOf (diagSum (idemToProjMat (linProjMat a)) (0 : Mat n A))
            (isStarProjection_diagSum (idemToProjMat_isStarProj (linProjMat_idem a hu)) (IsStarProjection.zero _)) :=
            classOf_castMat hcast _ _
      _ = polyK0 a hu := K0Unital.classOf_diagSum_zero_right n _ _
  exact h1.symm.trans (hpath.symm.trans h0)

private lemma polyK0_shiftAppend {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (a : Fin (d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) :
    polyK0 (shiftAppend a) (fun z hz => by
      rw [polyEval_shiftAppend]
      have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
      have hzu : IsUnit (z • (1 : Mat n A)) :=
        isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ hzn, one_smul, mul_one],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ hzn, one_smul, mul_one]⟩
      rw [show z • polyEval a z = (z • (1 : Mat n A)) * polyEval a z by rw [smul_mul_assoc, one_mul]]
      exact hzu.mul (hu z hz)) =
      K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _) + polyK0 a hu := by
  have hu'' : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (shiftAppend a) z) := fun z hz => by
    rw [polyEval_shiftAppend]
    have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    have hzu : IsUnit (z • (1 : Mat n A)) :=
      isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hzn, one_smul, mul_one],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hzn, one_smul, mul_one]⟩
    rw [show z • polyEval a z = (z • (1 : Mat n A)) * polyEval a z by rw [smul_mul_assoc, one_mul]]
    exact hzu.mul (hu z hz)
  set P'' : BMat (d + 1) n A := reblock (linProjMat (shiftAppend a))
  set P : BMat d n A := reblock (linProjMat a)
  obtain ⟨h00, hcol, hLR⟩ := pencilProj_shiftAppend_blocks a hu
  change P'' 0 0 = 1 at h00
  change ∀ r : Fin (d + 1), P'' r.succ 0 = 0 at hcol
  change ∀ (r c : Fin (d + 1)), P'' r.succ c.succ = P r c at hLR
  have hP''2 : P'' * P'' = P'' := by
    have h := congrArg reblock (linProjMat_idem (shiftAppend a) hu'')
    have : reblock (linProjMat (shiftAppend a) * linProjMat (shiftAppend a)) = P'' * P'' := by
      change unblockEquiv.symm (linProjMat (shiftAppend a) * linProjMat (shiftAppend a)) = _
      exact map_mul unblockEquiv.symm _ _
    rwa [this] at h
  have hP2 : P * P = P := by
    have h := congrArg reblock (linProjMat_idem a hu)
    have : reblock (linProjMat a * linProjMat a) = P * P := by
      change unblockEquiv.symm (linProjMat a * linProjMat a) = _
      exact map_mul unblockEquiv.symm _ _
    rwa [this] at h
  let bt : unitInterval → BMat (d + 1) n A := fun t =>
    Matrix.of fun r c =>
      if hr : r.val = 0 then
        if hc : c.val = 0 then 1 else (t.1 : ℂ) • P'' 0 c
      else
        if hc : c.val = 0 then 0 else P ⟨r.val - 1, by have := r.isLt; omega⟩ ⟨c.val - 1, by have := c.isLt; omega⟩
  have hbt_idem : ∀ t : unitInterval, bt t * bt t = bt t := fun t => by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    by_cases hr : r.val = 0
    · have hrb : r = 0 := Fin.ext hr; subst hrb
      by_cases hc : c.val = 0
      · have hcb : c = 0 := Fin.ext hc; subst hcb
        simp [bt]
      · simp only [bt, Matrix.of_apply, Fin.val_zero, ↓reduceDIte, hc, one_mul, Fin.val_succ,
          Nat.succ_ne_zero, Nat.add_sub_cancel]
        have hrel := congrFun (congrFun hP''2 0) c
        rw [Matrix.mul_apply, Fin.sum_univ_succ, h00, one_mul] at hrel
        calc (t.1 : ℂ) • P'' 0 c + ∑ k : Fin (d + 1), (t.1 : ℂ) • P'' 0 k.succ * P k ⟨c.val - 1, by have := c.isLt; omega⟩
            = (t.1 : ℂ) • (P'' 0 c + ∑ k : Fin (d + 1), P'' 0 k.succ * P'' k.succ c) := by
                rw [smul_add, Finset.smul_sum]
                congr 1; refine Finset.sum_congr rfl fun k _ => ?_
                have hc_eq : c = (⟨c.val - 1, by have := c.isLt; omega⟩ : Fin (d + 1)).succ :=
                  Fin.ext (by simp; omega)
                rw [smul_mul_assoc, ← hLR k ⟨c.val - 1, by have := c.isLt; omega⟩, ← hc_eq]
          _ = (t.1 : ℂ) • P'' 0 c := by rw [hrel]
    · by_cases hc : c.val = 0
      · have hcb : c = 0 := Fin.ext hc; subst hcb
        simp [bt]
      · simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte, Fin.val_zero, zero_mul, zero_add,
          Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have := congrFun (congrFun hP2 ⟨r.val - 1, by have := r.isLt; omega⟩) ⟨c.val - 1, by have := c.isLt; omega⟩
        rw [Matrix.mul_apply] at this
        exact this
  have hbt_cont : Continuous bt := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    by_cases hr : r.val = 0 <;> by_cases hc : c.val = 0 <;> simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const
    · exact continuous_const
    · exact continuous_const
  let et : unitInterval → Mat ((d + 1 + 1) * n) A := fun t => unblock (bt t)
  have het_cont : Continuous et := continuous_unblock.comp hbt_cont
  have het_idem : ∀ t, et t * et t = et t := fun t => by
    change unblock (bt t) * unblock (bt t) = unblock (bt t)
    rw [← map_mul, hbt_idem t]
  have he1 : et 1 = linProjMat (shiftAppend a) := by
    rw [← unblock_reblock (linProjMat (shiftAppend a))]
    refine congrArg unblock (Matrix.ext fun r c => ?_)
    change bt 1 r c = P'' r c
    by_cases hr : r.val = 0 <;> by_cases hc : c.val = 0
    · have hrb : r = (0 : Fin (d + 1 + 1)) := Fin.ext hr
      have hcb : c = (0 : Fin (d + 1 + 1)) := Fin.ext hc
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      rw [hrb, hcb, h00]
    · have hrb : r = (0 : Fin (d + 1 + 1)) := Fin.ext hr
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, Complex.ofReal_one, one_smul, hrb]
    · have hcb : c = (0 : Fin (d + 1 + 1)) := Fin.ext hc
      have hre : r = (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (d + 1)).succ := Fin.ext (by simp; omega)
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      rw [hre, hcb, hcol]
    · have hre : r = (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (d + 1)).succ := Fin.ext (by simp; omega)
      have hce : c = (⟨c.val - 1, by have := c.isLt; omega⟩ : Fin (d + 1)).succ := Fin.ext (by simp; omega)
      simp only [bt, Matrix.of_apply, hr, hc, ↓reduceDIte]
      rw [hre, hce, hLR]
      congr 1
  have hcast : n + (d + 1) * n = (d + 1 + 1) * n := by ring
  have he0 : et 0 = castMat hcast (diagSum (1 : Mat n A) (linProjMat a)) := by
    ext x y
    set rx := finProdFinEquiv.symm x
    set ry := finProdFinEquiv.symm y
    have hx : x.val = rx.1.val * n + rx.2.val := by
      change x.val = (x.val / n) * n + x.val % n
      rw [mul_comm (x.val / n) n, Nat.div_add_mod]
    have hy : y.val = ry.1.val * n + ry.2.val := by
      change y.val = (y.val / n) * n + y.val % n
      rw [mul_comm (y.val / n) n, Nat.div_add_mod]
    change bt 0 rx.1 ry.1 rx.2 ry.2 = _
    rw [castMat_apply]
    have hlt_iff : ∀ (r : Fin (d + 1 + 1)) (i : Fin n), r.val * n + i.val < n ↔ r.val = 0 := fun r i => by
      constructor
      · intro h; by_contra hc
        have h1 : 1 ≤ r.val := Nat.pos_of_ne_zero hc
        have h2 : n ≤ r.val * n := by simpa using Nat.mul_le_mul_right n h1
        omega
      · intro h; simp [h, i.isLt]
    by_cases hrx : rx.1.val = 0
    · have hxlt : x.val < n := hx ▸ (hlt_iff rx.1 rx.2).mpr hrx
      have hcx : finCongr hcast.symm x = Fin.castAdd ((d + 1) * n) ⟨x.val, hxlt⟩ := Fin.ext rfl
      by_cases hry : ry.1.val = 0
      · have hylt : y.val < n := hy ▸ (hlt_iff ry.1 ry.2).mpr hry
        have hcy : finCongr hcast.symm y = Fin.castAdd ((d + 1) * n) ⟨y.val, hylt⟩ := Fin.ext rfl
        rw [hcx, hcy, diagSum_apply_castAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte, Matrix.one_apply, Fin.ext_iff]
        have : rx.2.val = ry.2.val ↔ x.val = y.val := by rw [hx, hy, hrx, hry]; simp
        simp [this]
      · have hylt : ¬y.val < n := fun h => hry ((hlt_iff ry.1 ry.2).mp (hy ▸ h))
        have hcy : finCongr hcast.symm y = Fin.natAdd n ⟨y.val - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [hcx, hcy, diagSum_apply_castAdd_natAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, Complex.ofReal_zero, zero_smul]
        rfl
    · have hxlt : ¬x.val < n := fun h => hrx ((hlt_iff rx.1 rx.2).mp (hx ▸ h))
      have hcx : finCongr hcast.symm x = Fin.natAdd n ⟨x.val - n, by omega⟩ := Fin.ext (by simp; omega)
      by_cases hry : ry.1.val = 0
      · have hylt : y.val < n := hy ▸ (hlt_iff ry.1 ry.2).mpr hry
        have hcy : finCongr hcast.symm y = Fin.castAdd ((d + 1) * n) ⟨y.val, hylt⟩ := Fin.ext rfl
        rw [hcx, hcy, diagSum_apply_natAdd_castAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte, Matrix.zero_apply]
      · have hylt : ¬y.val < n := fun h => hry ((hlt_iff ry.1 ry.2).mp (hy ▸ h))
        have hcy : finCongr hcast.symm y = Fin.natAdd n ⟨y.val - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [hcx, hcy, diagSum_apply_natAdd]
        simp only [bt, Matrix.of_apply, hrx, hry, ↓reduceDIte]
        change linProjMat a (finProdFinEquiv (⟨rx.1.val - 1, by omega⟩, rx.2))
            (finProdFinEquiv (⟨ry.1.val - 1, by omega⟩, ry.2)) =
          linProjMat a ⟨x.val - n, by omega⟩ ⟨y.val - n, by omega⟩
        congr 1 <;> apply Fin.ext
        · change rx.2.val + n * (rx.1.val - 1) = x.val - n
          have h1 : rx.1.val * n = n * (rx.1.val - 1) + n := by
            conv_lhs => rw [show rx.1.val = (rx.1.val - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul, mul_comm]
          omega
        · change ry.2.val + n * (ry.1.val - 1) = y.val - n
          have h1 : ry.1.val * n = n * (ry.1.val - 1) + n := by
            conv_lhs => rw [show ry.1.val = (ry.1.val - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul, mul_comm]
          omega
  have hpath := classOf_idemToProjMat_eq_of_path et het_cont het_idem
  have h1 : K0Unital.classOf (idemToProjMat (et 1)) (idemToProjMat_isStarProj (het_idem 1)) =
      polyK0 (shiftAppend a) hu'' := by
    simp only [polyK0, he1]
  have h0 : K0Unital.classOf (idemToProjMat (et 0)) (idemToProjMat_isStarProj (het_idem 0)) =
      K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _) + polyK0 a hu := by
    have hEq_mat : idemToProjMat (et 0) =
        castMat hcast (diagSum (1 : Mat n A) (idemToProjMat (linProjMat a))) := by
      rw [he0, idemToProjMat_castMat, idemToProjMat_diagSum,
        idemToProjMat_of_isStarProj (IsStarProjection.one _)]
    calc K0Unital.classOf (idemToProjMat (et 0)) (idemToProjMat_isStarProj (het_idem 0))
        = K0Unital.classOf (castMat hcast (diagSum (1 : Mat n A) (idemToProjMat (linProjMat a))))
            (isStarProjection_castMat hcast
              (isStarProjection_diagSum (IsStarProjection.one _) (idemToProjMat_isStarProj (linProjMat_idem a hu)))) := by
            congr 1
      _ = K0Unital.classOf (diagSum (1 : Mat n A) (idemToProjMat (linProjMat a)))
            (isStarProjection_diagSum (IsStarProjection.one _) (idemToProjMat_isStarProj (linProjMat_idem a hu))) :=
            classOf_castMat hcast _ _
      _ = K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _) + polyK0 a hu :=
            K0Unital.classOf_diagSum _ _ _ _
  exact h1.symm.trans (hpath.symm.trans h0)

private lemma polyK0_bottCoeffs {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    polyK0 (bottCoeffs p) (fun z hz => by
      have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
      rw [polyEval_bottCoeffs]
      exact isUnit_iff_exists.mpr ⟨(1 - p) + z⁻¹ • p,
        (loop_idem_mul_inv hp.isIdempotentElem.eq hzn).1,
        (loop_idem_mul_inv hp.isIdempotentElem.eq hzn).2⟩) =
      K0Unital.classOf p hp := by
  have hEq : linProjMat (bottCoeffs p) = unblock (linDiagBlock 1 n p 0) :=
    pencilProj_bottCoeffs_eq p hp
  have hcast : n + n = (1 + 1) * n := by ring
  have hdiag : unblock (linDiagBlock 1 n p 0) = castMat hcast (diagSum p (0 : Mat n A)) := by
    ext x y
    set rx := finProdFinEquiv.symm x
    set ry := finProdFinEquiv.symm y
    have hx : x.val = rx.1.val * n + rx.2.val := by
      change x.val = (x.val / n) * n + x.val % n
      rw [mul_comm (x.val / n) n, Nat.div_add_mod]
    have hy : y.val = ry.1.val * n + ry.2.val := by
      change y.val = (y.val / n) * n + y.val % n
      rw [mul_comm (y.val / n) n, Nat.div_add_mod]
    change linDiagBlock 1 n p 0 rx.1 ry.1 rx.2 ry.2 = _
    rw [castMat_apply]
    have hlt_iff : ∀ (r : Fin 2) (i : Fin n), r.val * n + i.val < n ↔ r.val = 0 := fun r i => by
      fin_cases r <;> simp [i.isLt]
    by_cases hrx : rx.1.val = 0
    · have hxlt : x.val < n := hx ▸ (hlt_iff rx.1 rx.2).mpr hrx
      have hcx : finCongr hcast.symm x = Fin.castAdd n ⟨x.val, hxlt⟩ := Fin.ext rfl
      by_cases hry : ry.1.val = 0
      · have hylt : y.val < n := hy ▸ (hlt_iff ry.1 ry.2).mpr hry
        have hcy : finCongr hcast.symm y = Fin.castAdd n ⟨y.val, hylt⟩ := Fin.ext rfl
        rw [hcx, hcy, diagSum_apply_castAdd]
        simp only [linDiagBlock, Matrix.of_apply]
        rw [ite_eq_left ⟨hrx, hry⟩]
        congr 1
        · exact Fin.ext (by rw [hx, hrx]; simp)
        · exact Fin.ext (by rw [hy, hry]; simp)
      · have hylt : ¬y.val < n := fun h => hry ((hlt_iff ry.1 ry.2).mp (hy ▸ h))
        have hcy : finCongr hcast.symm y = Fin.natAdd n ⟨y.val - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [hcx, hcy, diagSum_apply_castAdd_natAdd]
        simp only [linDiagBlock, Matrix.of_apply]
        rw [ite_eq_right (fun h => hry h.2)]; simp
    · have hxlt : ¬x.val < n := fun h => hrx ((hlt_iff rx.1 rx.2).mp (hx ▸ h))
      have hcx : finCongr hcast.symm x = Fin.natAdd n ⟨x.val - n, by omega⟩ := Fin.ext (by simp; omega)
      by_cases hry : ry.1.val = 0
      · have hylt : y.val < n := hy ▸ (hlt_iff ry.1 ry.2).mpr hry
        have hcy : finCongr hcast.symm y = Fin.castAdd n ⟨y.val, hylt⟩ := Fin.ext rfl
        rw [hcx, hcy, diagSum_apply_natAdd_castAdd]
        simp only [linDiagBlock, Matrix.of_apply]
        rw [ite_eq_right (fun h => hrx h.1)]; simp
      · have hylt : ¬y.val < n := fun h => hry ((hlt_iff ry.1 ry.2).mp (hy ▸ h))
        have hcy : finCongr hcast.symm y = Fin.natAdd n ⟨y.val - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [hcx, hcy, diagSum_apply_natAdd]
        simp only [linDiagBlock, Matrix.of_apply]
        rw [ite_eq_right (fun h => hrx h.1)]
        have h1 : 1 ≤ rx.1.val := Nat.pos_of_ne_zero hrx
        simp [h1]
  have hsp : IsStarProjection (castMat hcast (diagSum p (0 : Mat n A))) :=
    isStarProjection_castMat hcast (isStarProjection_diagSum hp (IsStarProjection.zero _))
  unfold polyK0
  have hid : idemToProjMat (linProjMat (bottCoeffs p)) = castMat hcast (diagSum p (0 : Mat n A)) := by
    rw [hEq, hdiag, idemToProjMat_of_isStarProj hsp]
  calc K0Unital.classOf (idemToProjMat (linProjMat (bottCoeffs p))) _
      = K0Unital.classOf (castMat hcast (diagSum p (0 : Mat n A))) hsp := by congr 1
    _ = K0Unital.classOf (diagSum p (0 : Mat n A)) (isStarProjection_diagSum hp (IsStarProjection.zero _)) :=
        classOf_castMat hcast _ _
    _ = K0Unital.classOf p hp := K0Unital.classOf_diagSum_zero_right n p hp

/-- Degree-1 Laurent polynomial `z(1 - p + z p)` representing `bottLoop p`. -/
private def bottLaurent {A : Type*} [Ring A] {n : ℕ} (p : Mat n A) : Fin (2 * 1 + 1) → Mat n A :=
  shiftAppend (bottCoeffs p)

private lemma laurentLoop_bottLaurent {A : Type*} [CStarAlgebra A] {n : ℕ}
    (p : Mat n A) (hp : IsStarProjection p) :
    laurentLoop (bottLaurent p) = (bottLoop p hp).1 := by
  ext i j z
  simp only [laurentLoop, Matrix.of_apply, ContinuousMap.coe_mk, bottLaurent, shiftAppend, bottCoeffs,
    bottLoop_apply]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceDIte, ↓reduceIte]
  norm_num

private lemma polyK0_bottLaurent {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (p : Mat n A) (hp : IsStarProjection p)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (bottLaurent p) z)) :
    polyK0 (bottLaurent p) hu =
      K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _) + K0Unital.classOf p hp := by
  have hu0 : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (bottCoeffs p) z) := fun z hz => by
    have hzn : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    rw [polyEval_bottCoeffs]
    exact isUnit_iff_exists.mpr ⟨(1 - p) + z⁻¹ • p,
      (loop_idem_mul_inv hp.isIdempotentElem.eq hzn).1,
      (loop_idem_mul_inv hp.isIdempotentElem.eq hzn).2⟩
  exact (polyK0_shiftAppend (bottCoeffs p) hu0).trans (congrArg _ (polyK0_bottCoeffs p hp))

private lemma polyK0_padLaurent {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n d D : ℕ} (h : d ≤ D) (a : Fin (2 * d + 1) → Mat n A)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z)) :
    polyK0 (padLaurent h a) (fun z hz => by
      let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
      have h1 := polyEval_eq_zpow_mul_laurentLoop (padLaurent h a) zc
      have h2 := polyEval_eq_zpow_mul_laurentLoop a zc
      rw [laurentLoop_padLaurent h a] at h1
      have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
      have hzu : IsUnit ((z ^ D) • (1 : Mat n A)) :=
        isUnit_iff_exists.mpr ⟨(z ^ D)⁻¹ • 1,
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero D hzn), one_smul, mul_one],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero D hzn), one_smul, mul_one]⟩
      have hzu_d : IsUnit ((z ^ d)⁻¹ • (1 : Mat n A)) :=
        isUnit_iff_exists.mpr ⟨(z ^ d) • 1,
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero d hzn), one_smul, mul_one],
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero d hzn), one_smul, mul_one]⟩
      have hev : IsUnit (evalMat zc (laurentLoop a)) := by
        have := hzu_d.mul (hu z hz)
        rwa [h2, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero d hzn), one_smul] at this
      change IsUnit (polyEval (padLaurent h a) (zc : ℂ))
      rw [h1, show (zc : ℂ) ^ D • evalMat zc (laurentLoop a) =
        ((zc : ℂ) ^ D • (1 : Mat n A)) * evalMat zc (laurentLoop a) by rw [smul_mul_assoc, one_mul]]
      exact hzu.mul hev) =
      ((D - d : ℕ) : ℤ) • K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _) + polyK0 a hu := by
  have hstep : ∀ (k : ℕ) (b : Fin (2 * k + 1) → Mat n A)
      (hb : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval b z)),
      polyK0 (padLaurent (Nat.le_succ k) b) (fun z hz => by
        let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
        have h1 := polyEval_eq_zpow_mul_laurentLoop (padLaurent (Nat.le_succ k) b) zc
        have h2 := polyEval_eq_zpow_mul_laurentLoop b zc
        rw [laurentLoop_padLaurent (Nat.le_succ k) b] at h1
        have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
        have hzu : IsUnit (z • (1 : Mat n A)) :=
          isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
            by rw [smul_mul_smul_comm, mul_inv_cancel₀ hzn, one_smul, mul_one],
            by rw [smul_mul_smul_comm, inv_mul_cancel₀ hzn, one_smul, mul_one]⟩
        have : polyEval (padLaurent (Nat.le_succ k) b) z = (z • (1 : Mat n A)) * polyEval b z := by
          change polyEval (padLaurent (Nat.le_succ k) b) (zc : ℂ) = _
          rw [h1, h2, smul_mul_assoc, one_mul, smul_smul, pow_succ']
        rw [this]; exact hzu.mul (hb z hz)) =
      K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _) + polyK0 b hb := fun k b hb => by
    have heq : padLaurent (Nat.le_succ k) b = zeroAppend (shiftAppend b) := by
      funext m
      simp only [padLaurent, zeroAppend, shiftAppend]
      by_cases h1 : m.val = 0
      · simp [h1]
      · by_cases h2 : m.val < 2 * k + 2
        · have hm : k + 1 - k ≤ m.val ∧ m.val ≤ k + 1 + k := by omega
          simp only [hm, ↓reduceDIte, h2, h1]
          exact congrArg b (Fin.ext (by dsimp only; omega))
        · have hm : ¬(k + 1 - k ≤ m.val ∧ m.val ≤ k + 1 + k) := by omega
          simp only [hm, ↓reduceDIte, h2]
    have hshift_u : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (shiftAppend b) z) := fun z hz => by
      rw [polyEval_shiftAppend]
      have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
      have hzu : IsUnit (z • (1 : Mat n A)) :=
        isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ hzn, one_smul, mul_one],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ hzn, one_smul, mul_one]⟩
      rw [show z • polyEval b z = (z • (1 : Mat n A)) * polyEval b z by rw [smul_mul_assoc, one_mul]]
      exact hzu.mul (hb z hz)
    have hEq_k0 : polyK0 (padLaurent (Nat.le_succ k) b) (by rw [heq]; intro z hz; rw [polyEval_zeroAppend]; exact hshift_u z hz) =
        polyK0 (zeroAppend (shiftAppend b)) (fun z hz => by rw [polyEval_zeroAppend]; exact hshift_u z hz) :=
      polyK0_congr heq _ _
    rw [hEq_k0, polyK0_zeroAppend (shiftAppend b) hshift_u, polyK0_shiftAppend b hb]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero =>
      have heq : padLaurent (Nat.le_refl d) a = a := by
        funext m; simp [padLaurent, show m.val ≤ d + d by omega]
      simp only [Nat.add_zero, Nat.sub_self, Nat.cast_zero, zero_smul, zero_add]
      exact polyK0_congr heq _ _
  | succ t ih =>
      have hcomp : padLaurent (Nat.le_add_right d (t + 1)) a =
          padLaurent (Nat.le_succ (d + t)) (padLaurent (Nat.le_add_right d t) a) := by
        funext m
        have h1 : d + (t + 1) - d = t + 1 := Nat.add_sub_cancel_left d (t + 1)
        have h2 : d + t - d = t := Nat.add_sub_cancel_left d t
        have h3 : d + (t + 1) - (d + t) = 1 := by omega
        have hsucc : (d + t).succ = d + (t + 1) := (Nat.add_succ d t).symm
        simp only [padLaurent, hsucc, h1, h2, h3]
        by_cases hL : t + 1 ≤ m.val ∧ m.val ≤ d + (t + 1) + d
        · have hR : 1 ≤ m.val ∧ m.val ≤ d + (t + 1) + (d + t) := by omega
          have hR2 : t ≤ m.val - 1 ∧ m.val - 1 ≤ d + t + d := by omega
          rw [dite_eq_left hL, dite_eq_left hR, dite_eq_left hR2]
          exact congrArg a (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right hL]
          by_cases hR : 1 ≤ m.val ∧ m.val ≤ d + (t + 1) + (d + t)
          · have hR2 : ¬(t ≤ m.val - 1 ∧ m.val - 1 ≤ d + t + d) := by omega
            rw [dite_eq_left hR, dite_eq_right hR2]
          · rw [dite_eq_right hR]
      have hu_mid : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval (padLaurent (Nat.le_add_right d t) a) z) :=
        fun z hz => by
          let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
          have h1 := polyEval_eq_zpow_mul_laurentLoop (padLaurent (Nat.le_add_right d t) a) zc
          have h2 := polyEval_eq_zpow_mul_laurentLoop a zc
          rw [laurentLoop_padLaurent] at h1
          have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
          have hzu : IsUnit ((z ^ (d + t)) • (1 : Mat n A)) :=
            isUnit_iff_exists.mpr ⟨(z ^ (d + t))⁻¹ • 1,
              by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one],
              by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one]⟩
          have hzu_d : IsUnit ((z ^ d)⁻¹ • (1 : Mat n A)) :=
            isUnit_iff_exists.mpr ⟨(z ^ d) • 1,
              by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one],
              by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one]⟩
          have hev : IsUnit (evalMat zc (laurentLoop a)) := by
            have := hzu_d.mul (hu z hz)
            rwa [h2, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hzn), one_smul] at this
          change IsUnit (polyEval (padLaurent (Nat.le_add_right d t) a) (zc : ℂ))
          rw [h1, show (zc : ℂ) ^ (d + t) • evalMat zc (laurentLoop a) =
            ((zc : ℂ) ^ (d + t) • (1 : Mat n A)) * evalMat zc (laurentLoop a) by rw [smul_mul_assoc, one_mul]]
          exact hzu.mul hev
      have hu_next : ∀ z : ℂ, ‖z‖ = 1 →
          IsUnit (polyEval (padLaurent (Nat.le_succ (d + t)) (padLaurent (Nat.le_add_right d t) a)) z) :=
        hcomp ▸ (by
          intro z hz
          let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
          have h1 := polyEval_eq_zpow_mul_laurentLoop (padLaurent (Nat.le_add_right d (t + 1)) a) zc
          rw [laurentLoop_padLaurent] at h1
          have h2 := polyEval_eq_zpow_mul_laurentLoop a zc
          have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
          have hzu : IsUnit ((zc : ℂ) ^ (d + (t + 1)) • (1 : Mat n A)) :=
            isUnit_iff_exists.mpr ⟨((zc : ℂ) ^ (d + (t + 1)))⁻¹ • 1,
              by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one],
              by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one]⟩
          have hzu_d : IsUnit (((zc : ℂ) ^ d)⁻¹ • (1 : Mat n A)) :=
            isUnit_iff_exists.mpr ⟨(zc : ℂ) ^ d • 1,
              by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one],
              by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero _ hzn), one_smul, mul_one]⟩
          have hev : IsUnit (evalMat zc (laurentLoop a)) := by
            have := hzu_d.mul (hu z hz)
            rwa [h2, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hzn), one_smul] at this
          change IsUnit (polyEval (padLaurent (Nat.le_add_right d (t + 1)) a) (zc : ℂ))
          rw [h1, show (zc : ℂ) ^ (d + (t + 1)) • evalMat zc (laurentLoop a) =
            ((zc : ℂ) ^ (d + (t + 1)) • (1 : Mat n A)) * evalMat zc (laurentLoop a) by rw [smul_mul_assoc, one_mul]]
          exact hzu.mul hev)
      have hEq_k0 : polyK0 (padLaurent (Nat.le_add_right d (t + 1)) a) (hcomp.symm ▸ hu_next) =
          polyK0 (padLaurent (Nat.le_succ (d + t)) (padLaurent (Nat.le_add_right d t) a)) hu_next :=
        polyK0_congr hcomp _ _
      rw [hEq_k0, hstep (d + t) _ hu_mid, ih (Nat.le_add_right d t)]
      simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

/-- Operator-norm bound on `CStarMatrix.ofMatrixL` in terms of entry norms. -/
private lemma exists_ofMatrixL_entry_bound {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : Mat k B, (∀ i j, ‖M i j‖ < ε) →
      ‖CStarMatrix.ofMatrixStarAlgEquiv M‖ < 1 / 3 := by
  have hcont : Continuous (fun f : Fin k × Fin k → B =>
      CStarMatrix.ofMatrixStarAlgEquiv (Matrix.of fun i j => f (i, j))) :=
    CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j))
  obtain ⟨ε, hεpos, hε⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (1 / 3) (by norm_num)
  refine ⟨ε, hεpos, fun M hM => ?_⟩
  have hd : dist (fun p : Fin k × Fin k => M p.1 p.2) 0 < ε := by
    rw [dist_zero_right]
    exact (pi_norm_lt_iff hεpos).mpr fun p => hM p.1 p.2
  have hres := hε hd
  rw [show (Matrix.of fun i j => (0 : Fin k × Fin k → B) (i, j)) = 0 from Matrix.ext fun _ _ => rfl,
    map_zero, dist_zero_right] at hres
  exact hres

private lemma isUnit_polyEval_of_laurent_close {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [PartialOrder C(Circle, A)] [StarOrderedRing C(Circle, A)]
    {n d : ℕ} (u : unitary (Mat n C(Circle, A)))
    (a : Fin (2 * d + 1) → Mat n A)
    (hdist : ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop a) -
      CStarMatrix.ofMatrixStarAlgEquiv u.1‖ < 1) :
    ∀ z : ℂ, ‖z‖ = 1 → IsUnit (polyEval a z) := fun z hz => by
  let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
  have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
  obtain ⟨hg, _⟩ := joined_polarMat_of_norm_lt_one u (laurentLoop a) hdist
  have hev : IsUnit (evalMat zc (laurentLoop a)) := by
    have := (isUnit_circleMat_iff (laurentLoop a)).mp hg zc
    simpa using this.map CStarMatrix.ofMatrixStarAlgEquiv.symm
  have hzu : IsUnit ((z ^ d) • (1 : Mat n A)) :=
    isUnit_iff_exists.mpr ⟨(z ^ d)⁻¹ • 1,
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero d hzn), one_smul, mul_one],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero d hzn), one_smul, mul_one]⟩
  change IsUnit (polyEval a (zc : ℂ))
  rw [polyEval_eq_zpow_mul_laurentLoop a zc,
    show (zc : ℂ) ^ d • evalMat zc (laurentLoop a) =
      ((zc : ℂ) ^ d • (1 : Mat n A)) * evalMat zc (laurentLoop a) by rw [smul_mul_assoc, one_mul]]
  exact hzu.mul hev

/-- **Injectivity of the Bott map** `β_A : K₀(A) →+ K₁(C(Circle, A))` (Rørdam Section 11.1). -/
theorem bottMapUnital_injective (A : Type*) [CStarAlgebra A] :
    Function.Injective (bottMapUnital A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder C(Circle, A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(Circle, A) := CStarAlgebra.spectralOrderedRing _
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, p, q, hp, hq, rfl⟩ := K0Unital.exists_eq_classOf_sub x
  have hEqK1 : K1Unital.classOf (bottLoop p hp) = K1Unital.classOf (bottLoop q hq) := by
    rw [map_sub, sub_eq_zero, bottMapUnital_classOf, bottMapUnital_classOf] at hx
    exact hx
  obtain ⟨k, hnk, _, hjoined⟩ := Quotient.exact hEqK1
  let p' : Mat k A := castMat (Nat.add_sub_cancel' hnk) (diagSum p (0 : Mat (k - n) A))
  let q' : Mat k A := castMat (Nat.add_sub_cancel' hnk) (diagSum q (0 : Mat (k - n) A))
  have hp' : IsStarProjection p' :=
    isStarProjection_castMat _ (isStarProjection_diagSum hp (IsStarProjection.zero _))
  have hq' : IsStarProjection q' :=
    isStarProjection_castMat _ (isStarProjection_diagSum hq (IsStarProjection.zero _))
  have hbott_embed : ∀ (r : Mat n A) (hr : IsStarProjection r),
      unitaryEmbedTo hnk (bottLoop r hr) =
        bottLoop (castMat (Nat.add_sub_cancel' hnk) (diagSum r (0 : Mat (k - n) A)))
          (isStarProjection_castMat _ (isStarProjection_diagSum hr (IsStarProjection.zero _))) := by
    intro r hr
    apply Subtype.ext; ext i j z
    change castMat (Nat.add_sub_cancel' hnk)
      (diagSum (bottLoop r hr).1 (1 : Mat (k - n) C(Circle, A))) i j z =
        ((1 - castMat (Nat.add_sub_cancel' hnk) (diagSum r (0 : Mat (k - n) A))) +
          (z : ℂ) • castMat (Nat.add_sub_cancel' hnk) (diagSum r (0 : Mat (k - n) A))) i j
    have h1eq : (1 : Mat k A) = castMat (Nat.add_sub_cancel' hnk) (diagSum (1 : Mat n A) (1 : Mat (k - n) A)) := by
      rw [diagSum_one, map_one]
    conv_rhs => rw [h1eq, ← map_sub, ← map_smul, ← map_add]
    rw [castMat_apply, castMat_apply]
    set ci := finCongr (Nat.add_sub_cancel' hnk).symm i
    set cj := finCongr (Nat.add_sub_cancel' hnk).symm j
    have hci : ci = finSumFinEquiv (finSumFinEquiv.symm ci) := (Equiv.apply_symm_apply _ _).symm
    have hcj : cj = finSumFinEquiv (finSumFinEquiv.symm cj) := (Equiv.apply_symm_apply _ _).symm
    rw [hci, hcj]
    cases finSumFinEquiv.symm ci <;> cases finSumFinEquiv.symm cj
    · simp only [finSumFinEquiv_apply_left, diagSum_apply_castAdd, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply]
      rw [bottLoop_apply]; rfl
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        diagSum_apply_castAdd_natAdd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        sub_zero, smul_zero, add_zero]
      rfl
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        diagSum_apply_natAdd_castAdd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        sub_zero, smul_zero, add_zero]
      rfl
    · simp only [finSumFinEquiv_apply_right, diagSum_apply_natAdd, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, sub_zero, smul_zero, add_zero,
        Matrix.one_apply]
      split_ifs <;> rfl
  have hbp : unitaryEmbedTo hnk (bottLoop p hp) = bottLoop p' hp' := hbott_embed p hp
  have hbq : unitaryEmbedTo hnk (bottLoop q hq) = bottLoop q' hq' := hbott_embed q hq
  rw [hbp, hbq] at hjoined
  obtain ⟨γ⟩ := hjoined
  have hγC_cont : Continuous fun t : unitInterval => CStarMatrix.ofMatrixStarAlgEquiv (γ t).1 :=
    CStarMatrix.ofMatrixL.continuous.comp (continuous_subtype_val.comp γ.continuous)
  have huc : UniformContinuous fun t : unitInterval => CStarMatrix.ofMatrixStarAlgEquiv (γ t).1 :=
    CompactSpace.uniformContinuous_of_continuous hγC_cont
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (1 / 3) (by norm_num)
  obtain ⟨M, hMpos⟩ := exists_nat_gt (1 / δ)
  have hM1 : 1 ≤ M := by
    by_contra hc; push Not at hc
    have hM0 : M = 0 := by omega
    subst hM0; simp at hMpos; linarith [div_pos (one_pos : (0 : ℝ) < 1) hδpos]
  let ts : Fin (M + 1) → unitInterval := fun i =>
    ⟨(i.val : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩
  have hstep_dist : ∀ i : Fin M,
      ‖CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.succ)).1 -
        CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖ < 1 / 3 := fun i => by
    have hd : dist (ts i.succ) (ts i.castSucc) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [ts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδpos).mp hMpos; linarith)
    simpa [dist_eq_norm] using hδ hd
  obtain ⟨ε, hεpos, hε⟩ := exists_ofMatrixL_entry_bound (B := C(Circle, A)) k
  have happrox_int : ∀ i : Fin (M + 1),
      ∃ (di : ℕ) (ai : Fin (2 * di + 1) → Mat k A),
        1 ≤ di ∧
        ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop ai) -
          CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i)).1‖ < 1 / 3 := fun i => by
    obtain ⟨di, ai, hai⟩ := exists_laurent_approx (γ (ts i)).1 hεpos
    refine ⟨max 1 di, padLaurent (le_max_right 1 di) ai, le_max_left 1 di, ?_⟩
    rw [laurentLoop_padLaurent]
    exact hε (laurentLoop ai - (γ (ts i)).1) fun r c => by
      simpa [Matrix.sub_apply] using hai r c
  let pack : Fin (M + 1) → Σ di : ℕ, Fin (2 * di + 1) → Mat k A := fun i =>
    if i.val = 0 then ⟨1, bottLaurent p'⟩
    else if i.val = M then ⟨1, bottLaurent q'⟩
    else ⟨(happrox_int i).choose, (happrox_int i).choose_spec.choose⟩
  let di : Fin (M + 1) → ℕ := fun i => (pack i).1
  let ai : ∀ i : Fin (M + 1), Fin (2 * di i + 1) → Mat k A := fun i => (pack i).2
  have hdi_ge : ∀ i, 1 ≤ di i := fun i => by
    dsimp only [di, pack]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact (happrox_int i).choose_spec.choose_spec.1
  have hai_dist : ∀ i, ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (ai i)) -
      CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i)).1‖ < 1 / 3 := fun i => by
    by_cases hi0 : i.val = 0
    · have hieq : i = 0 := Fin.ext hi0; subst hieq
      have hts0 : ts 0 = 0 := Subtype.ext (by simp [ts])
      have hp0 : pack 0 = ⟨1, bottLaurent p'⟩ := by simp [pack]
      change ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (pack 0).2) -
        CStarMatrix.ofMatrixStarAlgEquiv (γ (ts 0)).1‖ < 1 / 3
      rw [hp0, hts0, γ.source, laurentLoop_bottLaurent p' hp', sub_self, norm_zero]; norm_num
    · by_cases hiM : i.val = M
      · have hieq : i = Fin.last M := Fin.ext hiM; subst hieq
        have htsM : ts (Fin.last M) = 1 :=
          Subtype.ext (by simp [ts, div_self (by positivity : (M : ℝ) ≠ 0)])
        have hpM : pack (Fin.last M) = ⟨1, bottLaurent q'⟩ := by
          simp [pack, show M ≠ 0 by omega]
        change ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (pack (Fin.last M)).2) -
          CStarMatrix.ofMatrixStarAlgEquiv (γ (ts (Fin.last M))).1‖ < 1 / 3
        rw [hpM, htsM, γ.target, laurentLoop_bottLaurent q' hq', sub_self, norm_zero]; norm_num
      · have hpi : pack i = ⟨(happrox_int i).choose, (happrox_int i).choose_spec.choose⟩ := by
          dsimp only [pack]; rw [ite_eq_right hi0, ite_eq_right hiM]
        change ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (pack i).2) -
          CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i)).1‖ < 1 / 3
        rw [hpi]
        exact (happrox_int i).choose_spec.choose_spec.2
  let d : ℕ := Finset.univ.sup di
  have h1d : 1 ≤ d := (hdi_ge 0).trans (Finset.le_sup (Finset.mem_univ (0 : Fin (M + 1))))
  let bi : Fin (M + 1) → (Fin (2 * d + 1) → Mat k A) := fun i =>
    padLaurent (Finset.le_sup (Finset.mem_univ i)) (ai i)
  have hbi_dist : ∀ i : Fin (M + 1),
      ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i)) -
        CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i)).1‖ < 1 / 3 := fun i => by
    rw [show laurentLoop (bi i) = laurentLoop (ai i) from laurentLoop_padLaurent _ _]
    exact hai_dist i
  have hbi_u : ∀ (i : Fin (M + 1)) (z : ℂ), ‖z‖ = 1 → IsUnit (polyEval (bi i) z) := fun i =>
    isUnit_polyEval_of_laurent_close (γ (ts i)) (bi i) ((hbi_dist i).trans (by norm_num))
  have hchain : ∀ i : Fin M, polyK0 (bi i.castSucc) (hbi_u i.castSucc) = polyK0 (bi i.succ) (hbi_u i.succ) := fun i => by
    let seg : unitInterval → (Fin (2 * d + 1) → Mat k A) := fun s m =>
      ((1 - s.1 : ℝ) : ℂ) • bi i.castSucc m + (s.1 : ℂ) • bi i.succ m
    have hseg_loop : ∀ s : unitInterval,
        laurentLoop (seg s) = ((1 - s.1 : ℝ) : ℂ) • laurentLoop (bi i.castSucc) + (s.1 : ℂ) • laurentLoop (bi i.succ) := fun s => by
      ext r c z
      simp only [laurentLoop, Matrix.of_apply, ContinuousMap.coe_mk, Matrix.add_apply,
        Matrix.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, seg, smul_add,
        Finset.sum_add_distrib, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ => ?_ <;> rw [smul_comm]
    have hseg_close : ∀ s : unitInterval,
        ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (seg s)) -
          CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖ < 1 := fun s => by
      have hs0 : 0 ≤ s.1 := s.2.1
      have hs1 : s.1 ≤ 1 := s.2.2
      have hdecomp : CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (seg s)) -
          CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 =
          ((1 - s.1 : ℝ) : ℂ) • (CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.castSucc)) -
            CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1) +
          (s.1 : ℂ) • (CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
            CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1) := by
        rw [hseg_loop, map_add, map_smul, map_smul, smul_sub, smul_sub]
        have h1 : ((1 - s.1 : ℝ) : ℂ) + (s.1 : ℂ) = 1 := by push_cast; ring
        have hsum : ((1 - s.1 : ℝ) : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 +
            (s.1 : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 =
            CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 := by rw [← add_smul, h1, one_smul]
        symm
        calc ((1 - s.1 : ℝ) : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.castSucc)) -
              ((1 - s.1 : ℝ) : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 +
              ((s.1 : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
              (s.1 : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1)
            = ((1 - s.1 : ℝ) : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.castSucc)) +
              (s.1 : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
              (((1 - s.1 : ℝ) : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 +
              (s.1 : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1) := by abel
          _ = ((1 - s.1 : ℝ) : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.castSucc)) +
              (s.1 : ℂ) • CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
              CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1 := by rw [hsum]
      have hsucc_dist : ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
          CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖ < 2 / 3 := by
        calc ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
              CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖
            = ‖(CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
                CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.succ)).1) +
               (CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.succ)).1 -
                CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1)‖ := by congr 1; abel
          _ ≤ ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
                CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.succ)).1‖ +
              ‖CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.succ)).1 -
                CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖ := norm_add_le _ _
          _ < 1 / 3 + 1 / 3 := add_lt_add (hbi_dist i.succ) (hstep_dist i)
          _ = 2 / 3 := by norm_num
      calc ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (seg s)) -
            CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖
          ≤ (1 - s.1) * ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.castSucc)) -
              CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖ +
            s.1 * ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop (bi i.succ)) -
              CStarMatrix.ofMatrixStarAlgEquiv (γ (ts i.castSucc)).1‖ := by
              rw [hdecomp]
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr hs1), Real.norm_of_nonneg hs0]
        _ < (1 - s.1) * (1 / 3) + s.1 * (2 / 3) := by
              by_cases hsz : s.1 = 0
              · rw [hsz]; simpa using hbi_dist i.castSucc
              · have hspos : 0 < s.1 := lt_of_le_of_ne hs0 (Ne.symm hsz)
                nlinarith [hbi_dist i.castSucc, hsucc_dist]
        _ ≤ 2 / 3 := by linarith
        _ < 1 := by norm_num
    have hseg_u : ∀ (s : unitInterval) (z : ℂ), ‖z‖ = 1 → IsUnit (polyEval (seg s) z) :=
      fun s => isUnit_polyEval_of_laurent_close (γ (ts i.castSucc)) (seg s) (hseg_close s)
    let aP : unitInterval → CStarMatrix (Fin ((2 * d + 1) * k)) (Fin ((2 * d + 1) * k)) A :=
      fun s => CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA (seg s)))
    let bP : unitInterval → CStarMatrix (Fin ((2 * d + 1) * k)) (Fin ((2 * d + 1) * k)) A :=
      fun _ => CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (A := A) (2 * d) k))
    have haP_cont : Continuous aP := by
      refine CStarMatrix.ofMatrixL.continuous.comp (continuous_unblock.comp ?_)
      refine continuous_pi fun r => continuous_pi fun c => ?_
      by_cases hr : r.val = 0
      · simp only [linA, Matrix.of_apply, hr, ↓reduceIte, seg]
        exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
      · simp only [linA, Matrix.of_apply, hr, ↓reduceIte]; exact continuous_const
    have huP : ∀ s z, ‖z‖ = 1 → IsUnit (aP s + z • bP s) := fun s z hz => by
      have hsum : aP s + z • bP s = CStarMatrix.ofMatrixStarAlgEquiv (unblock (linPolyB (seg s) z)) := by
        simp [aP, bP, linPolyB, map_add, map_smul]
      rw [hsum]
      exact ((isUnit_linPolyB_iff (seg s) z).mpr (hseg_u s z hz)).map
        (unblockEquiv.trans CStarMatrix.ofMatrixStarAlgEquiv)
    have hcont_proj := continuous_pencilProj_of_path aP bP haP_cont continuous_const huP
    let et : unitInterval → Mat ((2 * d + 1) * k) A := fun s => linProjMat (seg s)
    have het_cont : Continuous et := CStarMatrix.ofMatrixL.symm.continuous.comp hcont_proj
    have het_idem : ∀ s, et s * et s = et s := fun s => linProjMat_idem (seg s) (hseg_u s)
    have hpath := classOf_idemToProjMat_eq_of_path et het_cont het_idem
    have hs0 : seg 0 = bi i.castSucc := by funext m; simp [seg]
    have hs1 : seg 1 = bi i.succ := by funext m; simp [seg]
    have h0eq : polyK0 (bi i.castSucc) (hbi_u i.castSucc) =
        K0Unital.classOf (idemToProjMat (et 0)) (idemToProjMat_isStarProj (het_idem 0)) :=
      polyK0_congr hs0.symm _ (hseg_u 0)
    have h1eq : K0Unital.classOf (idemToProjMat (et 1)) (idemToProjMat_isStarProj (het_idem 1)) =
        polyK0 (bi i.succ) (hbi_u i.succ) :=
      polyK0_congr hs1 (hseg_u 1) _
    exact h0eq.trans (hpath.trans h1eq)
  have hchain_all : ∀ j : ℕ, (hj : j < M + 1) →
      polyK0 (bi 0) (hbi_u 0) = polyK0 (bi ⟨j, hj⟩) (hbi_u ⟨j, hj⟩) := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        have hstep := hchain ⟨j, by omega⟩
        exact (ih (by omega)).trans hstep
  have hends : polyK0 (bi 0) (hbi_u 0) = polyK0 (bi (Fin.last M)) (hbi_u (Fin.last M)) :=
    hchain_all M (Nat.lt_succ_self M)
  have hbi0_eq : bi 0 = padLaurent h1d (bottLaurent p') := by
    have hp0 : pack 0 = ⟨1, bottLaurent p'⟩ := by simp [pack]
    funext m
    change padLaurent (Finset.le_sup (f := di) (Finset.mem_univ (0 : Fin (M + 1)))) (pack 0).2 m =
      padLaurent h1d (bottLaurent p') m
    generalize Finset.le_sup (f := di) (Finset.mem_univ (0 : Fin (M + 1))) = hle0
    have : ∀ (s : Σ di : ℕ, Fin (2 * di + 1) → Mat k A) (hs : s = ⟨1, bottLaurent p'⟩)
        (hle : s.1 ≤ d), padLaurent hle s.2 m = padLaurent h1d (bottLaurent p') m := by
      rintro _ rfl hle; rfl
    exact this (pack 0) hp0 hle0
  have hbiM_eq : bi (Fin.last M) = padLaurent h1d (bottLaurent q') := by
    have hpM : pack (Fin.last M) = ⟨1, bottLaurent q'⟩ := by simp [pack, show M ≠ 0 by omega]
    funext m
    change padLaurent (Finset.le_sup (f := di) (Finset.mem_univ (Fin.last M))) (pack (Fin.last M)).2 m =
      padLaurent h1d (bottLaurent q') m
    generalize Finset.le_sup (f := di) (Finset.mem_univ (Fin.last M)) = hleM
    have : ∀ (s : Σ di : ℕ, Fin (2 * di + 1) → Mat k A) (hs : s = ⟨1, bottLaurent q'⟩)
        (hle : s.1 ≤ d), padLaurent hle s.2 m = padLaurent h1d (bottLaurent q') m := by
      rintro _ rfl hle; rfl
    exact this (pack (Fin.last M)) hpM hleM
  have hbott_u : ∀ (r : Mat k A) (hr : IsStarProjection r) (z : ℂ),
      ‖z‖ = 1 → IsUnit (polyEval (bottLaurent r) z) := fun r hr z hz => by
    have hzn : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
    let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
    have h1 := polyEval_eq_zpow_mul_laurentLoop (bottLaurent r) zc
    rw [laurentLoop_bottLaurent r hr] at h1
    change IsUnit (polyEval (bottLaurent r) (zc : ℂ))
    rw [h1]
    have hzu : IsUnit ((z ^ (1 : ℕ)) • (1 : Mat k A)) :=
      isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
        by rw [pow_one, smul_mul_smul_comm, mul_inv_cancel₀ hzn, one_smul, mul_one],
        by rw [pow_one, smul_mul_smul_comm, inv_mul_cancel₀ hzn, one_smul, mul_one]⟩
    have hev_eq : evalMat zc (bottLoop r hr).1 = (1 - r) + z • r := by
      ext i j
      change (bottLoop r hr).1 i j zc = ((1 - r) + z • r) i j
      rw [bottLoop_apply]; rfl
    have hev : IsUnit (evalMat zc (bottLoop r hr).1) := by
      rw [hev_eq]
      exact isUnit_iff_exists.mpr ⟨(1 - r) + z⁻¹ • r,
        (loop_idem_mul_inv hr.isIdempotentElem.eq hzn).1,
        (loop_idem_mul_inv hr.isIdempotentElem.eq hzn).2⟩
    rw [show (z ^ 1) • evalMat zc (bottLoop r hr).1 =
      ((z ^ 1) • (1 : Mat k A)) * evalMat zc (bottLoop r hr).1 by rw [smul_mul_assoc, one_mul]]
    exact hzu.mul hev
  have hbp_u := hbott_u p' hp'
  have hbq_u := hbott_u q' hq'
  have hlhs : polyK0 (bi 0) (hbi_u 0) =
      ((d : ℕ) : ℤ) • K0Unital.classOf (1 : Mat k A) (IsStarProjection.one _) + K0Unital.classOf p' hp' := by
    have hEq0 : polyK0 (bi 0) (hbi_u 0) =
        polyK0 (padLaurent h1d (bottLaurent p')) (hbi0_eq ▸ hbi_u 0) :=
      polyK0_congr hbi0_eq _ _
    rw [hEq0, polyK0_padLaurent h1d (bottLaurent p') hbp_u, polyK0_bottLaurent p' hp' hbp_u, ← add_assoc]
    congr 1
    set u1 := K0Unital.classOf (1 : Mat k A) (IsStarProjection.one _)
    calc ((d - 1 : ℕ) : ℤ) • u1 + u1
        = ((d - 1 : ℕ) : ℤ) • u1 + (1 : ℤ) • u1 := by rw [one_smul]
      _ = (((d - 1 : ℕ) : ℤ) + 1) • u1 := (add_smul _ _ _).symm
      _ = ((d : ℕ) : ℤ) • u1 := by congr 1; omega
  have hrhs : polyK0 (bi (Fin.last M)) (hbi_u (Fin.last M)) =
      ((d : ℕ) : ℤ) • K0Unital.classOf (1 : Mat k A) (IsStarProjection.one _) + K0Unital.classOf q' hq' := by
    have hEqM : polyK0 (bi (Fin.last M)) (hbi_u (Fin.last M)) =
        polyK0 (padLaurent h1d (bottLaurent q')) (hbiM_eq ▸ hbi_u (Fin.last M)) :=
      polyK0_congr hbiM_eq _ _
    rw [hEqM, polyK0_padLaurent h1d (bottLaurent q') hbq_u, polyK0_bottLaurent q' hq' hbq_u, ← add_assoc]
    congr 1
    set u1 := K0Unital.classOf (1 : Mat k A) (IsStarProjection.one _)
    calc ((d - 1 : ℕ) : ℤ) • u1 + u1
        = ((d - 1 : ℕ) : ℤ) • u1 + (1 : ℤ) • u1 := by rw [one_smul]
      _ = (((d - 1 : ℕ) : ℤ) + 1) • u1 := (add_smul _ _ _).symm
      _ = ((d : ℕ) : ℤ) • u1 := by congr 1; omega
  have hpq' : K0Unital.classOf p' hp' = K0Unital.classOf q' hq' :=
    add_left_cancel (hlhs.symm.trans (hends.trans hrhs))
  have hp_eq : K0Unital.classOf p' hp' = K0Unital.classOf p hp :=
    (classOf_castMat (Nat.add_sub_cancel' hnk) (diagSum p (0 : Mat (k - n) A))
      (isStarProjection_diagSum hp (IsStarProjection.zero _))).trans
      (K0Unital.classOf_diagSum_zero_right (k - n) p hp)
  have hq_eq : K0Unital.classOf q' hq' = K0Unital.classOf q hq :=
    (classOf_castMat (Nat.add_sub_cancel' hnk) (diagSum q (0 : Mat (k - n) A))
      (isStarProjection_diagSum hq (IsStarProjection.zero _))).trans
      (K0Unital.classOf_diagSum_zero_right (k - n) q hq)
  exact sub_eq_zero.mpr (hp_eq.symm.trans (hpq'.trans hq_eq))

/-! ### Surjectivity, unital Bott equivalence, and non-unital Bott periodicity -/

private lemma starAlgHom_map_sqrt {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) {a : R} (ha : 0 ≤ a) :
    CFC.sqrt (φ a) = φ (CFC.sqrt a) := by
  have hsqrt_nn : 0 ≤ CFC.sqrt a := CFC.sqrt_nonneg a
  have hφa_nn : 0 ≤ φ a := by
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at ha ⊢
    obtain ⟨x, hx⟩ := ha
    exact ⟨φ x, by rw [hx, map_mul, map_star]⟩
  have hφr_nn : 0 ≤ φ (CFC.sqrt a) := by
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsqrt_nn ⊢
    obtain ⟨x, hx⟩ := hsqrt_nn
    exact ⟨φ x, by rw [hx, map_mul, map_star]⟩
  refine (CFC.sqrt_eq_iff (φ a) (φ (CFC.sqrt a)) hφa_nn hφr_nn).mpr ?_
  rw [← map_mul, CFC.sqrt_mul_sqrt_self a ha]

private def cstarMatLiftHom {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) R →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) S where
  toFun M := CStarMatrix.ofMatrixStarAlgEquiv (mapMat n φ (CStarMatrix.ofMatrixStarAlgEquiv.symm M))
  map_one' := by simp
  map_mul' M N := by simp [map_mul]
  map_zero' := by simp
  map_add' M N := by simp [map_add]
  map_star' M := by simp [map_star]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, map_smul, map_one]

private lemma polarCStar_map_starAlgHom {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) {n : ℕ} (g : (CStarMatrix (Fin n) (Fin n) R)ˣ) :
    polarCStar (Units.map (cstarMatLiftHom φ n).toMonoidHom g) =
      ⟨cstarMatLiftHom φ n (polarCStar g).1,
        Unitary.mem_iff.mpr ⟨by
          rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (polarCStar g).2).1, map_one], by
          rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (polarCStar g).2).2, map_one]⟩⟩ := by
  let ψ := cstarMatLiftHom φ n
  have hpos : star (ψ g.1) * ψ g.1 = ψ (star g.1 * g.1) := by rw [map_mul, map_star]
  have hsq : CFC.sqrt (star (ψ g.1) * ψ g.1) = ψ (CFC.sqrt (star g.1 * g.1)) :=
    (congrArg CFC.sqrt hpos).trans (starAlgHom_map_sqrt ψ (star_mul_self_nonneg g.1))
  have hsg_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg g.1)).mpr ((IsUnit.star g.isUnit).mul g.isUnit)
  have hψsg_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg (ψ g.1))).mpr
    ((IsUnit.star (Units.map ψ.toMonoidHom g).isUnit).mul (Units.map ψ.toMonoidHom g).isUnit)
  have hinv_eq : (hψsg_u.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) S)ˣ).val =
      ψ (hsg_u.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) R)ˣ).val := by
    have hmul : (hψsg_u.unit : CStarMatrix (Fin n) (Fin n) S) *
        ψ (hsg_u.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) R)ˣ).val = 1 := by
      change CFC.sqrt (star (ψ g.1) * ψ g.1) * ψ _ = 1
      rw [hsq, ← map_mul, show CFC.sqrt (star g.1 * g.1) *
        (hsg_u.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) R)ˣ).val = 1 from hsg_u.unit.mul_inv, map_one]
    calc (hψsg_u.unit⁻¹ : (CStarMatrix (Fin n) (Fin n) S)ˣ).val
        = (hψsg_u.unit⁻¹ : _).val * 1 := (mul_one _).symm
      _ = (hψsg_u.unit⁻¹ : _).val * ((hψsg_u.unit : _).val * ψ (hsg_u.unit⁻¹ : _).val) := by rw [hmul]
      _ = ((hψsg_u.unit⁻¹ : _).val * (hψsg_u.unit : _).val) * ψ (hsg_u.unit⁻¹ : _).val := (mul_assoc _ _ _).symm
      _ = ψ (hsg_u.unit⁻¹ : _).val := by rw [hψsg_u.unit.inv_mul, one_mul]
  apply Subtype.ext
  change ψ g.1 * (hψsg_u.unit⁻¹ : _).val = ψ (g.1 * (hsg_u.unit⁻¹ : _).val)
  rw [hinv_eq, map_mul]

private lemma polarCStar_unitary_mul {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) R))
    (g : (CStarMatrix (Fin n) (Fin n) R)ˣ) :
    let uU : (CStarMatrix (Fin n) (Fin n) R)ˣ :=
      Units.mk u.1 (star u.1) (Unitary.mem_iff.mp u.2).2 (Unitary.mem_iff.mp u.2).1
    polarCStar (uU * g) = u * polarCStar g := by
  intro uU
  have hpos : star (u.1 * g.1) * (u.1 * g.1) = star g.1 * g.1 := by
    calc star (u.1 * g.1) * (u.1 * g.1)
        = (star g.1 * star u.1) * (u.1 * g.1) := by rw [star_mul]
      _ = star g.1 * ((star u.1 * u.1) * g.1) := by simp only [mul_assoc]
      _ = star g.1 * g.1 := by rw [(Unitary.mem_iff.mp u.2).1, one_mul]
  have hs_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg g.1)).mpr ((IsUnit.star g.isUnit).mul g.isUnit)
  have hus_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg (u.1 * g.1))).mpr
    ((IsUnit.star (uU * g).isUnit).mul (uU * g).isUnit)
  have hunit_eq : hus_u.unit = hs_u.unit := Units.ext (by
    change CFC.sqrt (star (u.1 * g.1) * (u.1 * g.1)) = CFC.sqrt (star g.1 * g.1)
    rw [hpos])
  apply Subtype.ext
  change (u.1 * g.1) * (hus_u.unit⁻¹ : _).val = u.1 * (g.1 * (hs_u.unit⁻¹ : _).val)
  rw [hunit_eq, mul_assoc]

private lemma polarCStar_mul_unitary {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    (g : (CStarMatrix (Fin n) (Fin n) R)ˣ)
    (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    let uU : (CStarMatrix (Fin n) (Fin n) R)ˣ :=
      Units.mk u.1 (star u.1) (Unitary.mem_iff.mp u.2).2 (Unitary.mem_iff.mp u.2).1
    polarCStar (g * uU) = polarCStar g * u := by
  intro uU
  let s := star g.1 * g.1
  let r := CFC.sqrt s
  have hr_nn : 0 ≤ r := CFC.sqrt_nonneg s
  have hpos : star (g.1 * u.1) * (g.1 * u.1) = star u.1 * s * u.1 := by
    simp only [s, star_mul, mul_assoc]
  have hconj_nn : 0 ≤ star u.1 * r * u.1 := by
    obtain ⟨r1, hr1⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr_nn
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
    exact ⟨r1 * u.1, by simp only [star_mul, hr1, mul_assoc]⟩
  have hpos_nn : 0 ≤ star u.1 * s * u.1 := by
    rw [← hpos]; exact star_mul_self_nonneg _
  have hsq : CFC.sqrt (star (g.1 * u.1) * (g.1 * u.1)) = star u.1 * r * u.1 := by
    rw [hpos]
    refine (CFC.sqrt_eq_iff _ _ hpos_nn hconj_nn).mpr ?_
    calc (star u.1 * r * u.1) * (star u.1 * r * u.1)
        = star u.1 * r * (u.1 * star u.1) * r * u.1 := by simp only [mul_assoc]
      _ = star u.1 * (r * r) * u.1 := by
            rw [(Unitary.mem_iff.mp u.2).2, mul_one]; simp only [mul_assoc]
      _ = star u.1 * s * u.1 := by rw [CFC.sqrt_mul_sqrt_self s (star_mul_self_nonneg g.1)]
  have hs_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg g.1)).mpr ((IsUnit.star g.isUnit).mul g.isUnit)
  have hsu_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg (g.1 * u.1))).mpr
    ((IsUnit.star (g * uU).isUnit).mul (g * uU).isUnit)
  have hinv_eq : (hsu_u.unit⁻¹ : _).val = star u.1 * (hs_u.unit⁻¹ : _).val * u.1 := by
    have hmul : (hsu_u.unit : CStarMatrix (Fin n) (Fin n) R) *
        (star u.1 * (hs_u.unit⁻¹ : _).val * u.1) = 1 := by
      change CFC.sqrt (star (g.1 * u.1) * (g.1 * u.1)) * _ = 1
      rw [hsq]
      calc (star u.1 * r * u.1) * (star u.1 * (hs_u.unit⁻¹ : _).val * u.1)
          = star u.1 * r * (u.1 * star u.1) * (hs_u.unit⁻¹ : _).val * u.1 := by simp only [mul_assoc]
        _ = star u.1 * (r * (hs_u.unit⁻¹ : _).val) * u.1 := by
              rw [(Unitary.mem_iff.mp u.2).2, mul_one]; simp only [mul_assoc]
        _ = star u.1 * u.1 := by
              rw [show r * (hs_u.unit⁻¹ : _).val = 1 from hs_u.unit.mul_inv, mul_one]
        _ = 1 := (Unitary.mem_iff.mp u.2).1
    calc (hsu_u.unit⁻¹ : _).val
        = (hsu_u.unit⁻¹ : _).val * 1 := (mul_one _).symm
      _ = (hsu_u.unit⁻¹ : _).val * ((hsu_u.unit : _).val * (star u.1 * (hs_u.unit⁻¹ : _).val * u.1)) := by rw [hmul]
      _ = ((hsu_u.unit⁻¹ : _).val * (hsu_u.unit : _).val) * (star u.1 * (hs_u.unit⁻¹ : _).val * u.1) := (mul_assoc _ _ _).symm
      _ = star u.1 * (hs_u.unit⁻¹ : _).val * u.1 := by rw [hsu_u.unit.inv_mul, one_mul]
  apply Subtype.ext
  change (g.1 * u.1) * (hsu_u.unit⁻¹ : _).val = (g.1 * (hs_u.unit⁻¹ : _).val) * u.1
  rw [hinv_eq]
  calc (g.1 * u.1) * (star u.1 * (hs_u.unit⁻¹ : _).val * u.1)
      = g.1 * (u.1 * star u.1) * (hs_u.unit⁻¹ : _).val * u.1 := by simp only [mul_assoc]
    _ = g.1 * (hs_u.unit⁻¹ : _).val * u.1 := by rw [(Unitary.mem_iff.mp u.2).2, mul_one]

private lemma polarMat_castMat {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {m n : ℕ} (h : m = n)
    (g : Mat m R) (hg : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g))
    (hg' : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (castMat h g))) :
    polarMat (castMat h g) hg' = unitaryCast h (polarMat g hg) := by
  subst h
  have hcast : castMat rfl g = g := Matrix.ext fun _ _ => rfl
  have huc : unitaryCast rfl (polarMat g hg) = polarMat g hg := unitaryCast_refl _
  rw [huc]
  apply Subtype.ext
  change CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hg'.unit).1 =
    CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hg.unit).1
  exact congrArg (fun u : unitary (CStarMatrix (Fin m) (Fin m) R) => u.1)
    (congrArg polarCStar (Units.ext (congrArg CStarMatrix.ofMatrixStarAlgEquiv hcast)))

private lemma polarMat_diagSum {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {m n : ℕ}
    (g₁ : Mat m R) (hg₁ : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g₁))
    (g₂ : Mat n R) (hg₂ : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g₂))
    (hg : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (diagSum g₁ g₂))) :
    polarMat (diagSum g₁ g₂) hg = unitaryDiagSum (polarMat g₁ hg₁) (polarMat g₂ hg₂) := by
  let g₁M := CStarMatrix.ofMatrixStarAlgEquiv g₁
  let g₂M := CStarMatrix.ofMatrixStarAlgEquiv g₂
  let gM := CStarMatrix.ofMatrixStarAlgEquiv (diagSum g₁ g₂)
  let φ : CStarMatrix (Fin m) (Fin m) R × CStarMatrix (Fin n) (Fin n) R →⋆ₐ[ℂ]
      CStarMatrix (Fin (m + n)) (Fin (m + n)) R :=
    { toFun := fun p => CStarMatrix.ofMatrixStarAlgEquiv
        (diagSum (CStarMatrix.ofMatrixStarAlgEquiv.symm p.1) (CStarMatrix.ofMatrixStarAlgEquiv.symm p.2))
      map_one' := by simp [diagSum_one]
      map_mul' := fun p q => by simp [map_mul, diagSum_mul]
      map_zero' := by
        simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
        rw [show diagSum (0 : Mat m R) (0 : Mat n R) = 0 from (diagSumHom R m n).map_zero, map_zero]
      map_add' := fun p q => by
        rw [← map_add]
        exact congrArg CStarMatrix.ofMatrixStarAlgEquiv ((diagSumHom R m n).map_add
          (CStarMatrix.ofMatrixStarAlgEquiv.symm p.1, CStarMatrix.ofMatrixStarAlgEquiv.symm p.2)
          (CStarMatrix.ofMatrixStarAlgEquiv.symm q.1, CStarMatrix.ofMatrixStarAlgEquiv.symm q.2))
      map_star' := fun p => by
        rw [← map_star]
        exact congrArg CStarMatrix.ofMatrixStarAlgEquiv (map_star (diagSumHom R m n)
          (CStarMatrix.ofMatrixStarAlgEquiv.symm p.1, CStarMatrix.ofMatrixStarAlgEquiv.symm p.2))
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change CStarMatrix.ofMatrixStarAlgEquiv
          (diagSum (CStarMatrix.ofMatrixStarAlgEquiv.symm (c • (1 : CStarMatrix (Fin m) (Fin m) R)))
            (CStarMatrix.ofMatrixStarAlgEquiv.symm (c • (1 : CStarMatrix (Fin n) (Fin n) R)))) = _
        rw [map_smul, map_smul, map_one, map_one]
        change CStarMatrix.ofMatrixStarAlgEquiv (diagSumHom R m n (c • (1 : Mat m R × Mat n R))) = _
        rw [map_smul, map_one, map_smul, map_one] }
  have hφ_apply : ∀ (x : CStarMatrix (Fin m) (Fin m) R) (y : CStarMatrix (Fin n) (Fin n) R),
      φ (x, y) = CStarMatrix.ofMatrixStarAlgEquiv
        (diagSum (CStarMatrix.ofMatrixStarAlgEquiv.symm x) (CStarMatrix.ofMatrixStarAlgEquiv.symm y)) :=
    fun _ _ => rfl
  let s₁ := star g₁M * g₁M
  let s₂ := star g₂M * g₂M
  let s := star gM * gM
  have hs_eq : s = φ (s₁, s₂) := by
    change star (φ (g₁M, g₂M)) * φ (g₁M, g₂M) = φ (star g₁M * g₁M, star g₂M * g₂M)
    rw [← map_star, ← map_mul]; rfl
  let r₁ := CFC.sqrt s₁
  let r₂ := CFC.sqrt s₂
  have hr_nn : 0 ≤ φ (r₁, r₂) := by
    obtain ⟨x₁, hx₁⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.sqrt_nonneg s₁)
    obtain ⟨x₂, hx₂⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.sqrt_nonneg s₂)
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
    exact ⟨φ (x₁, x₂), by rw [← map_star, ← map_mul]; exact congrArg φ (Prod.ext hx₁ hx₂)⟩
  have hsq : CFC.sqrt s = φ (r₁, r₂) := by
    refine (CFC.sqrt_eq_iff s (φ (r₁, r₂)) (star_mul_self_nonneg gM) hr_nn).mpr ?_
    rw [← map_mul, hs_eq]
    exact congrArg φ (Prod.ext (CFC.sqrt_mul_sqrt_self s₁ (star_mul_self_nonneg g₁M))
      (CFC.sqrt_mul_sqrt_self s₂ (star_mul_self_nonneg g₂M)))
  have hs1_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg g₁M)).mpr ((IsUnit.star hg₁).mul hg₁)
  have hs2_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg g₂M)).mpr ((IsUnit.star hg₂).mul hg₂)
  have hs_u := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg gM)).mpr ((IsUnit.star hg).mul hg)
  have hinv_eq : (hs_u.unit⁻¹ : _).val = φ ((hs1_u.unit⁻¹ : _).val, (hs2_u.unit⁻¹ : _).val) := by
    have hmul : (hs_u.unit : _) * φ ((hs1_u.unit⁻¹ : _).val, (hs2_u.unit⁻¹ : _).val) = 1 := by
      change CFC.sqrt s * φ _ = 1
      rw [hsq, ← map_mul]
      have h1 : r₁ * (hs1_u.unit⁻¹ : _).val = 1 := hs1_u.unit.mul_inv
      have h2 : r₂ * (hs2_u.unit⁻¹ : _).val = 1 := hs2_u.unit.mul_inv
      change φ (r₁ * (hs1_u.unit⁻¹ : _).val, r₂ * (hs2_u.unit⁻¹ : _).val) = 1
      rw [h1, h2]; exact map_one φ
    calc (hs_u.unit⁻¹ : _).val
        = (hs_u.unit⁻¹ : _).val * 1 := (mul_one _).symm
      _ = (hs_u.unit⁻¹ : _).val * ((hs_u.unit : _).val * φ ((hs1_u.unit⁻¹ : _).val, (hs2_u.unit⁻¹ : _).val)) := by rw [hmul]
      _ = ((hs_u.unit⁻¹ : _).val * (hs_u.unit : _).val) * φ ((hs1_u.unit⁻¹ : _).val, (hs2_u.unit⁻¹ : _).val) := (mul_assoc _ _ _).symm
      _ = φ ((hs1_u.unit⁻¹ : _).val, (hs2_u.unit⁻¹ : _).val) := by rw [hs_u.unit.inv_mul, one_mul]
  apply Subtype.ext
  have hval : (polarCStar hg.unit).1 = φ ((polarCStar hg₁.unit).1, (polarCStar hg₂.unit).1) := by
    change gM * (hs_u.unit⁻¹ : _).val = φ (g₁M * (hs1_u.unit⁻¹ : _).val, g₂M * (hs2_u.unit⁻¹ : _).val)
    rw [hinv_eq, show gM = φ (g₁M, g₂M) from by
      rw [hφ_apply]; simp [gM, g₁M, g₂M], ← map_mul]; rfl
  change CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hg.unit).1 =
    diagSum (CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hg₁.unit).1)
      (CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hg₂.unit).1)
  rw [hval, hφ_apply, StarAlgEquiv.symm_apply_apply]

private noncomputable def circleConstHom (A : Type*) [CStarAlgebra A] : A →⋆ₐ[ℂ] C(Circle, A) where
  toFun a := ContinuousMap.const Circle a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

private lemma continuous_circleConstHom (A : Type*) [CStarAlgebra A] :
    Continuous (circleConstHom A) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

/-- The winding-number unitary `z ↦ z^d • 1_n` in `unitary (Mat n C(Circle, A))`. -/
private noncomputable def circlePowLoop (A : Type*) [CStarAlgebra A] (d : ℕ) : C(Circle, A) :=
  { toFun := fun z => ((z : ℂ) ^ d) • (1 : A)
    continuous_toFun := (continuous_subtype_val.pow d).smul continuous_const }

private noncomputable def circlePowUnitary (A : Type*) [CStarAlgebra A] (d n : ℕ) :
    unitary (Mat n C(Circle, A)) :=
  ⟨Matrix.of fun i j => if i = j then circlePowLoop A d else 0,
    Unitary.mem_iff.mpr ⟨by
      ext i j z
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
        ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ContinuousMap.one_apply]
          change star (((z : ℂ) ^ d) • (1 : A)) * (((z : ℂ) ^ d) • (1 : A)) = 1
          rw [star_smul, star_one, smul_mul_smul_comm, mul_one, RCLike.star_def,
            map_pow, ← mul_pow, Complex.conj_mul',
            Circle.norm_coe, Complex.ofReal_one, one_pow, one_pow, one_smul]
        · simp [hij]
      · intro k _ hki
        have : (if k = i then circlePowLoop A d else 0) = 0 := ite_eq_right hki
        rw [this, ContinuousMap.zero_apply, star_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim, by
      ext i j z
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
        ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ContinuousMap.one_apply]
          change (((z : ℂ) ^ d) • (1 : A)) * star (((z : ℂ) ^ d) • (1 : A)) = 1
          rw [star_smul, star_one, smul_mul_smul_comm, mul_one, RCLike.star_def,
            map_pow, ← mul_pow, Complex.mul_conj',
            Circle.norm_coe, Complex.ofReal_one, one_pow, one_pow, one_smul]
        · simp [hij]
      · intro k _ hkj
        have : (if j = k then circlePowLoop A d else 0) = 0 := ite_eq_right hkj.symm
        rw [this, ContinuousMap.zero_apply, star_zero, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim⟩⟩

private lemma classOf_circlePowUnitary (A : Type*) [CStarAlgebra A] (d n : ℕ) :
    K1Unital.classOf (circlePowUnitary A d n) =
      ((d : ℕ) : ℤ) • bottMapUnital A (K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _)) := by
  rw [bottMapUnital_classOf]
  have h1 : circlePowUnitary A 1 n = bottLoop (1 : Mat n A) (IsStarProjection.one _) := by
    apply Subtype.ext; ext i j z
    change (if i = j then circlePowLoop A 1 else 0) z =
      ((1 - (1 : Mat n A)) + (z : ℂ) • (1 : Mat n A)) i j
    by_cases hij : i = j <;> simp [hij, circlePowLoop]
  induction d with
  | zero =>
      have h0 : circlePowUnitary A 0 n = 1 := by
        apply Subtype.ext; ext i j z
        change (if i = j then circlePowLoop A 0 else 0) z = (1 : Mat n C(Circle, A)) i j z
        rw [Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, circlePowLoop]
      rw [h0, K1Unital.classOf_one, Nat.cast_zero]
      exact (zero_smul ℤ (K1Unital.classOf (bottLoop (1 : Mat n A) (IsStarProjection.one _)))).symm
  | succ d ih =>
      have hmul : circlePowUnitary A (d + 1) n =
          circlePowUnitary A d n * circlePowUnitary A 1 n := by
        apply Subtype.ext; ext i j z
        change ((circlePowUnitary A (d + 1) n).1 i j) z =
          ((circlePowUnitary A d n).1 * (circlePowUnitary A 1 n).1) i j z
        rw [Matrix.mul_apply, ContinuousMap.sum_apply, Finset.sum_eq_single i]
        · rw [ContinuousMap.mul_apply]
          by_cases hij : i = j
          · subst hij
            have hcp : ∀ k : ℕ, (circlePowUnitary A k n).1 i i z = ((z : ℂ) ^ k) • (1 : A) :=
              fun k => by simp only [circlePowUnitary, Matrix.of_apply, ↓reduceIte, circlePowLoop]; rfl
            rw [hcp (d + 1), hcp d, hcp 1, smul_mul_smul_comm, mul_one, pow_one, pow_succ]
          · simp [circlePowUnitary, hij]
        · intro k _ hki
          rw [ContinuousMap.mul_apply]
          have : (circlePowUnitary A d n).1 i k = 0 := by
            change (if i = k then circlePowLoop A d else 0) = 0
            exact ite_eq_right hki.symm
          rw [this, ContinuousMap.zero_apply, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hmul, K1Unital.classOf_mul, ih, h1]
      set g := K1Unital.classOf (bottLoop (1 : Mat n A) (IsStarProjection.one _))
      calc ((d : ℕ) : ℤ) • g + g
          = ((d : ℕ) : ℤ) • g + (1 : ℤ) • g := by rw [one_smul]
        _ = (((d : ℕ) : ℤ) + 1) • g := (add_smul _ _ _).symm
        _ = ((d + 1 : ℕ) : ℤ) • g := by rw [← Nat.cast_succ]

private lemma linDiagBlock_mul_linS {A : Type*} [Ring A] (d n : ℕ) (p : Mat n A) :
    linDiagBlock d n p 1 * linS d n = linS d n := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp only [linDiagBlock, linS, Matrix.of_apply]
    by_cases h : 1 ≤ c.val ∧ c.val + 1 = r.val
    · have hr0 : r.val ≠ 0 := by omega
      have hr1 : 1 ≤ r.val := by omega
      simp [h, hr0, hr1]
    · rw [ite_eq_right h, mul_zero]
  · intro m _ hmr
    have hz : linDiagBlock d n p 1 r m = 0 := by
      simp only [linDiagBlock, Matrix.of_apply]
      rw [ite_eq_right (fun ⟨h1, h2⟩ => hmr (Fin.ext (by omega))),
        ite_eq_right (fun ⟨_, h2⟩ => hmr h2.symm)]
    rw [hz, zero_mul]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private lemma isUnit_linDiagBlock_one {A : Type*} [Ring A] {d n : ℕ} {p : Mat n A}
    (hp : IsUnit p) : IsUnit (linDiagBlock d n p 1) := by
  obtain ⟨q, hqp, hpq⟩ := isUnit_iff_exists.mp hp
  refine isUnit_iff_exists.mpr ⟨linDiagBlock d n q 1, ?_, ?_⟩
  · ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [linDiagBlock, Matrix.of_apply, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc
        by_cases hr0 : r.val = 0
        · simp [hr0, hqp]
        · simp [hr0, Nat.one_le_iff_ne_zero.mpr hr0]
      · simp only [ite_eq_right hrc]
        by_cases hr0 : r.val = 0
        · simp [hr0, show c.val ≠ 0 from fun hc0 => hrc (Fin.ext (by omega))]
        · simp [hr0, Nat.one_le_iff_ne_zero.mpr hr0, hrc]
    · intro m _ hmr
      have hz : linDiagBlock d n p 1 r m = 0 := by
        simp only [linDiagBlock, Matrix.of_apply]
        rw [ite_eq_right (fun ⟨h1, h2⟩ => hmr (Fin.ext (by omega))),
          ite_eq_right (fun ⟨_, h2⟩ => hmr h2.symm)]
      rw [hz, zero_mul]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [linDiagBlock, Matrix.of_apply, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc
        by_cases hr0 : r.val = 0
        · simp [hr0, hpq]
        · simp [hr0, Nat.one_le_iff_ne_zero.mpr hr0]
      · simp only [ite_eq_right hrc]
        by_cases hr0 : r.val = 0
        · simp [hr0, show c.val ≠ 0 from fun hc0 => hrc (Fin.ext (by omega))]
        · simp [hr0, Nat.one_le_iff_ne_zero.mpr hr0, hrc]
    · intro m _ hmr
      have hz : linDiagBlock d n q 1 r m = 0 := by
        simp only [linDiagBlock, Matrix.of_apply]
        rw [ite_eq_right (fun ⟨h1, h2⟩ => hmr (Fin.ext (by omega))),
          ite_eq_right (fun ⟨_, h2⟩ => hmr h2.symm)]
      rw [hz, zero_mul]
    · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- Unital `⋆`-algebra equivalence `C(Circle, CStarMatrix (Fin m) (Fin m) A) ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) C(Circle, A)`. -/
private noncomputable def circleCStarMatEquiv (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (m : ℕ) :
    C(Circle, CStarMatrix (Fin m) (Fin m) A) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin m) (Fin m) C(Circle, A) where
  toFun f := CStarMatrix.ofMatrixStarAlgEquiv (circleMatEquiv A m
    ⟨fun z => CStarMatrix.ofMatrixStarAlgEquiv.symm (f z),
      CStarMatrix.ofMatrixL.symm.continuous.comp f.continuous⟩)
  invFun M :=
    ⟨fun z => CStarMatrix.ofMatrixStarAlgEquiv ((circleMatEquiv A m).symm
        (CStarMatrix.ofMatrixStarAlgEquiv.symm M) z),
      CStarMatrix.ofMatrixL.continuous.comp
        (((circleMatEquiv A m).symm (CStarMatrix.ofMatrixStarAlgEquiv.symm M)).continuous)⟩
  left_inv f := by
    ext z i j
    change CStarMatrix.ofMatrixStarAlgEquiv.symm (f z) i j = f z i j
    rfl
  right_inv M := by
    apply CStarMatrix.ofMatrixStarAlgEquiv.symm.injective
    ext i j z
    rfl
  map_mul' f g := by
    rw [← map_mul, ← map_mul]
    exact congrArg CStarMatrix.ofMatrixStarAlgEquiv (congrArg (circleMatEquiv A m)
      (ContinuousMap.ext fun z => Matrix.ext fun i j =>
        congrFun (congrFun (map_mul CStarMatrix.ofMatrixStarAlgEquiv.symm (f z) (g z)) i) j))
  map_add' f g := by
    rw [← map_add, ← map_add]
    exact congrArg CStarMatrix.ofMatrixStarAlgEquiv (congrArg (circleMatEquiv A m)
      (ContinuousMap.ext fun z => Matrix.ext fun i j =>
        congrFun (congrFun (map_add CStarMatrix.ofMatrixStarAlgEquiv.symm (f z) (g z)) i) j))
  map_star' f := by
    rw [← map_star, ← map_star]; rfl
  map_smul' c f := by
    rw [← map_smul, ← map_smul]; rfl

private lemma continuous_circleCStarMatEquiv (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (m : ℕ) :
    Continuous (circleCStarMatEquiv A m) :=
  CStarMatrix.ofMatrixL.continuous.comp ((continuous_circleMatEquiv m).comp
    (ContinuousMap.continuous_of_continuous_uncurry _
      (CStarMatrix.ofMatrixL.symm.continuous.comp continuous_eval)))

private lemma isUnit_unblock_of_isUnit {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {d n : ℕ} {M : BMat d n A} (hM : IsUnit M) : IsUnit (unblock M) := by
  obtain ⟨N, h1, h2⟩ := isUnit_iff_exists.mp hM
  refine isUnit_iff_exists.mpr ⟨unblock N, ?_, ?_⟩
  · change unblockEquiv M * unblockEquiv N = 1
    rw [← map_mul, h1, map_one]
  · change unblockEquiv N * unblockEquiv M = 1
    rw [← map_mul, h2, map_one]

private lemma isUnit_cstarMat_of_isUnit {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} {M : Mat m A} (hM : IsUnit M) :
    IsUnit (CStarMatrix.ofMatrixStarAlgEquiv M) := by
  obtain ⟨N, h1, h2⟩ := isUnit_iff_exists.mp hM
  exact isUnit_iff_exists.mpr ⟨CStarMatrix.ofMatrixStarAlgEquiv N,
    by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one]⟩

private lemma continuous_polyTail {A : Type*} [CStarAlgebra A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) (k : Fin (d + 1)) {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x : X => polyTail a k (f x) := by
  refine continuous_finsetSum _ fun j _ => ?_
  by_cases hkj : k.val ≤ j.val
  · simp only [ite_eq_left hkj]
    exact (hf.pow _).smul continuous_const
  · simp only [ite_eq_right hkj]
    exact continuous_const

private lemma continuous_linN1 {A : Type*} [CStarAlgebra A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x : X => linN1 a (f x) := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [linN1, Matrix.of_apply]
  split_ifs
  · exact (continuous_polyTail a c hf).neg
  · exact continuous_const

private lemma continuous_linNR {A : Type*} [CStarAlgebra A] (d n : ℕ) {X : Type*}
    [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x : X => linNR (A := A) d n (f x) := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [linNR, Matrix.of_apply]
  split_ifs
  · exact (hf.pow _).smul continuous_const
  · exact continuous_const

private lemma continuous_linDiagBlock {A : Type*} [CStarAlgebra A] {d n : ℕ}
    (a : Fin (d + 1) → Mat n A) {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x : X => linDiagBlock d n (polyEval a (f x)) 1 := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [linDiagBlock, Matrix.of_apply]
  split_ifs
  · exact continuous_finsetSum _ fun m _ => (hf.pow _).smul continuous_const
  · exact continuous_const
  · exact continuous_const

/-- Helper: `polarMat` depends only on the underlying matrix. -/
private lemma polarMat_congr {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {m : ℕ} {g₁ g₂ : Mat m R} (h : g₁ = g₂)
    (h₁ : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g₁))
    (h₂ : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv g₂)) :
    polarMat g₁ h₁ = polarMat g₂ h₂ := by
  subst h; rfl

/-- Surjectivity of `bottMapUnital A` onto `ker(K₁(ev₁))` (Rørdam Section 11.1–11.3). -/
theorem bottMapUnital_surjective_ker (A : Type*) [CStarAlgebra A]
    (x : K1Unital C(Circle, A))
    (hx : K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle)) x = 0) :
    ∃ y : K0Unital A, bottMapUnital A y = x := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder C(Circle, A) := CStarAlgebra.spectralOrder C(Circle, A)
  let : StarOrderedRing C(Circle, A) := CStarAlgebra.spectralOrderedRing C(Circle, A)
  refine Quotient.inductionOn x (fun ⟨n, u⟩ hx => ?_) hx
  obtain ⟨ε, hεpos, hε⟩ := exists_ofMatrixL_entry_bound (B := C(Circle, A)) n
  obtain ⟨d, a, ha⟩ := exists_laurent_approx u.1 hεpos
  have hlaur_close : ‖CStarMatrix.ofMatrixStarAlgEquiv (laurentLoop a) -
      CStarMatrix.ofMatrixStarAlgEquiv u.1‖ < 1 := by
    have hlt := hε (laurentLoop a - u.1) fun i j => by simpa [Matrix.sub_apply] using ha i j
    rw [map_sub] at hlt
    linarith
  obtain ⟨hlaur_u, hjoined_u⟩ := joined_polarMat_of_norm_lt_one u (laurentLoop a) hlaur_close
  have hlaur_pt : ∀ z : Circle, IsUnit (evalMat z (laurentLoop a)) := fun z => by
    have h := (isUnit_circleMat_iff (laurentLoop a)).mp hlaur_u z
    simpa [circleMatEquiv, evalMat, mapMat_apply] using h
  have hpoly_u : ∀ z : Circle, IsUnit (polyEval a (z : ℂ)) := fun z => by
    rw [polyEval_eq_zpow_mul_laurentLoop a z]
    have hzu : IsUnit (((z : ℂ) ^ d) • (1 : Mat n A)) :=
      isUnit_iff_exists.mpr ⟨((z : ℂ) ^ d)⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero d (circle_coe_ne_zero z)), one_smul, mul_one],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero d (circle_coe_ne_zero z)), one_smul, mul_one]⟩
    rw [show ((z : ℂ) ^ d) • evalMat z (laurentLoop a) =
      (((z : ℂ) ^ d) • (1 : Mat n A)) * evalMat z (laurentLoop a) by rw [smul_mul_assoc, one_mul]]
    exact hzu.mul (hlaur_pt z)
  let m : ℕ := (2 * d + 1) * n
  have hL_u_pt : ∀ z : Circle, IsUnit (linPolyB a (z : ℂ)) := fun z =>
    (isUnit_linPolyB_iff a (z : ℂ)).mpr (hpoly_u z)
  have hL_loop_u : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (linPolyLoop a)) :=
    (isUnit_circleMat_iff (linPolyLoop a)).mpr fun z =>
      isUnit_unblock_of_isUnit (hL_u_pt z)
  let linU : unitary (Mat m C(Circle, A)) := polarMat (linPolyLoop a) hL_loop_u
  have hlin_path1 : K1Unital.classOf linU =
      ((d : ℕ) : ℤ) • bottMapUnital A (K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _)) +
      K1Unital.classOf u := by
    let F1 : unitInterval → Mat m C(Circle, A) := fun t =>
      Matrix.of fun p q =>
        { toFun := fun z => unblock (((1 : BMat (2 * d) n A) + (t.1 : ℂ) • linN1 a (z : ℂ)) *
            linPolyB a (z : ℂ) * ((1 : BMat (2 * d) n A) + (t.1 : ℂ) • linNR (2 * d) n (z : ℂ))) p q
          continuous_toFun := by
            have hcv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
            have hc1 : Continuous fun z : Circle => (1 : BMat (2 * d) n A) + (t.1 : ℂ) • linN1 a (z : ℂ) :=
              continuous_const.add ((continuous_const : Continuous fun _ : Circle => (t.1 : ℂ)).smul
                (continuous_linN1 a hcv))
            have hc2 : Continuous fun z : Circle => linPolyB a (z : ℂ) :=
              continuous_const.add (hcv.smul continuous_const)
            have hc3 : Continuous fun z : Circle => (1 : BMat (2 * d) n A) + (t.1 : ℂ) • linNR (2 * d) n (z : ℂ) :=
              continuous_const.add ((continuous_const : Continuous fun _ : Circle => (t.1 : ℂ)).smul
                (continuous_linNR (A := A) (2 * d) n hcv))
            exact (continuous_apply q).comp ((continuous_apply p).comp
              (continuous_unblock.comp ((hc1.mul hc2).mul hc3))) }
    have hF1_cont : Continuous F1 := by
      refine continuous_pi fun p => continuous_pi fun q =>
        ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hc1 : Continuous fun tz : unitInterval × Circle =>
          (1 : BMat (2 * d) n A) + (tz.1.1 : ℂ) • linN1 a (tz.2 : ℂ) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_linN1 a (continuous_subtype_val.comp continuous_snd)))
      have hc2 : Continuous fun tz : unitInterval × Circle => linPolyB a (tz.2 : ℂ) :=
        continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
      have hc3 : Continuous fun tz : unitInterval × Circle =>
          (1 : BMat (2 * d) n A) + (tz.1.1 : ℂ) • linNR (2 * d) n (tz.2 : ℂ) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_linNR (A := A) (2 * d) n (continuous_subtype_val.comp continuous_snd)))
      exact (continuous_apply q).comp ((continuous_apply p).comp
        (continuous_unblock.comp ((hc1.mul hc2).mul hc3)))
    have hF1_u : ∀ t : unitInterval, IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (F1 t)) := fun t => by
      refine (isUnit_circleMat_iff (F1 t)).mpr fun z => ?_
      have hE : IsUnit ((1 : BMat (2 * d) n A) + (t.1 : ℂ) • linN1 a (z : ℂ)) :=
        isUnit_iff_exists.mpr ⟨1 - (t.1 : ℂ) • linN1 a (z : ℂ),
          by simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_smul_comm, linN1_mul_self,
            smul_zero, add_zero, add_sub_cancel_right],
          by simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, linN1_mul_self,
            smul_zero, sub_zero, sub_add_cancel]⟩
      have hR : IsUnit ((1 : BMat (2 * d) n A) + (t.1 : ℂ) • linNR (2 * d) n (z : ℂ)) :=
        isUnit_iff_exists.mpr ⟨1 - (t.1 : ℂ) • linNR (2 * d) n (z : ℂ),
          by simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_smul_comm, linNR_mul_self,
            smul_zero, add_zero, add_sub_cancel_right],
          by simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, linNR_mul_self,
            smul_zero, sub_zero, sub_add_cancel]⟩
      exact isUnit_unblock_of_isUnit ((hE.mul (hL_u_pt z)).mul hR)
    have hj1 := joined_polarMat_of_path ⟨F1, hF1_cont⟩ hF1_u
    let F2 : unitInterval → Mat m C(Circle, A) := fun t =>
      Matrix.of fun p q =>
        { toFun := fun z => unblock (linDiagBlock (2 * d) n (polyEval a (z : ℂ)) 1 -
            (((1 - t.1 : ℝ) : ℂ) * (z : ℂ)) • linS (2 * d) n) p q
          continuous_toFun := by
            have hcv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
            have hcp := continuous_linDiagBlock a hcv
            exact (continuous_apply q).comp ((continuous_apply p).comp
              (continuous_unblock.comp (hcp.sub ((continuous_const.mul hcv).smul continuous_const)))) }
    have hF2_cont : Continuous F2 := by
      refine continuous_pi fun p => continuous_pi fun q =>
        ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hcv : Continuous (fun tz : unitInterval × Circle => (tz.2 : ℂ)) :=
        continuous_subtype_val.comp continuous_snd
      have hcp : Continuous (fun tz : unitInterval × Circle =>
          linDiagBlock (2 * d) n (polyEval a (tz.2 : ℂ)) 1) := continuous_linDiagBlock a hcv
      have hcw : Continuous fun tz : unitInterval × Circle =>
          ((1 - tz.1.1 : ℝ) : ℂ) * (tz.2 : ℂ) :=
        (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul hcv
      exact (continuous_apply q).comp ((continuous_apply p).comp
        (continuous_unblock.comp (hcp.sub (hcw.smul continuous_const))))
    have hF2_u : ∀ t : unitInterval, IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (F2 t)) := fun t => by
      refine (isUnit_circleMat_iff (F2 t)).mpr fun z => ?_
      have hfac : linDiagBlock (2 * d) n (polyEval a (z : ℂ)) 1 -
          (((1 - t.1 : ℝ) : ℂ) * (z : ℂ)) • linS (2 * d) n =
          linDiagBlock (2 * d) n (polyEval a (z : ℂ)) 1 *
            ((1 : BMat (2 * d) n A) - (((1 - t.1 : ℝ) : ℂ) * (z : ℂ)) • linS (2 * d) n) := by
        rw [mul_sub, mul_one, mul_smul_comm, linDiagBlock_mul_linS]
      change IsUnit (unblock (linDiagBlock (2 * d) n (polyEval a (z : ℂ)) 1 - _))
      rw [hfac]
      exact isUnit_unblock_of_isUnit
        ((isUnit_linDiagBlock_one (hpoly_u z)).mul
          (isUnit_one_sub_smul_linS (2 * d) n (((1 - t.1 : ℝ) : ℂ) * (z : ℂ))))
    have hj2 := joined_polarMat_of_path ⟨F2, hF2_cont⟩ hF2_u
    have hF1_0 : F1 0 = linPolyLoop a := by
      ext p q z; simp [F1, linPolyLoop]
    have hF1_1 : F1 1 = F2 0 := by
      ext p q z
      change unblock (((1 : BMat (2 * d) n A) + ((1 : ℝ) : ℂ) • linN1 a (z : ℂ)) *
          linPolyB a (z : ℂ) * ((1 : BMat (2 * d) n A) + ((1 : ℝ) : ℂ) • linNR (2 * d) n (z : ℂ))) p q =
        unblock (linDiagBlock (2 * d) n (polyEval a (z : ℂ)) 1 -
          (((1 - (0 : ℝ) : ℝ) : ℂ) * (z : ℂ)) • linS (2 * d) n) p q
      simp only [Complex.ofReal_one, one_smul, sub_zero, one_mul, linE1_mul_linPolyB_mul_linR]
    have hF2_1 : F2 1 = castMat (show n + (2 * d) * n = m by dsimp [m]; ring)
        (diagSum ((circlePowUnitary A d n).1 * laurentLoop a) (1 : Mat ((2 * d) * n) C(Circle, A))) := by
      ext p q z
      have hblk : F2 1 p q z =
          unblock (linDiagBlock (2 * d) n (polyEval a (z : ℂ)) 1) p q := by
        simp [F2]
      rw [hblk, unblock_linDiagBlock_one]
      have hpe : polyEval a (z : ℂ) =
          evalMat z ((circlePowUnitary A d n).1 * laurentLoop a) := by
        rw [polyEval_eq_zpow_mul_laurentLoop a z]
        ext i j
        change (z : ℂ) ^ d • laurentLoop a i j z =
          (∑ k : Fin n, (circlePowUnitary A d n).1 i k * laurentLoop a k j) z
        rw [ContinuousMap.sum_apply, Finset.sum_eq_single i]
        · rw [ContinuousMap.mul_apply,
            show (circlePowUnitary A d n).1 i i z = (z : ℂ) ^ d • (1 : A) by
              simp only [circlePowUnitary, Matrix.of_apply, ↓reduceIte, circlePowLoop]; rfl,
            smul_mul_assoc, one_mul]
        · intro k _ hki
          rw [ContinuousMap.mul_apply]
          have : (circlePowUnitary A d n).1 i k = 0 := by
            change (if i = k then circlePowLoop A d else 0) = 0
            exact ite_eq_right hki.symm
          rw [this, ContinuousMap.zero_apply, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hpe]
      simp only [castMat_apply]
      set ci := finCongr (show n + (2 * d) * n = m by dsimp [m]; ring).symm p
      set cj := finCongr (show n + (2 * d) * n = m by dsimp [m]; ring).symm q
      have hci : ci = finSumFinEquiv (finSumFinEquiv.symm ci) := (Equiv.apply_symm_apply _ _).symm
      have hcj : cj = finSumFinEquiv (finSumFinEquiv.symm cj) := (Equiv.apply_symm_apply _ _).symm
      rw [hci, hcj]
      cases finSumFinEquiv.symm ci <;> cases finSumFinEquiv.symm cj
      · simp only [finSumFinEquiv_apply_left, diagSum_apply_castAdd, evalMat, mapMat_apply]; rfl
      · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, diagSum_apply_castAdd_natAdd]
      · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, diagSum_apply_natAdd_castAdd]
      · simp [finSumFinEquiv_apply_right, diagSum_apply_natAdd, Matrix.one_apply]
        split_ifs <;> rfl
    have hpow_u : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (circlePowUnitary A d n).1) :=
      isUnit_iff_exists.mpr ⟨CStarMatrix.ofMatrixStarAlgEquiv (star (circlePowUnitary A d n).1),
        by rw [← map_mul, (Unitary.mem_iff.mp (circlePowUnitary A d n).2).2, map_one],
        by rw [← map_mul, (Unitary.mem_iff.mp (circlePowUnitary A d n).2).1, map_one]⟩
    have hprod_u : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv ((circlePowUnitary A d n).1 * laurentLoop a)) := by
      rw [map_mul]; exact hpow_u.mul hlaur_u
    have h1_u : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (1 : Mat ((2 * d) * n) C(Circle, A))) := by
      rw [map_one]; exact isUnit_one
    have hj_all : Joined linU (polarMat (F2 1) (hF2_u 1)) := by
      have h0eq : polarMat (F1 0) (hF1_u 0) = linU := polarMat_congr hF1_0 (hF1_u 0) hL_loop_u
      have h1eq : polarMat (F1 1) (hF1_u 1) = polarMat (F2 0) (hF2_u 0) :=
        polarMat_congr hF1_1 (hF1_u 1) (hF2_u 0)
      have hj1' : Joined linU (polarMat (F1 1) (hF1_u 1)) := by
        have := hj1
        change Joined (polarMat (F1 0) (hF1_u 0)) (polarMat (F1 1) (hF1_u 1)) at this
        rwa [h0eq] at this
      have hj2' : Joined (polarMat (F1 1) (hF1_u 1)) (polarMat (F2 1) (hF2_u 1)) := by
        have := hj2
        change Joined (polarMat (F2 0) (hF2_u 0)) (polarMat (F2 1) (hF2_u 1)) at this
        rwa [← h1eq] at this
      exact hj1'.trans hj2'
    have hpm_end : polarMat (F2 1) (hF2_u 1) =
        unitaryCast (show n + (2 * d) * n = m by dsimp [m]; ring)
          (unitaryDiagSum (polarMat ((circlePowUnitary A d n).1 * laurentLoop a) hprod_u)
            (1 : unitary (Mat ((2 * d) * n) C(Circle, A)))) := by
      have hdiag_u : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv
          (diagSum ((circlePowUnitary A d n).1 * laurentLoop a) (1 : Mat ((2 * d) * n) C(Circle, A)))) :=
        isUnit_cstarMat_of_isUnit (by
          obtain ⟨q1, h1a, h1b⟩ := isUnit_iff_exists.mp hprod_u
          let qM : Mat n C(Circle, A) := CStarMatrix.ofMatrixStarAlgEquiv.symm q1
          have hqM1 : ((circlePowUnitary A d n).1 * laurentLoop a) * qM = 1 := by
            apply CStarMatrix.ofMatrixStarAlgEquiv.injective
            calc CStarMatrix.ofMatrixStarAlgEquiv (((circlePowUnitary A d n).1 * laurentLoop a) * qM)
                = CStarMatrix.ofMatrixStarAlgEquiv ((circlePowUnitary A d n).1 * laurentLoop a) *
                  CStarMatrix.ofMatrixStarAlgEquiv qM := map_mul _ _ _
              _ = CStarMatrix.ofMatrixStarAlgEquiv ((circlePowUnitary A d n).1 * laurentLoop a) * q1 := by
                  rw [StarAlgEquiv.apply_symm_apply]
              _ = 1 := h1a
              _ = CStarMatrix.ofMatrixStarAlgEquiv 1 := (map_one _).symm
          have hqM2 : qM * ((circlePowUnitary A d n).1 * laurentLoop a) = 1 := by
            apply CStarMatrix.ofMatrixStarAlgEquiv.injective
            calc CStarMatrix.ofMatrixStarAlgEquiv (qM * ((circlePowUnitary A d n).1 * laurentLoop a))
                = CStarMatrix.ofMatrixStarAlgEquiv qM *
                  CStarMatrix.ofMatrixStarAlgEquiv ((circlePowUnitary A d n).1 * laurentLoop a) := map_mul _ _ _
              _ = q1 * CStarMatrix.ofMatrixStarAlgEquiv ((circlePowUnitary A d n).1 * laurentLoop a) := by
                  rw [StarAlgEquiv.apply_symm_apply]
              _ = 1 := h1b
              _ = CStarMatrix.ofMatrixStarAlgEquiv 1 := (map_one _).symm
          exact isUnit_iff_exists.mpr ⟨diagSum qM 1,
            by rw [← diagSum_mul, hqM1, mul_one, diagSum_one],
            by rw [← diagSum_mul, hqM2, mul_one, diagSum_one]⟩)
      have hcast_u : IsUnit (CStarMatrix.ofMatrixStarAlgEquiv
          (castMat (show n + (2 * d) * n = m by dsimp [m]; ring)
            (diagSum ((circlePowUnitary A d n).1 * laurentLoop a) (1 : Mat ((2 * d) * n) C(Circle, A))))) := by
        rw [← hF2_1]; exact hF2_u 1
      have heq1 : polarMat (F2 1) (hF2_u 1) =
          polarMat (castMat (show n + (2 * d) * n = m by dsimp [m]; ring)
            (diagSum ((circlePowUnitary A d n).1 * laurentLoop a) (1 : Mat ((2 * d) * n) C(Circle, A))))
            hcast_u := polarMat_congr hF2_1 (hF2_u 1) hcast_u
      rw [heq1, polarMat_castMat _ _ hdiag_u hcast_u, polarMat_diagSum _ hprod_u _ h1_u hdiag_u,
        show polarMat (1 : Mat ((2 * d) * n) C(Circle, A)) h1_u =
          (1 : unitary (Mat ((2 * d) * n) C(Circle, A))) from
          polarMat_of_unitary (1 : unitary (Mat ((2 * d) * n) C(Circle, A))) h1_u]
    have hpm_mul : polarMat ((circlePowUnitary A d n).1 * laurentLoop a) hprod_u =
        circlePowUnitary A d n * polarMat (laurentLoop a) hlaur_u := by
      let uM : unitary (CStarMatrix (Fin n) (Fin n) C(Circle, A)) :=
        ⟨CStarMatrix.ofMatrixStarAlgEquiv (circlePowUnitary A d n).1,
          Unitary.mem_iff.mpr ⟨by
            rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (circlePowUnitary A d n).2).1, map_one], by
            rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (circlePowUnitary A d n).2).2, map_one]⟩⟩
      let uU : (CStarMatrix (Fin n) (Fin n) C(Circle, A))ˣ :=
        Units.mk uM.1 (star uM.1) (Unitary.mem_iff.mp uM.2).2 (Unitary.mem_iff.mp uM.2).1
      have heqU : hprod_u.unit = uU * hlaur_u.unit := Units.ext (map_mul _ _ _)
      apply Subtype.ext
      change CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hprod_u.unit).1 =
        (circlePowUnitary A d n).1 * CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hlaur_u.unit).1
      rw [heqU, polarCStar_unitary_mul]
      change CStarMatrix.ofMatrixStarAlgEquiv.symm (uM.1 * (polarCStar hlaur_u.unit).1) = _
      rw [map_mul, StarAlgEquiv.symm_apply_apply]
    rw [hpm_end, hpm_mul] at hj_all
    calc K1Unital.classOf linU
        = K1Unital.classOf (unitaryCast (show n + (2 * d) * n = m by dsimp [m]; ring)
            (unitaryDiagSum (circlePowUnitary A d n * polarMat (laurentLoop a) hlaur_u)
              (1 : unitary (Mat ((2 * d) * n) C(Circle, A))))) :=
          Quotient.sound (UOneEq.of_joined hj_all)
      _ = K1Unital.classOf (unitaryDiagSum (circlePowUnitary A d n * polarMat (laurentLoop a) hlaur_u)
            (1 : unitary (Mat ((2 * d) * n) C(Circle, A)))) :=
          K1Unital.classOf_cast _ _
      _ = K1Unital.classOf (circlePowUnitary A d n * polarMat (laurentLoop a) hlaur_u) :=
          K1Unital.classOf_diagSum_one_right _
      _ = K1Unital.classOf (circlePowUnitary A d n) + K1Unital.classOf (polarMat (laurentLoop a) hlaur_u) :=
          K1Unital.classOf_mul _ _
      _ = ((d : ℕ) : ℤ) • bottMapUnital A (K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _)) +
          K1Unital.classOf u := by
          rw [classOf_circlePowUnitary, show K1Unital.classOf (polarMat (laurentLoop a) hlaur_u) =
            K1Unital.classOf u from Quotient.sound (UOneEq.of_joined hjoined_u.symm)]
  let R := CStarMatrix (Fin m) (Fin m) A
  let aR : R := CStarMatrix.ofMatrixStarAlgEquiv (unblock (linA a))
  let bR : R := CStarMatrix.ofMatrixStarAlgEquiv (unblock (linB (2 * d) n))
  have hab_u : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (aR + z • bR) := fun z hz => by
    let zc : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hz⟩
    have hEq : aR + z • bR = CStarMatrix.ofMatrixStarAlgEquiv (unblock (linPolyB a (zc : ℂ))) := by
      simp only [aR, bR, linPolyB, ← map_smul, ← map_add]; rfl
    rw [hEq]
    exact isUnit_cstarMat_of_isUnit (isUnit_unblock_of_isUnit (hL_u_pt zc))
  let eCM := circleCStarMatEquiv A m
  let u0 : (C(Circle, R))ˣ := Units.map eCM.symm.toMonoidHom hL_loop_u.unit
  have hu0_val : ∀ z : Circle, u0.val z = aR + (z : ℂ) • bR := fun z => by
    change CStarMatrix.ofMatrixStarAlgEquiv (Matrix.of fun p q =>
      unblock (linPolyB a (z : ℂ)) p q) = _
    simp only [aR, bR, linPolyB, ← map_smul, ← map_add]
    rfl
  obtain ⟨hW_u, hP_idem, u1, hu1_val, hju01⟩ := joined_pencil_to_proj_loop hab_u u0 hu0_val
  let P : R := pencilProj aR bR
  let W : R := aR * (1 - P) + bR * P
  let pR : R := idemToProj P
  have hpR : IsStarProjection pR := (idemToProj_props hP_idem).1
  let u_e : (C(Circle, R))ˣ :=
    { val := ⟨fun z => (1 - P) + (z : ℂ) • P,
        continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
      inv := ⟨fun z => (1 - P) + (z : ℂ)⁻¹ • P,
        continuous_const.add ((continuous_subtype_val.inv₀ circle_coe_ne_zero).smul continuous_const)⟩
      val_inv := ContinuousMap.ext fun z => (loop_idem_mul_inv hP_idem (circle_coe_ne_zero z)).1
      inv_val := ContinuousMap.ext fun z => (loop_idem_mul_inv hP_idem (circle_coe_ne_zero z)).2 }
  let u_p : (C(Circle, R))ˣ :=
    { val := ⟨fun z => (1 - pR) + (z : ℂ) • pR,
        continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
      inv := ⟨fun z => (1 - pR) + (z : ℂ)⁻¹ • pR,
        continuous_const.add ((continuous_subtype_val.inv₀ circle_coe_ne_zero).smul continuous_const)⟩
      val_inv := ContinuousMap.ext fun z => (loop_idem_mul_inv hpR.isIdempotentElem.eq (circle_coe_ne_zero z)).1
      inv_val := ContinuousMap.ext fun z => (loop_idem_mul_inv hpR.isIdempotentElem.eq (circle_coe_ne_zero z)).2 }
  let constW : (C(Circle, R))ˣ :=
    { val := ContinuousMap.const Circle W
      inv := ContinuousMap.const Circle (hW_u.unit⁻¹ : Rˣ).val
      val_inv := ContinuousMap.ext fun _ => hW_u.unit.mul_inv
      inv_val := ContinuousMap.ext fun _ => hW_u.unit.inv_mul }
  have hu1_eq : u1 = constW * u_e := Units.ext (ContinuousMap.ext fun z => hu1_val z)
  have hju0p : Joined u0 (constW * u_p) := by
    obtain ⟨γ2⟩ := joined_idem_to_proj_loop hP_idem
    have hj2' : Joined (constW * u_e) (constW * u_p) :=
      ⟨⟨⟨fun t => constW * γ2 t, continuous_const.mul γ2.continuous⟩,
        by change constW * γ2 0 = _; rw [γ2.source],
        by change constW * γ2 1 = _; rw [γ2.target]⟩⟩
    exact hju01.trans (hu1_eq ▸ hj2')
  let pMat : Mat m A := CStarMatrix.ofMatrixStarAlgEquiv.symm pR
  have hpMat : IsStarProjection pMat :=
    ⟨by change CStarMatrix.ofMatrixStarAlgEquiv.symm (pR * pR) = _
        rw [hpR.isIdempotentElem.eq],
     by change CStarMatrix.ofMatrixStarAlgEquiv.symm (star pR) = _
        rw [hpR.isSelfAdjoint.star_eq]⟩
  let wMat : unitary (Mat m A) := polarMat (CStarMatrix.ofMatrixStarAlgEquiv.symm W)
    (by simpa using hW_u)
  let wConst : unitary (Mat m C(Circle, A)) := unitaryMapMat (circleConstHom A) wMat
  have hlin_path2 : K1Unital.classOf linU =
      K1Unital.classOf wConst + bottMapUnital A (K0Unital.classOf pMat hpMat) := by
    obtain ⟨γ⟩ := hju0p
    let γC : C(unitInterval, Mat m C(Circle, A)) :=
      ⟨fun t => CStarMatrix.ofMatrixStarAlgEquiv.symm (eCM (γ t).1),
        CStarMatrix.ofMatrixL.symm.continuous.comp
          ((continuous_circleCStarMatEquiv A m).comp (Units.continuous_val.comp γ.continuous))⟩
    have hγC_u : ∀ t : unitInterval, IsUnit (CStarMatrix.ofMatrixStarAlgEquiv (γC t)) := fun t => by
      change IsUnit (eCM (γ t).1)
      exact isUnit_iff_exists.mpr ⟨eCM (γ t).inv,
        by rw [← map_mul, (γ t).val_inv, map_one], by rw [← map_mul, (γ t).inv_val, map_one]⟩
    have hj := joined_polarMat_of_path γC hγC_u
    have h0eq : polarMat (γC 0) (hγC_u 0) = linU := by
      apply Subtype.ext
      change CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar (hγC_u 0).unit).1 =
        CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar hL_loop_u.unit).1
      refine congrArg (fun x => CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar x).1) (Units.ext ?_)
      change eCM (γ 0).1 = CStarMatrix.ofMatrixStarAlgEquiv (linPolyLoop a)
      rw [γ.source]
      exact eCM.apply_symm_apply _
    have heCM_constW : eCM constW.1 =
        cstarMatLiftHom (circleConstHom A) m W := by
      apply CStarMatrix.ofMatrixStarAlgEquiv.symm.injective
      ext i j z; rfl
    have heCM_up : eCM u_p.1 =
        CStarMatrix.ofMatrixStarAlgEquiv (bottLoop pMat hpMat).1 := by
      apply CStarMatrix.ofMatrixStarAlgEquiv.symm.injective
      ext i j z
      change ((1 - pR) + (z : ℂ) • pR) i j = (bottLoop pMat hpMat).1 i j z
      rw [bottLoop_apply]; rfl
    have h1eq : polarMat (γC 1) (hγC_u 1) = wConst * bottLoop pMat hpMat := by
      let bU : unitary (CStarMatrix (Fin m) (Fin m) C(Circle, A)) :=
        ⟨CStarMatrix.ofMatrixStarAlgEquiv (bottLoop pMat hpMat).1,
          Unitary.mem_iff.mpr ⟨by
            rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (bottLoop pMat hpMat).2).1, map_one], by
            rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (bottLoop pMat hpMat).2).2, map_one]⟩⟩
      let bUU : (CStarMatrix (Fin m) (Fin m) C(Circle, A))ˣ :=
        Units.mk bU.1 (star bU.1) (Unitary.mem_iff.mp bU.2).2 (Unitary.mem_iff.mp bU.2).1
      let gW : (CStarMatrix (Fin m) (Fin m) C(Circle, A))ˣ :=
        Units.map (cstarMatLiftHom (circleConstHom A) m).toMonoidHom hW_u.unit
      have hfac : (hγC_u 1).unit = gW * bUU := Units.ext (by
        change eCM (γ 1).1 = gW.1 * bU.1
        rw [γ.target, Units.val_mul, map_mul, heCM_constW, heCM_up]; rfl)
      apply Subtype.ext
      change CStarMatrix.ofMatrixStarAlgEquiv.symm (polarCStar (hγC_u 1).unit).1 =
        wConst.1 * (bottLoop pMat hpMat).1
      rw [hfac, polarCStar_mul_unitary, polarCStar_map_starAlgHom]
      change CStarMatrix.ofMatrixStarAlgEquiv.symm
        (cstarMatLiftHom (circleConstHom A) m (polarCStar hW_u.unit).1 *
          CStarMatrix.ofMatrixStarAlgEquiv (bottLoop pMat hpMat).1) = _
      rw [map_mul, StarAlgEquiv.symm_apply_apply]
      rfl
    rw [h0eq, h1eq] at hj
    calc K1Unital.classOf linU
        = K1Unital.classOf (wConst * bottLoop pMat hpMat) := Quotient.sound (UOneEq.of_joined hj)
      _ = K1Unital.classOf wConst + K1Unital.classOf (bottLoop pMat hpMat) := K1Unital.classOf_mul _ _
      _ = K1Unital.classOf wConst + bottMapUnital A (K0Unital.classOf pMat hpMat) := by
          rw [bottMapUnital_classOf]
  have hsum_eq :
      ((d : ℕ) : ℤ) • bottMapUnital A (K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _)) +
        K1Unital.classOf u =
      K1Unital.classOf wConst + bottMapUnital A (K0Unital.classOf pMat hpMat) :=
    hlin_path1.symm.trans hlin_path2
  have hw0 : K1Unital.classOf wMat = 0 := by
    have hev := congrArg (K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))) hsum_eq
    simp only [map_add, map_zsmul] at hev
    rw [evalOne_bottMapUnital, evalOne_bottMapUnital, zsmul_zero, zero_add, add_zero] at hev
    rw [show K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))
      (K1Unital.classOf u) = 0 from hx] at hev
    have hwev : K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))
        (K1Unital.classOf wConst) = K1Unital.classOf wMat :=
      (K1Unital.map_classOf (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle)) wConst).trans
        (congrArg K1Unital.classOf (Subtype.ext (Matrix.ext fun _ _ => rfl)))
    rw [hwev] at hev
    exact hev.symm
  have hwc0 : K1Unital.classOf wConst = 0 := by
    have := congrArg (K1Unital.map (circleConstHom A) (continuous_circleConstHom A)) hw0
    rw [K1Unital.map_classOf, map_zero] at this
    exact this
  rw [hwc0, zero_add] at hsum_eq
  refine ⟨K0Unital.classOf pMat hpMat - ((d : ℕ) : ℤ) • K0Unital.classOf (1 : Mat n A) (IsStarProjection.one _), ?_⟩
  rw [map_sub, map_zsmul]
  exact (eq_sub_of_add_eq' hsum_eq).symm

/-- **Unital Bott periodicity** (Rørdam Theorem 11.1.2):
`β_A : K₀(A) ≃+ ker(K₁(ev₁) : K₁(C(Circle, A)) →+ K₁(A))`. -/
noncomputable def bottEquivUnital (A : Type*) [CStarAlgebra A] :
    K0Unital A ≃+
      (K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))).ker :=
  AddEquiv.ofBijective
    ({ toFun := fun x => ⟨bottMapUnital A x, evalOne_bottMapUnital x⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun x y => Subtype.ext (map_add _ x y) } :
      K0Unital A →+
        (K1Unital.map (Suspension.circleEvalOne A) (continuous_eval_const (1 : Circle))).ker)
    ⟨fun _ _ h => bottMapUnital_injective A (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => let ⟨x, hx⟩ := bottMapUnital_surjective_ker A y hy; ⟨x, Subtype.ext hx⟩⟩

@[simp]
lemma bottEquivUnital_val {A : Type*} [CStarAlgebra A] (x : K0Unital A) :
    (bottEquivUnital A x).val = bottMapUnital A x := rfl

lemma bottEquivUnital_naturality {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (x : K0Unital A) :
    (bottEquivUnital B (K0Unital.map f x)).val =
      K1Unital.map (Suspension.circleMap f) (map_continuous (Suspension.circleMap f))
        (bottEquivUnital A x).val :=
  (congrFun (congrArg DFunLike.coe (bottMapUnital_naturality f)) x).symm

end BottPeriodicity

end Bott

namespace K0

section BottNonUnital

lemma exact_suspension_inr_proj (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Exact
      (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
      (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom) := by
  intro f
  constructor
  · intro hf
    have hfst : ∀ t : Set.Ioo (0 : ℝ) 1, (f t).fst = 0 := fun t => by
      have := congrFun (congrArg DFunLike.coe hf) t
      exact this
    have hnorm : ∀ t : Set.Ioo (0 : ℝ) 1, ‖(f t).snd‖ = ‖f t‖ := fun t => by
      have hft : f t = Unitization.inr (f t).snd := Unitization.ext (hfst t) rfl
      conv_rhs => rw [hft]
      exact (Unitization.norm_inr (f t).snd).symm
    have hdist : ∀ s t : Set.Ioo (0 : ℝ) 1, dist (f s).snd (f t).snd = dist (f s) (f t) := fun s t => by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : f s - f t = Unitization.inr ((f s).snd - (f t).snd) :=
        Unitization.ext (by simp [hfst s, hfst t]) rfl
      conv_rhs => rw [hsub]
      exact (Unitization.norm_inr _).symm
    let g : Suspension A :=
      { toFun := fun t => (f t).snd
        continuous_toFun := Metric.continuous_iff.mpr fun t ε hε => by
          obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp f.continuous t ε hε
          exact ⟨δ, hδ, fun s hs => by rw [hdist]; exact hb s hs⟩
        zero_at_infty' := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty f) ε hε] with t ht
          simpa [dist_zero_right, hnorm t] using ht }
    refine ⟨g, ?_⟩
    apply ZeroAtInftyContinuousMap.ext; intro t
    change Unitization.inr (f t).snd = f t
    exact (Unitization.ext (show (f t).fst = (Unitization.inr (f t).snd : Unitization ℂ A).fst from hfst t) rfl).symm
  · rintro ⟨g, rfl⟩
    ext t
    simp [Suspension.map_apply, unitizationProjHom_apply]

lemma suspension_proj_comp_inl (A : Type*) [NonUnitalCStarAlgebra A] :
    (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom).comp
      (Suspension.map (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom) =
      NonUnitalStarAlgHom.id ℂ (Suspension ℂ) := by
  ext f t
  simp [Suspension.map_apply, unitizationProjHom_apply, Unitization.algebraMap_eq_inl]

lemma k1_suspension_proj_comp_inr_zero (A : Type*) [NonUnitalCStarAlgebra A]
    (x : K1 (Suspension A)) :
    K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)
      (K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) x) = 0 := by
  have h := congrFun (congrArg DFunLike.coe (K1.map_comp
    (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)
    (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)))) x
  have hcomp0 : (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom).comp
      (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) = 0 :=
    NonUnitalStarAlgHom.ext fun f => ZeroAtInftyContinuousMap.ext fun t => by
      simp [Suspension.map_apply, unitizationProjHom_apply]
  change ((K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)).comp
    (K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)))) x = 0
  rw [← h, hcomp0, K1.map_zero]
  rfl

/-- Identification `K₁(SA) ≃+ ker(K₁(SA⁺) → K₁(Sℂ))` from the split exact sequence
`0 → SA → SA⁺ → Sℂ → 0`. -/
noncomputable def k1SuspensionKerEquiv (A : Type*) [NonUnitalCStarAlgebra A] :
    K1 (Suspension A) ≃+
      (K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)).ker :=
  let ιK : K1 (Suspension A) →+
      (K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)).ker :=
    { toFun := fun x =>
        ⟨K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) x,
          k1_suspension_proj_comp_inr_zero A x⟩
      map_zero' := Subtype.ext (_root_.map_zero _)
      map_add' := fun x y => Subtype.ext (_root_.map_add _ x y) }
  AddEquiv.ofBijective ιK
    ⟨fun x y h =>
      K1.map_injective_of_splitExact
        (Suspension.map_injective (Unitization.inr_injective (R := ℂ) (A := A)))
        (exact_suspension_inr_proj A)
        (suspension_proj_comp_inl A)
        (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
      have hsurj : Function.Surjective (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom) :=
        fun g => ⟨Suspension.map (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom g,
          congrFun (congrArg DFunLike.coe (suspension_proj_comp_inl A)) g⟩
      obtain ⟨x, hx⟩ := (K1.halfExact
        (Suspension.map_injective (Unitization.inr_injective (R := ℂ) (A := A)))
        hsurj (exact_suspension_inr_proj A) y).mp hy
      exact ⟨x, Subtype.ext hx⟩⟩

/-- **Bott periodicity** `β_A : K₀(A) ≃+ K₁(SA)` for any (possibly non-unital) C*-algebra `A`
(Rørdam–Larsen–Laustsen Theorem 11.1.2 / Corollary 11.1.3). -/
noncomputable def bottEquiv (A : Type*) [NonUnitalCStarAlgebra A] :
    K0 A ≃+ K1 (Suspension A) := by
  let eU := Bott.bottEquivUnital (Unitization ℂ A)
  let eK := Suspension.k1EquivKerEvalOne (Unitization ℂ A)
  let eKer := k1SuspensionKerEquiv A
  let φ : K0 A →+ (K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)).ker :=
    { toFun := fun x =>
        ⟨eK.symm (eU x.1), by
          change K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom)
            (eK.symm (eU x.1)) = 0
          apply (Suspension.k1EquivKerEvalOne ℂ).injective
          apply Subtype.ext
          rw [_root_.map_zero, ZeroMemClass.coe_zero,
            Suspension.k1EquivKerEvalOne_naturality (unitizationProjHom A),
            eK.apply_symm_apply,
            ← Bott.bottEquivUnital_naturality (unitizationProjHom A) x.1,
            show K0Unital.map (unitizationProjHom A) x.1 = 0 from x.2,
            show (Bott.bottEquivUnital ℂ 0).val = 0 from
              congrArg Subtype.val (Bott.bottEquivUnital ℂ).map_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        change eK.symm (eU (x.1 + y.1)) = eK.symm (eU x.1) + eK.symm (eU y.1)
        rw [eU.map_add, eK.symm.map_add]) }
  have hbij : Function.Bijective φ :=
    ⟨fun x y h => by
      apply Subtype.ext
      have h1 : eK.symm (eU x.1) = eK.symm (eU y.1) := congrArg Subtype.val h
      exact eU.injective (eK.symm.injective h1),
     fun ⟨y, hy⟩ => by
      let xU : K0Unital (Unitization ℂ A) := eU.symm (eK y)
      have hxker : K0Unital.map (unitizationProjHom A) xU = 0 := by
        apply (Bott.bottEquivUnital ℂ).injective
        apply Subtype.ext
        rw [show (Bott.bottEquivUnital ℂ 0).val = 0 from congrArg Subtype.val (Bott.bottEquivUnital ℂ).map_zero,
          Bott.bottEquivUnital_naturality (unitizationProjHom A) xU,
          show (eU xU).val = (eK y).val from congrArg Subtype.val (eU.apply_symm_apply (eK y)),
          ← Suspension.k1EquivKerEvalOne_naturality (unitizationProjHom A) y,
          show K1.map (Suspension.map (unitizationProjHom A).toNonUnitalStarAlgHom) y = 0 from hy,
          show (Suspension.k1EquivKerEvalOne ℂ 0).val = 0 from
            congrArg Subtype.val (Suspension.k1EquivKerEvalOne ℂ).map_zero]
      refine ⟨⟨xU, hxker⟩, Subtype.ext ?_⟩
      change eK.symm (eU xU) = y
      rw [eU.apply_symm_apply, eK.symm_apply_apply]⟩
  exact (AddEquiv.ofBijective φ hbij).trans eKer.symm

/-- Naturality of Bott periodicity `β_A : K₀(A) ≃+ K₁(SA)`. -/
theorem bottEquiv_naturality {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (K1.map (Suspension.map φ)).comp (bottEquiv A).toAddMonoidHom =
      (bottEquiv B).toAddMonoidHom.comp (K0.map φ) := by
  ext x
  change K1.map (Suspension.map φ) (bottEquiv A x) = bottEquiv B (K0.map φ x)
  apply K1.map_injective_of_splitExact
    (Suspension.map_injective (Unitization.inr_injective (R := ℂ) (A := B)))
    (exact_suspension_inr_proj B)
    (suspension_proj_comp_inl B)
  have hL : K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
      (K1.map (Suspension.map φ) (bottEquiv A x)) =
      K1.map (Suspension.map (Unitization.starMap φ).toNonUnitalStarAlgHom)
        (K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) (bottEquiv A x)) := by
    have h1 := congrFun (congrArg DFunLike.coe (K1.map_comp
      (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B)) (Suspension.map φ))) (bottEquiv A x)
    have h2 := congrFun (congrArg DFunLike.coe (K1.map_comp
      (Suspension.map (Unitization.starMap φ).toNonUnitalStarAlgHom)
      (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)))) (bottEquiv A x)
    change ((K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B))).comp
        (K1.map (Suspension.map φ))) (bottEquiv A x) =
      ((K1.map (Suspension.map (Unitization.starMap φ).toNonUnitalStarAlgHom)).comp
        (K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)))) (bottEquiv A x)
    rw [← h1, ← h2, ← Suspension.map_comp, ← Suspension.map_comp]
    congr 1; congr 1
    exact congrArg Suspension.map (NonUnitalStarAlgHom.ext fun a => by
      change Unitization.inr (φ a) = Unitization.starMap φ (Unitization.inr a)
      exact (Unitization.starMap_inr φ a).symm)
  have hspecA : K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) (bottEquiv A x) =
      (Suspension.k1EquivKerEvalOne (Unitization ℂ A)).symm (Bott.bottEquivUnital (Unitization ℂ A) x.1) := by
    dsimp only [bottEquiv, AddEquiv.trans_apply]
    exact congrArg Subtype.val ((k1SuspensionKerEquiv A).apply_symm_apply _)
  have hspecB : K1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B)) (bottEquiv B (K0.map φ x)) =
      (Suspension.k1EquivKerEvalOne (Unitization ℂ B)).symm (Bott.bottEquivUnital (Unitization ℂ B) (K0.map φ x).1) := by
    dsimp only [bottEquiv, AddEquiv.trans_apply]
    exact congrArg Subtype.val ((k1SuspensionKerEquiv B).apply_symm_apply _)
  rw [hL, hspecA, hspecB]
  apply (Suspension.k1EquivKerEvalOne (Unitization ℂ B)).injective
  apply Subtype.ext
  rw [Suspension.k1EquivKerEvalOne_naturality (Unitization.starMap φ),
    (Suspension.k1EquivKerEvalOne (Unitization ℂ A)).apply_symm_apply,
    (Suspension.k1EquivKerEvalOne (Unitization ℂ B)).apply_symm_apply,
    show (K0.map φ x).1 = K0Unital.map (Unitization.starMap φ) x.1 from rfl,
    ← Bott.bottEquivUnital_naturality (Unitization.starMap φ) x.1]

end BottNonUnital

end K0

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
