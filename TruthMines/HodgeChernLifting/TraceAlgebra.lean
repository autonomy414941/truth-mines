module

public import TruthMines.HodgeChernLifting.CohomologyRing
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Closed graded traces on matrices over the invariant cohomology algebra

The central differential is zero. Evaluation of an even component
of the matrix trace is a graded trace for the parity involution.
In particular the degree-two tests and degree-four tests live on
one associative algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open scoped DirectSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] (L : Submodule ℤ E) [DiscreteTopology L]
  [FiniteDimensional ℝ E] [IsZLattice ℝ L]

theorem scale_mul (r : ℂ) (x y : Coh L) :
    (r • x) * y = r • (x*y) ∧ x * (r • y) = r • (x*y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' =>
    simp only [smul_add, add_mul, hx.1, hx'.1, hx.2, hx'.2, and_self]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' =>
      simp only [smul_add, mul_add, hy.1, hy'.1, hy.2, hy'.2, and_self]
    | of j b =>
      rw [← DirectSum.of_smul ℂ i, ← DirectSum.of_smul ℂ j]
      rw [homogeneous_mul, homogeneous_mul, homogeneous_mul, cup_scale_left, cup_scale_right,
        DirectSum.of_smul]
      exact ⟨rfl,rfl⟩

instance : Algebra ℂ (Coh L) :=
  Algebra.ofModule (fun r x y => (scale_mul L r x y).1) (fun r x y => (scale_mul L r x y).2)

/-- Koszul parity on the (0,*) column. -/
def parity : Coh L →+* Coh L :=
  DirectSum.toSemiring (fun k => (DirectSum.of (H L) k).comp
      (((-1 : ℂ)^k) • (LinearMap.id : H L k →ₗ[ℂ] H L k)).toAddMonoidHom)
    (by
      change DirectSum.of (H L) 0 (((-1 : ℂ)^0) • unitClass L) = 1
      rw [pow_zero, one_smul]
      exact (DirectSum.one_def (H L)).symm)
    (by
      intro k l a b
      change DirectSum.of (H L) (k+l) (((-1:ℂ)^(k+l)) • cup a b) =
        DirectSum.of (H L) k (((-1:ℂ)^k) • a) * DirectSum.of (H L) l (((-1:ℂ)^l) • b)
      rw [homogeneous_mul,cup_scales,pow_add])

@[simp] theorem parity_of {k : ℕ} (a : H L k) :
    parity L (DirectSum.of (H L) k a) = DirectSum.of (H L) k (((-1:ℂ)^k) • a) := by
  rw [parity,DirectSum.toSemiring_of]
  rfl

theorem parity_involutive (x : Coh L) : parity L (parity L x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [RingHom.map_add (parity L), RingHom.map_add (parity L), hx, hy]
  | of i a =>
    rw [parity_of, parity_of, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- Evaluation on the degree-n component using its invariant representative. -/
def evaluate {n : ℕ} (v : Fin n → E) : Coh L →ₗ[ℂ] ℂ where
  toFun x := rep (x n) v
  map_add' x y := by simp
  map_smul' c x := by simp [DirectSum.smul_apply]

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem cast_of {k l : ℕ} (e : k = l) (a : H L k) :
    DirectSum.of (H L) l (cast (congrArg (H L) e) a) = DirectSum.of (H L) k a := by
  cases e
  rfl

private theorem homogeneous_cycle {n : ℕ} (hn : Even n) (v : Fin n → E)
    {k l : ℕ} (a : H L k) (b : H L l) :
    evaluate L v (DirectSum.of (H L) k a * DirectSum.of (H L) l b) =
      evaluate L v (DirectSum.of (H L) l b * parity L (DirectSum.of (H L) k a)) := by
  have he : DirectSum.of (H L) (l+k) (cup b a) =
      ((-1:ℂ)^(k*l)) • DirectSum.of (H L) (k+l) (cup a b) := by
    rw [← cast_of L (Nat.add_comm l k), cup_comm, DirectSum.of_smul]
  rw [parity_of, homogeneous_mul, homogeneous_mul, cup_scale_right,
    DirectSum.of_smul, he, smul_smul, ← pow_add]
  by_cases h : n = k+l
  · have hk : Even k ↔ Even l := Nat.even_add.mp (h ▸ hn)
    have h' : Even (k + k*l) := Nat.even_add.mpr (by rw [Nat.even_mul]; tauto)
    rw [h'.neg_one_pow, one_smul]
  · rw [map_smul]
    have h₀ : evaluate L v (DirectSum.of (H L) (k+l) (cup a b)) = 0 := by
      change rep ((DirectSum.of (H L) (k+l) (cup a b)) n) v = 0
      rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]
      rfl
    rw [h₀, smul_zero]

theorem evaluate_cycle {n : ℕ} (hn : Even n) (v : Fin n → E) (x y : Coh L) :
    evaluate L v (x*y) = evaluate L v (y*parity L x) := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, RingHom.map_zero (parity L), mul_zero]
  | add x x' hx hx' => rw [add_mul, (evaluate L v).map_add, hx, hx', RingHom.map_add (parity L), mul_add,
      (evaluate L v).map_add]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero,zero_mul]
    | add y y' hy hy' => rw [mul_add, (evaluate L v).map_add, hy, hy', add_mul,
        (evaluate L v).map_add]
    | of j b => exact homogeneous_cycle L hn v a b

end TruthMines.HodgeChernLifting.Torus
