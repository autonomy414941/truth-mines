module

public import TruthMines.Results.EFunctions.Orders
public import TruthMines.Core.LinearAlgebra.Determinant.Jacobi
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring

/-!
# The differential system on maximal minors

For a polynomial frame spanning an invariant module, all maximal
minors together generate an invariant line. This uses the induced
connection on a tensor power, with repeated column indices allowed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def Connection.coordinates (g : Poly) (A : Matrix I I Poly) : Connection g (I → Poly) where
  op :=
    { toFun := fun x i => g * derivative (x i) + ∑ k, A i k * x k
      map_add' := by
        intro x y
        ext i : 1
        simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
        ring
      map_smul' := by
        intro c x
        ext i : 1
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, mul_smul_comm, smul_add, smul_sum] }
  rule f x := by
    ext i : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivative_mul, mul_add, mul_sum]
    simp_rw [mul_left_comm f (A i _)]
    ring

lemma coordinates_op (g : Poly) (A : Matrix I I Poly) (x : I → Poly) (i : I) :
    (Connection.coordinates g A).op x i = g * derivative (x i) + ∑ k, A i k * x k := rfl

def minorMat {R : Type} (b : J → I → R) (u : J → I) : Matrix J J R :=
  Matrix.of fun i j => b i (u j)

def minors {R : Type} [CommRing R] (b : J → I → R) (u : J → I) : R := (minorMat b u).det

def exterior (g : Poly) (A : Matrix I I Poly) (J : Type) [Fintype J] [DecidableEq J] :
    Connection g ((J → I) → Poly) where
  op :=
    { toFun := fun x u => g * derivative (x u) +
        ∑ j : J, ∑ k, A (u j) k * x (Function.update u j k)
      map_add' := by
        intro x y
        ext u : 1
        simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
        ring
      map_smul' := by
        intro c x
        ext u : 1
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, mul_smul_comm, smul_add, smul_sum] }
  rule f x := by
    ext u : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivative_mul, mul_add, mul_sum]
    simp_rw [mul_left_comm f (A _ _)]
    ring

omit [Fintype I] in
private lemma cramer_minor (b : J → I → Poly) (u : J → I) (j : J) (k : I) :
    (minorMat b u).cramer (fun i => b i k) j = minors b (Function.update u j k) := by
  rw [cramer_apply]
  unfold minors
  congr 1
  ext i t : 1
  by_cases h : t = j <;> simp [minorMat, h]

private lemma trace_minor (A : Matrix I I Poly) (b : J → I → Poly) (u : J → I) :
    let M := minorMat b u
    let T := Matrix.of fun i j => ∑ k, A (u j) k * b i k
    (M.adjugate * T).trace =
      ∑ j : J, ∑ k, A (u j) k * minors b (Function.update u j k) := by
  let M := minorMat b u
  change ∑ j, (M.adjugate *ᵥ fun i => ∑ k, A (u j) k * b i k) j = _
  apply sum_congr rfl
  intro j _
  rw [← cramer_eq_adjugate_mulVec]
  have h : (fun i => ∑ k, A (u j) k * b i k) = ∑ k, A (u j) k • (fun i => b i k) := by
    ext; simp
  rw [h, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, M, cramer_minor]

theorem minors_invariant {g : Poly} {A : Matrix I I Poly} {b : J → I → Poly}
    (B : Matrix J J Poly)
    (h : ∀ i, (Connection.coordinates g A).op (b i) = ∑ t, B i t • b t) :
    (exterior g A J).Invariant (minors b) := by
  refine ⟨B.trace, ?_⟩
  ext u : 1
  let M := minorMat b u
  let T := Matrix.of fun i j => ∑ k, A (u j) k * b i k
  let D : Derivation ℚ Poly Poly := g • Polynomial.derivative'
  have he : M.map D = B * M - T := by
    ext i j : 1
    have hh := congrFun (h i) (u j)
    simp only [coordinates_op, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
    exact eq_sub_of_add_eq hh
  change D M.det + _ = B.trace * M.det
  rw [Core.LinearAlgebra.Determinant.jacobi, he, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul, show (M.adjugate * T).trace = _ from trace_minor A b u]
  change M.det * B.trace - _ + (∑ j, ∑ k, A (u j) k * minors b (Function.update u j k)) = _
  rw [sub_add_cancel, mul_comm]

end TruthMines.EFunctions
