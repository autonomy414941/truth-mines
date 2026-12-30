module

public import TruthMines.Results.SparseFractions.Tensor
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Extracting infinitesimal actions and recovering shears

The arguments take place in the subalgebra of operators preserving a
subspace. To pass back from an infinitesimal action with square-zero
components to the whole one-parameter subgroup, differentiate its
matrix coefficients and induct on the Taylor order.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

open Polynomial

variable {J K : Type} [Fintype J] [Field K]

def layer (A : J → Mat K) (s : Finset J) : Tensor J K :=
  pack (fun j => if j ∈ s then A j else 1)

theorem layer_apply (A : J → Mat K) (s : Finset J) (r c : Bits J) :
    layer A s r c = (∏ j ∈ s, A j (r j) (c j)) *
      ∏ j ∈ univ \ s, (1 : Mat K) (r j) (c j) := by
  have h : (univ.filter fun j => j ∉ s) = univ \ s := by ext; simp
  simp only [layer, pack_apply, Matrix.ite_apply, prod_ite, h, filter_mem_eq_of_subset (subset_univ s)]

theorem pack_pencil (A : J → Mat K) (t : K) :
    pack (fun j => 1 + t • A j) =
      ∑ s ∈ univ.powerset, t ^ s.card • layer A s := by
  ext r c
  simp only [pack_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    layer_apply]
  simp_rw [add_comm ((1 : Mat K) _ _)]
  rw [prod_add]
  simp only [prod_mul_distrib, prod_const, mul_assoc]

def test (A : J → Mat K) (f : Module.Dual K (Tensor J K)) : K[X] :=
  ∑ s ∈ univ.powerset, C (f (layer A s)) * X ^ s.card

theorem test_eval (A : J → Mat K) (f : Module.Dual K (Tensor J K)) (t : K) :
    (test A f).eval t = f (pack (fun j => 1 + t • A j)) := by
  simp only [test, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, pack_pencil,
    map_sum, map_smul, smul_eq_mul, mul_comm]

theorem test_linear (A : J → Mat K) (f : Module.Dual K (Tensor J K)) :
    (test A f).coeff 1 = f (tangent A) := by
  have h : (univ.powerset.filter fun s : Finset J => 1 = s.card) =
      powersetCard 1 univ := by ext; simp [eq_comm]
  simp only [test, finsetSum_coeff, coeff_C_mul_X_pow, ← sum_filter, h, powersetCard_one,
    sum_map, Function.Embedding.coeFn_mk, tangent, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [layer, mem_singleton, place]
  congr 2
  funext k
  by_cases hk : k = j <;> simp [hk]

variable [CharZero K] {S : Subalgebra K (Tensor J K)} {A : J → Mat K}

theorem extract (h : ∀ t : K, pack (fun j => 1 + t • A j) ∈ S) :
    tangent A ∈ S := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule _).mp ?_
  intro f hf
  have he : test A f = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [test_eval, eval_zero]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ (h t)
  rw [← test_linear, he, coeff_zero]

private theorem diff_test (h : ∀ j, A j * A j = 0) (f : Module.Dual K (Tensor J K)) :
    derivative (test A f) = test A (f.comp (LinearMap.mulLeft K (tangent A))) := by
  apply Polynomial.funext
  intro t
  let g := f.comp (LinearMap.mulRight K (pack (fun j => 1 + t • A j)))
  have ht : (test A f).comp (X + C t) = test A g := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_add, eval_X, eval_C, test_eval, test_eval]
    change f _ = f (pack _ * pack _)
    rw [← pack_mul]
    congr 2
    funext j
    rw [add_smul, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, h,
      smul_zero, smul_zero, add_zero]
    abel
  have hd := congrArg (fun p : K[X] => (derivative p).eval 0) ht
  simp only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    eval_comp, eval_add, eval_X, eval_C, zero_add] at hd
  rw [hd, ← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add, zero_add, mul_one,
    test_linear, test_eval]
  rfl

theorem integrate (h : ∀ j, A j * A j = 0) (ha : tangent A ∈ S) (t : K) :
    pack (fun j => 1 + t • A j) ∈ S := by
  have hz (n : ℕ) (f : Module.Dual K (Tensor J K)) (hf : f ∈ S.toSubmodule.dualAnnihilator) :
      (test A f).coeff n = 0 := by
    induction n generalizing f with
    | zero =>
      rw [coeff_zero_eq_eval_zero, test_eval]
      simp only [zero_smul, add_zero, pack_one]
      exact (Submodule.mem_dualAnnihilator f).mp hf _ S.one_mem
    | succ n ih =>
      have he : (derivative (test A f)).coeff n = 0 := by
        rw [diff_test h]
        apply ih
        refine (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_
        exact (Submodule.mem_dualAnnihilator f).mp hf _ (S.mul_mem ha hx)
      rw [coeff_derivative] at he
      exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule _).mp ?_
  intro f hf
  have he : test A f = 0 := Polynomial.ext fun n => (hz n f hf).trans (coeff_zero _).symm
  rw [← test_eval, he, eval_zero]

end TruthMines.SparseFractions
