module

public import TruthMines.DyadicFractions.Weights

/-!
# Infinitesimal stabilizers of individual coefficient vectors

We keep track of the vector itself. A line without its normalization would
leave undetermined scalar factors in the subsequent finite-state argument.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

def component (v : Bits J → K) (b : Bits J) : Module.Dual K (Tensor J K) where
  toFun T := (T *ᵥ v) b
  map_add' T U := by simp [add_mulVec]
  map_smul' t T := by simp [smul_mulVec]

def Kills (v : Bits J → K) (M : J → Mat K) := tangent M *ᵥ v = 0

variable {M N : J → Mat K} {v : Bits J → K}

namespace Kills

theorem cong (h : Kills v M) (he : ∀ j, M j = N j) : Kills v N :=
  funext he ▸ h

theorem add (h : Kills v M) (g : Kills v N) : Kills v (fun j => M j + N j) := by
  unfold Kills at *
  rw [tangent_add,add_mulVec,h,g,add_zero]

theorem sub (h : Kills v M) (g : Kills v N) : Kills v (fun j => M j - N j) := by
  unfold Kills at *
  rw [tangent_sub,sub_mulVec,h,g,sub_zero]

theorem smul (h : Kills v M) (a : K) : Kills v (fun j => a • M j) := by
  unfold Kills at *
  rw [tangent_smul,smul_mulVec,h,smul_zero]

theorem bracket (h : Kills v M) (g : Kills v N) :
    Kills v (fun j => M j * N j - N j * M j) := by
  unfold Kills at *
  rw [tangent_bracket,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,h,g,
    mulVec_zero,mulVec_zero,sub_zero]

theorem conjugate (h : Kills v M) (t : J → K) :
    Kills (pack (fun j => shock (t j)) *ᵥ v)
      (fun j => shock (t j) * M j * shock (-t j)) := by
  have he : tangent (fun j => shock (t j) * M j * shock (-t j)) *
      pack (fun j => shock (t j)) = pack (fun j => shock (t j)) * tangent M := by
    unfold tangent
    rw [Matrix.sum_mul,Matrix.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold place
    rw [← pack_mul,← pack_mul]
    congr 1
    funext k
    by_cases hk : k = j <;> simp [hk,mul_assoc,shock_cancel]
  unfold Kills at *
  rw [mulVec_mulVec,he,← mulVec_mulVec,h,mulVec_zero]

open Polynomial

variable [CharZero K]

theorem of_fixed (h : ∀ n : ℕ, pack (fun j => 1 + (n : K) • M j) *ᵥ v = v) :
    Kills v M := by
  funext b
  have hp : test M (component v b) = C (v b) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨n,rfl⟩
    rw [Set.mem_ofPred_eq,test_eval,eval_C]
    exact congrFun (h n) b
  change component v b (tangent M) = 0
  rw [← test_linear,hp,coeff_C_of_ne_zero one_ne_zero]

theorem integrate (h : Kills v M) (hn : ∀ j, M j * M j = 0) (t : K) :
    pack (fun j => 1 + t • M j) *ᵥ v = v := by
  funext b
  have he : derivative (test M (component v b)) = 0 := by
    rw [diff_test hn]
    apply Polynomial.funext
    intro x
    rw [test_eval,eval_zero]
    change ((pack _ * tangent M) *ᵥ v) b = 0
    rw [← mulVec_mulVec,show tangent M *ᵥ v = 0 from h,mulVec_zero]
    rfl
  have hp : test M (component v b) = C (v b) := by
    apply Polynomial.ext
    rintro (_|n)
    · rw [coeff_zero_eq_eval_zero,test_eval,coeff_C_zero]
      simp only [zero_smul,add_zero,pack_one]
      exact congrFun (one_mulVec v) b
    · have h' := congrArg (fun p : K[X] => p.coeff n) he
      simp only [coeff_derivative,coeff_zero] at h'
      rw [coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
      exact (mul_eq_zero.mp h').resolve_right (by exact_mod_cast n.succ_ne_zero)
  have he' := congrArg (Polynomial.eval t) hp
  rw [test_eval,eval_C] at he'
  exact he'

end Kills


end TruthMines.DyadicFractions
