module

public import TruthMines.Results.DyadicFractions.Balance

/-!
# Recovering the full triangular groups

Interpolation extends one nonzero translation to every parameter.
The product of three translations gives back the digit change.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {A : J → Prop} {x : Fin 2} {t : K} {v : Bits J → K} {r : J → ℝ}

def component (v : Bits J → K) (b : Bits J) : Module.Dual K (Tensor J K) where
  toFun T := (T *ᵥ v) b
  map_add' T U := by simp [add_mulVec]
  map_smul' t T := by simp [smul_mulVec]

variable [CharZero K]

theorem unipotent (ht : t ≠ 0) (h : act A (raise x t) *ᵥ v = v) (s : K) :
    act A (raise x s) *ᵥ v = v := by
  let R (j : J) : Mat K := if A j then (if x = 0 then upper 1 else lower 1) else 0
  have he (z : K) : pack (fun j => 1 + z • R j) = act A (raise x z) := by
    unfold act
    congr 1
    funext j
    by_cases hj : A j
    · ext i k
      fin_cases i <;> fin_cases k <;> fin_cases x <;> simp [R,hj,raise,upper,lower]
    · simp [R,hj]
  have hn (n : ℕ) : act A (raise x (n*t)) *ᵥ v = v := by
    induction n with
    | zero => simp [raise_zero,act_one]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,raise_add,act_mul,← mulVec_mulVec,h,ih]
  funext b
  have hp : test R (component v b) = Polynomial.C (v b) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (n : K) * t) ?_).mono ?_
    · intro i j hij
      exact Nat.cast_injective (mul_right_cancel₀ ht hij)
    · rintro _ ⟨n,rfl⟩
      simp only [Set.mem_ofPred_eq,test_eval,he,Polynomial.eval_C]
      exact congrFun (hn n) b
  have he' := congrArg (Polynomial.eval s) hp
  rw [test_eval,he,Polynomial.eval_C] at he'
  exact he'

omit [CharZero K] in
theorem shock_factors (t : K) : shock t = raise 0 (-1) * raise 1 (-t) * raise 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raise,shock,lower,upper,Matrix.mul_apply,Fin.sum_univ_two]; ring

def Stable (A : J → Prop) (v : Bits J → K) :=
  ∀ (x : Fin 2) (s : K), act A (raise x s) *ᵥ v = v

omit [CharZero K] in
theorem Stable.shock_eq (h : Stable A v) (t : K) : act A (shock t) *ᵥ v = v := by
  rw [shock_factors,act_mul,act_mul,← mulVec_mulVec,← mulVec_mulVec,h,h,h]

theorem stable_of_small (ht : Ordinary t) (hv : Parity v) (hr : ∀ j, 1 ≤ r j)
    (h : ∀ x b, (act A (shock t) *ᵥ v) b ≠ 0 → |cost A r x b| < 1) :
    Stable A v := by
  have hw : Stable A (act A (shock t) *ᵥ v) :=
    fun x => unipotent (ht.ne x) (fixed_of_bound ht hv hr (h x))
  have he := hw.shock_eq (-t)
  rw [mulVec_mulVec,← act_mul,shock_cancel,act_one,one_mulVec] at he
  exact he.symm ▸ hw

end TruthMines.DyadicFractions
