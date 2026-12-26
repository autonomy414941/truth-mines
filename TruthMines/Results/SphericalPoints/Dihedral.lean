module

public import TruthMines.Results.SphericalPoints.Existence
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Termination for the infinite family of dihedral signatures

When two weights equal `n` and the third is two, the degree-`n`
coordinates come from a second-order recurrence. Its two characteristic
roots obey a Riccati equation. We use only their sum and product.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints.Dihedral

variable {R : Type*} [CommRing R] [Differential R]

def seq (L M P : R) : ℕ → R
  | 0 => 1
  | 1 => L
  | d+2 => 2*M*seq L M P (d+1)-P*seq L M P d

lemma seq_step (L M P : R) (n : ℕ)
    (hL : Differential.deriv L = -L^2-(n-1 : R)*(L^2-2*M*L+P))
    (hM : Differential.deriv M = P-2*M^2)
    (hP : Differential.deriv P = -2*M*P) (d : ℕ) :
    Differential.deriv (seq L M P d) + n*L*seq L M P d =
      (n-d : R)*seq L M P (d+1) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp [seq, hL]; ring
  | more d h₀ h₁ =>
    rw [seq, seq, seq,
      map_sub, Derivation.leibniz, Derivation.leibniz _ P, Derivation.leibniz _ 2,
      hP, hM, show Differential.deriv (2 : R) = 0 by rw [← one_add_one_eq_two]; simp, eq_sub_of_add_eq h₀, eq_sub_of_add_eq h₁, seq]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring

private def binomial (n : ℕ) (u : ℕ → R) : R[X] :=
  ∑ i ∈ range (n+1), C ((n.choose i : R)*u i) * X^i

omit [Differential R] in
private lemma coeff (n : ℕ) (u : ℕ → R) (d : ℕ) :
    (binomial n u).coeff d = (n.choose d : R)*u d := by
  rw [binomial, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rename_i h
    rw [Nat.choose_eq_zero_of_lt (by omega : n < d), Nat.cast_zero, zero_mul]

private lemma weight (n : ℕ) (L : R) (u : ℕ → R)
    (hu : ∀ d : ℕ, Differential.deriv (u d) + n*L*u d = (n-d : R)*u (d+1)) :
    Weight (n*L) (binomial n u) := by
  rw [Weight, flow_apply]
  ext d
  rw [coeff_sub, coeff_derivative, Differential.coeff_mapCoeffs, coeff_C_mul, coeff, coeff,
    Derivation.leibniz, Derivation.map_natCast, eq_sub_of_add_eq (hu d)]
  have he : (n.choose (d+1) : R)*(d+1 : R) = (n.choose d : R)*(n-d : R) := by
    by_cases h : d ≤ n
    · simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub h] using
        congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n d)
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < d+1),
        Nat.choose_eq_zero_of_lt (by omega : n < d)]
      simp
  simp only [smul_eq_mul]
  linear_combination u (d+1)*he

theorem hasForm [Nontrivial R] (n : ℕ) (L J M : R)
    (hL : Differential.deriv L = -L^2-(n-1 : R)*(J-L)*(M-L))
    (hJ : Differential.deriv J = -J^2-(n-1 : R)*(M-J)*(L-J))
    (hM : Differential.deriv M = -M^2-(L-M)*(J-M)) :
    HasForm n L := by
  let P := M^2 - (L-M)*(J-M)
  have hp : Differential.deriv P = -2*M*P := by
    unfold P
    rw [map_sub, Derivation.leibniz_pow, Derivation.leibniz, map_sub, map_sub, hL, hM, hJ]
    simp only [nsmul_eq_mul, smul_eq_mul, show 2-1=1 by rfl, pow_one]
    ring
  have hm : Differential.deriv M = P-2*M^2 := by rw [hM]; unfold P; ring
  have hl : Differential.deriv L = -L^2-(n-1 : R)*(L^2-2*M*L+P) := by
    rw [hL]; unfold P; ring
  refine ⟨binomial n (seq L M P), weight n L _ (seq_step L M P n hl hm hp), ?_, ?_⟩
  · rw [← coeff_zero_eq_eval_zero, coeff]
    simp [seq]
  · refine natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hd)

end SphericalPoints.Dihedral
