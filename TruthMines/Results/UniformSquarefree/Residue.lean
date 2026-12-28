module

public import TruthMines.Results.UniformSquarefree.Compose
public import Mathlib.Data.Int.CardIntervalMod

/-! # Counting one class on an initial segment -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def oneCount (r d N : ℕ) : ℝ :=
  ∑ n ∈ range N, if n ≡ r [MOD d] then (1 : ℝ) else 0

lemma oneCount_eq (r : ℕ) {d : ℕ} (hd : 0 < d) (N : ℕ) :
    oneCount r d N = ((N / d : ℕ) : ℝ) + if r % d < N % d then (1 : ℝ) else 0 := by
  simp [oneCount, sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd]

lemma oneCount_error (r : ℕ) {d : ℕ} (hd : 0 < d) (N : ℕ) :
    |oneCount r d N - N / (d : ℝ)| ≤ 1 := by
  have hd' := Nat.cast_pos (α := ℝ) |>.mpr hd
  have hl : ((N/d : ℕ) : ℝ) ≤ N/(d : ℝ) := by
    rw [le_div_iff₀ hd']; exact_mod_cast Nat.div_mul_le_self N d
  have hu : N/(d : ℝ) ≤ ((N/d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hd',add_mul,one_mul]; exact_mod_cast (Nat.lt_div_mul_add (a := N) hd).le
  rw [oneCount_eq _ hd,abs_sub_le_iff]
  split <;> constructor <;> linarith

lemma oneCount_exact (r : ℕ) {d N : ℕ} (hN : 0 < N) (hd : d ∣ N) :
    oneCount r d N = N / (d : ℝ) := by
  rw [oneCount_eq _ (Nat.pos_of_dvd_of_pos hd hN),Nat.mod_eq_zero_of_dvd hd,
    ite_eq_right (Nat.not_lt_zero _),add_zero,Nat.cast_div hd (by
      exact_mod_cast (Nat.pos_of_dvd_of_pos hd hN).ne')]

end UniformSquarefree
