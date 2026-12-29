module

public import TruthMines.Results.LacunarySeries.Realization.Coefficients

/-!
# Comparing monomials in the two exponents

Every fixed power of the shift is negligible compared with the larger
exponent. Thus the lexicographic order, comparing the powers of `M`
first, strictly orders all monomials by asymptotic size.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}
variable {A : Coding b c ν} {i : ι} {s : Scale}

open MvPolynomial

abbrev Powers := Bool →₀ ℕ

def rank (m : Powers) : ℕ ×ₗ ℕ := toLex (m true,m false)

theorem rank_injective : Function.Injective rank := by
  intro m l he
  have hh := Prod.mk.inj (toLex.injective he)
  ext a
  cases a
  · exact hh.2
  · exact hh.1

def pair {R : Type} (x y : R) (j : Bool) : R := if j then x else y

namespace Coding

variable (A : Coding b c ν)

def power (m : Powers) (n : ℕ) : ℂ := (A.M n : ℂ) ^ m true * (A.k n : ℂ) ^ m false

theorem k_pos (n : ℕ) : 0 < A.k n := (Nat.zero_le n).trans_lt (A.shift n)

theorem norm_power (m : Powers) (n : ℕ) :
    ‖A.power m n‖ = (A.M n : ℝ) ^ m true * (A.k n : ℝ) ^ m false := by
  simp [power,norm_pow]

theorem power_ge (m : Powers) (n : ℕ) : 1 ≤ ‖A.power m n‖ := by
  rw [A.norm_power]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (Nat.one_le_cast.mpr (A.M_pos _)))
    (one_le_pow₀ (Nat.one_le_cast.mpr (A.k_pos _)))

theorem power_ratio {m l : Powers} (h : rank m < rank l) :
    Tendsto (fun n => A.power m n / A.power l n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_div,norm_power]
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨he,h⟩
  · refine squeeze_zero (fun _ => by positivity) (fun n => ?_) (A.shift_limit (m false))
    have hM : (1 : ℝ) ≤ A.M n := Nat.one_le_cast.mpr (A.M_pos _)
    have hk : (1 : ℝ) ≤ A.k n := Nat.one_le_cast.mpr (A.k_pos _)
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,← pow_succ,
      mul_comm _ ((A.k n : ℝ) ^ m false)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_right₀ hM h).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))
  · have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp A.k_grows
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)
    have hM : (1 : ℝ) ≤ A.M n := Nat.one_le_cast.mpr (A.M_pos _)
    have hk : (1 : ℝ) ≤ A.k n := Nat.one_le_cast.mpr (A.k_pos _)
    change m true = l true at he
    simp only [Function.comp_apply]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,he,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk h) (by positivity)

def evaluate (p : MvPolynomial Bool ℂ) : ℕ → ℂ :=
  ∑ m ∈ p.support, (fun _ => p.coeff m) * A.power m

theorem leading (p : MvPolynomial Bool ℂ) {l : Powers} (hl : l ∈ p.support)
    (hmax : ∀ m ∈ p.support, rank m ≤ rank l) :
    Tendsto (A.evaluate p * (A.power l)⁻¹) atTop (𝓝 (p.coeff l)) := by
  let v (m : Powers) := if m = l then p.coeff l else 0
  have hh (m : Powers) (hm : m ∈ p.support) :
      Tendsto (fun n => p.coeff m * (A.power m n / A.power l n)) atTop (𝓝 (v m)) := by
    by_cases he : m = l
    · subst m
      have hn (n : ℕ) : A.power l n ≠ 0 :=
        norm_pos_iff.mp (zero_lt_one.trans_le (A.power_ge l n))
      simp [v,div_self (hn _)]
    · have hlt : rank m < rank l := (hmax _ hm).lt_of_ne (rank_injective.ne he)
      simpa [v,he] using (A.power_ratio hlt).const_mul (p.coeff m)
  have he : ∑ m ∈ p.support, v m = p.coeff l := by simp [v,hl]
  rw [← he]
  refine (tendsto_finsetSum p.support hh).congr fun n => ?_
  simp only [evaluate,Pi.mul_apply,Pi.inv_apply,Finset.sum_apply,Finset.sum_mul,mul_assoc,
    div_eq_mul_inv]

end Coding

end TruthMines.LacunarySeries.Realization
