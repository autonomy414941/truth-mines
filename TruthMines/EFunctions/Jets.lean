module

public import TruthMines.EFunctions.Orders
public import TruthMines.ExponentialSubspace.Counting
import Mathlib.Tactic.GCongr

/-! # Rational Taylor derivatives and their arithmetic bounds -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Finset
open scoped Nat
open ExponentialSubspace (integers clear_den)

def jet (n : ℕ) : Series →ₗ[ℚ] ℚ := (n ! : ℚ) • coeff n

lemma jet_apply (n : ℕ) (f : Series) : jet n f = (n ! : ℚ) * coeff n f := rfl

lemma jet_zero {n : ℕ} {a : Series} : jet n a = 0 ↔ coeff n a = 0 := by
  rw [jet_apply, mul_eq_zero]
  simp [Nat.factorial_ne_zero]

lemma coeff_jet (n : ℕ) (a : Series) : coeff n a = jet n a / (n ! : ℚ) := by
  rw [jet_apply, mul_div_cancel_left₀]
  positivity

lemma jet_derivative (n : ℕ) (a : Series) : jet n (derivative a) = jet (n+1) a := by
  rw [jet_apply, jet_apply, coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

lemma jet_mul (n : ℕ) (a b : Series) :
    jet n (a*b) = ∑ m ∈ range (n+1), n.choose m * jet m a * jet (n-m) b := by
  rw [jet_apply, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro m hm
  have he : (n.choose m : ℚ) * (m ! : ℚ) * ((n-m)! : ℚ) = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hm))
  rw [jet_apply, jet_apply, ← he]
  ring

lemma jet_poly {p : Poly} {n : ℕ} (h : p.natDegree < n) : jet n p = 0 := by
  rw [jet_zero, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt h]

lemma norm_nat (d : ℕ) : ‖(d : ℚ)‖ = (d : ℝ) := by
  rw [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_of_nonneg (by positivity)]

lemma norm_jet_mul {a b : Series} {n : ℕ} {A B : ℝ}
    (ha : ∀ i ≤ n, ‖jet i a‖ ≤ A) (hb : ∀ i ≤ n, ‖jet i b‖ ≤ B) :
    ‖jet n (a*b)‖ ≤ 2^n * A * B := by
  rw [jet_mul]
  have hA := (norm_nonneg _).trans (ha n le_rfl)
  have he : ∑ m ∈ range (n+1), (n.choose m : ℝ) = 2^n := by exact_mod_cast Nat.sum_range_choose n
  rw [← he, sum_mul, sum_mul]
  apply norm_sum_le_of_le
  intro m hm
  rw [norm_mul, norm_mul, norm_nat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha m (by simpa using hm)) (by positivity))
    (hb (n-m) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

def Clears (d n : ℕ) (a : Series) : Prop :=
  ∀ i ≤ n, (d : ℚ) * jet i a ∈ integers

lemma Clears.scale {a : Series} {d e n : ℕ} (h : Clears d n a) (hd : d ∣ e) : Clears e n a := by
  obtain ⟨t,rfl⟩ := hd
  intro i hi
  rw [Nat.cast_mul, mul_comm (d : ℚ) (t : ℚ), mul_assoc]
  exact integers.mul_mem (natCast_mem _ _) (h i hi)

lemma Clears.mul {a b : Series} {d e n : ℕ} (ha : Clears d n a) (hb : Clears e n b) :
    Clears (d*e) n (a*b) := by
  intro i hi
  rw [jet_mul, Nat.cast_mul, mul_sum]
  apply integers.sum_mem
  intro j hj
  have h : j ≤ i := by simpa using hj
  rw [show (d : ℚ)*e*(i.choose j * jet j a * jet (i-j) b) =
    i.choose j * (d*jet j a) * (e*jet (i-j) b) from by ring]
  exact integers.mul_mem (integers.mul_mem (natCast_mem _ _) (ha _ (h.trans hi)))
    (hb _ ((Nat.sub_le _ _).trans hi))

/-- The arithmetic conditions on an E-function in the strict sense. -/
structure Height (a : Series) (H : ℝ) : Prop where
  one : 1 ≤ H
  norm : ∀ n : ℕ, ‖jet n a‖ ≤ H^(n+1)
  den : ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ H^(n+1) ∧ Clears d n a

def Arithmetic (a : Series) : Prop := ∃ H, Height a H

variable {a b : Series} {H G : ℝ}

lemma Height.mono (h : Height a H) (hg : H ≤ G) : Height a G := by
  have hp := zero_le_one.trans h.one
  refine ⟨h.one.trans hg,fun n => (h.norm n).trans (pow_le_pow_left₀ hp hg _),fun n => ?_⟩
  obtain ⟨d,hd,he,hc⟩ := h.den n
  exact ⟨d,hd,he.trans (pow_le_pow_left₀ hp hg _),hc⟩

lemma Height.bound (h : Height a H) {n i : ℕ} (hi : i ≤ n) : ‖jet i a‖ ≤ H^(n+1) :=
  (h.norm i).trans (pow_le_pow_right₀ h.one (Nat.add_le_add_right hi 1))

lemma Height.product (ha : Height a H) (hb : Height b G) : Height (a*b) (2*H*G) := by
  have h₁ := ha.one
  have h₂ := hb.one
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) h₂,
    fun n => ?_,fun n => ?_⟩
  · rw [mul_pow, mul_pow]
    refine (norm_jet_mul (fun _ hi => ha.bound hi) (fun _ hi => hb.bound hi)).trans ?_
    gcongr; norm_num; omega
  · obtain ⟨d,hd,he,hc⟩ := ha.den n
    obtain ⟨e,he',hh,hf⟩ := hb.den n
    refine ⟨d*e,by positivity,?_,hc.mul hf⟩
    rw [Nat.cast_mul, mul_pow]
    exact mul_le_mul (he.trans (pow_le_pow_left₀ (by positivity) (by linarith : H ≤ 2*H) _))
      hh (by positivity) (by positivity)

lemma Arithmetic.mul (ha : Arithmetic a) (hb : Arithmetic b) : Arithmetic (a*b) := by
  obtain ⟨_,h⟩ := ha
  obtain ⟨_,k⟩ := hb
  exact ⟨_,h.product k⟩

end TruthMines.EFunctions
