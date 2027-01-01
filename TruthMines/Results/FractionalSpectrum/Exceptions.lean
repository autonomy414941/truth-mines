module

public import TruthMines.Results.FractionalSpectrum.Orientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small projected family incurs a factor 100 in the word weight.
Its small size pays for a high moment of that factor. Summing the
moment over the fibers controls the squared norm used below. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b q : ℕ} {f : Input d a n → Output d b n}

structure Large (d q : ℕ) : Prop where
  size : 100 ≤ d
  moment : 8*(100 : ℝ)^(2*(q+1)) ≤ width d
  cost : (5 : ℝ) ≤ (101/100)^q

theorem Large.pos (h : Large d q) : 0 < d := lt_of_lt_of_le (by decide) h.size

theorem Large.three (h : Large d q) : 3 ≤ d := le_trans (by decide) h.size

theorem Large.penalty_bound (h : Large d q) {s : Finset (Pair d)} (hi : Cross s s) :
    (#s : ℝ) * penalty s ^ (2*(q+1)) ≤ width d := by
  unfold penalty
  split
  · rw [one_pow,mul_one]
    exact_mod_cast intersect_size h.three hi
  next hs =>
    have e : (#s : ℝ) ≤ 8 := by exact_mod_cast le_of_not_gt hs
    exact (mul_le_mul_of_nonneg_right e (by positivity)).trans h.moment

theorem fiber_size (hf : Reflects f) (z : Key d b n) :
    #(fiber f z) ≤ ∏ i, #(family f z i) := by
  unfold family
  apply size_product (f := inner)
  intro x hx y hy he
  have e : key f x = key f y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  have hc : Compatible (f x) (f y) := e₁ ▸ Compatible.self _
  exact Prod.ext (hf x y hc).1 (funext fun i => Prod.ext (congrFun e₂ i) (congrFun he i))

theorem fiber_moment (h : Large d q) (hf : Reflects f) (z : Key d b n) :
    (∑ x ∈ fiber f z, weight f x ^ (2*(q+1))) ≤ (width d : ℝ)^n := by
  have e : ∑ x ∈ fiber f z, weight f x ^ (2*(q+1)) =
      (#(fiber f z) : ℝ) * fine f z ^ (2*(q+1)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    rw [weight, (mem_filter.mp hx).2]
  rw [e]
  have h₁ : (#(fiber f z) : ℝ) ≤ ∏ i, (#(family f z i) : ℝ) := by
    exact_mod_cast fiber_size hf z
  have hp : 0 ≤ fine f z := by
    unfold fine
    exact prod_nonneg fun i _ => le_trans zero_le_one (penalty_ge _)
  refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp (2*(q+1)))).trans ?_
  unfold fine
  rw [← prod_pow, ← prod_mul_distrib]
  have hh := prod_le_prod₀ (s := univ) (f := fun i =>
    (#(family f z i) : ℝ) * penalty (family f z i) ^ (2*(q+1)))
    (fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (zero_le_one.trans (penalty_ge _)) _))
    (fun i _ => h.penalty_bound (family_self f hf z i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using hh

theorem weight_moment (h : Large d q) (hf : Reflects f) :
    (∑ x, weight f x ^ (2*(q+1))) ≤ vol d b n * 5^n := by
  rw [← sum_fiberwise univ (key f)]
  have he : Fintype.card (Key d b n) = b * (5*d)^n * 5^n := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_word, card_word,
      card_Y, Fintype.card_fin]
  refine (sum_le_card_nsmul _ _ _ (fun z _ => fiber_moment h hf z)).trans (le_of_eq ?_)
  rw [nsmul_eq_mul,card_univ,he,vol_eq]
  push_cast
  simp only [mul_pow]
  ring

private theorem truncate (h : Large d q) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x^2 ≤ (101/100)^n + x^(2*(q+1)) / 5^n := by
  rcases le_total (x^2) ((101/100 : ℝ)^n) with l|l
  · exact l.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity), pow_mul, pow_succ' (x^2) q, mul_le_mul_iff_right₀]
  · have e := pow_le_pow_left₀ (by norm_num) h.cost n
    rw [← pow_mul, mul_comm q n, pow_mul] at e
    exact e.trans (pow_le_pow_left₀ (by positivity) l q)
  · exact lt_of_lt_of_le (by positivity) l

theorem weight_bound (h : Large d q) (ha : 0 < a) (hf : Reflects f) :
    (∑ x, weight f x ^ 2) ≤ (1+b/(a : ℝ)) * vol d a n * (101/100)^n := by
  refine (sum_le_sum (s := univ) (fun x _ => truncate h n _ (zero_le_one.trans
    (weight_ge f x)))).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← sum_div]
  have he := div_le_div_of_nonneg_right (weight_moment h hf)
    (by positivity : 0 ≤ (5 : ℝ)^n)
  rw [mul_div_cancel_right₀ _ (by positivity)] at he
  change vol d a n * _ + _ ≤ _
  refine (add_le_add_right he _).trans ?_
  have h₁ : (b/(a : ℝ))*vol d a n = vol d b n := by
    rw [vol_eq,vol_eq]
    field_simp
  rw [add_mul,one_mul,h₁,add_mul]
  have hv : 0 ≤ vol d b n := Nat.cast_nonneg _
  exact add_le_add le_rfl (le_mul_of_one_le_right hv (one_le_pow₀ (by norm_num)))

end TruthMines.Results.FractionalSpectrum
