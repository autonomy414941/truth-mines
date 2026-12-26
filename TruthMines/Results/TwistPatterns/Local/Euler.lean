module

public import TruthMines.Results.TwistPatterns.Local.Trace
public import TruthMines.Results.TwistPatterns.Local.Exponential
public import TruthMines.Results.TwistPatterns.Polar.Pair

/-! # From logarithmic traces to the actual degree-forty Euler product -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.LocalTheory

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Polynomial Arch Polar

lemma reciprocal_product (S : Multiset ℂ) (w : ℂ) :
    (S.map fun a => (1 - a * w)⁻¹).prod = (S.map fun a => 1 - a * w).prod⁻¹ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S _ => simp [mul_comm]

lemma product_eval {P : ℂ[X]} (h : UnitPoly P) {w : ℂ} (hw : ‖w‖ < 1) :
    cexp (psumL (P.roots.map Inv.inv) w) = (P.eval w)⁻¹ := by
  have hn : ∀ x ∈ P.roots.map Inv.inv, ‖x‖ ≤ 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_inv, h.unit_root r ((mem_roots h.ne_zero).mp hr), inv_one]
  rw [exp_psumL hn hw, reciprocal_product]
  conv_rhs => rw [eq_linearFactors_roots h.coeff_zero]
  rw [linearFactors, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_one, eval_mul, eval_C, eval_X]

lemma moment_real (m : ℕ) (t : ℝ) (k : ℕ) :
    ((recipPowerSum (poly m t) k).re : ℂ) = recipPowerSum (poly m t) k := by
  have h := congrArg Complex.im (poly_real m t k)
  simp only [conj_im] at h
  apply Complex.ext
  · rw [ofReal_re]
  · rw [ofReal_im]; linarith

lemma Lfac_block {m : ℕ} {B t : ℝ} (hm : 5 ≤ m) (hB : threshold m ≤ B)
    (ht : |t| ≤ 1 / 1000) (p : Nat.Primes) {w : ℂ} (hw : ‖w‖ < 1) :
    Lfac (traces hm hB) p t w = (block m t w)⁻¹ := by
  have hu := poly_unit hm (by linarith : |t| < 1)
  rw [← poly_eval hm, ← product_eval hu hw, Lfac, psumL]
  congr 1
  apply tsum_congr
  intro k
  simp only [traces, moment_real]
  rw [recipPowerSum, Multiset.map_map]
  rfl

lemma twist_lt_one (i : Twist) (p : Nat.Primes) {s : ℂ} (hs : 2 / 3 < s.re) :
    ‖i.χ p * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, Data.norm_prime_cpow, neg_re]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (Data.prime_pos p).le _) (i.χ.norm_le_one _)).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Data.prime_two_le p]) (by linarith))

/-- One common majorant for the two blocks. -/
def cap : ℝ := max (threshold 16) (threshold 24)

def first : Local (parameters cap) :=
  traces (by decide : 5 ≤ 16) (le_max_left _ _)

def second : Local (parameters cap) :=
  traces (by decide : 5 ≤ 24) (le_max_right _ _)

variable {c : ℝ} {A : Step c} {L : ℕ} {hL : Large L} {hL' : Large (L + 8)}
variable (R : Realized (n := 8) (le_refl 8) hL A first)
variable (R' : Realized (n := 12) (Nat.le_add_right 8 4) hL' A.neg second)

lemma euler (i : Twist) (s : ℂ) (hs : 2 / 3 < s.re) :
    ∃ w : ℂ, HasProd (fun p : Nat.Primes =>
        (localPoly R.t R'.t p (i.χ p * (p : ℂ) ^ (-s)))⁻¹) w ∧
      pair R R' i s = arch L i s * w := by
  obtain ⟨a, ha, he⟩ := R.euler (by decide) i s hs
  obtain ⟨b, hb, he'⟩ := R'.euler (by decide) i s hs
  refine ⟨a * b, ?_, ?_⟩
  · have h := ha.mul hb
    have h₁ (p : Nat.Primes) :=
      Lfac_block (by decide : 5 ≤ 16) (le_max_left _ (threshold 24))
        (R.small p) p (twist_lt_one i p hs)
    have h₂ (p : Nat.Primes) :=
      Lfac_block (by decide : 5 ≤ 24) (le_max_right (threshold 16) _)
        (R'.small p) p (twist_lt_one i p hs)
    simp only [first, second, cap, h₁, h₂] at h
    simpa only [localPoly, mul_inv] using h
  · rw [pair, Pi.mul_apply, he, he', mul_mul_mul_comm, G_product]

lemma diagonal :
    Summable (fun p : Nat.Primes => (R.t p + R'.t p) ^ 2 / (p : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (summable_log_rpow (by norm_num : (1 : ℝ) < 4 / 3))
  have h₁ : |R.t p + R'.t p| ≤ 2 * τ p :=
    (abs_add_le _ _).trans (by linarith [R.decay p, R'.decay p])
  have h₂ : |R.t p + R'.t p| ≤ 1 / 2 :=
    (abs_add_le _ _).trans (by linarith [R.small p, R'.small p])
  have h : (R.t p + R'.t p) ^ 2 ≤ τ p := by
    rw [← sq_abs, sq]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by have := τ_nonneg p; positivity)).trans_eq (by ring)
  refine (div_le_div_of_nonneg_right h (Data.prime_pos p).le).trans_eq ?_
  rw [τ, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add (Data.prime_pos p)]
  norm_num

end TruthMines.Results.TwistPatterns.LocalTheory
