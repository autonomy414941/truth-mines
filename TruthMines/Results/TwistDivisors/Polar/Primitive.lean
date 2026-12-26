module

public import TruthMines.Results.TwistDivisors.Polar.Path
public import TruthMines.Results.TwistDivisors.Kernel.Definition
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Convex

/-! # An exact antiderivative in the absolutely convergent half-plane -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Polar

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data

def cp (i j : Twist) (p : Nat.Primes) : ℂ :=
  i.χ p * conj (j.χ p)

lemma cp_le (i j : Twist) (p : Nat.Primes) : ‖cp i j p‖ ≤ 1 := by
  rw [cp, norm_mul, norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (i.χ.norm_le_one p)).trans (j.χ.norm_le_one p)

def g (i j : Twist) (p : Nat.Primes) (w : ℂ) := cp i j p * (p : ℂ) ^ (-w)

def g' (i j : Twist) (p : Nat.Primes) (w : ℂ) :=
  -(cp i j p * (Real.log p : ℂ) * (p : ℂ) ^ (-w))

lemma g_sum (i j : Twist) {w : ℂ} (hw : 1 < w.re) :
    Summable fun p => g i j p w := by
  refine Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr
    (by linarith : -w.re < -1)) (fun p => ?_)
  rw [g, norm_mul, norm_prime_cpow, neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (prime_pos _).le _) (cp_le i j p)

lemma g_deriv (i j : Twist) (p : Nat.Primes) (w : ℂ) :
    HasDerivAt (g i j p) (g' i j p w) w := by
  have hd := (((hasDerivAt_id w).neg).const_cpow (.inl (prime_ne_zero p))).const_mul (cp i j p)
  unfold g g'
  simp only [Pi.neg_apply, id_eq] at hd
  convert hd using 1
  rw [ofReal_log (prime_pos p).le, ofReal_natCast]
  ring

lemma g'_le (i j : Twist) {σ : ℝ} (p : Nat.Primes) (w : ℂ) (hw : σ < w.re) :
    ‖g' i j p w‖ ≤ Real.log p * (p : ℝ) ^ (-σ) := by
  have hp : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have hl := Real.log_nonneg hp
  rw [g', norm_neg, norm_mul, norm_mul, norm_prime_cpow, neg_re, Complex.norm_real,
    Real.norm_of_nonneg hl]
  exact mul_le_mul (mul_le_of_le_one_left hl (cp_le i j p))
    (Real.rpow_le_rpow_of_exponent_le hp (by linarith))
    (Real.rpow_nonneg (prime_pos _).le _) hl

lemma sum_g_deriv (i j : Twist) {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt (fun s => ∑' p, g i j p s) (∑' p, g' i j p w) w := by
  let σ := (w.re + 1) / 2
  have hσ : 1 < σ := by unfold σ; linarith
  have h : w ∈ {z : ℂ | σ < z.re} := by show σ < w.re; unfold σ; linarith
  exact hasDerivAt_tsum_of_isPreconnected (summable_log_rpow hσ)
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt σ).isPreconnected
    (fun p w _ => g_deriv i j p w) (fun p w hw => g'_le i j p w hw) h (g_sum i j hw) h

variable [DecidableEq Twist] {CH : ℝ} (K : Kernel CH)

def prim (i j : Twist) (w : ℂ) :=
  -(∑' p, g i j p w) - if i = j then log (w - 1) else 0

lemma prim_deriv (i j : Twist) {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt (prim i j) (K.H i j w) w := by
  have hd : HasDerivAt (fun w => log (w - 1)) (1 / (w - 1)) w := by
    have hslit : w - 1 ∈ slitPlane := Or.inl (by simp; linarith)
    simpa [Function.comp_def, one_div] using (Complex.hasDerivAt_log hslit).comp w
      ((hasDerivAt_id w).sub_const 1)
  have h := (sum_g_deriv i j hw).neg
  simp only [g', cp, tsum_neg, neg_neg] at h
  rw [K.sum_eq i j w hw]
  unfold prim
  by_cases hij : i = j
  · subst j; simp only [ite_true]
    exact h.sub hd
  · simp only [hij, ite_false, sub_zero]
    exact h

lemma eval_path (i j : Twist) {a : ℝ} (ha : |a| ≤ 1 / 24) {z : ℂ} (hz : 1 / 6 < z.re) :
    path (K.H i j) a z = prim i j (1 + z - a) - prim i j (1 + z) := by
  have h (x : ℝ) (hx : x ∈ uIcc 0 (-a)) : 1 < (1 + z + x).re := by
    rw [add_re, add_re, ofReal_re, one_re]
    linarith [(abs_le.mp (along ha hx)).1]
  exact path_eq (fun x hx => prim_deriv K i j (h x hx))
    ((K.holo i j).continuousOn.comp' (by fun_prop)
      (fun x hx => show 1 / 2 < (1 + z + x).re by linarith [h x hx]))

end TruthMines.Results.TwistDivisors.Polar
