module

public import TruthMines.Results.TwistPatterns.Polar.Regular
public import TruthMines.Results.TwistPatterns.Polar.Primitive
public import TruthMines.Results.TwistPatterns.Polar.Input

/-! # The divisor left after subtracting the regular part -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data

variable {c : ℝ} (A : Step c)

def atom (i : Twist) (z : ℂ) (p : Nat.Primes) (j : Twist) :=
  (input A j p : ℂ) * charsP.val i p * (p : ℂ) ^ (-(1 / 2 + z))

def raw (i : Twist) (z : ℂ) :=
  ∑' p : Nat.Primes, (U A p : ℂ) * charsP.val i p * (p : ℂ) ^ (-(1 / 2 + z))

lemma atom_eq (i : Twist) (z : ℂ) (p : Nat.Primes) (j : Twist) :
    atom A i z p j = g i j p (1 + z) - g i j p (1 + z - A.a j) := by
  have hp := prime_ne_zero p
  rw [atom, input_cast, g, g, cp, show -(1 + z - A.a j) = (A.a j : ℂ) + -(1 + z) by ring,
    cpow_add _ _ hp, show -(1 + z) = -(1 / 2 : ℂ) + -(1 / 2 + z) by ring, cpow_add _ _ hp]
  ring

lemma atom_sum (hc : 0 ≤ c) (hc' : c ≤ 1 / 24) (i : Twist) {z : ℂ} (hz : 1 / 6 < z.re) :
    Summable (Function.uncurry (atom A i z)) := by
  let σ := 1 + z.re - 1 / 6
  have hs : 1 < σ := by unfold σ; linarith
  have h₁ := summable_log_rpow hs
  have h₂ := wt_summable.mul_left c
  have hn (p : Nat.Primes) : 0 ≤ Real.log p * (p : ℝ) ^ (-σ) :=
    mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (by positivity)
  refine Summable.of_norm_bounded (h₁.mul_of_nonneg h₂ hn fun j => mul_nonneg hc (wt_nonneg j)) ?_
  rintro ⟨p, j⟩
  simp only [Function.uncurry, atom, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_prime_cpow, neg_re, add_re, div_ofNat_re, one_re]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (input_le A hc hc' j p) (charsP.val_norm i p)
    (norm_nonneg _) (mul_nonneg (mul_nonneg hc (wt_nonneg j))
      (Polar.τ_nonneg p))) (by positivity)).trans_eq ?_
  unfold Polar.τ
  rw [mul_one, mul_assoc, mul_assoc, mul_assoc, ← Real.rpow_add (prime_pos p)]
  unfold σ
  ring_nf

lemma raw_swap (hc : 0 ≤ c) (hc' : c ≤ 1 / 24) (i : Twist) {z : ℂ} (hz : 1 / 6 < z.re) :
    raw A i z = ∑' j, ∑' p, atom A i z p j := by
  have h := atom_sum A hc hc' i hz
  have e (p : Nat.Primes) : (U A p : ℂ) * charsP.val i p * (p : ℂ) ^ (-(1 / 2 + z)) =
      ∑' j, atom A i z p j := by
    rw [U, Complex.ofReal_tsum, ← tsum_mul_right, ← tsum_mul_right]
    rfl
  simp_rw [raw, e]
  exact h.tsum_comm.symm

variable [DecidableEq Twist] {CH : ℝ} (K : Kernel charsP (3 / 4 - 1 / 6) CH)

lemma integrate_atom (hc' : c ≤ 1 / 24) (i j : Twist) {z : ℂ} (hz : 1 / 6 < z.re) :
    ∑' p, atom A i z p j = path (K.H i j) (A.a j) z +
      if i = j then log (z - A.a i) - log z else 0 := by
  have h1 : 1 < (1 + z).re := by simp; linarith
  have h2 : 1 < (1 + z - A.a j).re := by
    simp; linarith [A.narrow hc' j, le_abs_self (A.a j)]
  simp_rw [atom_eq]
  rw [Summable.tsum_sub (g_sum i j h1) (g_sum i j h2), eval_path K i j (A.narrow hc' j) hz,
    prim, prim, show 1 + z - A.a j - 1 = z - A.a j by ring, add_sub_cancel_left]
  split_ifs with hij
  · rw [hij]; ring
  · ring

lemma raw_sub (hCH : 0 ≤ CH) (hc : 0 ≤ c) (hc' : c ≤ 1 / 24)
    (i : Twist) {z : ℂ} (hz : 1 / 6 < z.re) :
    raw A i z - reg K A i z = log (z - A.a i) - log z := by
  rw [raw_swap A hc hc' i hz]
  simp_rw [integrate_atom A K hc' i _ hz]
  have h0 : lo ≤ z.re := by unfold lo; linarith
  have hs : Summable fun j => if i = j then log (z - A.a i) - log z else 0 :=
    summable_of_ne_finset_zero (s := {i}) fun j hj => by
      have he : j ≠ i := by simpa using hj
      simp [Ne.symm he]
  rw [Summable.tsum_add (reg_sum K A hCH hc' i h0) hs, tsum_ite_eq', reg]
  ring

lemma exp_raw_sub (hCH : 0 ≤ CH) (hc : 0 ≤ c) (hc' : c ≤ 1 / 24)
    (i : Twist) {z : ℂ} (hz : 1 / 6 < z.re) :
    cexp (raw A i z - reg K A i z) = (z - A.a i) / z := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have ha : z - A.a i ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith [A.narrow hc' i, le_abs_self (A.a i)]
  rw [raw_sub A K hCH hc hc' i hz, Complex.exp_sub, Complex.exp_log ha, Complex.exp_log hz0]

end TruthMines.Results.TwistPatterns.Polar
