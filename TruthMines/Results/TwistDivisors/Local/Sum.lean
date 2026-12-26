module

public import TruthMines.Results.TwistDivisors.Local.Scale
public import TruthMines.Results.TwistDivisors.Kernel.Regular

/-! # The nonlinear continuation and its dependence on the prime traces -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.LocalTheory.Law

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data Polar Cross

variable {h : ℝ} (S : Law h) {t u : Nat.Primes → ℝ}

def total (t : Nat.Primes → ℝ) (i : Twist) (z : ℂ) :=
  ∑' p, S.rest p (t p) (atPrime i p (1 / 2 + z))

def cost := S.M * ∑' p, rad p ^ 4

lemma pos_cost : 0 ≤ S.cost := mul_nonneg S.pos.le (tsum_nonneg fun _ => by positivity)

lemma total_summable (ht : ∀ p, Allowed h p (t p)) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    Summable fun p => S.rest p (t p) (atPrime i p (1 / 2 + z)) :=
  (sum_fourth.mul_left S.M).of_norm_bounded fun p => S.bound _ _ (ht p) _ (arg_le _ _ hz)

lemma total_le (ht : ∀ p, Allowed h p (t p)) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    ‖S.total t i z‖ ≤ S.cost := by
  rw [cost, ← tsum_mul_left]
  exact tsum_of_norm_bounded (sum_fourth.mul_left S.M).hasSum fun p =>
    S.bound _ _ (ht p) _ (arg_le i p hz)

lemma total_lipschitz (ht : ∀ p, Allowed h p (t p)) (hu : ∀ p, Allowed h p (u p))
    {d : ℝ} (hd : 0 ≤ d) (hδ : ∀ p, |t p - u p| ≤ d * scale h p)
    (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    ‖S.total t i z - S.total u i z‖ ≤ S.cost * d := by
  rw [total, total, ← (S.total_summable ht i hz).tsum_sub (S.total_summable hu i hz),
    cost, mul_right_comm, ← tsum_mul_left]
  exact tsum_of_norm_bounded (sum_fourth.mul_left (S.M * d)).hasSum fun p =>
    S.lip _ _ _ (ht p) (hu p) d hd (hδ p) _ (arg_le _ _ hz)

lemma total_diff (ht : ∀ p, Allowed h p (t p)) (i : Twist) :
    DifferentiableOn ℂ (S.total t i) {z | lo < z.re} := by
  refine differentiableOn_tsum_of_summable_norm (sum_fourth.mul_left S.M) ?_
    (isOpen_lt continuous_const continuous_re) (fun p _ hz => S.bound _ _ (ht p) _ (arg_le _ _ (le_of_lt hz)))
  intro p z hz
  exact ((S.analytic p _ (ht p) _ (arg_le i p (le_of_lt hz))).comp z
    ((atPrime_diff i p _).comp z (differentiableAt_id.const_add _))).differentiableWithinAt

lemma atPrime_dual (i : Twist) (p : Nat.Primes) (z : ℂ) :
    atPrime (dual i) p (1/2 + conj z) = conj (atPrime i p (1/2+z)) := by
  rw [atPrime, atPrime, dual_val, map_mul, ← conj_prime]
  simp [map_ofNat]

lemma total_conj (ht : ∀ p, Allowed h p (t p)) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    S.total t (dual i) (conj z) = conj (S.total t i z) := by
  rw [total, total, conj_tsum]
  exact tsum_congr fun p => by rw [atPrime_dual, S.symm _ _ (ht p) _ (arg_le i p hz)]

end TruthMines.Results.TwistDivisors.LocalTheory.Law
