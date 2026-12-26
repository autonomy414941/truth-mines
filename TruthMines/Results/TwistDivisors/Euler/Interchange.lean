module

public import TruthMines.Results.TwistDivisors.Boundary.FixedPoint

/-! # Exchanging the countably many twists and heights with a prime series -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open MeasureTheory Arch Cross Data LocalTheory

variable {L : ℕ} {h : ℝ}

lemma pairs_sum {g : Nat.Primes → Index → ℂ} {B : Nat.Primes → ℝ} (b : Base L)
    (hg : ∀ p, Test L (g p) (B p)) (hs : Summable B) (V : Profile) :
    HasSum (fun p => pair L V (g p)) (pair L V (fun x => ∑' p, g p x)) := by
  have hi (p : Nat.Primes) := (hg p).integrable b V
  have h₁ : Summable (fun p => ∫ x, ‖amp L V x * g p x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun x => norm_nonneg _)
      (fun p => ?_) ((hs.mul_left 2).mul_right (η L))
    rw [← major_mass b.weight, ← integral_const_mul]
    exact integral_mono (hi p).norm ((major_integral b.weight).const_mul _)
      (fun x => folded (amp_norm b V x) ((hg p).bound x))
  have h₂ := (hasSum_integral_of_summable_integral_norm hi h₁).mul_left κ
  simp_rw [tsum_mul_left] at h₂
  exact h₂

def price (h : ℝ) (z : ℂ) (p : Nat.Primes) := Real.log p * (p : ℝ) ^ (-(1 + z.re - h))

lemma price_sum {z : ℂ} (hz : h < z.re) : Summable (price h z) :=
  summable_log_rpow (show 1 < 1 + z.re - h by linarith)

lemma scale_arg (h : ℝ) (z : ℂ) (i : Twist) (p : Nat.Primes) :
    scale h p * ‖atPrime i p (1/2+z)‖ ≤ price h z p := by
  refine (mul_le_mul_of_nonneg_left (atPrime_bound i p le_rfl) (scale_nonneg _ _)).trans_eq ?_
  rw [scale,price,mul_assoc, ← Real.rpow_add (prime_pos _)]
  congr 2
  norm_num
  ring

lemma linear_sum (t : Nat.Primes → ℝ) {B : ℝ} (hb : 0 ≤ B) (ht : ∀ p, |t p| ≤ B * scale h p)
    (i : Twist) {z : ℂ} (hz : h < z.re) :
    Summable fun p => (t p : ℂ) * atPrime i p (1/2+z) := by
  refine ((price_sum hz).mul_left B).of_norm_bounded fun p => ?_
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (ht p) (norm_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (scale_arg h z i p) hb))

lemma prime_interchange (b : Base L) (hh : 0 < h) (V : Profile)
    (i : Twist) {z : ℂ} (hz : h < z.re) :
    HasSum (fun p => (increment h L V p : ℂ) * atPrime i p (1/2+z))
      (pair L V (fun x => ∑' p, prime h p x * atPrime i p (1/2+z))) := by
  have hg (p : Nat.Primes) :
      Test L (fun x => prime h p x * atPrime i p (1/2+z)) (2 * price h z p) := by
    refine ⟨(prime_cont h p).mul_const _,fun x => ?_⟩
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right ((prime_test b hh p).bound x) (norm_nonneg _)).trans ?_
    rw [mul_right_comm, mul_assoc 2 (scale h p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_arg h z i p)
      zero_le_two) (zero_le_one.trans (b.one' x))
  refine (pairs_sum b hg ((price_sum hz).mul_left 2) V).congr_fun fun p => ?_
  rw [increment_real b hh, pair, pair]
  simp_rw [← mul_assoc, integral_mul_const]
  rw [mul_assoc]

end TruthMines.Results.TwistDivisors.Boundary
