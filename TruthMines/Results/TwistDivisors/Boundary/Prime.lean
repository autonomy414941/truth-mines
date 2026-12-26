module

public import TruthMines.Results.TwistDivisors.Boundary.Pairing
public import TruthMines.Results.TwistDivisors.Local.Sum

/-! # One real trace for each prime from the two horizontal displacements -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Data Cross LocalTheory

def point (h : ℝ) (x : Index) := pt h x.2

lemma point_flip (h : ℝ) (x : Index) : point h (flip x) = conj (point h x) := by
  apply Complex.ext <;> simp [point,flip]

def prime (h : ℝ) (p : Nat.Primes) (x : Index) :=
  (Real.log p : ℂ) *
    (conj (x.1.χ p) * (p : ℂ) ^ (point h x - 1/2)
      - x.1.χ p * (p : ℂ) ^ (-point h x - 1/2))

lemma prime_cont (h : ℝ) (p : Nat.Primes) : Continuous (prime h p) := by
  rw [continuous_prod_of_discrete_left]
  intro i
  unfold prime point
  dsimp only
  have hn : 0 < (p : ℂ).re := by rw [natCast_re]; exact prime_pos p
  have hp : Continuous (fun x => (p : ℂ) ^ (pt h x - 1/2)) :=
    continuous_const.cpow ((pt_cont h).sub continuous_const) fun _ => .inl hn
  have hm : Continuous (fun x => (p : ℂ) ^ (-pt h x - 1/2)) :=
    continuous_const.cpow ((pt_cont h).neg.sub continuous_const) fun _ => .inl hn
  exact Continuous.mul continuous_const ((hp.const_mul (conj (i.χ p))).sub (hm.const_mul (i.χ p)))

lemma prime_flip (h : ℝ) (p : Nat.Primes) (x : Index) :
    prime h p (flip x) = conj (prime h p x) := by
  have hc : (flip x).1.χ p = conj (x.1.χ p) := dual_val x.1 p
  rw [prime, prime, point_flip, hc]
  simp only [map_mul, map_sub, map_neg, map_div₀, map_one, map_ofNat, conj_ofReal,
    ← conj_prime, conj_conj]

variable {h : ℝ} {L : ℕ}

lemma prime_size (hh : 0 < h) (p : Nat.Primes) (x : Index) :
    ‖prime h p x‖ ≤ 2 * scale h p := by
  have hn := prime_one p
  have hl := Real.log_nonneg hn
  rw [prime, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, scale, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hl
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_conj, norm_prime_cpow, norm_prime_cpow]
  have he : (point h x - 1/2).re = h - 1/2 := by norm_num [point]
  have he' : (-point h x - 1/2).re = -h - 1/2 := by norm_num [point]
  rw [he, he', two_mul]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (x.1.χ.norm_le_one _))
    ((mul_le_of_le_one_left (by positivity) (x.1.χ.norm_le_one _)).trans
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)))

lemma prime_test (b : Base L) (hh : 0 < h) (p : Nat.Primes) :
    Test L (prime h p) (2 * scale h p) :=
  ⟨prime_cont h p, fun x => (prime_size hh p x).trans
    (le_mul_of_one_le_right (mul_nonneg zero_le_two (scale_nonneg _ _)) (b.one' x))⟩

def increment (h : ℝ) (L : ℕ) (V : Profile) (p : Nat.Primes) :=
  (pair L V (prime h p)).re

lemma increment_real (b : Base L) (hh : 0 < h) (V : Profile) (p : Nat.Primes) :
    (increment h L V p : ℂ) = pair L V (prime h p) := by
  have ht := prime_test b hh p
  have he := ht.conjugate b ht (prime_flip h p) V
  apply Complex.ext
  · rfl
  have h₀ := congrArg Complex.im he
  rw [conj_im] at h₀
  rw [ofReal_im]
  linarith

lemma inc_bound (b : Base L) (hh : 0 < h) (V : Profile) (p : Nat.Primes) :
    |increment h L V p| ≤ 4 * η L * scale h p := by
  exact (abs_re_le_norm _).trans (((prime_test b hh p).est b V).trans_eq (by ring))

lemma inc_lip (b : Base L) (hh : 0 < h) (V W : Profile) (p : Nat.Primes) :
    |increment h L V p - increment h L W p| ≤
      2 * η L * dist V W * scale h p := by
  rw [increment, increment, ← sub_re]
  exact (abs_re_le_norm _).trans (((prime_test b hh p).lip b V W).trans_eq (by ring))

end TruthMines.Results.TwistDivisors.Boundary
