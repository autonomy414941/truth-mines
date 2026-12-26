module

public import TruthMines.Results.PositiveTwists.Envelope

/-! # Holomorphy, symmetry and summability of the actual nonlinear Euler remainders -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

def piece (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (t : Free b) (i : Idx ℓ)
    (p : Nat.Primes) (a : ℂ × ℂ) (z : ℂ) (n : ℕ) :=
  residual Q S t i p a (n+1) / ((n+1 : ℕ) : ℂ) * inversePower p (1/2+z) ^ (n+1)

def remainder (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (t : Free b) (i : Idx ℓ)
    (p : Nat.Primes) (a : ℂ × ℂ) (z : ℂ) :=
  ∑' n, piece Q S t i p a z n

def major (ℓ : Nat.Primes) (K : ℝ) (p : Nat.Primes) :=
  K * primeMajor ℓ p * ∑' n, powerMajor n

variable {Q : Quadratic ℓ} {S : Cutoff b ℓ R} {K : ℝ} {z : ℂ}

theorem piece_bound {w : ℂ} {n : ℕ} {D : ℝ} (hK : 0 < K) (hD : 0 ≤ D)
    (h : ‖w‖ ≤ K * ((n+1:ℕ):ℝ) * saving ℓ p (n+1) * D)
    (hz : -(3/20 : ℝ) < z.re) :
    ‖w / ((n+1 : ℕ) : ℂ) * inversePower p (1/2+z) ^ (n+1)‖ ≤
      K * primeMajor ℓ p * powerMajor n * D := by
  rw [norm_mul, norm_pow, norm_div, norm_natCast]
  have he : ‖w‖ / ((n+1:ℕ):ℝ) ≤ K * D * saving ℓ p (n+1) :=
    (div_le_iff₀ (by positivity)).mpr (h.trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_assoc (K * D)]
  exact (mul_le_mul_of_nonneg_left (saved_bound ℓ p n (centered hz))
    (by positivity : 0 ≤ K*D)).trans_eq (by ring)

variable (h : Envelope Q S K)
include h

theorem Envelope.piece_size (i : Idx ℓ) (p : Nat.Primes) (hra : bothReal a)
    (ha : ‖a‖ ≤ R) (n : ℕ) (hz : -(3/20 : ℝ) < z.re) :
    ‖piece Q S t i p a z n‖ ≤ K * primeMajor ℓ p * powerMajor n := by
  have he := h.size t i p a (n+1) (by omega) hra ha
  simpa only [mul_one, piece] using piece_bound (D := 1) h.pos zero_le_one
    (he.trans_eq (mul_one _).symm) hz

theorem Envelope.piece_sum (i : Idx ℓ) (p : Nat.Primes) (hra : bothReal a)
    (ha : ‖a‖ ≤ R) (hz : -(3/20 : ℝ) < z.re) :
    Summable (piece Q S t i p a z) :=
  .of_norm_bounded (power_sum_major.mul_left (K * primeMajor ℓ p))
    (fun n => h.piece_size i p hra ha n hz)

theorem Envelope.errors (E : Signs ℓ) :
    E.rows.Errors R (major ℓ K) (remainder Q S) := by
  refine ⟨?_, ((prime_sum ℓ).mul_left K).mul_right _, ?_, ?_, ?_, ?_⟩
  · intro p
    exact mul_nonneg (mul_pos h.pos (prime_pos _ _)).le (tsum_nonneg fun n => (power_pos n).le)
  · intro t i p x hr hx z hz
    apply series_diff (w := fun n z => piece Q S t i p x z n)
      (power_sum_major.mul_left (K*primeMajor ℓ p)) _
      (fun n _ hy => h.piece_size _ _ hr hx n hy) hz
    intro n y _
    unfold piece inversePower
    fun_prop
  · intro t i p x hr _ z _
    rw [remainder, remainder, Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    change piece Q S t (turn i) p x (conj z) n = _
    rw [piece, piece, residual_symm Q S _ hr, map_mul, map_div₀, map_natCast,
      map_pow, ← inversePower_conj, map_add, map_div₀, map_one, map_ofNat]
  · intro t i p x hr hx z hz
    rw [major, ← tsum_mul_left]
    exact bound_series (power_sum_major.mul_left _)
      (fun n => h.piece_size i p hr hx n hz)
  intro t u i p x y hr hx hr' hy z hz
  rw [remainder, remainder, ← (h.piece_sum i p hr hx hz).tsum_sub (h.piece_sum i p hr' hy hz),
    major, ← tsum_mul_left, ← tsum_mul_right]
  apply bound_series ((power_sum_major.mul_left _).mul_right _)
  intro n
  rw [piece, piece, ← sub_mul, ← sub_div]
  exact piece_bound h.pos (by positivity) (h.lip t u i p x y (n+1) (by omega) hr hx hr' hy) hz

end Local

end TruthMines.Results.PositiveTwists
