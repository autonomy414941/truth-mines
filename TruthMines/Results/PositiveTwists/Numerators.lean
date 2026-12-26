module

public import TruthMines.Results.PositiveTwists.SquareBounds
public import TruthMines.Results.PositiveTwists.Avoid
public import TruthMines.Results.PositiveTwists.BlockKernel

/-! # Local logarithmic numerators and the three reference products -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

def reference (Q : Quadratic ℓ) (i : Idx ℓ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  match i.1 with
  | .std => joint Q.χ i.2.η p.val ^ k
  | .sym => i.2.η p.val ^ k
  | .alt => 0

def feed (Q : Quadratic ℓ) (hb : 7 ≤ b) (c : Box b) (i : Idx ℓ)
    (p : Nat.Primes) (k : ℕ) : ℂ :=
  i.2.η p.val ^ k * i.1.trace (scaled (Q.sign p) (spectrum hb c)) k

def phase (Q : Quadratic ℓ) (i : Idx ℓ) (p : Nat.Primes) (k : ℕ) :=
  i.2.η p.val ^ k * (if i.1 = .std then Q.sign p ^ k else 1)

variable (Q : Quadratic ℓ) (hb : 7 ≤ b) (c : Box b) (i : Idx ℓ) (p : Nat.Primes) (k : ℕ)

theorem reference_size : ‖reference Q i p k‖ ≤ 1 := by
  unfold reference
  cases i.1
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((joint Q.χ i.2.η).norm_le_one _)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (i.2.η.norm_le_one _)
  · simp

theorem reference_symm : reference Q (turn i) p k = conj (reference Q i p k) := by
  rcases i with ⟨t,w⟩
  cases t
  · change joint Q.χ w.η⁻¹ p.val ^ k = conj (joint Q.χ w.η p.val ^ k)
    rw [joint_value, joint_value, map_pow, map_mul, inverse_value, Q.real]
  · exact congrArg (fun z => z^k) (inverse_value _ _) |>.trans (map_pow _ _ _).symm
  · exact (map_zero _).symm

theorem feed_eq : feed Q hb c i p k = phase Q i p k * i.1.trace (spectrum hb c) k := by
  rw [feed, trace_scaled _ _ (Q.sign_square p), phase, mul_assoc]

theorem phase_le : ‖phase Q i p k‖ ≤ 1 := by
  rw [phase, norm_mul, norm_pow]
  split <;> simp only [norm_pow, Q.sign_unit, one_pow, norm_one, mul_one] <;>
    exact pow_le_one₀ (norm_nonneg _) (i.2.η.norm_le_one _)

theorem feed_size : ‖feed Q hb c i p k‖ ≤ (2*(b:ℝ))^2 + 2*b := by
  rw [feed_eq, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phase_le _ _ _ _)).trans (trace_size _ _ _ _)

theorem feed_symm : feed Q hb c (turn i) p k = conj (feed Q hb c i p k) := by
  have hv := scaled_conj hb c (Q.sign_real p)
  rcases i with ⟨t,w⟩
  cases t <;> simp only [feed, turn, Twist.dual, ← inverse_value, Test.trace, map_pow,
    map_mul, map_div₀, map_add, map_sub, map_ofNat, power_real _ hv] <;> rfl

theorem feed_lip (hb : 7 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c d : Box b) (i : Idx ℓ) (p : Nat.Primes) (k : ℕ),
      ‖feed Q hb c i p k - feed Q hb d i p k‖ ≤ K * k * dist c d := by
  obtain ⟨K,hK,h⟩ := trace_lip hb
  refine ⟨K,hK,?_⟩
  intro c d i p k
  rw [feed_eq, feed_eq, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phase_le _ _ _ _)).trans (h _ _ _ _)

end Local

end TruthMines.Results.PositiveTwists
