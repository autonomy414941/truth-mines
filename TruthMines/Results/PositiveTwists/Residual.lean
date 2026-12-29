module

public import TruthMines.Results.PositiveTwists.Numerators

/-! # Exact cancellation of the linear part, including the omitted primes -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

variable (Q : Quadratic ℓ) (S : Cutoff b ℓ R)

def residual (t : Free b) (i : Idx ℓ) (p : Nat.Primes) (a : ℂ × ℂ) (k : ℕ) :=
  feed Q S.large (S.knobs p t a) i p k - reference Q i p k -
    if k = 1 then pairing (Blocks.row Q S.primes i p) a * stepSize p else 0

theorem raw (i : Idx ℓ) (h : k ≠ 1 ∨ p = ℓ) :
    residual Q S t i p a k = feed Q S.large (S.knobs p t a) i p k - reference Q i p k := by
  rcases h with hk|rfl
  · simp [residual, hk]
  simp [residual, Blocks.row, S.special, pairing]

theorem linear_symm (i : Idx ℓ) (p : Nat.Primes) (ha : bothReal a) :
    pairing (Blocks.row Q S.primes (turn i) p) a =
      conj (pairing (Blocks.row Q S.primes i p) a) := by
  rcases i with ⟨v,w⟩
  cases v <;> by_cases hp : p ∈ S.primes <;>
    simp only [Blocks.row, turn, Twist.dual, hp, pairing, ↓reduceIte, Prod.fst_zero, Prod.snd_zero,
      map_mul, map_add, map_zero, map_neg, map_div₀, map_ofNat, Q.real, ← inverse_value,
      ha.1, ha.2] <;> rfl

theorem residual_symm (i : Idx ℓ) (ha : bothReal a) :
    residual Q S t (turn i) p a k = conj (residual Q S t i p a k) := by
  simp only [residual, feed_symm, reference_symm, map_sub,
    apply_ite (⇑(conj : ℂ →+* ℂ)), map_zero, map_mul, conj_ofReal, linear_symm Q S i p ha]

theorem first_residual (i : Idx ℓ) (hp : p ≠ ℓ) (hra : bothReal a) (ha : ‖a‖ ≤ R) :
    residual Q S t i p a 1 =
      if i.1 = .sym then i.2.η p.val * (S.scale p * a.1)^2 else 0 := by
  rcases i with ⟨v,w⟩
  cases v <;> by_cases he : p ∈ S.primes <;>
    simp only [residual, feed_eq, phase, Q.at_good hp, reference, joint_value, pow_one,
      Test.trace, Nat.mul_one, trace_one, trace_two, S.first p t ha, S.second p t ha, ofReal_mul,
      conj_eq_iff_re.mp hra.1, conj_eq_iff_re.mp hra.2, pairing, Blocks.row, Cutoff.scale, he,
      reduceCtorEq, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, ofReal_zero] <;> ring

theorem agree_second (i : Idx ℓ) (p : Nat.Primes) (ha : ‖a‖ ≤ R) (t u : Free b) :
    feed Q S.large (S.knobs p t a) i p 2 = feed Q S.large (S.knobs p u a) i p 2 := by
  have h := moments_agree S.large ((S.first p t ha).trans (S.first p u ha).symm)
    ((S.second p t ha).trans (S.second p u ha).symm)
  rw [feed_eq, feed_eq]
  cases i.1 <;> simp only [Test.trace, h 2 (by decide) (by decide),
    h (2*2) (by decide) (by decide)]

theorem second_origin (i : Idx ℓ) (hp : p ≠ ℓ) :
    residual Q S t i p 0 2 = 0 := by
  have ha : ‖(0 : ℂ × ℂ)‖ ≤ R := by rw [norm_zero]; exact zero_le_one.trans S.pos
  have h := at_zero S.large (c := S.knobs p t 0) (by rw [S.first p t ha]; simp)
    (by rw [S.second p t ha]; simp)
  rw [raw Q S _ (.inl (by decide)), feed_eq]
  rcases i with ⟨v,w⟩
  cases v <;> simp only [phase, Q.at_good hp, reference, joint_value, Test.trace,
    h 2 (by decide) (by decide), h (2*2) (by decide) (by decide), reduceCtorEq, ↓reduceIte] <;> ring

end Local

end TruthMines.Results.PositiveTwists
