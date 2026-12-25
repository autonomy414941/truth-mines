module

public import TruthMines.Results.TotallyRealFiniteFold.Chord

/-!
# Primitive coordinates for the central point

An explicit Bézout identity removes the finite ideal factor in the upper
height estimate. Bounding both coefficients keeps the fibers finite.
Rational points have such certificates with equal sizes at every place.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open TruthMines.Core.NumberTheory.SingleFold
open NumberField Height Ideal Real
open WeierstrassCurve.Affine.Point hiding map_zero

private lemma small_bezout (r : ℚ) :
    ∃ U V : ℤ, r.num * U + (r.den : ℤ) * V = 1 ∧
      (U : ℝ) ^ 2 + V ^ 2 ≤ 4 * ((r.num : ℝ) ^ 2 + (r.den : ℝ) ^ 2) := by
  obtain ⟨t, s, q, ht, he⟩ := RationalCode.inverse_exists r.den_pos r.reduced
  have ht' : t ≤ r.den := by omega
  have hq : q ≤ r.num.natAbs + 1 := Nat.le_of_mul_le_mul_right (by
    rw [add_mul, one_mul]
    have := Nat.mul_le_mul_left r.num.natAbs ht'
    omega) r.den_pos
  refine ⟨r.num.sign * t, 1 - q, ?_, ?_⟩
  · have he' : (r.num.natAbs : ℤ) * t + r.den = 1 + (q : ℤ) * r.den := by exact_mod_cast he
    rw [← mul_assoc, mul_comm r.num, Int.sign_mul_self]
    linarith
  have hu : |(r.num.sign * t : ℤ)| ≤ (r.den : ℤ) := by
    rcases Int.sign_trichotomy r.num with h | h | h <;> rw [h] <;> simp <;> omega
  have hv : |(1 - q : ℤ)| ≤ |r.num| + 1 := by
    rw [abs_le, ← Int.natCast_natAbs]
    omega
  have hu' : |((r.num.sign * t : ℤ) : ℝ)| ≤ (r.den : ℝ) := by exact_mod_cast hu
  have hv' : |((1 - q : ℤ) : ℝ)| ≤ |(r.num : ℝ)| + 1 := by exact_mod_cast hv
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hu' 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hv' 2
  rw [sq_abs] at h1 h2
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have h3 := sq_nonneg (|(r.num : ℝ)| - 1)
  have h4 := sq_abs (r.num : ℝ)
  nlinarith [sq_nonneg (r.num : ℝ)]

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Primitive pair with bounded witnesses, normalized at infinity. -/
def Primitive (a b u w : 𝓞 K) : Prop :=
  a * u + b * w = 1 ∧ ∀ v, 1 ≤ sqSize a b v ∧ sqSize u w v ≤ 4 * sqSize a b v

variable {a b u w : 𝓞 K}

omit [NumberField K] in
lemma Primitive.ne (h : Primitive a b u w) : pair a b ≠ 0 := by
  apply pair_ne
  by_contra! hz
  have := h.1
  simp [hz.1, hz.2] at this

lemma Primitive.volume_le (h : Primitive a b u w) :
    volume a b ≤ 2 ^ places K * exp (2 * logHeight (pair a b)) := by
  have ha : a ∈ span ({a,b} : Set (𝓞 K)) := subset_span (by simp)
  have hb : b ∈ span ({a,b} : Set (𝓞 K)) := subset_span (by simp)
  have hi : span ({a,b} : Set (𝓞 K)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    rw [← h.1]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  simpa only [hi, absNorm_top, Nat.cast_one, one_pow, mul_one] using (volume_bounds h.ne).2

lemma Primitive.size_le (h : Primitive a b u w) (v : InfinitePlace K) :
    sqSize a b v ≤ 2 ^ places K * exp (2 * logHeight (pair a b)) :=
  (le_volume (fun i => (h.2 i).1) v).trans h.volume_le

private lemma rational_coordinates (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (x : Fin 2 → K) (hr : ∃ R : EC ℚ, ∀ i, x i = algebraMap ℚ K (R.xRep i)) :
    ∃ a b u w : 𝓞 K, Fits a b x ∧ Primitive a b u w ∧
      ∀ v z, sqSize a b v = sqSize a b z := by
  obtain ⟨R, hx⟩ := hr
  cases R with
  | zero =>
    refine ⟨1,0,1,0, ⟨1, one_ne_zero, ?_⟩, ⟨by simp, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [hx, xRep]
    · intro v
      norm_num [sqSize]
    · simp [sqSize]
  | some r y hr =>
    obtain ⟨U, V, he, hb⟩ := small_bezout r
    have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hd' : (r.den : K) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    refine ⟨r.num, r.den, U, V, ⟨r.den, hd', ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · have hq : (r.num : ℚ) = r.den * r := by
        rw [mul_comm]
        exact (div_eq_iff (by exact_mod_cast r.den_pos.ne')).mp r.num_div_den
      have hh := congrArg (algebraMap ℚ K) hq
      simp only [map_intCast, map_mul, map_natCast] at hh
      ext i
      fin_cases i <;> simp [hx, xRep, hh]
    · exact_mod_cast he
    · intro v
      simp only [sqSize_eq, map_intCast, map_natCast]
      exact ⟨by nlinarith [sq_nonneg (r.num : ℝ)], hb⟩
    · simp [sqSize]

theorem rational_center (P : EC K) (hr : ∃ R : EC ℚ, ∀ i, P.xRep i = algebraMap ℚ K (R.xRep i)) :
    ∃ a b u w t : 𝓞 K, Primitive a b u w ∧ Cubic a b t ∧ Tracks a b t P ∧
      ∀ v, exp (2 * P.naiveHeight) ≤ sqSize a b v ^ places K := by
  obtain ⟨a, b, u, w, hf, hp, he⟩ := rational_coordinates K _ hr
  obtain ⟨t, ht, h⟩ := lift_pair hf
  refine ⟨a, b, u, w, t, hp, ht, h, fun v => ?_⟩
  rw [← volume_constant (fun i => he i v), naiveHeight_eq_logHeight, ← hf.height]
  exact (volume_bounds hp.ne).1

end TruthMines.Results.TotallyRealFiniteFold
