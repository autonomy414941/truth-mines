import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Periodic heat and a rectangular test

For the short clock in the accompanying paper this verifies the
three-step induction with the actual fourth-power comparisons. The
hypotheses about traces come from permutation symmetry and the power
norm inequality along each positive transfer direction. The stability
bound for all iterates needs these hypotheses at every enlarged box.
-/

set_option autoImplicit false
noncomputable section
namespace WindowTest

/-- Monotonicity of the partition function per unit length in logarithms,
and the exchanged rectangle at time s, give the upper defect bound.
Variables w and v are the old and new log Perron eigenvalues. -/
theorem exchange {t s y w v x z c : ℝ}
    (ht : 0 ≤ t) (hs : 0 < s)
    (hu : t*v+z ≤ y*(t*w+x))
    (hl : (y*s)*w ≤ s*v+c) :
    z - (t/s)*c ≤ y*x := by
  have hh := mul_le_mul_of_nonneg_left hl ht
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sub, ← mul_assoc s (_ / _) _, mul_div_cancel₀ _ hs.ne']
  linear_combination hh + s*hu

/-- One fourth-power comparison. The two constraints on v are
the second moment estimates at normalized time t. -/
def Step (a x : ℝ) : Prop :=
  0 ≤ x ∧ ∃ v : ℝ, 0 ≤ v ∧ v ≤ x ∧ v ≤ x^2 ∧
      (1+x)^2 ≤ (1+a)^4*(1+v)

/-- The two times have weights A and B after spatial doubling.
Here w is the old top heat weight and z the new one. -/
theorem partition_step {a x v w z A B : ℝ}
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hvx : v ≤ x) (hv2 : v ≤ x^2)
    (hw : 0 < w) (hA : 0 ≤ A) (h1 : A = z*(1+x))
    (h2 : B = z^2*(1+v)) (hu : A ≤ (w*(1+a))^2) (hl : w^4 ≤ B) :
    Step a x := by
  refine ⟨hx, v, hv, hvx, hv2, ?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hw 4)
  calc
    _ ≤ B*(1+x)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = A^2*(1+v) := by rw [h1, h2]; ring
    _ ≤ ((w*(1+a))^2)^2*(1+v) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hu _) (by linarith)
    _ = _ := by ring

/-- Invert a binary comparison. The first moment condition excludes
the wrong branch even if x was initially not known to be small. -/
theorem invert {a x M : ℝ} (hs : Step a x)
    (hm : 0 ≤ M) (hM : M < 1)
    (hc : (1+a)^4 * (1+M^2) ≤ (1+M)^2) : x ≤ M := by
  obtain ⟨hx, v, _, h1, h2, hp⟩ := hs
  have ha : 0 ≤ (1+a)^4 := by positivity
  have hsmall : (1+a)^4 < 2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1+M^2)
    apply lt_of_le_of_lt hc
    nlinarith [sq_pos_of_ne_zero (by linarith : 1-M ≠ 0)]
  have hxl : x < 1 := by
    have h := hp.trans (mul_le_mul_of_nonneg_left (add_le_add_right h1 1) ha)
    nlinarith [mul_lt_mul_of_pos_right hsmall (by linarith : 0 < 1+x)]
  have h := hp.trans (mul_le_mul_of_nonneg_left (add_le_add_right h2 1) ha)
  have hratio : (1+x)^2*(1+M^2) ≤ (1+M)^2*(1+x^2) := by
    calc
      _ ≤ (1+a)^4*(1+x^2)*(1+M^2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (1+a)^4*(1+M^2)*(1+x^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  by_contra! bad
  have hprod : 0 < 1-x*M := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr bad) hprod]

theorem fourth {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/20) :
    (1+r)^4 ≤ 1 + 4*r + 7*r^2 := by
  have h : 0 ≤ 1-4*r-r^2 := by nlinarith
  nlinarith [mul_nonneg h (sq_nonneg r)]

/-- Sufficient scalar conditions for the three steps. -/
theorem next_side {a x t b c : ℝ} (hs : Step a x)
    (ht : 0 ≤ t) (ht' : t ≤ 1/100) (ha : 0 ≤ a) (hu : a ≤ b*t)
    (hb : 0 ≤ b) (hb' : b ≤ 5) (hc : 0 ≤ c) (hc' : c ≤ 10)
    (hnum : (4*b + 7*b^2/100)*(1+(c/100)^2) ≤ 2*c) :
    x ≤ c*t := by
  have h1 : b*t ≤ 1/20 := by nlinarith
  have h2 : c*t ≤ c/100 := by nlinarith
  refine invert hs (by positivity) (by linarith) ?_
  have ha' : (1+a)^4 ≤ 1+(4*b+7*b^2/100)*t := by
    calc
      _ ≤ (1+b*t)^4 := by gcongr
      _ ≤ _ := (fourth (by positivity) h1).trans (by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) ht) (sub_nonneg.mpr ht')])
  have h3 : (1+a)^4*(1+(c*t)^2) ≤ (1+(4*b+7*b^2/100)*t)*(1+(c*t)^2) :=
    mul_le_mul_of_nonneg_right ha' (by positivity)
  have h4 : (4*b+7*b^2/100)*(1+(c*t)^2) ≤ 2*c := by
    refine le_trans ?_ hnum
    gcongr
  nlinarith [mul_le_mul_of_nonneg_right h4 ht]

theorem triple {a x₀ x₁ x₂ x₃ : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/10) (h₀ : 0 ≤ x₀) (hp : x₀ ≤ a^2)
    (s₁ : Step x₀ x₁) (s₂ : Step x₁ x₂) (s₃ : Step x₂ x₃) :
    x₃ ≤ (49/5)*a^2 := by
  have ht : a^2 ≤ 1/100 := by nlinarith
  have h₁ := next_side (b := 1) (c := 21/10) s₁ (sq_nonneg a)
    ht h₀ (by simpa using hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := next_side (c := 22/5) s₂ (sq_nonneg a)
    ht s₁.1 h₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact next_side s₃ (sq_nonneg a) ht s₂.1 h₂
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem iterate {x : ℕ → ℝ} (h : ∀ n, 0 ≤ x n) (h0 : x 0 ≤ 1/10)
    (hs : ∀ n, x n ≤ 1/10 → x (n+1) ≤ (49/5)*(x n)^2)
    (n : ℕ) : x n ≤ 1/10 ∧ (49/5)*x n ≤ ((49/5)*x 0)^(2^n) := by
  induction n with
  | zero => exact ⟨h0, by simp⟩
  | succ n ih =>
    constructor
    · refine (hs n ih.1).trans ?_
      nlinarith [h n, ih.1]
    · calc
        _ ≤ (49/5)*((49/5)*(x n)^2) :=
            mul_le_mul_of_nonneg_left (hs n ih.1) (by norm_num)
        _ = ((49/5)*x n)^2 := by ring
        _ ≤ (((49/5)*x 0)^(2^n))^2 := pow_le_pow_left₀ (by have := h n; positivity) ih.2 _
        _ = _ := by rw [← pow_mul, pow_succ]

end WindowTest
