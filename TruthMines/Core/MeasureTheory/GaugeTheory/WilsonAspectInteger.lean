module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAspect
import Mathlib.Tactic

/-!
# Integer witnesses for varying the aspect of a Wilson test

The denominator g is common to the entire calculation. A pair of witnesses
brackets the two non-integral powers of the small relative mass needed for
a spatial move. The first move uses a purity bound directly.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo.Aspect

open IntegerTest BinaryTransfer

variable {g t m l u x y a b : ℕ} [NeZero t]

omit [NeZero t] in
private theorem pos (g x : ℕ) : 0 ≤ unit g x := by unfold unit; positivity

private theorem roots {s : ℝ} (hs : 0 ≤ s) (l : ℕ) :
    (s ^ scale t l)^t = s^l := by
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  rw [← Real.rpow_mul_natCast hs, scale, div_mul_cancel₀ _ ht.ne', Real.rpow_natCast]

private theorem ratio_eq {s q : ℝ} (hs : 0 ≤ s) :
    rank q (headMass s) = (1+s^q)/(1+s)^q := by
  unfold rank
  have he : 1-headMass s = s/(1+s) := by unfold headMass; field_simp; ring
  rw [he, headMass, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
    Real.div_rpow hs (by positivity), add_div]

omit [NeZero t] in
private theorem clear (hg : 0 < g) (h : a^t * g^l ≤ x^l * g^t) :
    unit g a ^ t ≤ unit g x ^ l := by
  unfold unit
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

omit [NeZero t] in
private theorem plus (hg : 0 < g) (x : ℕ) :
    1 + unit g x = ((g:ℝ)+x)/g := by
  unfold unit
  field_simp

omit [NeZero t] in
private theorem small (hg : 0 < g) (hx : x ≤ g) : unit g x ≤ 1 := by
  rw [unit, div_le_one (by positivity : (0:ℝ) < g)]
  exact_mod_cast hx

/-- A lower witness a for the old power and an upper witness b for the new one. -/
abbrev Link (g t m l x y a b : ℕ) : Prop :=
  a^t * g^l ≤ x^l * g^t ∧ y^m * g^t ≤ b^t * g^m ∧
  (g+b)^t * (g+x)^l * g^m ≤ (g+a)^t * (g+y)^m * g^l

private theorem compare (hg : 0 < g) (h : Link g t m l x y a b) :
    rank (scale t m) (headMass (unit g y)) ≤ (1+unit g a)/(1+unit g x)^scale t l := by
  rw [ratio_eq (pos _ _)]
  have hy : unit g y ^ scale t m ≤ unit g b := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (pos _ _) _) (pos _ _) (NeZero.ne t)).mp
    rw [roots (pos _ _)]
    exact clear hg h.2.1
  have hy₀ := pos g y
  have hb₀ := pos g b
  have ha₀ := pos g a
  have hx₀ := pos g x
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (le_refl 1) hy) (by positivity)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (NeZero.ne t)).mp
  rw [mul_pow, mul_pow, roots (by positivity), roots (by positivity), plus hg, plus hg,
    plus hg, plus hg, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm,
    div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc, ← mul_assoc, mul_right_comm _ ((g:ℝ)^t),
    mul_right_comm (((g:ℝ)+a)^t * (g+y:ℝ)^m) ((g:ℝ)^t)]
  have hc : ((g:ℝ)+b)^t * (g+x:ℝ)^l * g^m ≤ ((g:ℝ)+a)^t * (g+y:ℝ)^m * g^l := by
    exact_mod_cast h.2.2
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem Link.sound (hg : 0 < g) (h : Link g t m l x y a b) :
    rank (scale t m) (headMass (unit g y)) ≤ rank (scale t l) (headMass (unit g x)) := by
  refine (compare hg h).trans ?_
  rw [ratio_eq (pos _ _)]
  have hx₀ := pos g x
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add (le_refl 1)
  apply (pow_le_pow_iff_left₀ (pos _ _) (Real.rpow_nonneg hx₀ _) (NeZero.ne t)).mp
  rw [roots hx₀]
  exact clear hg h.1

theorem first (hg : 0 < g) (h : Link g t m l x y 0 b) :
    rank (scale t m) (headMass (unit g y)) ≤ headMass (unit g x) ^ scale t l := by
  refine (compare hg h).trans ?_
  have hx := pos g x
  rw [headMass, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  simp [unit]

/-- All three lower and upper witnesses, together with the two intermediate costs. -/
structure Cycle where
  p : ℕ
  q : ℕ
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  b₂ : ℕ
  a₃ : ℕ
  b₃ : ℕ

abbrev Sides (g t m l x y : ℕ) (z : Cycle) : Prop :=
  t < m ∧ m < l ∧ x ≤ g ∧ z.p ≤ g ∧ z.q ≤ g ∧ y ≤ g ∧
  Link g t m l x z.p z.a₁ z.b₁ ∧ Link g t m l z.p z.q z.a₂ z.b₂ ∧
  Link g t m l z.q y z.a₃ z.b₃

variable {N k : ℕ} [NeZero k] [NeZero m] [NeZero l] {β : ℝ} {z : Cycle}

private theorem lastTwo (hβ : 0 ≤ β) (hg : 0 < g) (hc : Sides g t m l x y z)
    (h : test N β k t m m m l (unit g z.p)) : test N β k t l l l l (unit g y) := by
  obtain ⟨ht, hl, _, hp, hq, hy, _, h₂, h₃⟩ := hc
  have hh := side hβ ht hl (pos _ _) (small hg hp) (h₂.sound hg) h
  exact renew hβ ht hl (pos _ _) (small hg hy)
    (side hβ ht hl (pos _ _) (small hg hq) (h₃.sound hg) hh)

theorem start (hβ : 0 ≤ β) (hg : 0 < g) (z : Cycle)
    (hc : Sides g t m l x y z ∧ z.a₁ = 0 ∧ l ≤ 2*t)
    (h : ratio N β (t*k) (m*k) (m*k) (m*k) ≤ (1+unit g x)^2) :
    test N β k t l l l l (unit g y) := by
  have h₁ := hc.1.2.2.2.2.2.2.1
  rw [hc.2.1] at h₁
  exact lastTwo hβ hg hc.1 (entry hβ hc.1.2.1 hc.2.2 (pos _ _) (first hg h₁) h)

theorem grow (hβ : 0 ≤ β) (hg : 0 < g) (hc : Sides g t m l x y z)
    (h : test N β k t m m m m (unit g x)) : test N β k t l l l l (unit g y) :=
  lastTwo hβ hg hc (side hβ hc.1 hc.2.1 (pos _ _) (small hg hc.2.2.1)
    (hc.2.2.2.2.2.2.1.sound hg) h)

/-- The input and output sizes of a list need not have the same aspect ratio. -/
inductive Move
  | space (l y : ℕ) (z : Cycle)
  | time (u y : ℕ)

abbrev Time (g t m u x y : ℕ) : Prop :=
  t < u ∧ u < m ∧ x ≤ g ∧ y ≤ g ∧ x^u * g^t ≤ y^t * g^u

def check (g t' m' y' : ℕ) : ℕ → ℕ → ℕ → List Move → Bool
  | t, m, x, [] => decide (t = t' ∧ m = m' ∧ x = y')
  | t, m, x, .space l y z :: r => decide (Sides g t m l x y z) && check g t' m' y' t l y r
  | t, m, x, .time u y :: r => decide (Time g t m u x y) && check g t' m' y' u m y r

theorem apply_moves {t' m' y' : ℕ} [NeZero t'] [NeZero m'] (hβ : 0 ≤ β)
    (hg : 0 < g) (r : List Move) (hc : check g t' m' y' t m x r = true)
    (h : test N β k t m m m m (unit g x)) : test N β k t' m' m' m' m' (unit g y') := by
  induction r generalizing t m x with
  | nil =>
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact h
  | cons a r ih =>
    cases a with
    | space l y z =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have : NeZero l := ⟨(lt_trans (NeZero.pos m) hc.1.2.1).ne'⟩
      exact ih hc.2 (grow hβ hg hc.1 h)
    | time u y =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨htu, hum, hx, hy, hxy⟩, hr⟩ := hc
      have : NeZero u := ⟨(lt_trans (NeZero.pos t) htu).ne'⟩
      exact ih hr (later hβ htu hum (pos _ _) (small hg hx) (pos _ _) (small hg hy)
        (clear hg hxy) h)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo.Aspect

