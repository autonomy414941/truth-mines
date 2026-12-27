module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MidbandAffinity
public import Mathlib.Tactic.FieldSimp

/-!
# Predicting a sequence of cells with loss evaluated in the true law

Harmonic overlap telescopes with a one-sided bound on the loss at each
new cell. No conditional likelihood ratio or support comparison is
required. The history and the new cell may both have continuous laws.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ConditionalPrediction

open _root_.MeasureTheory
open MidbandAffinity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p q : X → ℝ} {a b f g : ℝ}

/-- The value at two zero arguments is zero. -/
def harmonic (a b : ℝ) : ℝ := 2 * a * b / (a + b)

theorem harmonic_bounds (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ harmonic a b ∧ harmonic a b ≤ Real.sqrt (a * b) := by
  unfold harmonic
  refine ⟨by positivity, ?_⟩
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · rw [← h, div_zero]
    exact Real.sqrt_nonneg _
  apply (div_le_iff₀ h).mpr
  have h₁ : Real.sqrt (a * b) ≤ (a + b) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (a-b)]⟩
  nlinarith [Real.sq_sqrt (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (a*b))]

private theorem tangent (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    harmonic a b * (2 * Real.sqrt (f*g) - (a*f + b*g)/(a+b)) ≤
      harmonic (a*f) (b*g) := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h, harmonic]
  rcases hb.eq_or_lt with h | hb
  · simp [← h, harmonic]
  have hp : 0 < a+b := by positivity
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha.le hf) (mul_nonneg hb.le hg))
    with h | h
  · have hf0 : f = 0 := (mul_eq_zero.mp (show a*f=0 by
      nlinarith [mul_nonneg hb.le hg])).resolve_left ha.ne'
    have hg0 : g = 0 := (mul_eq_zero.mp (show b*g=0 by
      nlinarith [mul_nonneg ha.le hf])).resolve_left hb.ne'
    simp [hf0, hg0, harmonic]
  let d := (a*f + b*g)/(a+b)
  have hd : 0 < d := div_pos h hp
  have hz : 2 * Real.sqrt (f*g) - d ≤ f*g/d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (Real.sqrt (f*g)-d), Real.sq_sqrt (mul_nonneg hf hg)]
  apply (mul_le_mul_of_nonneg_left hz (harmonic_bounds ha.le hb.le).1).trans
  apply le_of_eq
  dsimp [d, harmonic]
  field_simp

/-- Integrability of the pointwise geometric mean of two densities. -/
theorem root_int (hp : Law μ p) (hq : Law μ q) :
    Integrable (fun x => Real.sqrt (p x * q x)) μ := by
  refine ((hp.int.add hq.int).div_const 2).mono' ?_ ?_
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (hp.int.aestronglyMeasurable.mul hq.int.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg (add_nonneg (hp.pos x) (hq.pos x)) (by norm_num),
    by change _ ≤ ((p x + q x) / 2)^2; nlinarith [sq_nonneg (p x-q x)]⟩

private theorem harmonic_int (hp : Law μ p) (hq : Law μ q) :
    Integrable (fun x => harmonic (p x) (q x)) μ := by
  refine (root_int hp hq).mono' ?_ ?_
  · have hp' := hp.int.aestronglyMeasurable
    have hq' := hq.int.aestronglyMeasurable
    exact ((((aestronglyMeasurable_const (b := (2 : ℝ))).mul hp').mul hq').aemeasurable.div
      (hp'.add hq').aemeasurable).aestronglyMeasurable
  filter_upwards with x
  obtain ⟨hn, hl⟩ := harmonic_bounds (hp.pos x) (hq.pos x)
  rwa [Real.norm_eq_abs, abs_of_nonneg hn]

/-- The cost of one update is paid only under the old true mass a. -/
theorem cell (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : Law μ p) (hq : Law μ q) :
    harmonic a b - (∫ x, harmonic (a * p x) (b * q x) ∂μ) ≤
      4 * a * (1 - affinity μ p q) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have e : a = 0 := by linarith
    simp [e, harmonic]
  have h₁ := hp.int.const_mul a
  have h₂ := hq.int.const_mul b
  have hj : Integrable (fun x => (a*p x + b*q x)/(a+b)) μ := (h₁.add h₂).div_const (a+b)
  have hi := ((root_int hp hq).const_mul 2).sub hj
  have hr : Integrable (fun x => harmonic (a*p x) (b*q x)) μ := by
    refine (h₁.add h₂).mono' ?_ ?_
    · have u := h₁.aestronglyMeasurable
      have v := h₂.aestronglyMeasurable
      exact ((((aestronglyMeasurable_const (b := (2 : ℝ))).mul u).mul v).aemeasurable.div
        (u.add v).aemeasurable).aestronglyMeasurable
    filter_upwards with x
    obtain ⟨hn, hl⟩ := harmonic_bounds (mul_nonneg ha (hp.pos x)) (mul_nonneg hb (hq.pos x))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    apply hl.trans
    change _ ≤ a*p x + b*q x
    apply Real.sqrt_le_iff.mpr
    have h₃ := mul_nonneg ha (hp.pos x)
    have h₄ := mul_nonneg hb (hq.pos x)
    exact ⟨add_nonneg h₃ h₄, by nlinarith [mul_nonneg h₃ h₄]⟩
  have ht := integral_mono (hi.const_mul (harmonic a b)) hr
    (fun x => tangent ha hb (hp.pos x) (hq.pos x))
  rw [integral_const_mul] at ht
  change harmonic a b *
    (∫ x, 2 * Real.sqrt (p x * q x) - (a * p x + b * q x) / (a+b) ∂μ) ≤ _ at ht
  rw [integral_sub ((root_int hp hq).const_mul 2) hj, integral_const_mul,
    integral_div, integral_add h₁ h₂, integral_const_mul, integral_const_mul, hp.mass, hq.mass,
    mul_one, mul_one, div_self h.ne'] at ht
  have hc : harmonic a b ≤ 2 * a := by
    apply (div_le_iff₀ h).mpr
    nlinarith
  have hcost := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (affinity_bounds hp hq).2)
  unfold affinity at *
  linarith

def overlap (μ : Measure X) (p q : X → ℝ) : ℝ := ∫ x, harmonic (p x) (q x) ∂μ

theorem overlap_le (hp : Law μ p) (hq : Law μ q) :
    overlap μ p q ≤ affinity μ p q :=
  integral_mono (harmonic_int hp hq) (root_int hp hq)
    (fun x => (harmonic_bounds (hp.pos x) (hq.pos x)).2)

def extend (p : X → ℝ) (f : X → Y → ℝ) (x : X × Y) := p x.1 * f x.1 x.2

/-- The history is integrated in the true law. The prediction kernel g
may choose arbitrary normalized continuations at null histories. -/
theorem step [SFinite μ] [SFinite ν] {f g : X → Y → ℝ}
    (hp : Law μ p) (hq : Law μ q) (hf : ∀ x, Law ν (f x)) (hg : ∀ x, Law ν (g x))
    (hP : Law (μ.prod ν) (extend p f)) (hQ : Law (μ.prod ν) (extend q g))
    (hL : Integrable (fun x => p x * (1 - affinity ν (f x) (g x))) μ) :
    overlap μ p q - overlap (μ.prod ν) (extend p f) (extend q g) ≤
      4 * ∫ x, p x * (1 - affinity ν (f x) (g x)) ∂μ := by
  have hi := harmonic_int hP hQ
  unfold overlap
  rw [integral_prod _ hi, ← integral_sub (harmonic_int hp hq) hi.integral_prod_left,
    ← integral_const_mul]
  refine integral_mono ((harmonic_int hp hq).sub hi.integral_prod_left) (hL.const_mul 4) ?_
  intro x
  dsimp only
  rw [← mul_assoc]
  exact cell (hp.pos x) (hq.pos x) (hf x) (hg x)

/-- Telescoping for an arbitrary finite list of updates, where H records
the harmonic overlaps on the changing history spaces. -/
theorem chain (hp : Law μ p) (hq : Law μ q) (n : ℕ) (H cost : ℕ → ℝ)
    (start : H 0 = 1) (stop : H n = overlap μ p q)
    (hs : ∀ i < n, H i - H (i+1) ≤ 4 * cost i) :
    1 - affinity μ p q ≤ 4 * ∑ i ∈ Finset.range n, cost i := by
  have ht : ∀ k ≤ n, H 0 - H k ≤ 4 * ∑ i ∈ Finset.range k, cost i := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), hs k hk]
  have h := ht n le_rfl
  rw [start, stop] at h
  linarith [overlap_le hp hq]

end TruthMines.Core.MeasureTheory.GaugeTheory.ConditionalPrediction
