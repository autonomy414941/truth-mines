module

public import TruthMines.Results.Autoconvolution.Statement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

/-- The function vanishes outside the closed interval of radius R. -/
def Within (f : ℝ → ℝ) (R : ℝ) : Prop := ∀ x, R < |x| → f x = 0

/-- Bounded measurable test functions with bounded support. No common bound
or regularity is imposed on competitors in the final statement. -/
structure Good (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |f x| ≤ K
  rad : ∃ R : ℝ, Within f R

structure Prob (f : ℝ → ℝ) (R : ℝ) : Prop extends Good f where
  nn : ∀ x, 0 ≤ f x
  supp : Within f R
  mass : (∫ x, f x) = 1

lemma Good.int (hf : Good f) : Integrable f := by
  obtain ⟨K, _, hk⟩ := hf.bd
  obtain ⟨r, hr⟩ := hf.rad
  have hi : Integrable ((Icc (-r) r).indicator (fun _ => K)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  apply hi.mono' hf.meas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc (-r) r
  · rw [indicator_of_mem hx]
    exact hk x
  rw [indicator_of_notMem hx, hr x (lt_of_not_ge (mt abs_le.mp hx)), abs_zero]

lemma Good.add (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨a, ha, fa⟩ := hf.bd
  obtain ⟨b, hb, gb⟩ := hg.bd
  obtain ⟨r, hr⟩ := hf.rad
  obtain ⟨s, hs⟩ := hg.rad
  refine ⟨hf.meas.add hg.meas, ⟨a+b, by positivity, fun x =>
    (abs_add_le ..).trans (add_le_add (fa x) (gb x))⟩, max r s, ?_⟩
  intro x hx
  simp [hr x (max_lt_iff.mp hx).1, hs x (max_lt_iff.mp hx).2]

lemma Good.scale (hf : Good f) (a : ℝ) : Good (fun x => a * f x) := by
  obtain ⟨k, hk, fk⟩ := hf.bd
  obtain ⟨r, hr⟩ := hf.rad
  refine ⟨measurable_const.mul hf.meas, ⟨|a| * k, by positivity, fun x => ?_⟩, r, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (fk x) (abs_nonneg _)
  · intro x hx
    simp [hr x hx]

lemma Good.sub (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Good.mul (hf : Good f) (hg : Good g) : Good (fun x => f x * g x) := by
  obtain ⟨a, ha, fa⟩ := hf.bd
  obtain ⟨b, hb, gb⟩ := hg.bd
  obtain ⟨r, hr⟩ := hf.rad
  refine ⟨hf.meas.mul hg.meas, ⟨a*b, by positivity, fun x => ?_⟩, r, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (fa x) (gb x) (abs_nonneg _) ha
  · intro x hx
    simp [hr x hx]

lemma Good.sq (hf : Good f) : Good (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

lemma Good.abs (hf : Good f) : Good (fun x => |f x|) := by
  obtain ⟨r, hr⟩ := hf.rad
  refine ⟨continuous_abs.measurable.comp hf.meas, by simpa only [abs_abs] using hf.bd, r, ?_⟩
  intro x hx
  simp [hr x hx]

lemma Good.rp (hf : Good f) (hn : ∀ x, 0 ≤ f x) (hp : 0 < p) :
    Good (fun x => f x ^ p) := by
  obtain ⟨k, hk, fk⟩ := hf.bd
  obtain ⟨r, hr⟩ := hf.rad
  refine ⟨hf.meas.pow measurable_const, ⟨k ^ p, by positivity, fun x => ?_⟩, r, ?_⟩
  · rw [abs_of_nonneg (Real.rpow_nonneg (hn _) _)]
    exact Real.rpow_le_rpow (hn x) ((le_abs_self _).trans (fk x)) hp.le
  · intro x hx
    simp only [hr x hx, Real.zero_rpow hp.ne']

lemma Good.ind (hf : Good f) {s : Set ℝ} (hs : MeasurableSet s) :
    Good (s.indicator f) := by
  obtain ⟨k, hk, fk⟩ := hf.bd
  obtain ⟨r, hr⟩ := hf.rad
  refine ⟨hf.meas.indicator hs, ⟨k, hk, fun x => ?_⟩, r, ?_⟩
  · by_cases h : x ∈ s <;> simp [h, hk, fk]
  · intro x hx
    simp [indicator, hr x hx]

lemma Prob.density (hf : Prob f 1) : Density f :=
  ⟨hf.int, hf.nn, hf.supp, hf.mass⟩

end TruthMines.Results.Autoconvolution
