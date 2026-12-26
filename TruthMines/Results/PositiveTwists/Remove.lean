module

public import TruthMines.Results.PositiveTwists.Reflection
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removing two simple zeros without introducing any new ones -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

/-- Open middle strip of the reflection. -/
def middle := {z : ℂ | |z.re| < 1/8}

theorem open_middle : IsOpen middle :=
  isOpen_lt Complex.continuous_re.abs continuous_const

theorem neg_middle {z : ℂ} (h : z ∈ middle) : -z ∈ middle := by
  simpa only [middle, mem_ofPred, Complex.neg_re, abs_neg] using h

/-- A pointwise version convenient for multiplying the factors in the strip. -/
structure Clean (f : ℂ → ℂ) (z : ℂ) : Prop where
  diff : DifferentiableAt ℂ f z
  simple : f z = 0 → deriv f z ≠ 0

variable {f g : ℂ → ℂ} {z : ℂ}

theorem Clean.mul (hf : Clean f z) (hg : Clean g z) (hd : f z ≠ 0 ∨ g z ≠ 0) :
    Clean (f * g) z := by
  refine ⟨hf.diff.mul hg.diff, ?_⟩
  rw [Pi.mul_apply, mul_eq_zero, deriv_mul hf.diff hg.diff]
  rintro (hz|hz)
  · rw [hz, zero_mul, add_zero]
    exact mul_ne_zero (hf.simple hz) (hd.resolve_left (not_not.mpr hz))
  · rw [hz, mul_zero, zero_add]
    exact mul_ne_zero (hd.resolve_right (not_not.mpr hz)) (hg.simple hz)

theorem Clean.of_left (h : Clean (f * g) z) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) : Clean g z ∧ (f z = 0 → g z ≠ 0) := by
  have hd (he : g z = 0) : f z ≠ 0 ∧ deriv g z ≠ 0 := by
    have hh := h.simple (by simp [he])
    rw [deriv_mul hf hg, he, mul_zero, zero_add, mul_ne_zero_iff] at hh
    exact hh
  exact ⟨⟨hg, fun he => (hd he).2⟩, fun he hg => (hd hg).1 he⟩

def cutPair (f : ℂ → ℂ) (b : ℂ) := dslope (dslope f b) (-b)

def quadratic (b : ℂ) (z : ℂ) := z^2 - b^2

theorem quadratic_zero (b z : ℂ) : quadratic b z = 0 ↔ z = b ∨ z = -b := by
  rw [quadratic, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

theorem quadratic_diff (b z : ℂ) : DifferentiableAt ℂ (quadratic b) z := by
  unfold quadratic
  fun_prop

theorem quadratic_clean {b : ℂ} (hb : b ≠ 0) (z : ℂ) : Clean (quadratic b) z := by
  have hd : HasDerivAt (quadratic b) (2 * z) z := by
    unfold quadratic
    simpa using ((hasDerivAt_id' z).pow 2).sub_const (b^2)
  refine ⟨hd.differentiableAt, fun he => ?_⟩
  rw [hd.deriv]
  apply mul_ne_zero (by norm_num)
  rcases (quadratic_zero b z).mp he with rfl|rfl
  · exact hb
  · exact neg_ne_zero.mpr hb

theorem cutPair_eq {b : ℂ} (hb : b ≠ 0) (h₁ : f b = 0) (h₂ : f (-b) = 0) :
    quadratic b * cutPair f b = f := by
  have he : dslope f b (-b) = 0 := by
    have hs := sub_smul_dslope f b (-b)
    rw [smul_eq_mul, h₁, h₂, sub_zero, mul_eq_zero] at hs
    exact hs.resolve_left (by intro hm; apply hb; linear_combination -hm/2)
  ext1 x
  have h₃ := sub_smul_dslope (dslope f b) (-b) x
  have h₄ := sub_smul_dslope f b x
  rw [smul_eq_mul, he, sub_zero] at h₃
  rw [smul_eq_mul, h₁, sub_zero] at h₄
  rw [Pi.mul_apply, quadratic, sq_sub_sq, mul_comm (x+b), mul_assoc, cutPair,
    ← sub_neg_eq_add x b, h₃, h₄]

theorem cutPair_diff {b : ℂ} (hb : b ∈ middle)
    (hf : ∀ w ∈ middle, Clean f w) (hz : z ∈ middle) :
    DifferentiableAt ℂ (cutPair f b) z := by
  have hh : DifferentiableOn ℂ (cutPair f b) middle := by
    apply (Complex.differentiableOn_dslope (open_middle.mem_nhds (neg_middle hb))).mpr
    apply (Complex.differentiableOn_dslope (open_middle.mem_nhds hb)).mpr
    exact fun w hw => (hf w hw).diff.differentiableWithinAt
  exact hh.differentiableAt (open_middle.mem_nhds hz)

theorem clean_quotient {b : ℂ} (hb : b ≠ 0) (hm : b ∈ middle)
    (h₁ : f b = 0) (h₂ : f (-b) = 0)
    (hf : ∀ w ∈ middle, Clean f w) (hz : z ∈ middle) :
    Clean (cutPair f b) z ∧ (z = b ∨ z = -b → cutPair f b z ≠ 0) := by
  have hp : Clean (quadratic b * cutPair f b) z := by
    rw [cutPair_eq hb h₁ h₂]; exact hf z hz
  rw [← quadratic_zero]
  exact hp.of_left (quadratic_diff b z) (cutPair_diff hm hf hz)

private theorem punctured_avoid (z b : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ b := by
  rcases eq_or_ne z b with rfl|hne
  · exact self_mem_nhdsWithin
  · exact (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds

theorem cutPair_even {b : ℂ} (hb : b ≠ 0) (hm : b ∈ middle)
    (h₁ : f b = 0) (h₂ : f (-b) = 0) (c : ℂ)
    (hf : ∀ w ∈ middle, Clean f w) (he : ∀ w, f w = c * f (-w)) (hz : z ∈ middle) :
    cutPair f b z = c * cutPair f b (-z) := by
  have hp (x : ℂ) : quadratic b x * cutPair f b x = f x :=
    congrFun (cutPair_eq hb h₁ h₂) x
  have h₃ := (cutPair_diff hm hf hz).continuousAt
  have h₄ := ((cutPair_diff hm hf (neg_middle hz)).continuousAt.comp
    (continuousAt_id.neg (x := z))).const_mul c
  apply tendsto_nhds_unique (h₃.tendsto.mono_left nhdsWithin_le_nhds)
    (Tendsto.congr' _ (h₄.tendsto.mono_left nhdsWithin_le_nhds) : Tendsto _ (𝓝[≠] z) _)
  filter_upwards [punctured_avoid z b, punctured_avoid z (-b)] with w h1 h2
  change c * cutPair f b (-w) = cutPair f b w
  apply mul_left_cancel₀ (show quadratic b w ≠ 0 from fun hn =>
    ((quadratic_zero b w).mp hn).elim h1 h2)
  rw [hp, he w, mul_left_comm, show quadratic b w = quadratic b (-w) by simp [quadratic], hp]

end TruthMines.Results.PositiveTwists
