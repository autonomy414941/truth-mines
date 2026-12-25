module

public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detecting private contributions after thinning

A test at zero detects points with no competing translate. Retaining each shift with
probability `t` replaces its generating function variable by `1 - t + t*z`.
We need a lower bound uniform in the degree, even for small `t`.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Complex Complex.HadamardThreeLines Set

private noncomputable def cayley (w : ℂ) : ℂ := (w - 1) / (w + 1)

private lemma denom_ne {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma norm_cayley {w : ℂ} (hw : 0 ≤ w.re) : ‖cayley w‖ ≤ 1 := by
  rw [cayley, norm_div, div_le_one (norm_pos_iff.mpr (denom_ne hw))]
  have h : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_sub, normSq_add]
    simp
    linarith
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

private lemma cayley_line {w : ℂ} {t : ℝ} (ht : 0 < t)
    (hw : w.re = (1 - t) / t) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ cayley w = 1 - t + t * z := by
  let u := (t : ℂ) * (w + 1) - 1
  have hu : u.re = 0 := by
    simp only [u, sub_re, mul_re, ofReal_re, ofReal_im, add_re, one_re, hw]
    field_simp
    ring
  refine ⟨cayley u, norm_cayley hu.ge, ?_⟩
  have hden : w + 1 ≠ 0 := by
    intro h
    have := denom_ne hu.ge
    apply this
    simp [u, h]
  have hden' := denom_ne hu.ge
  unfold cayley
  field_simp
  dsimp [u]
  ring

/-- Interpolation between a closed disc and the internally tangent disc of
radius `t` with common right endpoint 1. -/
theorem disc_interpolation {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t a b : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ a)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (1 - t + t * z)‖ ≤ b) :
    ‖f 0‖ ≤ a ^ (1 - 1 / ((1 - t) / t)) * b ^ (1 / ((1 - t) / t)) := by
  let r := (1 - t) / t
  have hr : 1 ≤ r := (le_div_iff₀ ht).mpr (by linarith)
  have hc : DifferentiableOn ℂ (f ∘ cayley) {z : ℂ | 0 ≤ z.re} := by
    apply hf.comp_differentiableOn
    exact (differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _) fun _ hz =>
      denom_ne hz
  have hstrip : DiffContOnCl ℂ (f ∘ cayley) (verticalStrip 0 r) := by
    apply DifferentiableOn.diffContOnCl
    exact hc.mono (closure_minimal (fun _ hz => hz.1.le) (isClosed_le continuous_const continuous_re))
  have h := norm_le_interp_of_mem_verticalClosedStrip'
    (f := f ∘ cayley) (z := 1) (a := a) (b := b) (l := 0) (u := r)
    (by linarith) (by exact ⟨by simp, by simpa using hr⟩) hstrip
    (by
      refine ⟨a, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact ha _ (norm_cayley hw.1))
    (fun _ hz => ha _ (norm_cayley (ge_of_eq hz)))
    (by
      intro w hw
      obtain ⟨z, hz, he⟩ := cayley_line (w := w) ht hw
      rw [Function.comp_apply, he]
      exact hb z hz)
  simpa [r, cayley] using h

/-- A discrepancy at zero survives independent thinning on some bounded complex test. -/
theorem thinning_signal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t L : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) (hL : 1 ≤ L)
    (hunit : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ 2) (hgap : 1 / L ≤ ‖f 0‖) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (1 / (2 * L)) ^ (1 / t) ≤ ‖f (1 - t + t * z)‖ := by
  by_contra! h
  have hmain := disc_interpolation hf ht ht' hunit (fun z hz => (h z hz).le)
  have hL' : 0 < L := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hbase : 0 < 1 / (2 * L) := by positivity
  have hsmall : 1 / (2 * L) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hleft : (2 : ℝ) ^ (1 - 1 / ((1 - t) / t)) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (sub_le_self 1 (by positivity))).trans_eq (Real.rpow_one 2)
  have hright : ((1 / (2 * L)) ^ (1 / t)) ^ (1 / ((1 - t) / t)) < 1 / (2 * L) := by
    rw [← Real.rpow_mul hbase.le, show 1 / t * (1 / ((1 - t) / t)) = 1 / (1 - t) by
      field_simp]
    simpa using Real.rpow_lt_rpow_of_exponent_gt hbase hsmall
      (show 1 < 1 / (1 - t) by rw [lt_div_iff₀ ht1]; linarith)
  have hlt := mul_lt_mul' hleft hright (by positivity) (by norm_num)
  rw [show 2 * (1 / (2 * L)) = 1 / L by field_simp] at hlt
  exact (not_lt.mpr hgap) (hmain.trans_lt hlt)

end TruthMines.Results.RandomTranslateCoverage
