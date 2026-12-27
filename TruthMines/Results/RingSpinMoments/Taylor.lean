module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Formal Taylor series along a complex direction in a real vector space. -/
@[expose] public noncomputable section
open Filter PowerSeries
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E)
  {f g : E → ℂ}


/-- The two real directions stand for the real and imaginary parts of the test vector. -/
def diff (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x v + Complex.I * fderiv ℝ f x w

/-- This only uses derivatives at zero. It requires no holomorphic extension. -/
def jet (f : E → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => (diff v w)^[k] f 0 / (k.factorial : ℂ)

@[simp] lemma jet_zero_coeff (f : E → ℂ) : constantCoeff (jet v w f) = f 0 := by
  simp [jet]

lemma jet_diff (f : E → ℂ) : jet v w (diff v w f) = derivative (jet v w f) := by
  ext k
  rw [coeff_derivative, jet, jet, coeff_mk, coeff_mk, Function.iterate_succ_apply,
    Nat.factorial_succ]
  push_cast
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

lemma smooth_diff (hf : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ ∞ (diff v w f) 0 := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

lemma eventually_diff (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℝ f x :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)

lemma jet_congr (h : f =ᶠ[𝓝 0] g) : jet v w f = jet v w g := by
  have he (k : ℕ) : (diff v w)^[k] f =ᶠ[𝓝 0] (diff v w)^[k] g := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with x hx
      simp only [diff, hx]
  ext k
  rw [jet, jet, coeff_mk, coeff_mk, (he k).eq_of_nhds]

lemma diff_const (c : ℂ) : diff v w (fun _ => c) = 0 := by
  funext x
  simp [diff]

@[simp] lemma jet_zero : jet v w (0 : E → ℂ) = 0 := by
  ext k
  have e : (diff v w)^[k] (0 : E → ℂ) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact diff_const _ _ 0
  simp [jet, e]

@[simp] lemma jet_const (c : ℂ) : jet v w (fun _ => c) = C c := by
  apply derivative.ext
  · rw [← jet_diff, diff_const, jet_zero, derivative_C]
  · simp

lemma diff_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    diff v w (f + g) =ᶠ[𝓝 0] diff v w f + diff v w g := by
  filter_upwards [eventually_diff hf, eventually_diff hg] with x h k
  simp [diff, fderiv_add h k]
  ring

lemma diff_mul (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    diff v w (f * g) =ᶠ[𝓝 0] f * diff v w g + g * diff v w f := by
  filter_upwards [eventually_diff hf, eventually_diff hg] with x h k
  simp [diff, fderiv_mul h k]
  ring

lemma jet_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    jet v w (f + g) = jet v w f + jet v w g := by
  ext k
  induction k generalizing f g with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k ih =>
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    apply mul_right_cancel₀ hk
    rw [← coeff_derivative, ← coeff_derivative, ← jet_diff, map_add,
      ← jet_diff, ← jet_diff, jet_congr v w (diff_add v w hf hg)]
    exact ih (smooth_diff v w hf) (smooth_diff v w hg)

lemma jet_mul (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    jet v w (f * g) = jet v w f * jet v w g := by
  ext k
  induction k generalizing f g with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k ih =>
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    apply mul_right_cancel₀ hk
    have hx := smooth_diff v w hf
    have hy := smooth_diff v w hg
    rw [← coeff_derivative, ← coeff_derivative, ← jet_diff, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, ← jet_diff, ← jet_diff,
      jet_congr v w (diff_mul v w hf hg), jet_add v w (f := f * diff v w g) (g := g * diff v w f) (hf.mul hy) (hg.mul hx),
      map_add, map_add, ih hf hy, ih hg hx]

end Taylor

end TruthMines.Results.RingSpinMoments
