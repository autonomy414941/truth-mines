module

public import TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip.SmoothModes
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Actual first derivatives of the closed-strip Fourier series
-/

@[expose] public noncomputable section
open scoped ContDiff Topology
open Set Filter Function Complex ContinuousLinearMap

namespace TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip

def dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Plane → F) (p : Plane) : F := fderiv ℝ f p (1,0)

def dy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Plane → F) (p : Plane) : F := fderiv ℝ f p (0,1)

private theorem dx_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} {p : Plane} (h : DifferentiableAt ℝ f p) :
    dx f p = deriv (fun x => f (x,p.2)) p.1 := by
  have hh := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have he := h.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hh (Prod.eta p).symm
  exact he.deriv.symm

private theorem dy_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} {p : Plane} (h : DifferentiableAt ℝ f p) :
    dy f p = deriv (fun y => f (p.1,y)) p.2 := by
  have hh := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have he := h.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hh (Prod.eta p).symm
  exact he.deriv.symm

private theorem phase_hasDerivAt (t : ℝ) : HasDerivAt phase (-I * phase t) t := by
  have h := (Real.hasDerivAt_cos t).ofReal_comp.sub
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const I)
  unfold phase
  convert h using 1
  push_cast
  linear_combination (Complex.sin (t : ℂ)) * Complex.I_mul_I

private theorem mode_dx (μ : ℝ) (m : ℕ) (p : Plane) (hμ : 0 ≤ μ) (hp : 0 ≤ p.1) :
    dx (mode μ m) p = -(m : ℂ) * (μ : ℂ) * mode μ m p := by
  rw [dx_eq_deriv ((mode_smooth μ m).differentiable (by simp) p)]
  have h := (decay_hasDerivAt (show 0 ≤ (m : ℝ)*μ*p.1 by positivity)).ofReal_comp
  have hscale : HasDerivAt (fun x : ℝ => (m : ℝ)*μ*x) ((m : ℝ)*μ) p.1 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id p.1).const_mul ((m : ℝ)*μ)
  have hd := (h.scomp p.1 hscale).mul_const (phase ((m : ℝ)*p.2))
  change deriv (fun x => (decay ((m : ℝ)*μ*x) : ℂ) * phase ((m : ℝ)*p.2)) p.1 = _
  simp only [Function.comp_apply] at hd
  rw [hd.deriv, mode, decay_eq (by positivity : 0 ≤ (m : ℝ)*μ*p.1)]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_neg]
  ring

private theorem mode_dy (μ : ℝ) (m : ℕ) (p : Plane) :
    dy (mode μ m) p = -(m : ℂ) * I * mode μ m p := by
  rw [dy_eq_deriv ((mode_smooth μ m).differentiable (by simp) p)]
  have hscale : HasDerivAt (fun y : ℝ => (m : ℝ)*y) (m : ℝ) p.2 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id p.2).const_mul (m : ℝ)
  have hd := ((phase_hasDerivAt ((m : ℝ)*p.2)).scomp p.2 hscale).const_mul
    (decay ((m : ℝ)*μ*p.1) : ℂ)
  change deriv (fun y => (decay ((m : ℝ)*μ*p.1) : ℂ) * phase ((m : ℝ)*y)) p.2 = _
  simp only [Function.comp_apply] at hd
  rw [hd.deriv, mode]
  simp only [Complex.real_smul, Complex.ofReal_natCast]
  ring

private theorem mode_cr (μ : ℝ) (m : ℕ) (p : Plane) (hμ : 0 ≤ μ) (hp : 0 ≤ p.1) :
    dx (mode μ m) p = (μ : ℂ) * (-I) * dy (mode μ m) p := by
  rw [mode_dx μ m p hμ hp, mode_dy]
  calc
    _ = ((μ : ℂ) * (m : ℂ) * (I*I)) * mode μ m p := by rw [I_mul_I]; ring
    _ = _ := by ring

/-- The rescaled Cauchy-Riemann equality on the closed half-strip. -/
theorem wave_cr (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a)
    (hμ : 0 ≤ μ) {p : Plane} (hp : 0 ≤ p.1) :
    dx (wave μ a) p = (μ : ℂ) * (-I) * dy (wave μ a) p := by
  let D (n : ℤ) := fderiv ℝ (fun q => a n • mode μ (frequency n) q) p
  have hd : Summable D := wave_fderiv_summable μ a ha p
  have he : fderiv ℝ (wave μ a) p = ∑' n, D n := wave_fderiv μ a ha p
  have hx : HasSum (fun n => D n (1,0)) (dx (wave μ a) p) := by
    have h := (ContinuousLinearMap.apply ℝ ℂ (1,0)).hasSum hd.hasSum
    rwa [← he] at h
  have hy : HasSum (fun n => D n (0,1)) (dy (wave μ a) p) := by
    have h := (ContinuousLinearMap.apply ℝ ℂ (0,1)).hasSum hd.hasSum
    rwa [← he] at h
  have hxy : ∀ n, D n (1,0) = (μ : ℂ) * (-I) * D n (0,1) := by
    intro n
    have hh := ((mode_smooth μ (frequency n)).differentiable (by simp) p).hasFDerivAt.const_smul (a n)
    change fderiv ℝ (fun q => a n • mode μ (frequency n) q) p (1,0) = _
    change _ = (μ : ℂ) * (-I) * fderiv ℝ (fun q => a n • mode μ (frequency n) q) p (0,1)
    change HasFDerivAt (fun q => a n • mode μ (frequency n) q) _ p at hh
    rw [hh.fderiv, smul_apply, smul_apply]
    change a n • dx (mode μ (frequency n)) p = _ * (a n • dy (mode μ (frequency n)) p)
    rw [mode_cr μ _ p hμ hp]
    simp only [Complex.real_smul]
    ring
  have hy' := hy.mul_left ((μ : ℂ) * (-I))
  simp_rw [← hxy] at hy'
  exact hx.unique hy'

/-- The reversed half-strip has the same Cauchy-Riemann orientation. -/
def reflectedWave (τ μ : ℝ) (a : ℤ → ℝ) (p : Plane) : ℂ :=
  wave μ a (τ-p.1,-p.2)

theorem reflectedWave_smooth (τ μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) :
    ContDiff ℝ ∞ (reflectedWave τ μ a) := by
  change ContDiff ℝ ∞ (wave μ a ∘ fun p : Plane => (τ-p.1,-p.2))
  exact (wave_smooth μ a ha).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg)

theorem reflectedWave_cr (τ μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a)
    (hμ : 0 ≤ μ) {p : Plane} (hp : p.1 ≤ τ) :
    dx (reflectedWave τ μ a) p = (μ : ℂ) * (-I) * dy (reflectedWave τ μ a) p := by
  let L : Plane →L[ℝ] Plane := -(ContinuousLinearMap.id ℝ Plane)
  have hR : HasFDerivAt (fun p : Plane => (τ-p.1,-p.2)) L p := by
    have H : HasFDerivAt (fun q : Plane => ((τ,0) : Plane) - q) L p := (hasFDerivAt_id p).const_sub _
    convert H using 1
    funext q
    exact Prod.ext rfl (by simp)
  have hw := ((wave_smooth μ a ha).differentiable (by simp) _).hasFDerivAt.comp p hR
  change HasFDerivAt (reflectedWave τ μ a) _ p at hw
  simp only [dx,dy,hw.fderiv, ContinuousLinearMap.comp_apply, L, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]
  have H := wave_cr μ a ha hμ (p := (τ-p.1,-p.2)) (sub_nonneg.mpr hp)
  rw [dx,dy] at H
  rw [H]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip
