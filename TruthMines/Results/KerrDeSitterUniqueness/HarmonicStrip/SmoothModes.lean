module

public import TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip.SineData
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Fourier modes on the closed strip

The cutoff is identically one on the physical half-strip and is scaled by
the frequency outside it. Thus the series has an ambient smooth extension,
without claiming that the extension is harmonic outside the physical strip.
-/

@[expose] public noncomputable section
open scoped ContDiff BigOperators Topology
open Set Filter Function Complex ContinuousLinearMap

namespace TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip

abbrev Plane := ℝ × ℝ

def decay (t : ℝ) : ℝ := Real.smoothTransition (t+1) * Real.exp (-t)

private theorem decay_smooth : ContDiff ℝ ∞ decay := by
  unfold decay
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.contDiff_exp.comp contDiff_id.neg)

theorem decay_eq {t : ℝ} (ht : 0 ≤ t) : decay t = Real.exp (-t) := by
  rw [decay, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem decay_zero {t : ℝ} (ht : t ≤ -1) : decay t = 0 := by
  rw [decay, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem decay_deriv_nonneg (k : ℕ) :
    EqOn (iteratedDeriv k decay) (fun t => (-1 : ℝ)^k * Real.exp (-t)) (Ici 0) := by
  have h : EqOn decay (fun t => Real.exp ((-1 : ℝ)*t)) (Ioi 0) := by
    intro t ht
    simpa only [neg_one_mul] using decay_eq (mem_Ioi.mp ht).le
  have h' := h.iteratedDeriv_of_isOpen isOpen_Ioi k
  rw [iteratedDeriv_exp_const_mul] at h'
  have H := h'.closure (decay_smooth.continuous_iteratedDeriv k (by simp))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  simpa only [closure_Ioi, neg_one_mul] using H

theorem decay_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt decay (-Real.exp (-t)) t := by
  have h := decay_deriv_nonneg 1 ht
  simp only [iteratedDeriv_one, pow_one, neg_one_mul] at h
  rw [← h]
  exact (decay_smooth.differentiable (by simp) t).hasDerivAt

private theorem decay_derivatives_bounded (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k decay t‖ ≤ C := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image (decay_smooth.continuous_iteratedDeriv k (by simp))).isBounded
  refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : 0 ≤ t
  · rw [decay_deriv_nonneg k ht, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans (le_max_left _ _)
  by_cases hs : t < -1
  · have h : decay =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
      (eventually_lt_nhds hs).mono fun _ hx => decay_zero hx.le
    rw [h.iteratedDeriv_eq k]
    simp [le_trans zero_le_one (le_max_left (1 : ℝ) C)]
  · exact (hC _ ⟨t, ⟨le_of_not_gt hs, le_of_not_ge ht⟩, rfl⟩).trans (le_max_right _ _)

def phase (t : ℝ) : ℂ := (Real.cos t : ℂ) - (Real.sin t : ℂ) * I

private theorem phase_smooth : ContDiff ℝ ∞ phase := by
  unfold phase
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).sub
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

private theorem phase_periodic : Periodic phase (2 * Real.pi) := by
  intro x
  simp [phase, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem phase_derivatives_bounded (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k phase t‖ ≤ C := by
  have hp : Periodic (iteratedDeriv k phase) (2 * Real.pi) := by
    intro x
    have hh := congrFun (iteratedDeriv_comp_add_const k phase (2 * Real.pi)) x
    rw [show (fun y => phase (y + 2 * Real.pi)) = phase from funext phase_periodic] at hh
    exact hh.symm
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (hp.isBounded_of_continuous (by positivity : 2 * Real.pi ≠ 0)
      (phase_smooth.continuous_iteratedDeriv k (by simp)))
  exact ⟨C, (norm_nonneg _).trans (hC _ (mem_range_self 0)), fun t => hC _ (mem_range_self t)⟩

private theorem lifted_derivatives_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k f t‖ ≤ C)
    (L : Plane →L[ℝ] ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖iteratedFDeriv ℝ k (f ∘ L) p‖ ≤ C := by
  obtain ⟨C,hC,hfC⟩ := h k
  refine ⟨C * ‖L‖^k, by positivity, fun p => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f (L p)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                gcongr
                exact hfC _

private def complexDecay (t : ℝ) : ℂ := decay t

private theorem complexDecay_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k complexDecay t‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := decay_derivatives_bounded k
  refine ⟨‖Complex.ofRealCLM‖*C, by positivity, fun t => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ decay) t‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left decay_smooth.contDiffAt (by simp)]
  refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  gcongr
  exact h _

private def template (p : Plane) : ℂ := complexDecay p.1 * phase p.2

private theorem complexDecay_smooth : ContDiff ℝ ∞ complexDecay :=
  Complex.ofRealCLM.contDiff.comp decay_smooth

private theorem template_smooth : ContDiff ℝ ∞ template :=
  (complexDecay_smooth.comp contDiff_fst).mul (phase_smooth.comp contDiff_snd)

private theorem template_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖iteratedFDeriv ℝ k template p‖ ≤ C := by
  choose A hA hA' using lifted_derivatives_bound complexDecay_smooth complexDecay_bound
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  choose B hB hB' using lifted_derivatives_bound phase_smooth phase_derivatives_bounded
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A i * B (k-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB (k-i))), fun p => ?_⟩
  exact (norm_iteratedFDeriv_mul_le
    (complexDecay_smooth.comp contDiff_fst) (phase_smooth.comp contDiff_snd) p
    (by simp : k ≤ (∞ : ℕ∞ω))).trans (Finset.sum_le_sum fun i _ => by
    apply mul_le_mul
      (mul_le_mul_of_nonneg_left (hA' i p) (by positivity))
      (hB' (k-i) p)
      (norm_nonneg _)
      (mul_nonneg (by positivity) (hA i)))

/-- The dimensionless rescaling of the half-strip. -/
private def scaleBase (μ : ℝ) : Plane →L[ℝ] Plane :=
  (μ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

def mode (μ : ℝ) (m : ℕ) (p : Plane) : ℂ :=
  (decay ((m : ℝ)*μ*p.1) : ℂ) * phase ((m : ℝ)*p.2)

private theorem mode_eq_template (μ : ℝ) (m : ℕ) :
    mode μ m = template ∘ ((m : ℝ) • scaleBase μ) := by
  funext p
  unfold mode template scaleBase complexDecay
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  simp only [mul_assoc, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

theorem mode_smooth (μ : ℝ) (m : ℕ) : ContDiff ℝ ∞ (mode μ m) := by
  rw [mode_eq_template]
  exact template_smooth.comp (((m : ℝ) • scaleBase μ).contDiff)

private theorem mode_bound (μ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) p,
      ‖iteratedFDeriv ℝ k (mode μ m) p‖ ≤ C * (m : ℝ)^k := by
  obtain ⟨C,hC,h⟩ := template_bound k
  refine ⟨C*‖scaleBase μ‖^k, by positivity, fun m p => ?_⟩
  let L : Plane →L[ℝ] Plane := (m : ℝ) • scaleBase μ
  rw [mode_eq_template]
  change ‖iteratedFDeriv ℝ k (template ∘ L) p‖ ≤ _
  rw [L.iteratedFDeriv_comp_right template_smooth p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k template (L p)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * ‖L‖^k := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact h _
    _ = _ := by simp only [L, norm_smul, Real.norm_natCast, mul_pow]; ring

/-- A frequency sequence has rapid summability if every polynomially weighted
absolute sum converges. -/
def Rapid (a : ℤ → ℝ) : Prop :=
  ∀ k : ℕ, Summable (fun n => (frequency n : ℝ)^k * |a n|)

def wave (μ : ℝ) (a : ℤ → ℝ) (p : Plane) : ℂ :=
  ∑' n : ℤ, a n • mode μ (frequency n) p

private theorem term_bounds (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) :
    ∃ v : ℕ → ℤ → ℝ, (∀ k, Summable (v k)) ∧
      ∀ k n p, ‖iteratedFDeriv ℝ k (fun p => a n • mode μ (frequency n) p) p‖ ≤ v k n := by
  choose C hC h using mode_bound μ
  refine ⟨fun k n => C k * ((frequency n : ℝ)^k * |a n|),
    fun k => (ha k).mul_left _, fun k n p => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' ((mode_smooth μ _).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |a n| * (C k * (frequency n : ℝ)^k) := by gcongr; exact h _ _ _
    _ = _ := by ring

theorem wave_smooth (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) : ContDiff ℝ ∞ (wave μ a) := by
  obtain ⟨v,hv,h⟩ := term_bounds μ a ha
  exact contDiff_tsum (fun n => (mode_smooth μ _).const_smul (a n)) (fun k _ => hv k)
    (fun k n p _ => h k n p)

theorem wave_summable (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) (p : Plane) :
    Summable (fun n => a n • mode μ (frequency n) p) := by
  obtain ⟨v,hv,h⟩ := term_bounds μ a ha
  exact Summable.of_norm_bounded (hv 0) fun n => by
    simpa only [norm_iteratedFDeriv_zero] using h 0 n p

theorem wave_fderiv (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) (p : Plane) :
    fderiv ℝ (wave μ a) p = ∑' n : ℤ,
      fderiv ℝ (fun q => a n • mode μ (frequency n) q) p := by
  obtain ⟨v,hv,h⟩ := term_bounds μ a ha
  exact fderiv_tsum_apply (hv 1)
    (fun n => ((mode_smooth μ _).const_smul (a n)).differentiable (by simp))
    (fun n q => by simpa only [norm_iteratedFDeriv_one] using h 1 n q)
    (wave_summable μ a ha (0 : Plane)) p

theorem wave_fderiv_summable (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) (p : Plane) :
    Summable (fun n : ℤ => fderiv ℝ (fun q => a n • mode μ (frequency n) q) p) := by
  obtain ⟨v,hv,h⟩ := term_bounds μ a ha
  exact Summable.of_norm_bounded (hv 1) fun n => by
    simpa only [norm_iteratedFDeriv_one] using h 1 n p

end TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip
