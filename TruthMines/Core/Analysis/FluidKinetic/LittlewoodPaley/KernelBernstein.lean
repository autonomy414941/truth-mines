module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley.DyadicPartition

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Generic Poisson Summation, Periodic Littlewood–Paley Kernels, and Bernstein Inequalities

For arbitrary dimension `d : ℕ`, this module proves:

1. **`d`-dimensional Poisson summation and rapid kernel decay** for smooth compactly supported
   symbols `σ : Space d → ℂ` (`ContDiff ℝ ⊤ σ`, `∀ ξ, R ≤ ‖ξ‖ → σ ξ = 0`):
   * `exists_invFourierD_prod_decay`: `‖σ̌(z)‖ ≤ C * ∏ i : Fin d, (1 + z i ^ 2)⁻¹` via iterated
     coordinatewise integration by parts with `1 - (2π)⁻² ∂_i²`.
   * `poisson_sum_d` and `torusKernel_poisson_d`: exact `d`-dimensional Poisson summation formula
     `∑_k σ(2⁻ʲ k) e^{2π i k · y} = ∑_n 2^{jd} σ̌(2ʲ (y - n))`.
   * `exists_torusKernel_Lr_bound`: uniform `L^r(𝕋^d)` bounds
     `‖torusKernel σ j‖_{L^r} ≤ C * 2^{jd(1 - 1/r)}` for all `j : ℕ` and all `1 ≤ r ≤ ∞`.
2. **Young's convolution inequality on `UnitAddTorus (Fin d)`** (`eLpNorm_torusConv_le`) for all
   `1 ≤ p ≤ q ≤ ∞` with `1/p + 1/r = 1 + 1/q`, and exact Fourier multiplier identity
   (`mFourierCoeff_torusConv`).
3. **Uniform `L^p` boundedness of `Δ_j` and `S_j`** (`1 ≤ p ≤ ∞`, all `j : ℤ`):
   * `eLpNorm_blockPoly_mFourierCoeff_le` and `eLpNorm_lowPoly_mFourierCoeff_le`.
4. **Full Bernstein Inequalities** (`1 ≤ p ≤ q ≤ ∞`, all `α : Fin d → ℕ`):
   * `eLpNorm_blockPoly_le_bernstein` and `eLpNorm_lowPoly_le_bernstein`:
     `‖Δ_j c‖_{L^q} ≤ C_B(d) * 2^{max(j,0) d (1/p - 1/q)} * ‖Δ_j c‖_{L^p}`.
   * `eLpNorm_iterDerivBlock_le`: `‖∂^α Δ_j c‖_{L^p} ≤ C_{d,α} * 2^{max(j,0) |α|} * ‖Δ_j c‖_{L^p}`.
   * `eLpNorm_blockPoly_le_sum_iterDeriv`:
     `2^{jm} * ‖Δ_j c‖_{L^p} ≤ C_{d,m} * ∑ i : Fin d, ‖∂_i^m Δ_j c‖_{L^p}` for `j ≥ 0`.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

noncomputable section

open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace
  TruthMines.Core.EuclideanPeriodization
open Filter Topology MeasureTheory Set
open TruthMines.Core.EuclideanPeriodization TruthMines.Core.Analysis.FluidKinetic

/-! ## 1D Inverse Fourier Transform, Integration by Parts, and Poisson Summation -/

/-- One-dimensional inverse Fourier transform `ǧ(t) = ∫ s : ℝ, g s * e^{2π i s t} ds`. -/
def invFourier1 (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, g s * Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))

/-- One-dimensional elliptic differential operator `(1 - (2π)⁻² d²/ds²) g`. -/
def diffOp1 (g : ℝ → ℂ) (s : ℝ) : ℂ :=
  g s - (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * deriv (deriv g) s

private theorem sum_pi_prod_le {d : ℕ} (f : Fin d → ℤ → ℝ)
    (hf_nn : ∀ i k, 0 ≤ f i k) (hf_sum : ∀ i, Summable (f i))
    (S : Finset (Fin d → ℤ)) :
    ∑ n ∈ S, ∏ i : Fin d, f i (n i) ≤ ∏ i : Fin d, ∑' k : ℤ, f i k := by
  classical
  let B : Fin d → Finset ℤ := fun i => S.image fun n => n i
  have hsub : S ⊆ Fintype.piFinset B := fun n hn => by
    rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_image_of_mem _ hn
  calc ∑ n ∈ S, ∏ i : Fin d, f i (n i)
      ≤ ∑ n ∈ Fintype.piFinset B, ∏ i : Fin d, f i (n i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun i _ => hf_nn i _
    _ = ∏ i : Fin d, ∑ k ∈ B i, f i k :=
      (Finset.prod_univ_sum (t := B) (f := fun i k => f i k)).symm
    _ ≤ ∏ i : Fin d, ∑' k : ℤ, f i k :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => hf_nn i k)
          (fun i _ => (hf_sum i).sum_le_tsum (B i) fun k _ => hf_nn i k)

private theorem contDiff_nat_integral_of_compact {m : ℕ} :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : (Fin m → ℝ) × ℝ → E} {K : Set ℝ},
      ContDiff ℝ (⊤ : ℕ∞) F → IsCompact K →
      ContDiff ℝ (n : ℕ∞) (fun x : Fin m → ℝ => ∫ t in K, F (x, t))
  | 0, E, _, _, _, F, K, hF, hK => by
    change ContDiff ℝ (0 : WithTop ℕ∞) (fun x : Fin m → ℝ => ∫ t in K, F (x, t))
    rw [contDiff_zero]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    let s : Set (Fin m → ℝ) := Metric.closedBall x₀ 1
    have hs_nhds : s ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ zero_lt_one
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_
      (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun x =>
        (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Filter.eventually_of_mem hs_nhds fun x hx =>
        (ae_restrict_mem hK.measurableSet).mono fun t ht =>
          (hM (x, t) ⟨hx, ht⟩).trans (le_max_left M 0)
    · exact (ae_restrict_mem hK.measurableSet).mono fun t _ =>
        (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  | n + 1, E, _, _, _, F, K, hF, hK => by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    let F' : (Fin m → ℝ) × ℝ → ((Fin m → ℝ) →L[ℝ] E) := fun p =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ)
    have hF'_cd : ContDiff ℝ (⊤ : ℕ∞) F' := by
      have hfderiv_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) :=
        contDiff_infty.mpr fun k =>
          hF.fderiv_right (m := (k : ℕ∞)) (by
            rw [← WithTop.coe_one, ← WithTop.coe_add]
            exact WithTop.coe_le_coe.mpr le_top)
      exact (ContinuousLinearMap.compL ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ) E).flip
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) |>.contDiff.comp hfderiv_cd
    have hhas : ∀ x₀ : Fin m → ℝ,
        HasFDerivAt (fun x : Fin m → ℝ => ∫ t in K, F (x, t))
          (∫ t in K, F' (x₀, t)) x₀ := by
      intro x₀
      let s : Set (Fin m → ℝ) := Metric.closedBall x₀ 1
      have hs_nhds : s ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ zero_lt_one
      obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn
        hF'_cd.continuous.continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds
        (Filter.Eventually.of_forall fun x =>
          (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK)
        ((hF'_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((ae_restrict_mem hK.measurableSet).mono fun t ht x hx =>
          (hM (x, t) ⟨hx, ht⟩).trans (le_max_left M 0))
        (integrable_const _)
        ((ae_restrict_mem hK.measurableSet).mono fun t _ x _ => by
          have hd : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
            ((hF.differentiable (by simp)).differentiableAt).hasFDerivAt
          have hinl : HasFDerivAt (fun y : Fin m → ℝ => (y, t))
              (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
          exact hd.comp x hinl)
    have hfderiv_eq : fderiv ℝ (fun x : Fin m → ℝ => ∫ t in K, F (x, t)) =
        fun x => ∫ t in K, F' (x, t) := funext fun x => (hhas x).fderiv
    change ContDiff ℝ (((n : ℕ) : WithTop ℕ∞) + 1) (fun x : Fin m → ℝ => ∫ t in K, F (x, t))
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hhas x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hfderiv_eq]
      exact contDiff_nat_integral_of_compact n hF'_cd hK

private theorem contDiff_integral_of_compact {m : ℕ} {F : (Fin m → ℝ) × ℝ → ℂ} {K : Set ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hK : IsCompact K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ => ∫ t in K, F (x, t)) :=
  contDiff_infty.mpr fun n => contDiff_nat_integral_of_compact n hF hK

private theorem norm_exp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (r : ℂ)).re = 0 := by
    have heq : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

private theorem hasDerivAt_exp_two_pi_I (t s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ)))
      ((2 * Real.pi * Complex.I * (t : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))) s := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * (t : ℂ)) s := by
    have h1 : HasDerivAt (fun u : ℝ => u * t) t s := by
      simpa using (hasDerivAt_id s).mul_const t
    have h2 : HasDerivAt (fun u : ℝ => ((u * t : ℝ) : ℂ)) (t : ℂ) s := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasFDerivAt (x := s * t)).comp_hasDerivAt s h1
    simpa [mul_assoc] using h2.const_mul (2 * Real.pi * Complex.I)
  simpa [mul_comm] using hlin.cexp

private theorem deriv_eq_zero_of_eq_zero_outside {g : ℝ → ℂ} {R : ℝ}
    (hg : ∀ s : ℝ, R ≤ |s| → g s = 0) {s : ℝ} (hs : R < |s|) :
    deriv g s = 0 := by
  have hev : g =ᶠ[𝓝 s] fun _ => 0 := by
    have hopen : IsOpen {u : ℝ | R < |u|} := isOpen_lt continuous_const continuous_abs
    exact Filter.eventually_of_mem (hopen.mem_nhds hs) fun u hu => hg u (le_of_lt hu)
  rw [hev.deriv_eq, deriv_const]

/-- Integration-by-parts multiplier identity:
`invFourier1 (diffOp1 g) t = (1 + t²) * invFourier1 g t` for compactly supported `C²` functions. -/
theorem invFourier1_diffOp1 {g : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ (2 : ℕ) g) (hsupp : ∀ s : ℝ, R ≤ |s| → g s = 0) (t : ℝ) :
    invFourier1 (diffOp1 g) t = ((1 + t ^ 2 : ℝ) : ℂ) * invFourier1 g t := by
  let a : ℝ := -(R + 1)
  let b : ℝ := R + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hdg_supp : ∀ s : ℝ, R + 1 ≤ |s| → deriv g s = 0 := fun s hs =>
    deriv_eq_zero_of_eq_zero_outside hsupp (by linarith)
  have hddg_supp : ∀ s : ℝ, R + 1 ≤ |s| → deriv (deriv g) s = 0 := fun s hs => by
    have hev : deriv g =ᶠ[𝓝 s] fun _ => 0 := by
      have hopen : IsOpen {u : ℝ | R < |u|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventually_of_mem (hopen.mem_nhds (by linarith : R < |s|))
        fun u hu => deriv_eq_zero_of_eq_zero_outside hsupp hu
    rw [hev.deriv_eq, deriv_const]
  let E : ℝ → ℂ := fun s => Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))
  have hE_cont : Continuous E := by
    change Continuous fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))
    fun_prop
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hdg_cd : ContDiff ℝ (1 : ℕ) (deriv g) :=
    contDiffOn_univ.mp (hg.contDiffOn.deriv_of_isOpen isOpen_univ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hddg_cont : Continuous (deriv (deriv g)) := hdg_cd.continuous_deriv (by norm_num)
  have hdiff_g : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    ((hg.differentiable (by norm_num)).differentiableAt (x := s)).hasDerivAt
  have hdiff_dg : ∀ s, HasDerivAt (deriv g) (deriv (deriv g) s) s := fun s =>
    ((hdg_cd.differentiable (by norm_num)).differentiableAt (x := s)).hasDerivAt
  have hE_deriv : ∀ s, HasDerivAt E ((2 * Real.pi * Complex.I * (t : ℂ)) * E s) s :=
    fun s => hasDerivAt_exp_two_pi_I t s
  have hEq_int : ∀ (f : ℝ → ℂ), (∀ s, R + 1 ≤ |s| → f s = 0) →
      (∫ s : ℝ, f s * E s) = ∫ s in a..b, f s * E s := by
    intro f hf
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases hs : s ∈ Ioc a b
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have habs : R + 1 ≤ |s| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h1 | h2
        · rw [abs_of_nonpos (by dsimp [a] at h1; linarith)]; dsimp [a] at h1; linarith
        · rw [abs_of_pos (by dsimp [b] at h2; linarith)]; dsimp [b] at h2; linarith
      rw [hf s habs, zero_mul]
  have hga : g a = 0 := hsupp a (by rw [show |a| = R + 1 by dsimp [a]; rw [abs_neg, abs_of_pos (by linarith)]]; linarith)
  have hgb : g b = 0 := hsupp b (by rw [show |b| = R + 1 by dsimp [b]; rw [abs_of_pos (by linarith)]]; linarith)
  have hdga : deriv g a = 0 := hdg_supp a (by dsimp [a]; rw [abs_neg, abs_of_pos (by linarith)])
  have hdgb : deriv g b = 0 := hdg_supp b (by dsimp [b]; rw [abs_of_pos (by linarith)])
  have hibp1 : ∫ s in a..b, deriv (deriv g) s * E s =
      -(2 * Real.pi * Complex.I * (t : ℂ)) * ∫ s in a..b, deriv g s * E s := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (u := deriv g) (u' := deriv (deriv g)) (v := E)
      (v' := fun s => (2 * Real.pi * Complex.I * (t : ℂ)) * E s)
      (hdg_cont.continuousOn) (hE_cont.continuousOn)
      (fun s _ => hdiff_dg s) (fun s _ => hE_deriv s)
      (hddg_cont.intervalIntegrable a b)
      ((continuous_const.mul hE_cont).intervalIntegrable a b)
    rw [hdgb, hdga, zero_mul, zero_mul, sub_zero] at h
    rw [intervalIntegral.integral_add
          (f := fun s => deriv (deriv g) s * E s)
          (g := fun s => deriv g s * ((2 * Real.pi * Complex.I * (t : ℂ)) * E s))
          ((hddg_cont.mul hE_cont).intervalIntegrable a b)
          ((hdg_cont.mul (continuous_const.mul hE_cont)).intervalIntegrable a b)] at h
    have hpull : (∫ s in a..b, deriv g s * ((2 * Real.pi * Complex.I * (t : ℂ)) * E s)) =
        (2 * Real.pi * Complex.I * (t : ℂ)) * ∫ s in a..b, deriv g s * E s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hpull] at h
    linear_combination h
  have hibp2 : ∫ s in a..b, deriv g s * E s =
      -(2 * Real.pi * Complex.I * (t : ℂ)) * ∫ s in a..b, g s * E s := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (u := g) (u' := deriv g) (v := E)
      (v' := fun s => (2 * Real.pi * Complex.I * (t : ℂ)) * E s)
      (hg_cont.continuousOn) (hE_cont.continuousOn)
      (fun s _ => hdiff_g s) (fun s _ => hE_deriv s)
      (hdg_cont.intervalIntegrable a b)
      ((continuous_const.mul hE_cont).intervalIntegrable a b)
    rw [hgb, hga, zero_mul, zero_mul, sub_zero] at h
    rw [intervalIntegral.integral_add
          (f := fun s => deriv g s * E s)
          (g := fun s => g s * ((2 * Real.pi * Complex.I * (t : ℂ)) * E s))
          ((hdg_cont.mul hE_cont).intervalIntegrable a b)
          ((hg_cont.mul (continuous_const.mul hE_cont)).intervalIntegrable a b)] at h
    have hpull : (∫ s in a..b, g s * ((2 * Real.pi * Complex.I * (t : ℂ)) * E s)) =
        (2 * Real.pi * Complex.I * (t : ℂ)) * ∫ s in a..b, g s * E s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hpull] at h
    linear_combination h
  have hibp : ∫ s in a..b, deriv (deriv g) s * E s =
      -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((t ^ 2 : ℝ) : ℂ) * ∫ s in a..b, g s * E s := by
    rw [hibp1, hibp2]
    have hsq : -(2 * Real.pi * Complex.I * (t : ℂ)) * -(2 * Real.pi * Complex.I * (t : ℂ)) =
        -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((t ^ 2 : ℝ) : ℂ) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; ring_nf; rw [hI]; ring
    calc -(2 * Real.pi * Complex.I * (t : ℂ)) *
            (-(2 * Real.pi * Complex.I * (t : ℂ)) * ∫ s in a..b, g s * E s)
        = (-(2 * Real.pi * Complex.I * (t : ℂ)) * -(2 * Real.pi * Complex.I * (t : ℂ))) *
            ∫ s in a..b, g s * E s := by ring
      _ = _ := by rw [hsq]
  have h1 : invFourier1 (diffOp1 g) t = ∫ s in a..b, diffOp1 g s * E s :=
    hEq_int (diffOp1 g) fun s hs => by simp [diffOp1, hsupp s (by linarith), hddg_supp s hs]
  have h2 : invFourier1 g t = ∫ s in a..b, g s * E s :=
    hEq_int g fun s hs => hsupp s (by linarith)
  rw [h1, h2]
  have hsplit : (∫ s in a..b, diffOp1 g s * E s) =
      (∫ s in a..b, g s * E s) -
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * ∫ s in a..b, deriv (deriv g) s * E s := by
    simp only [diffOp1, sub_mul]
    rw [intervalIntegral.integral_sub
          (f := fun s => g s * E s)
          (g := fun s => (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * deriv (deriv g) s * E s)
          ((hg_cont.mul hE_cont).intervalIntegrable a b)
          (((continuous_const.mul hddg_cont).mul hE_cont).intervalIntegrable a b),
        ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [hsplit, hibp]
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp [hpi]
  ring

theorem norm_invFourier1_le {g : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ (2 : ℕ) g) (hsupp : ∀ s : ℝ, R ≤ |s| → g s = 0) (t : ℝ) :
    ‖invFourier1 g t‖ ≤
      (∫ s in Icc (-(R + 1)) (R + 1), ‖diffOp1 g s‖) * (1 + t ^ 2)⁻¹ := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hddg_cont : Continuous (deriv (deriv g)) :=
    (contDiffOn_univ.mp (hg.contDiffOn.deriv_of_isOpen isOpen_univ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).continuous_deriv (by norm_num)
  have hdiff_cont : Continuous (diffOp1 g) :=
    hg.continuous.sub (continuous_const.mul hddg_cont)
  have hbound : ‖invFourier1 (diffOp1 g) t‖ ≤ ∫ s in Icc (-(R + 1)) (R + 1), ‖diffOp1 g s‖ := by
    have hsupp' : ∀ s : ℝ, s ∉ Icc (-(R + 1)) (R + 1) → diffOp1 g s = 0 := by
      intro s hs
      have habs : R < |s| := by
        simp only [mem_Icc, not_and_or, not_le] at hs
        rcases hs with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hd : deriv (deriv g) s = 0 := by
        have hev : deriv g =ᶠ[𝓝 s] fun _ => 0 := by
          have hopen : IsOpen {u : ℝ | R < |u|} := isOpen_lt continuous_const continuous_abs
          exact Filter.eventually_of_mem (hopen.mem_nhds habs)
            fun u hu => deriv_eq_zero_of_eq_zero_outside hsupp hu
        rw [hev.deriv_eq, deriv_const]
      simp [diffOp1, hsupp s habs.le, hd]
    calc ‖invFourier1 (diffOp1 g) t‖
        ≤ ∫ s : ℝ, ‖diffOp1 g s * Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, ‖diffOp1 g s‖ := by
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only; rw [norm_mul, norm_exp_two_pi_I, mul_one]
      _ = ∫ s in Icc (-(R + 1)) (R + 1), ‖diffOp1 g s‖ := by
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          congr 1; funext s
          by_cases hs : s ∈ Icc (-(R + 1)) (R + 1)
          · rw [Set.indicator_of_mem hs]
          · rw [Set.indicator_of_notMem hs, hsupp' s hs, norm_zero]
  rw [invFourier1_diffOp1 hR hg hsupp t, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le] at hbound
  exact (le_mul_inv_iff₀ hpos).mpr (by linarith)

/-- Elementary uniform lattice sum bound: `∑' n : ℤ, (1 + (x - n)²)⁻¹ ≤ 6` for every `x : ℝ`. -/
theorem tsum_inv_one_add_sub_int_sq_le (x : ℝ) :
    Summable (fun n : ℤ => (1 + (x - (n : ℝ)) ^ 2)⁻¹) ∧
      ∑' n : ℤ, (1 + (x - (n : ℝ)) ^ 2)⁻¹ ≤ 6 := by
  let f : ℝ := Int.fract x
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have heq : ∀ n : ℤ, x - (n : ℝ) = f - ((n - ⌊x⌋ : ℤ) : ℝ) := fun n => by
    dsimp only [f, Int.fract]; push_cast; ring
  have hshift : (fun n : ℤ => (1 + (x - (n : ℝ)) ^ 2)⁻¹) =
      fun n : ℤ => (1 + (f - ((Equiv.subRight ⌊x⌋ n) : ℝ)) ^ 2)⁻¹ := by
    ext n; simp [Equiv.subRight, heq n]
  have hp2 : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hsum_pos : Summable (fun m : ℕ => (1 + ((m : ℝ)) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mp <|
      ((summable_nat_add_iff 1).mpr hp2).of_nonneg_of_le (fun _ => by positivity) fun m =>
        inv_anti₀ (by positivity) (by linarith)
  have hbound_pos : ∑' m : ℕ, (1 + ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 3 / 2 := by
    have htel : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 + ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        if N = 0 then (0 : ℝ) else 3 / 2 - (N : ℝ)⁻¹ := by
      intro N
      induction N with
      | zero => norm_num
      | succ N ih =>
        rw [Finset.sum_range_succ]
        by_cases hN : N = 0
        · subst hN; norm_num
        · rw [ite_eq_right hN] at ih; simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹ := by
            have hd : (N : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹ = ((N : ℝ) * ((N + 1 : ℕ) : ℝ))⁻¹ := by
              field_simp [hN_pos.ne', hN1_pos.ne']; push_cast; ring
            rw [hd]
            exact inv_anti₀ (mul_pos hN_pos hN1_pos) (by push_cast; nlinarith)
          linarith
    exact ((summable_nat_add_iff 1).mpr hsum_pos).tsum_le_of_sum_range_le fun N => by
      have h := htel N
      split_ifs at h with hN
      · linarith
      · linarith [show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  have hf_sum : Summable (fun k : ℤ => (1 + (f - (k : ℝ)) ^ 2)⁻¹) ∧
      ∑' k : ℤ, (1 + (f - (k : ℝ)) ^ 2)⁻¹ ≤ 6 := by
    have hnat_tail : ∀ m : ℕ, (1 + (f - ((m + 2 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
        (1 + ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun m =>
      inv_anti₀ (by positivity) (by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - f := by push_cast; linarith
        nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity])
    have hneg_tail : ∀ m : ℕ, (1 + (f - ((-(m + 1 : ℕ) : ℤ) : ℝ)) ^ 2)⁻¹ ≤
        (1 + ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun m =>
      inv_anti₀ (by positivity) (by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ f + ((m + 1 : ℕ) : ℝ) := by linarith
        simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
        nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity])
    have htail_pos_s : Summable (fun m : ℕ => (1 + ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hsum_pos
    have hnat2 : Summable (fun m : ℕ => (1 + (f - ((m + 2 : ℕ) : ℝ)) ^ 2)⁻¹) :=
      htail_pos_s.of_nonneg_of_le (fun _ => by positivity) hnat_tail
    have hnat : Summable (fun m : ℕ => (1 + (f - (m : ℝ)) ^ 2)⁻¹) :=
      (summable_nat_add_iff 2).mp hnat2
    have hneg1 : Summable (fun m : ℕ => (1 + (f - ((-(m + 1 : ℕ) : ℤ) : ℝ)) ^ 2)⁻¹) :=
      htail_pos_s.of_nonneg_of_le (fun _ => by positivity) hneg_tail
    have hneg : Summable (fun m : ℕ => (1 + (f - (-(m : ℤ) : ℝ)) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mp (hneg1.congr fun m => by push_cast; rfl)
    have hfull : Summable (fun k : ℤ => (1 + (f - (k : ℝ)) ^ 2)⁻¹) :=
      summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg.congr fun m => by push_cast; rfl⟩
    refine ⟨hfull, ?_⟩
    have hsplit_nat : ∑' m : ℕ, (1 + (f - (m : ℝ)) ^ 2)⁻¹ ≤ 7 / 2 := by
      rw [hnat.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hnat).tsum_eq_zero_add]
      have h0 : (1 + (f - ((0 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h1 : (1 + (f - ((1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h2 : ∑' m : ℕ, (1 + (f - ((m + 2 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 :=
        (hnat2.tsum_le_tsum hnat_tail htail_pos_s).trans hbound_pos
      have hrew : (fun m : ℕ => (1 + (f - ((m + 1 + 1 : ℕ) : ℝ)) ^ 2)⁻¹) =
          fun m : ℕ => (1 + (f - ((m + 2 : ℕ) : ℝ)) ^ 2)⁻¹ := rfl
      simpa only [zero_add, hrew] using by linarith
    have hsplit_neg : ∑' m : ℕ, (1 + (f - ((-(m + 1 : ℕ) : ℤ) : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 :=
      (hneg1.tsum_le_tsum hneg_tail htail_pos_s).trans hbound_pos
    have hpos_neg := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => (1 + (f - (k : ℝ)) ^ 2)⁻¹)
      hnat (hneg1.congr fun m => by push_cast; rfl)
    rw [show (∑' k : ℤ, (1 + (f - (k : ℝ)) ^ 2)⁻¹) =
        (∑' m : ℕ, (1 + (f - (m : ℝ)) ^ 2)⁻¹) +
          ∑' m : ℕ, (1 + (f - ((-(m + 1 : ℕ) : ℤ) : ℝ)) ^ 2)⁻¹ by
      simpa using hpos_neg]
    linarith
  rw [hshift]
  exact ⟨(Equiv.subRight ⌊x⌋).summable_iff.mpr hf_sum.1,
    by rw [(Equiv.subRight ⌊x⌋).tsum_eq (fun k => (1 + (f - (k : ℝ)) ^ 2)⁻¹)]; exact hf_sum.2⟩

/-- One-dimensional Poisson summation formula for compactly supported `C²` functions:
`∑' k : ℤ, g k * e^{2π i k y} = ∑' n : ℤ, invFourier1 g (y - n)`. -/
theorem poisson_sum_1d {g : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ (2 : ℕ) g) (hsupp : ∀ s : ℝ, R ≤ |s| → g s = 0) (y : ℝ) :
    ∑' k : ℤ, g (k : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * y : ℝ) : ℂ)) =
      ∑' n : ℤ, invFourier1 g (y - (n : ℝ)) := by
  let f : ℝ → ℂ := fun s => g s * Complex.exp (2 * Real.pi * Complex.I * ((s * y : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    refine hg.continuous.mul ?_
    change Continuous fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((s * y : ℝ) : ℂ))
    fun_prop
  have hf_decay : f =O[cocompact ℝ] fun s : ℝ => |s| ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have hmem : (Icc (-R) R)ᶜ ∈ cocompact ℝ :=
      isCompact_Icc.compl_mem_cocompact
    filter_upwards [hmem] with s hs
    have habs : R ≤ |s| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hs
      rcases hs with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [f, hsupp s habs]
  have hFf_eq : ∀ n : ℤ, 𝓕 f (n : ℝ) = invFourier1 g (y - (n : ℝ)) := by
    intro n
    rw [Real.fourier_eq']
    unfold invFourier1
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only [f, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; simp only [conj_trivial]; push_cast; ring
  have hFf_sum : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) := by
    let C : ℝ := ∫ s in Icc (-(R + 1)) (R + 1), ‖diffOp1 g s‖
    have hdom := (tsum_inv_one_add_sub_int_sq_le y).1.mul_left C
    refine Summable.of_norm_bounded hdom fun n => ?_
    rw [hFf_eq n]
    exact norm_invFourier1_le hR hg hsupp (y - (n : ℝ))
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hf_cont one_lt_two hf_decay hFf_sum 0
  have hL : (∑' k : ℤ, f (0 + (k : ℝ))) =
      ∑' k : ℤ, g (k : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * y : ℝ) : ℂ)) := by
    simp [f]
  have hR' : (∑' n : ℤ, 𝓕 f (n : ℝ) * fourier n ((0 : ℝ) : UnitAddCircle)) =
      ∑' n : ℤ, invFourier1 g (y - (n : ℝ)) :=
    tsum_congr fun n => by rw [show fourier n ((0 : ℝ) : UnitAddCircle) = 1 by simp, mul_one, hFf_eq n]
  rw [← hL, hps, hR']

/-! ## `d`-Dimensional Inverse Fourier Transform, Rapid Decay, and Poisson Summation -/

/-- `d`-dimensional inverse Fourier transform `ǧ(z) = ∫ ξ : Fin d → ℝ, g ξ * e^{2π i ξ · z} dξ`. -/
def invFourierD {d : ℕ} (g : (Fin d → ℝ) → ℂ) (z : Fin d → ℝ) : ℂ :=
  ∫ ξ : Fin d → ℝ,
    g ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, ξ i * z i : ℝ) : ℂ))

/-- Coordinate partial derivative `∂_i g(ξ) = Dg(ξ)(e_i)` on `Fin d → ℝ`. -/
def coordDeriv {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  fderiv ℝ g ξ (Pi.single i 1)

/-- Coordinate elliptic differential operator `(1 - (2π)⁻² ∂_i²) g` on `Fin d → ℝ`. -/
def coordDiffOp {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  g ξ - (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * coordDeriv i (coordDeriv i g) ξ

theorem contDiff_coordDeriv {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv i g) := by
  have hfderiv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
    contDiff_infty.mpr fun k =>
      hg.fderiv_right (m := (k : ℕ∞)) (by
        rw [← WithTop.coe_one, ← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top)
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))).contDiff.comp hfderiv

theorem contDiff_coordDiffOp {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (coordDiffOp i g) :=
  hg.sub (contDiff_const.mul (contDiff_coordDeriv i (contDiff_coordDeriv i hg)))

theorem coordDeriv_eq_zero_outside {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℂ} {R : ℝ}
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ j : Fin d, R < |ξ j|) → g ξ = 0)
    {ξ : Fin d → ℝ} (hξ : ∃ j : Fin d, R < |ξ j|) :
    coordDeriv i g ξ = 0 := by
  have hev : g =ᶠ[𝓝 ξ] fun _ => 0 := by
    obtain ⟨j, hj⟩ := hξ
    have hopen : IsOpen {η : Fin d → ℝ | R < |η j|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply j))
    exact Filter.eventually_of_mem (hopen.mem_nhds hj) fun η hη => hsupp η ⟨j, hη⟩
  simp [coordDeriv, hev.fderiv_eq]

theorem coordDiffOp_eq_zero_outside {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℂ} {R : ℝ}
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ j : Fin d, R < |ξ j|) → g ξ = 0)
    {ξ : Fin d → ℝ} (hξ : ∃ j : Fin d, R < |ξ j|) :
    coordDiffOp i g ξ = 0 := by
  have h1 := coordDeriv_eq_zero_outside i hsupp hξ
  have h2 := coordDeriv_eq_zero_outside i (fun η hη => coordDeriv_eq_zero_outside i hsupp hη) hξ
  simp [coordDiffOp, hsupp ξ hξ, h2]

theorem coordDeriv_eq_deriv_update {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ξ : Fin d → ℝ) (t : ℝ) :
    deriv (fun u : ℝ => g (Function.update ξ i u)) t = coordDeriv i g (Function.update ξ i t) := by
  have hupd : HasDerivAt (fun u : ℝ => Function.update ξ i u) (Pi.single i (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using hasDerivAt_id' t
    · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const t (ξ j)
  have hgd : HasFDerivAt g (fderiv ℝ g (Function.update ξ i t)) (Function.update ξ i t) :=
    ((hg.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hcomp : HasDerivAt (fun u : ℝ => g (Function.update ξ i u))
      (fderiv ℝ g (Function.update ξ i t) (Pi.single i (1 : ℝ))) t :=
    hgd.comp_hasDerivAt t hupd
  exact hcomp.deriv

theorem invFourierD_coordDiffOp {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ j : Fin d, R < |ξ j|) → g ξ = 0)
    (z : Fin d → ℝ) :
    invFourierD (coordDiffOp i g) z = ((1 + z i ^ 2 : ℝ) : ℂ) * invFourierD g z := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hsupp_box : ∀ (h : (Fin (m + 1) → ℝ) → ℂ),
        (∀ ξ, (∃ j, R < |ξ j|) → h ξ = 0) →
        ContDiff ℝ (⊤ : ℕ∞) h →
        Integrable (fun ξ : Fin (m + 1) → ℝ =>
          h ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ j, ξ j * z j : ℝ) : ℂ))) volume := by
      intro h hh hcd
      have hcb : IsCompact (Set.pi univ fun _ : Fin (m + 1) => Icc (-(R + 1)) (R + 1)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      refine (Continuous.integrable_of_hasCompactSupport ?_ ?_)
      · refine hcd.continuous.mul ?_
        change Continuous fun ξ : Fin (m + 1) → ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j, ξ j * z j : ℝ) : ℂ))
        fun_prop
      · refine HasCompactSupport.of_support_subset_isCompact hcb fun ξ hξ => ?_
        intro j _
        by_contra hnot
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have habs : R < |ξ j| := by
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hξ (by simp [hh ξ ⟨j, habs⟩])
    have hint_L := hsupp_box (coordDiffOp i g) (fun _ h => coordDiffOp_eq_zero_outside i hsupp h)
      (contDiff_coordDiffOp i hg)
    have hint_R := hsupp_box g hsupp hg
    have hsplit_sum : ∀ (t : ℝ) (η : Fin m → ℝ),
        (∑ j : Fin (m + 1), e.symm (t, η) j * z j) =
          t * z i + ∑ k : Fin m, η k * z (i.succAbove k) := by
      intro t η
      rw [Fin.sum_univ_succAbove _ i]
      simp [e, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hrewrite : ∀ (h : (Fin (m + 1) → ℝ) → ℂ),
        Integrable (fun ξ : Fin (m + 1) → ℝ =>
          h ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ j, ξ j * z j : ℝ) : ℂ))) volume →
        invFourierD h z =
          ∫ η : Fin m → ℝ,
            Complex.exp (2 * Real.pi * Complex.I * ((∑ k : Fin m, η k * z (i.succAbove k) : ℝ) : ℂ)) *
              invFourier1 (fun t => h (e.symm (t, η))) (z i) := by
      intro h hh
      unfold invFourierD
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
      have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          h (e.symm p) *
            Complex.exp (2 * Real.pi * Complex.I * ((∑ j, e.symm p j * z j : ℝ) : ℂ))) volume :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hh
      rw [show (∫ p : ℝ × (Fin m → ℝ),
            h (e.symm p) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j, e.symm p j * z j : ℝ) : ℂ))) =
          ∫ p : ℝ × (Fin m → ℝ),
            h (e.symm p) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j, e.symm p j * z j : ℝ) : ℂ))
              ∂(volume.prod volume) from rfl,
          MeasureTheory.integral_prod_symm _ hint_prod]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun η => ?_)
      dsimp only
      unfold invFourier1
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [hsplit_sum t η, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    rw [hrewrite (coordDiffOp i g) hint_L, hrewrite g hint_R, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun η => ?_)
    let slice : ℝ → ℂ := fun t => g (e.symm (t, η))
    have hslice_cd : ContDiff ℝ (2 : ℕ) slice := by
      have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => e.symm (t, η)) := by
        rw [contDiff_pi]
        intro j
        by_cases hj : j = i
        · subst hj
          have : (fun t : ℝ => e.symm (t, η) j) = fun t => t := by
            funext t; simp [e]
          rw [this]; exact contDiff_id
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          have : (fun t : ℝ => e.symm (t, η) (i.succAbove k)) = fun _ => η k := by
            funext t; simp [e]
          rw [this]; exact contDiff_const
      exact (hg.comp hmap).of_le (by simp)
    have hslice_supp : ∀ t : ℝ, R + 1 ≤ |t| → slice t = 0 := fun t ht =>
      hsupp (e.symm (t, η)) ⟨i, by simp [e]; linarith⟩
    have hslice_eq : (fun t => coordDiffOp i g (e.symm (t, η))) = diffOp1 slice := by
      funext t
      have hupd : ∀ u : ℝ, Function.update (e.symm (t, η)) i u = e.symm (u, η) := by
        intro u; funext j
        by_cases hj : j = i
        · subst hj; simp [e]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [e, Fin.succAbove_ne]
      have hd1 : ∀ u : ℝ, deriv slice u = coordDeriv i g (e.symm (u, η)) := by
        intro u
        have heq := coordDeriv_eq_deriv_update i hg (e.symm (t, η)) u
        simp_rw [hupd] at heq
        exact heq
      have hd2 : deriv (deriv slice) t = coordDeriv i (coordDeriv i g) (e.symm (t, η)) := by
        have hfun : deriv slice = fun u => coordDeriv i g (Function.update (e.symm (t, η)) i u) := by
          funext u; rw [hd1 u, hupd u]
        rw [hfun]
        simpa [hupd t] using coordDeriv_eq_deriv_update i (contDiff_coordDeriv i hg) (e.symm (t, η)) t
      simp [coordDiffOp, diffOp1, slice, hd2]
    dsimp only
    rw [hslice_eq, invFourier1_diffOp1 (by linarith) hslice_cd hslice_supp (z i)]
    ring

/-- Coordinate-factorized rapid decay of the inverse Fourier transform of any compactly supported
smooth function `g : (Fin d → ℝ) → ℂ`:
`‖ǧ(z)‖ ≤ C * ∏ i : Fin d, (1 + z i ^ 2)⁻¹`. -/
theorem exists_invFourierD_prod_decay {d : ℕ} {g : (Fin d → ℝ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ j : Fin d, R < |ξ j|) → g ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin d → ℝ,
      ‖invFourierD g z‖ ≤ C * ∏ i : Fin d, (1 + z i ^ 2)⁻¹ := by
  have hind : ∀ S : Finset (Fin d),
      ∃ h : (Fin d → ℝ) → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) h ∧
        (∀ ξ, (∃ j, R < |ξ j|) → h ξ = 0) ∧
        ∀ z, (∏ i ∈ S, ((1 + z i ^ 2 : ℝ) : ℂ)) * invFourierD g z = invFourierD h z := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨g, hg, hsupp, fun _ => by simp⟩
    | @insert i S hi ih =>
      obtain ⟨h, hh_cd, hh_supp, hh_eq⟩ := ih
      refine ⟨coordDiffOp i h, contDiff_coordDiffOp i hh_cd,
        fun _ hξ => coordDiffOp_eq_zero_outside i hh_supp hξ, fun z => ?_⟩
      rw [Finset.prod_insert hi, mul_assoc, hh_eq z,
          ← invFourierD_coordDiffOp i hR hh_cd hh_supp z]
  obtain ⟨h, hh_cd, hh_supp, hh_eq⟩ := hind Finset.univ
  let C : ℝ := ∫ ξ : Fin d → ℝ, ‖h ξ‖
  have hC_nn : 0 ≤ C := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine ⟨C, hC_nn, fun z => ?_⟩
  have hnorm_h : ‖invFourierD h z‖ ≤ C := by
    calc ‖invFourierD h z‖
        ≤ ∫ ξ : Fin d → ℝ,
            ‖h ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ i, ξ i * z i : ℝ) : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = C := MeasureTheory.integral_congr_ae (ae_of_all _ fun ξ => by
            dsimp only; rw [norm_mul, norm_exp_two_pi_I, mul_one])
  rw [← hh_eq z, norm_mul, norm_prod] at hnorm_h
  have hprod_eq : ∏ i : Fin d, ‖((1 + z i ^ 2 : ℝ) : ℂ)‖ = ∏ i : Fin d, (1 + z i ^ 2) :=
    Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hprod_eq] at hnorm_h
  have hprod_pos : 0 < ∏ i : Fin d, (1 + z i ^ 2) := Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib]
  exact (le_mul_inv_iff₀ hprod_pos).mpr (by linarith)

/-- `d`-dimensional Poisson summation formula for smooth compactly supported functions
`g : (Fin d → ℝ) → ℂ`, proved by induction on `d` from `poisson_sum_1d`. -/
theorem poisson_sum_d : ∀ {d : ℕ} {g : (Fin d → ℝ) → ℂ} {R : ℝ} (_hR : 0 < R)
    (_hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (_hsupp : ∀ ξ : Fin d → ℝ, (∃ j : Fin d, R < |ξ j|) → g ξ = 0)
    (y : Fin d → ℝ),
    ∑' k : Fin d → ℤ,
        g (fun i => (k i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (k i : ℝ) * y i : ℝ) : ℂ)) =
      ∑' n : Fin d → ℤ, invFourierD g (fun i => y i - (n i : ℝ))
  | 0, g, _, _, _, _, y => by
    unfold invFourierD
    have hL : (∑' k : Fin 0 → ℤ,
        g (fun i => (k i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin 0, (k i : ℝ) * y i : ℝ) : ℂ))) =
        g Fin.elim0 := by
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      exact congr_arg g (funext fun i => Fin.elim0 i)
    have hR : (∑' n : Fin 0 → ℤ,
        ∫ ξ : Fin 0 → ℝ, g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin 0, ξ i * (y i - (n i : ℝ)) : ℝ) : ℂ))) =
        g Fin.elim0 := by
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      have hvol : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
        simp [Measure.real, volume_pi]
      have hconst : ∀ (n₀ : Fin 0 → ℤ) (ξ : Fin 0 → ℝ),
          g ξ * Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 0, ξ i * (y i - (n₀ i : ℝ)) : ℝ) : ℂ)) =
          g Fin.elim0 := fun _ ξ => by
        rw [show ξ = Fin.elim0 from funext fun i => Fin.elim0 i]
        simp [Finset.univ_eq_empty]
      simp_rw [hconst]
      rw [MeasureTheory.integral_const, hvol, one_smul]
    rw [hL, hR]
  | m + 1, g, R, hR, hg, hsupp, y => by
    let eI : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) :=
      (Fin.consEquiv (fun _ : Fin (m + 1) => ℤ))
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving eR volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let y₀ : ℝ := y 0
    let y' : Fin m → ℝ := fun k => y k.succ
    -- Define the 1D Fourier transform in coordinate `0` for each fixed `n₀ : ℤ`.
    let g_slice : ℤ → (Fin m → ℝ) → ℂ := fun n₀ η =>
      invFourier1 (fun t => g (Fin.cons t η)) (y₀ - (n₀ : ℝ))
    obtain ⟨Cg, hCg_nn, hCg⟩ := exists_invFourierD_prod_decay hR hg hsupp
    have hsum_R : Summable (fun n : Fin (m + 1) → ℤ =>
        invFourierD g (fun i => y i - (n i : ℝ))) := by
      have hdom : Summable (fun n : Fin (m + 1) → ℤ =>
          Cg * ∏ i : Fin (m + 1), (1 + (y i - (n i : ℝ)) ^ 2)⁻¹) := by
        have h1 : ∀ i : Fin (m + 1), Summable (fun k : ℤ => (1 + (y i - (k : ℝ)) ^ 2)⁻¹) :=
          fun i => (tsum_inv_one_add_sub_int_sq_le (y i)).1
        refine (summable_of_sum_le (c := ∏ i : Fin (m + 1), ∑' k : ℤ, (1 + (y i - (k : ℝ)) ^ 2)⁻¹)
          (fun _ => Finset.prod_nonneg fun _ _ => by positivity) ?_).mul_left Cg
        exact sum_pi_prod_le
          (fun i k => (1 + (y i - (k : ℝ)) ^ 2)⁻¹) (fun _ _ => by positivity) h1
      exact Summable.of_norm_bounded hdom fun n => hCg _
    have hsum_L : Summable (fun k : Fin (m + 1) → ℤ =>
        g (fun i => (k i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * y i : ℝ) : ℂ))) := by
      refine summable_of_ne_finset_zero (s := freqCube (m + 1) ⌈R⌉₊) fun k hk => ?_
      rw [mem_freqCube_iff] at hk; push Not at hk
      obtain ⟨j, hj⟩ := hk
      have habs : R < |(k j : ℝ)| := by
        have h1 : (⌈R⌉₊ : ℝ) < |(k j : ℝ)| := by exact_mod_cast hj
        linarith [Nat.le_ceil R]
      rw [hsupp (fun i => (k i : ℝ)) ⟨j, habs⟩, zero_mul]
    -- Rewrite LHS as sum over `k' ∈ freqCube m ⌈R⌉₊` then `k₀ ∈ ℤ`.
    have hLHS : ∑' k : Fin (m + 1) → ℤ,
        g (fun i => (k i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * y i : ℝ) : ℂ)) =
        ∑ k' ∈ freqCube m ⌈R⌉₊,
          (∑' k₀ : ℤ, g (Fin.cons (k₀ : ℝ) (fun j => (k' j : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin m, (k' j : ℝ) * y' j : ℝ) : ℂ)) := by
      rw [← eI.tsum_eq]
      have hpair : Summable (fun p : ℤ × (Fin m → ℤ) =>
          g (fun i => (eI p i : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (eI p i : ℝ) * y i : ℝ) : ℂ))) :=
        eI.summable_iff.mpr hsum_L
      have hpair_sw : Summable (Function.uncurry fun k' k₀ =>
          g (fun i => (eI (k₀, k') i : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (eI (k₀, k') i : ℝ) * y i : ℝ) : ℂ))) :=
        (Equiv.prodComm (Fin m → ℤ) ℤ).summable_iff.mpr hpair
      rw [hpair.tsum_prod' (fun _ => hpair.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
      rw [hpair_sw.tsum_comm]
      have hfin : ∑' k' : Fin m → ℤ, ∑' k₀ : ℤ,
            g (fun i => (eI (k₀, k') i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (eI (k₀, k') i : ℝ) * y i : ℝ) : ℂ)) =
          ∑ k' ∈ freqCube m ⌈R⌉₊, ∑' k₀ : ℤ,
            g (fun i => (eI (k₀, k') i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (eI (k₀, k') i : ℝ) * y i : ℝ) : ℂ)) := by
        refine tsum_eq_sum fun k' hk' => ?_
        rw [mem_freqCube_iff] at hk'; push Not at hk'
        obtain ⟨j, hj⟩ := hk'
        have habs : R < |(k' j : ℝ)| := by
          have : (⌈R⌉₊ : ℝ) < |(k' j : ℝ)| := by exact_mod_cast hj
          linarith [Nat.le_ceil R]
        calc (∑' k₀ : ℤ,
                (g fun i => ((eI (k₀, k') i : ℤ) : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ i, ((eI (k₀, k') i : ℤ) : ℝ) * y i : ℝ) : ℂ)))
            = ∑' _k₀ : ℤ, (0 : ℂ) := tsum_congr fun k₀ => by
                have hcons : (fun i : Fin (m + 1) => ((eI (k₀, k') i : ℤ) : ℝ)) =
                    Fin.cons (α := fun _ => ℝ) (k₀ : ℝ) (fun j => (k' j : ℝ)) := by
                  funext i; refine Fin.cases ?_ ?_ i <;> simp [eI]
                rw [hcons, hsupp _ ⟨j.succ, by simpa using habs⟩, zero_mul]
          _ = 0 := tsum_zero
      rw [hfin]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun k₀ => ?_
      have hcons : (fun i : Fin (m + 1) => (eI (k₀, k') i : ℝ)) =
          Fin.cons (k₀ : ℝ) (fun j => (k' j : ℝ)) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [eI]
      have hsum_eq : (∑ i : Fin (m + 1), (eI (k₀, k') i : ℝ) * y i) =
          (k₀ : ℝ) * y₀ + ∑ j : Fin m, (k' j : ℝ) * y' j := by
        rw [Fin.sum_univ_succ]; simp [eI, y₀, y']
      rw [hcons, hsum_eq, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    -- Apply 1D Poisson summation to each `k'`.
    have hstep1 : ∀ k' ∈ freqCube m ⌈R⌉₊,
        (∑' k₀ : ℤ, g (Fin.cons (k₀ : ℝ) (fun j => (k' j : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ))) =
          ∑' n₀ : ℤ, g_slice n₀ (fun j => (k' j : ℝ)) := by
      intro k' _
      have hcd : ContDiff ℝ (2 : ℕ) (fun t : ℝ => g (Fin.cons (α := fun _ => ℝ) t (fun j => (k' j : ℝ)))) := by
        have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Fin.cons (α := fun _ => ℝ) t (fun j => (k' j : ℝ))) := by
          rw [contDiff_pi]; intro i
          refine Fin.cases ?_ ?_ i
          · exact contDiff_id
          · intro j; exact contDiff_const
        exact (hg.comp hmap).of_le (by simp)
      have hsp : ∀ t : ℝ, R + 1 ≤ |t| → g (Fin.cons (α := fun _ => ℝ) t (fun j => (k' j : ℝ))) = 0 := fun t ht =>
        hsupp (Fin.cons (α := fun _ => ℝ) t (fun j => (k' j : ℝ))) ⟨0, by simpa using by linarith⟩
      exact poisson_sum_1d (by linarith) hcd hsp y₀
    -- Show `g_slice n₀` is smooth, compactly supported, and summable in `n₀`.
    have hg_slice_cd : ∀ n₀ : ℤ, ContDiff ℝ (⊤ : ℕ∞) (g_slice n₀) := by
      intro n₀
      let a : ℝ := -(R + 1)
      let b : ℝ := R + 1
      have hcompact : ∀ η : Fin m → ℝ, g_slice n₀ η =
          ∫ t in Icc a b, g (Fin.cons t η) *
            Complex.exp (2 * Real.pi * Complex.I * ((t * (y₀ - (n₀ : ℝ)) : ℝ) : ℂ)) := by
        intro η; unfold g_slice invFourier1
        rw [← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; funext t
        by_cases ht : t ∈ Icc a b
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          have habs : R < |t| := by
            simp only [mem_Icc, not_and_or, not_le] at ht
            rcases ht with h1 | h2
            · rw [abs_of_neg (by dsimp [a] at h1; linarith)]; dsimp [a] at h1; linarith
            · rw [abs_of_pos (by dsimp [b] at h2; linarith)]; dsimp [b] at h2; linarith
          change g (Fin.cons (α := fun _ => ℝ) t η) *
            Complex.exp (2 * Real.pi * Complex.I * ((t * (y₀ - (n₀ : ℝ)) : ℝ) : ℂ)) = 0
          rw [hsupp (Fin.cons (α := fun _ => ℝ) t η) ⟨0, by simpa using habs⟩, zero_mul]
      have hfun_eq : g_slice n₀ = fun η =>
          ∫ t in Icc a b, g (Fin.cons (α := fun _ => ℝ) t η) *
            Complex.exp (2 * Real.pi * Complex.I * ((t * (y₀ - (n₀ : ℝ)) : ℝ) : ℂ)) :=
        funext hcompact
      rw [hfun_eq]
      have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin m → ℝ) × ℝ =>
          g (Fin.cons (α := fun _ => ℝ) p.2 p.1) *
            Complex.exp (2 * Real.pi * Complex.I * ((p.2 * (y₀ - (n₀ : ℝ)) : ℝ) : ℂ))) := by
        have hcons_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin m → ℝ) × ℝ =>
            Fin.cons (α := fun _ => ℝ) p.2 p.1) := by
          rw [contDiff_pi]; intro i
          refine Fin.cases ?_ ?_ i
          · exact contDiff_snd
          · intro j; exact contDiff_pi.mp contDiff_fst j
        have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin m → ℝ) × ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * ((p.2 * (y₀ - (n₀ : ℝ)) : ℝ) : ℂ))) :=
          Complex.contDiff_exp.comp (contDiff_const.mul
            (Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul contDiff_const)))
        exact (hg.comp hcons_cd).mul hexp_cd
      have hcb_set : IsCompact (Icc a b) := isCompact_Icc
      exact contDiff_integral_of_compact hF_cd hcb_set
    have hg_slice_supp : ∀ n₀ : ℤ, ∀ η : Fin m → ℝ, (∃ j : Fin m, R < |η j|) → g_slice n₀ η = 0 := by
      intro n₀ η ⟨j, hj⟩
      simp [g_slice, invFourier1,
        hsupp (Fin.cons (α := fun _ => ℝ) _ η) ⟨j.succ, by simpa using hj⟩]
    have hg_slice_sum : ∀ η : Fin m → ℝ, Summable (fun n₀ : ℤ => g_slice n₀ η) := by
      intro η
      have hcd : ContDiff ℝ (2 : ℕ) (fun t : ℝ => g (Fin.cons (α := fun _ => ℝ) t η)) := by
        have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Fin.cons (α := fun _ => ℝ) t η) := by
          rw [contDiff_pi]; intro i
          refine Fin.cases contDiff_id (fun _ => contDiff_const) i
        exact (hg.comp hmap).of_le (by simp)
      have hsp : ∀ t : ℝ, R + 1 ≤ |t| → g (Fin.cons t η) = 0 := fun t ht =>
        hsupp _ ⟨0, by simpa using by linarith⟩
      let C := ∫ s in Icc (-(R + 2)) (R + 2), ‖diffOp1 (fun t => g (Fin.cons t η)) s‖
      refine Summable.of_norm_bounded ((tsum_inv_one_add_sub_int_sq_le y₀).1.mul_left C) fun n₀ => ?_
      simpa only [show R + 1 + 1 = R + 2 by ring] using
        norm_invFourier1_le (R := R + 1) (by linarith) hcd hsp (y₀ - (n₀ : ℝ))
    -- Swap finite sum over `k'` with `∑' n₀`, apply IH in dimension `m`, and apply Fubini!
    rw [hLHS]
    calc ∑ k' ∈ freqCube m ⌈R⌉₊,
            (∑' k₀ : ℤ, g (Fin.cons (k₀ : ℝ) (fun j => (k' j : ℝ))) *
                Complex.exp (2 * Real.pi * Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin m, (k' j : ℝ) * y' j : ℝ) : ℂ))
        = ∑ k' ∈ freqCube m ⌈R⌉₊,
            ∑' n₀ : ℤ, g_slice n₀ (fun j => (k' j : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin m, (k' j : ℝ) * y' j : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun k' hk' => ?_
          rw [hstep1 k' hk', ← tsum_mul_right]
      _ = ∑' n₀ : ℤ, ∑ k' ∈ freqCube m ⌈R⌉₊,
            g_slice n₀ (fun j => (k' j : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin m, (k' j : ℝ) * y' j : ℝ) : ℂ)) := by
          exact (Summable.tsum_finsetSum fun k' _ =>
            (hg_slice_sum _).mul_right _).symm
      _ = ∑' n₀ : ℤ, ∑' k' : Fin m → ℤ,
            g_slice n₀ (fun j => (k' j : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin m, (k' j : ℝ) * y' j : ℝ) : ℂ)) := by
          refine tsum_congr fun n₀ => (tsum_eq_sum fun k' hk' => ?_).symm
          rw [mem_freqCube_iff] at hk'; push Not at hk'
          obtain ⟨j, hj⟩ := hk'
          have habs : R < |(k' j : ℝ)| := by
            have : (⌈R⌉₊ : ℝ) < |(k' j : ℝ)| := by exact_mod_cast hj
            linarith [Nat.le_ceil R]
          rw [hg_slice_supp n₀ (fun j => (k' j : ℝ)) ⟨j, habs⟩, zero_mul]
      _ = ∑' n₀ : ℤ, ∑' n' : Fin m → ℤ,
            invFourierD (g_slice n₀) (fun j => y' j - (n' j : ℝ)) := by
          refine tsum_congr fun n₀ => poisson_sum_d hR (hg_slice_cd n₀) (hg_slice_supp n₀) y'
      _ = ∑' n₀ : ℤ, ∑' n' : Fin m → ℤ,
            invFourierD g (fun i => y i - (eI (n₀, n') i : ℝ)) := by
          refine tsum_congr fun n₀ => tsum_congr fun n' => ?_
          unfold invFourierD
          rw [← hmp.symm.integral_comp eR.symm.measurableEmbedding]
          have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
              g (eR.symm p) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ i, eR.symm p i * (y i - (eI (n₀, n') i : ℝ)) : ℝ) : ℂ))) volume := by
            have hcb : IsCompact (Set.pi univ fun _ : Fin (m + 1) => Icc (-(R + 1)) (R + 1)) :=
              isCompact_univ_pi fun _ => isCompact_Icc
            have hbase : Integrable (fun ξ : Fin (m + 1) → ℝ =>
                g ξ * Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ i, ξ i * (y i - (eI (n₀, n') i : ℝ)) : ℝ) : ℂ))) volume := by
              refine Continuous.integrable_of_hasCompactSupport ?_ ?_
              · refine hg.continuous.mul ?_
                change Continuous fun ξ : Fin (m + 1) → ℝ =>
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ i, ξ i * (y i - (eI (n₀, n') i : ℝ)) : ℝ) : ℂ))
                fun_prop
              · refine HasCompactSupport.of_support_subset_isCompact hcb fun ξ hξ j _ => ?_
                by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
                have habs : R < |ξ j| := by
                  rcases hnot with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                exact hξ (by simp [hsupp ξ ⟨j, habs⟩])
            exact (hmp.symm.integrable_comp_emb eR.symm.measurableEmbedding).mpr hbase
          rw [show (∫ p : ℝ × (Fin m → ℝ),
                g (eR.symm p) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ i, eR.symm p i * (y i - (eI (n₀, n') i : ℝ)) : ℝ) : ℂ))) =
              ∫ p : ℝ × (Fin m → ℝ),
                g (eR.symm p) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ i, eR.symm p i * (y i - (eI (n₀, n') i : ℝ)) : ℝ) : ℂ))
                  ∂(volume.prod volume) from rfl,
              MeasureTheory.integral_prod_symm _ hint_p]
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun η => ?_)
          dsimp only [g_slice, invFourier1]
          rw [← MeasureTheory.integral_mul_const]
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
          have hcons : eR.symm (t, η) = Fin.cons (α := fun _ => ℝ) t η := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp [eR]
          have hsum_eq :
              (∑ i : Fin (m + 1), Fin.cons (α := fun _ => ℝ) t η i * (y i - (eI (n₀, n') i : ℝ))) =
                t * (y₀ - (n₀ : ℝ)) + ∑ j : Fin m, η j * (y' j - (n' j : ℝ)) := by
            rw [Fin.sum_univ_succ]; simp [eI, y₀, y']
          dsimp only
          rw [hcons, hsum_eq, Complex.ofReal_add, mul_add, Complex.exp_add]
          ring
      _ = ∑' n : Fin (m + 1) → ℤ, invFourierD g (fun i => y i - (n i : ℝ)) := by
          have hpair : Summable (fun p : ℤ × (Fin m → ℤ) =>
              invFourierD g (fun i => y i - (eI p i : ℝ))) :=
            eI.summable_iff.mpr hsum_R
          rw [← hpair.tsum_prod' (fun n₀ => hpair.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
          exact eI.tsum_eq (fun n : Fin (m + 1) → ℤ => invFourierD g (fun i => y i - (n i : ℝ)))

/-! ## Periodic Dyadic Kernels and Uniform `L^r(𝕋^d)` Bounds (`1 ≤ r ≤ ∞`) -/

/-- Periodic convolution kernel `K_j(y) = ∑_k σ(2⁻ʲ k) e^{2π i k · y}` on `UnitAddTorus (Fin d)`
associated to a compactly supported smooth symbol `σ : Space d → ℂ`. -/
def torusKernel {d : ℕ} (σ : Space d → ℂ) (j : ℕ) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k ∈ freqCube d (⌈(4 : ℝ)⌉₊ * 2 ^ j),
    σ ((2 : ℝ) ^ (-(j : ℤ)) • intFreq k) • UnitAddTorus.mFourier k

theorem torusKernel_eq_sum_of_support {d : ℕ} {σ : Space d → ℂ} {R : ℝ} (hR : R ≤ 4)
    (hsupp : ∀ ξ : Space d, R ≤ ‖ξ‖ → σ ξ = 0) (j : ℕ) (y : UnitAddTorus (Fin d)) :
    torusKernel σ j y =
      ∑' k : Fin d → ℤ, σ ((2 : ℝ) ^ (-(j : ℤ)) • intFreq k) * UnitAddTorus.mFourier k y := by
  have hzero : ∀ k : Fin d → ℤ, k ∉ freqCube d (4 * 2 ^ j) →
      σ ((2 : ℝ) ^ (-(j : ℤ)) • intFreq k) * UnitAddTorus.mFourier k y = 0 := by
    intro k hk
    rw [mem_freqCube_iff] at hk; push Not at hk
    obtain ⟨i, hi⟩ := hk
    have hnorm : R ≤ ‖(2 : ℝ) ^ (-(j : ℤ)) • intFreq k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (4 * 2 ^ j : ℝ) ≤ |(k i : ℝ)| := by
        have hnat : 4 * 2 ^ j ≤ (k i).natAbs := by
          have hlt : ((4 * 2 ^ j : ℕ) : ℤ) < |k i| := by exact_mod_cast hi
          rw [Int.abs_eq_natAbs] at hlt
          exact le_of_lt (Int.ofNat_lt.mp hlt)
        have hreal : ((4 * 2 ^ j : ℕ) : ℝ) ≤ ((k i).natAbs : ℝ) := Nat.cast_le.mpr hnat
        have habs : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        simpa [Nat.cast_mul, Nat.cast_pow, habs] using hreal
      have h2 : |(k i : ℝ)| ≤ ‖intFreq k‖ := by
        simpa only [Real.norm_eq_abs, intFreq_apply] using PiLp.norm_apply_le (intFreq k) i
      calc R ≤ 4 := hR
        _ = (2 : ℝ) ^ (-(j : ℤ)) * (4 * (2 : ℝ) ^ j) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(j : ℤ))) 4, mul_assoc,
                zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), mul_one]
        _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * ‖intFreq k‖ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    rw [hsupp _ hnorm, zero_mul]
  rw [tsum_eq_sum hzero]
  simp [torusKernel]

theorem mFourierCoeff_torusKernel {d : ℕ} {σ : Space d → ℂ} {R : ℝ} (hR : R ≤ 4)
    (hsupp : ∀ ξ : Space d, R ≤ ‖ξ‖ → σ ξ = 0) (j : ℕ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(torusKernel σ j)) k = σ ((2 : ℝ) ^ (-(j : ℤ)) • intFreq k) := by
  unfold torusKernel
  rw [mFourierCoeff_finset_sum_mFourier]
  split_ifs with hk
  · rfl
  · simp only [Nat.ceil_ofNat] at hk
    rw [mem_freqCube_iff] at hk; push Not at hk
    obtain ⟨i, hi⟩ := hk
    have hnorm : R ≤ ‖(2 : ℝ) ^ (-(j : ℤ)) • intFreq k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (4 * 2 ^ j : ℝ) ≤ |(k i : ℝ)| := by
        have hnat : 4 * 2 ^ j ≤ (k i).natAbs := by
          have hlt : ((4 * 2 ^ j : ℕ) : ℤ) < |k i| := by exact_mod_cast hi
          rw [Int.abs_eq_natAbs] at hlt
          exact le_of_lt (Int.ofNat_lt.mp hlt)
        have hreal : ((4 * 2 ^ j : ℕ) : ℝ) ≤ ((k i).natAbs : ℝ) := Nat.cast_le.mpr hnat
        have habs : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        simpa [Nat.cast_mul, Nat.cast_pow, habs] using hreal
      have h2 : |(k i : ℝ)| ≤ ‖intFreq k‖ := by
        simpa only [Real.norm_eq_abs, intFreq_apply] using PiLp.norm_apply_le (intFreq k) i
      calc R ≤ 4 := hR
        _ = (2 : ℝ) ^ (-(j : ℤ)) * (4 * (2 : ℝ) ^ j) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(j : ℤ))) 4, mul_assoc,
                zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), mul_one]
        _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * ‖intFreq k‖ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    exact (hsupp _ hnorm).symm

/-- `d`-dimensional Poisson summation representation of `torusKernel σ j`. -/
theorem torusKernel_poisson_d {d : ℕ} {σ : Space d → ℂ} {R : ℝ} (hR : 0 < R) (hR4 : R ≤ 4)
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hsupp : ∀ ξ : Space d, R ≤ ‖ξ‖ → σ ξ = 0)
    (j : ℕ) (y : Fin d → ℝ) :
    torusKernel σ j (fun i => (y i : UnitAddCircle)) =
      ∑' n : Fin d → ℤ,
        ((2 : ℝ) ^ (j * d) : ℂ) *
          invFourierD (fun ξ => σ (WithLp.toLp 2 ξ))
            (fun i => (2 : ℝ) ^ j * (y i - (n i : ℝ))) := by
  let g : (Fin d → ℝ) → ℂ := fun ξ => σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 ξ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    hσ.comp ((contDiff_const_smul _).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff))
  have hg_supp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, R * (2 : ℝ) ^ j < |ξ i|) → g ξ = 0 := by
    intro ξ ⟨i, hi⟩
    apply hsupp
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcoord : |ξ i| ≤ ‖WithLp.toLp 2 ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ξ) i
    calc R = (2 : ℝ) ^ (-(j : ℤ)) * (R * (2 : ℝ) ^ j) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(j : ℤ))) R, mul_assoc,
                zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * ‖WithLp.toLp 2 ξ‖ :=
          mul_le_mul_of_nonneg_left (hi.le.trans hcoord) (by positivity)
  have hps := poisson_sum_d (by positivity : 0 < R * (2 : ℝ) ^ j) hg_cd hg_supp y
  rw [torusKernel_eq_sum_of_support hR4 hsupp]
  have hL : (∑' k : Fin d → ℤ,
      σ ((2 : ℝ) ^ (-(j : ℤ)) • intFreq k) *
        UnitAddTorus.mFourier k (fun i => (y i : UnitAddCircle))) =
      ∑' k : Fin d → ℤ, g (fun i => (k i : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (k i : ℝ) * y i : ℝ) : ℂ)) := by
    refine tsum_congr fun k => ?_
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one,
      div_one, ← Complex.exp_sum]
    congr 1; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hps]
  refine tsum_congr fun n => ?_
  unfold invFourierD
  let c : ℝ := (2 : ℝ) ^ j
  have hc : 0 < c := by positivity
  have hch := Measure.integral_comp_smul volume
    (fun η : Fin d → ℝ => σ (WithLp.toLp 2 η) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i : Fin d, η i * (c * (y i - (n i : ℝ))) : ℝ) : ℂ))) (c⁻¹)
  have hfin : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos hc d)] at hch
  have hEq : (fun ξ : Fin d → ℝ =>
      g ξ * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i : Fin d, ξ i * (y i - (n i : ℝ)) : ℝ) : ℂ))) =
      fun ξ => σ (WithLp.toLp 2 (c⁻¹ • ξ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin d, (c⁻¹ • ξ) i * (c * (y i - (n i : ℝ))) : ℝ) : ℂ)) := by
    funext ξ
    have hsm : (2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 ξ = WithLp.toLp 2 (c⁻¹ • ξ) := by
      ext i; simp [c, zpow_neg, zpow_natCast]
    have hsum : (∑ i : Fin d, (c⁻¹ • ξ) i * (c * (y i - (n i : ℝ)))) =
        ∑ i : Fin d, ξ i * (y i - (n i : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']
    rw [show g ξ = σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 ξ) from rfl, hsm, hsum]
  rw [hEq, hch]
  simp only [c, ← pow_mul, mul_comm j d, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat]

private theorem lintegral_inv_one_add_sq_le :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) ≤ ENNReal.ofReal 6 := by
  have hsplit : (univ : Set ℝ) = Iic (-1) ∪ Ioc (-1) 1 ∪ Ioi 1 := by
    ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
    by_cases h1 : t ≤ -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 1
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  have hmid : ∫⁻ t in Ioc (-1 : ℝ) 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹) ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ t in Ioc (-1 : ℝ) 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹)
        ≤ ∫⁻ _t in Ioc (-1 : ℝ) 1, (1 : ℝ≥0∞) :=
          lintegral_mono fun t => by
            have hle : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
            exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one
      _ = ENNReal.ofReal 2 := by
          rw [setLIntegral_one, Real.volume_Ioc]; norm_num
  have htail_pos : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2)⁻¹) ≤ ENNReal.ofReal 1 := by
    have hint_r : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    calc ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2)⁻¹)
        ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) := by
          refine setLIntegral_mono (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) fun t ht => ?_
          apply ENNReal.ofReal_le_ofReal
          have heq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
                ← sq]
          rw [heq]
          exact inv_anti₀ (sq_pos_of_pos (lt_trans zero_lt_one ht)) (by linarith)
      _ = ENNReal.ofReal (∫ t in Ioi (1 : ℝ), t ^ (-2 : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_r
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
              Real.rpow_nonneg (lt_trans zero_lt_one ht).le _)).symm
      _ = ENNReal.ofReal 1 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  have htail_neg : ∫⁻ t in Iic (-1 : ℝ), ENNReal.ofReal ((1 + t ^ 2)⁻¹) ≤ ENNReal.ofReal 1 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hrew : ∫⁻ t in Iic (-1 : ℝ), ENNReal.ofReal ((1 + t ^ 2)⁻¹) =
        ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2)⁻¹) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
          ← hmp.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding]
      congr 1; funext t
      by_cases ht : t ∈ Ici (1 : ℝ)
      · rw [Set.indicator_of_mem ht,
            Set.indicator_of_mem (show -t ∈ Iic (-1 : ℝ) by simpa [mem_Ici, mem_Iic] using ht)]
        simp
      · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (show -t ∉ Iic (-1 : ℝ) by simpa [mem_Ici, mem_Iic] using ht)]
    have hae : (Ici (1 : ℝ) : Set ℝ) =ᵐ[volume] Ioi (1 : ℝ) := Ioi_ae_eq_Ici.symm
    rw [hrew, setLIntegral_congr hae]
    exact htail_pos
  calc ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹)
      = ∫⁻ t in Iic (-1) ∪ Ioc (-1) 1 ∪ Ioi 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹) := by
        rw [← hsplit, Measure.restrict_univ]
    _ ≤ (∫⁻ t in Iic (-1) ∪ Ioc (-1) 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹)) +
          ∫⁻ t in Ioi 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Iic (-1), ENNReal.ofReal ((1 + t ^ 2)⁻¹)) +
          (∫⁻ t in Ioc (-1) 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹)) +
          ∫⁻ t in Ioi 1, ENNReal.ofReal ((1 + t ^ 2)⁻¹) :=
        add_le_add (lintegral_union_le _ _ _) le_rfl
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 2 + ENNReal.ofReal 1 := by gcongr
    _ ≤ ENNReal.ofReal 6 := by
        rw [← ENNReal.ofReal_add zero_le_one (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem lintegral_cube_tsum_sub {d : ℕ} {hfun : (Fin d → ℝ) → ℝ≥0∞}
    (hhm : Measurable hfun) :
    (∫⁻ w in Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1),
        ∑' n : Fin d → ℤ, hfun (fun i => w i - (n i : ℝ))) =
      ∫⁻ z : Fin d → ℝ, hfun z := by
  have hshift_m : ∀ n : Fin d → ℤ,
      AEMeasurable (fun w : Fin d → ℝ => hfun (fun i => w i - (n i : ℝ)))
        (volume.restrict (Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1))) := fun n =>
    (hhm.comp (measurable_id.sub (measurable_const (a := fun i : Fin d => (n i : ℝ))))).aemeasurable
  rw [lintegral_tsum hshift_m]
  have hpart : ∀ n : Fin d → ℤ,
      (∫⁻ w in Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1),
          hfun (fun i => w i - (n i : ℝ))) =
      ∫⁻ z in Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ))), hfun z := by
    intro n
    have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure (Fin d → ℝ))
      (fun i => (n i : ℝ))
    have hemb := (Homeomorph.subRight (fun i : Fin d => (n i : ℝ))).measurableEmbedding
    have hset : (fun w : Fin d → ℝ => w - fun i => (n i : ℝ)) ⁻¹'
        Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ))) =
        Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1) := by
      ext w; simp only [mem_preimage, mem_univ_pi, Pi.sub_apply, mem_Ioc]
      exact forall_congr' fun i => by constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
        ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
    rw [← hmp.lintegral_comp_emb hemb
          ((Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ)))).indicator hfun)]
    congr 1; funext w
    by_cases hw : w ∈ Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1)
    · have hw' : w - (fun i => (n i : ℝ)) ∈
          Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ))) := by
        change w ∈ (fun w : Fin d → ℝ => w - fun i => (n i : ℝ)) ⁻¹'
          Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ)))
        rwa [hset]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; rfl
    · have hw' : w - (fun i => (n i : ℝ)) ∉
          Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ))) := by
        intro h; exact hw (by rw [← hset]; exact h)
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  simp_rw [hpart]
  rw [← lintegral_iUnion (fun n => MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  · have huniv : (⋃ n : Fin d → ℤ,
        Set.pi univ (fun i : Fin d => Ioc (-(n i : ℝ)) (1 - (n i : ℝ)))) = univ := by
      ext z; simp only [mem_iUnion, mem_univ_pi, mem_Ioc, mem_univ, iff_true]
      refine ⟨fun i => 1 - ⌈z i⌉, fun i => ?_⟩
      push_cast; constructor <;> linarith [Int.le_ceil (z i), Int.ceil_lt_add_one (z i)]
    rw [huniv, Measure.restrict_univ]
  · intro n m hnm
    refine Set.disjoint_left.mpr fun z hzn hzm => hnm ?_
    funext i
    have h1 := hzn i trivial; have h2 := hzm i trivial
    simp only [mem_Ioc] at h1 h2
    have hlt1 : (n i : ℝ) - (m i : ℝ) < 1 := by linarith
    have hlt2 : (m i : ℝ) - (n i : ℝ) < 1 := by linarith
    have h1z : n i - m i < 1 := by exact_mod_cast hlt1
    have h2z : m i - n i < 1 := by exact_mod_cast hlt2
    omega

private theorem lintegral_fintype_prod_eq_pow {k : ℕ} {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ u : Fin k → ℝ, ∏ i : Fin k, φ (u i)) = (∫⁻ t : ℝ, φ t) ^ k := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, lintegral_one]
    simp [volume_pi]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hrew' : (fun p : ℝ × (Fin k → ℝ) => ∏ i : Fin (k + 1), φ (e.symm p i)) =
        fun p => φ p.1 * ∏ j : Fin k, φ (p.2 j) := funext fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    rw [hrew', show (∫⁻ p : ℝ × (Fin k → ℝ), φ p.1 * ∏ j : Fin k, φ (p.2 j)) =
        ∫⁻ p : ℝ × (Fin k → ℝ), φ p.1 * ∏ j : Fin k, φ (p.2 j) ∂(volume.prod volume) from rfl,
        lintegral_prod_mul (f := φ) (g := fun u : Fin k → ℝ => ∏ j : Fin k, φ (u j))
          hφ.aemeasurable
          (Finset.measurable_prod Finset.univ fun j _ => hφ.comp (measurable_pi_apply j)).aemeasurable,
        ih, pow_succ']

/-- Uniform `L^r(𝕋^d)` bound on `torusKernel σ j` for ALL `j : ℕ` and ALL `1 ≤ r ≤ ∞`:
`eLpNorm (torusKernel σ j) r volume ≤ ENNReal.ofReal (C * 2^(j * d * (1 - 1 / r.toReal)))`. -/
theorem exists_torusKernel_Lr_bound {d : ℕ} {σ : Space d → ℂ} {R : ℝ} (hR : 0 < R) (hR4 : R ≤ 4)
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hsupp : ∀ ξ : Space d, R ≤ ‖ξ‖ → σ ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (r : ℝ≥0∞), 1 ≤ r →
      eLpNorm (⇑(torusKernel σ j)) r volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (1 - (r.toReal)⁻¹))) := by
  let g : (Fin d → ℝ) → ℂ := fun ξ => σ (WithLp.toLp 2 ξ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    hσ.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff
  have hg_supp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, R < |ξ i|) → g ξ = 0 := fun ξ ⟨i, hi⟩ =>
    hsupp _ (hi.le.trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ξ) i))
  obtain ⟨Cσ, hCσ_nn, hCσ⟩ := exists_invFourierD_prod_decay hR hg_cd hg_supp
  refine ⟨Cσ * (6 : ℝ) ^ d, by positivity, fun j r hr => ?_⟩
  have hsum_dom : ∀ y : Fin d → ℝ,
      Summable (fun n : Fin d → ℤ =>
        ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * (y i - (n i : ℝ))) ^ 2)⁻¹) := by
    intro y
    refine summable_of_sum_le (c := ∏ i : Fin d, ∑' k : ℤ, (1 + (y i - (k : ℝ)) ^ 2)⁻¹)
      (fun _ => Finset.prod_nonneg fun _ _ => by positivity) fun S => ?_
    refine (Finset.sum_le_sum fun n _ => Finset.prod_le_prod₀
      (fun _ _ => by positivity) (fun i _ => ?_)).trans
      (sum_pi_prod_le (fun i k => (1 + (y i - (k : ℝ)) ^ 2)⁻¹)
        (fun _ _ => by positivity) (fun i => (tsum_inv_one_add_sub_int_sq_le (y i)).1) S)
    exact inv_anti₀ (by positivity) (by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hsq : (y i - (n i : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ j * (y i - (n i : ℝ))) ^ 2 := by
        rw [mul_pow]; nlinarith [one_le_pow₀ h2j (n := 2), sq_nonneg (y i - (n i : ℝ))]
      linarith)
  have hpt_bound : ∀ y : UnitAddTorus (Fin d),
      ‖torusKernel σ j y‖ ≤ Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d) := by
    intro y
    have hlift : ∀ i : Fin d, ∃ r : ℝ, (r : UnitAddCircle) = y i :=
      fun i => QuotientAddGroup.mk_surjective (y i)
    choose yr hyr using hlift
    have hy_eq : (fun i => (yr i : UnitAddCircle)) = y := funext hyr
    rw [← hy_eq, torusKernel_poisson_d hR hR4 hσ hsupp j yr]
    have hterm_le : ∀ n : Fin d → ℤ,
        ‖((2 : ℝ) ^ (j * d) : ℂ) *
          invFourierD g (fun i => (2 : ℝ) ^ j * (yr i - (n i : ℝ)))‖ ≤
        (2 : ℝ) ^ (j * d) * (Cσ * ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * (yr i - (n i : ℝ))) ^ 2)⁻¹) := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hCσ _) (by positivity)
    calc ‖∑' n : Fin d → ℤ, _‖
        ≤ ∑' n : Fin d → ℤ,
            ‖((2 : ℝ) ^ (j * d) : ℂ) *
              invFourierD g (fun i => (2 : ℝ) ^ j * (yr i - (n i : ℝ)))‖ :=
          norm_tsum_le_tsum_norm (((hsum_dom yr).mul_left Cσ).mul_left _ |>.of_nonneg_of_le
            (fun _ => norm_nonneg _) hterm_le)
      _ ≤ (2 : ℝ) ^ (j * d) * (Cσ * ∑' n : Fin d → ℤ,
            ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * (yr i - (n i : ℝ))) ^ 2)⁻¹) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact Summable.tsum_le_tsum hterm_le
            (((hsum_dom yr).mul_left Cσ).mul_left _ |>.of_nonneg_of_le
              (fun _ => norm_nonneg _) hterm_le)
            (((hsum_dom yr).mul_left Cσ).mul_left _)
      _ ≤ (2 : ℝ) ^ (j * d) * (Cσ * (6 : ℝ) ^ d) := by
          gcongr
          calc ∑' n : Fin d → ℤ, ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * (yr i - (n i : ℝ))) ^ 2)⁻¹
              ≤ ∑' n : Fin d → ℤ, ∏ i : Fin d, (1 + (yr i - (n i : ℝ)) ^ 2)⁻¹ := by
                have hbase_sum : Summable (fun n : Fin d → ℤ =>
                    ∏ i : Fin d, (1 + (yr i - (n i : ℝ)) ^ 2)⁻¹) :=
                  summable_of_sum_le (c := ∏ i : Fin d, ∑' k : ℤ, (1 + (yr i - (k : ℝ)) ^ 2)⁻¹)
                    (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
                    (sum_pi_prod_le (fun i k => (1 + (yr i - (k : ℝ)) ^ 2)⁻¹)
                      (fun _ _ => by positivity)
                      (fun i => (tsum_inv_one_add_sub_int_sq_le (yr i)).1))
                exact (hsum_dom yr).tsum_le_tsum (fun n => Finset.prod_le_prod₀
                  (fun _ _ => by positivity) (fun i _ => inv_anti₀ (by positivity) (by
                    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
                    have hsq : (yr i - (n i : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ j * (yr i - (n i : ℝ))) ^ 2 := by
                      rw [mul_pow]; nlinarith [one_le_pow₀ h2j (n := 2), sq_nonneg (yr i - (n i : ℝ))]
                    linarith))) hbase_sum
            _ ≤ ∏ i : Fin d, ∑' k : ℤ, (1 + (yr i - (k : ℝ)) ^ 2)⁻¹ := by
                exact Real.tsum_le_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
                  (sum_pi_prod_le (fun i k => (1 + (yr i - (k : ℝ)) ^ 2)⁻¹)
                    (fun _ _ => by positivity)
                    (fun i => (tsum_inv_one_add_sub_int_sq_le (yr i)).1))
            _ ≤ ∏ _i : Fin d, (6 : ℝ) :=
                Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun _ => by positivity)
                  (fun i _ => (tsum_inv_one_add_sub_int_sq_le (yr i)).2)
            _ = (6 : ℝ) ^ d := by simp
      _ = Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d) := by ring
  have hLinf : eLpNorm (⇑(torusKernel σ j)) ⊤ volume ≤
      ENNReal.ofReal (Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) := by
    rw [eLpNorm_exponent_top (torusKernel σ j).continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun y => ?_)
    exact hpt_bound y
  have hL1 : eLpNorm (⇑(torusKernel σ j)) 1 volume ≤ ENNReal.ofReal (Cσ * (6 : ℝ) ^ d) := by
    rw [eLpNorm_one_eq_lintegral_enorm (torusKernel σ j).continuous.aestronglyMeasurable]
    let hfun : (Fin d → ℝ) → ℝ≥0∞ := fun w =>
      ENNReal.ofReal ((2 : ℝ) ^ (j * d) *
        (Cσ * ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * w i) ^ 2)⁻¹))
    have hhm : Measurable hfun := by
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.mul ?_))
      exact Finset.measurable_prod Finset.univ fun i _ =>
        ((measurable_const.add ((measurable_const.mul (measurable_pi_apply i)).pow_const 2)).inv)
    have hpre := UnitAddTorus.lintegral_preimage (d := Fin d)
      (fun y => ‖torusKernel σ j y‖ₑ) (fun _ => 0)
    have hpre' : (∫⁻ w in Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1),
        ‖torusKernel σ j (fun i => (w i : UnitAddCircle))‖ₑ) =
        ∫⁻ y, ‖torusKernel σ j y‖ₑ := by
      have hset : (Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1)) =
          {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Ioc (0 : ℝ) (0 + 1)} := by
        ext x; simp
      rw [hset]; exact hpre.symm
    rw [← hpre']
    have hshift : ∀ w : Fin d → ℝ,
        ‖torusKernel σ j (fun i => (w i : UnitAddCircle))‖ₑ ≤
          ∑' n : Fin d → ℤ, hfun (fun i => w i - (n i : ℝ)) := by
      intro w
      rw [torusKernel_poisson_d hR hR4 hσ hsupp j w]
      have hterm_le : ∀ n : Fin d → ℤ,
          ‖((2 : ℝ) ^ (j * d) : ℂ) *
            invFourierD g (fun i => (2 : ℝ) ^ j * (w i - (n i : ℝ)))‖ ≤
          (2 : ℝ) ^ (j * d) * (Cσ * ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * (w i - (n i : ℝ))) ^ 2)⁻¹) := by
        intro n; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (hCσ _) (by positivity)
      have hs : Summable (fun n : Fin d → ℤ =>
          ‖((2 : ℝ) ^ (j * d) : ℂ) *
            invFourierD g (fun i => (2 : ℝ) ^ j * (w i - (n i : ℝ)))‖) :=
        (((hsum_dom w).mul_left Cσ).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      calc ‖∑' n : Fin d → ℤ, _‖ₑ
          = ENNReal.ofReal ‖∑' n : Fin d → ℤ, _‖ := by rw [ofReal_norm]
        _ ≤ ENNReal.ofReal (∑' n : Fin d → ℤ,
              (2 : ℝ) ^ (j * d) *
                (Cσ * ∏ i : Fin d, (1 + ((2 : ℝ) ^ j * (w i - (n i : ℝ))) ^ 2)⁻¹)) :=
            ENNReal.ofReal_le_ofReal ((norm_tsum_le_tsum_norm hs).trans
              (hs.tsum_le_tsum hterm_le (((hsum_dom w).mul_left Cσ).mul_left _)))
        _ = ∑' n : Fin d → ℤ, hfun (fun i => w i - (n i : ℝ)) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (((hsum_dom w).mul_left Cσ).mul_left _)
    have hcube_eq : (∫⁻ w in Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1),
        ∑' n : Fin d → ℤ, hfun (fun i => w i - (n i : ℝ))) =
        ∫⁻ z : Fin d → ℝ, hfun z :=
      lintegral_cube_tsum_sub hhm
    have hscale : (∫⁻ z : Fin d → ℝ, hfun z) =
        ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + u i ^ 2)⁻¹) := by
      let c : ℝ := (2 : ℝ) ^ j
      have hc : 0 < c := by positivity
      have heq : hfun = fun z => ENNReal.ofReal (c ^ d) *
          ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + (c • z) i ^ 2)⁻¹) := by
        funext z; dsimp only [hfun, c]
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [← pow_mul, mul_comm]
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hmap := (lintegral_map_equiv (μ := (volume : Measure (Fin d → ℝ)))
        (fun u : Fin d → ℝ => ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + u i ^ 2)⁻¹))
        (Homeomorph.smul (isUnit_iff_ne_zero.2 hc.ne').unit).toMeasurableEquiv).symm
      rw [show (∫⁻ a : Fin d → ℝ, ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + (c • a) i ^ 2)⁻¹)) =
            ∫⁻ a : Fin d → ℝ, ENNReal.ofReal (Cσ * ∏ i : Fin d,
              (1 + (Homeomorph.smul (isUnit_iff_ne_zero.2 hc.ne').unit).toMeasurableEquiv a i ^ 2)⁻¹) from rfl,
          hmap,
          show (⇑(Homeomorph.smul (isUnit_iff_ne_zero.2 hc.ne').unit).toMeasurableEquiv :
              (Fin d → ℝ) → (Fin d → ℝ)) = fun x => c • x from rfl,
          Measure.map_addHaar_smul volume hc.ne']
      have hfin : Module.finrank ℝ (Fin d → ℝ) = d := by simp
      rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hc d)), lintegral_smul_measure, smul_eq_mul,
          ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le d),
          mul_inv_cancel₀ (pow_pos hc d).ne', ENNReal.ofReal_one, one_mul]
    have hprod_int : (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + u i ^ 2)⁻¹)) ≤
        ENNReal.ofReal (Cσ * (6 : ℝ) ^ d) := by
      have hrew : (fun u : Fin d → ℝ => ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + u i ^ 2)⁻¹)) =
          fun u => ENNReal.ofReal Cσ * ∏ i : Fin d, ENNReal.ofReal ((1 + u i ^ 2)⁻¹) := by
        funext u
        rw [ENNReal.ofReal_mul hCσ_nn,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
      rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hφ_m : Measurable (fun t : ℝ => ENNReal.ofReal ((1 + t ^ 2)⁻¹)) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_id.pow_const 2)).inv)
      rw [lintegral_fintype_prod_eq_pow hφ_m, ENNReal.ofReal_mul hCσ_nn, ENNReal.ofReal_pow (by norm_num)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' lintegral_inv_one_add_sq_le d) bot_le
    calc (∫⁻ w in Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1),
            ‖torusKernel σ j (fun i => (w i : UnitAddCircle))‖ₑ)
        ≤ ∫⁻ w in Set.pi univ (fun _ : Fin d => Ioc (0 : ℝ) 1),
            ∑' n : Fin d → ℤ, hfun (fun i => w i - (n i : ℝ)) := lintegral_mono hshift
      _ = ∫⁻ z : Fin d → ℝ, hfun z := hcube_eq
      _ = ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Cσ * ∏ i : Fin d, (1 + u i ^ 2)⁻¹) := hscale
      _ ≤ ENNReal.ofReal (Cσ * (6 : ℝ) ^ d) := hprod_int
  -- Interpolate between `L^1` and `L^∞` for all `1 ≤ r ≤ ∞`.
  by_cases hrt : r = ⊤
  · subst hrt
    simpa only [ENNReal.toReal_top, inv_zero, sub_zero, mul_one, Real.rpow_natCast] using hLinf
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (by exact (lt_of_lt_of_le zero_lt_one hr).ne') hrt
    have hr_ge : 1 ≤ r.toReal := by
      simpa using ENNReal.toReal_mono hrt hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt (torusKernel σ j).continuous.aestronglyMeasurable]
    simp_rw [one_div]
    have hpt_r : ∀ y : UnitAddTorus (Fin d),
        ‖torusKernel σ j y‖ₑ ^ r.toReal ≤
          ENNReal.ofReal ((Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) ^ (r.toReal - 1)) *
            ‖torusKernel σ j y‖ₑ := by
      intro y
      have h1 : ‖torusKernel σ j y‖ₑ ≤ ENNReal.ofReal (Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_bound y)
      calc ‖torusKernel σ j y‖ₑ ^ r.toReal
          = ‖torusKernel σ j y‖ₑ ^ (r.toReal - 1) * ‖torusKernel σ j y‖ₑ := by
            have h := ENNReal.rpow_add_of_nonneg (x := ‖torusKernel σ j y‖ₑ) (r.toReal - 1) 1
              (by linarith) zero_le_one
            rw [sub_add_cancel, ENNReal.rpow_one] at h; exact h
        _ ≤ ENNReal.ofReal (Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) ^ (r.toReal - 1) *
              ‖torusKernel σ j y‖ₑ :=
            mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow h1 (by linarith)) bot_le
        _ = ENNReal.ofReal ((Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) ^ (r.toReal - 1)) *
              ‖torusKernel σ j y‖ₑ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    calc (∫⁻ y, ‖torusKernel σ j y‖ₑ ^ r.toReal) ^ r.toReal⁻¹
        ≤ (ENNReal.ofReal ((Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) ^ (r.toReal - 1)) *
            ∫⁻ y, ‖torusKernel σ j y‖ₑ) ^ r.toReal⁻¹ := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt_r
      _ ≤ (ENNReal.ofReal ((Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (j * d)) ^ (r.toReal - 1)) *
            ENNReal.ofReal (Cσ * (6 : ℝ) ^ d)) ^ r.toReal⁻¹ := by
          rw [eLpNorm_one_eq_lintegral_enorm (torusKernel σ j).continuous.aestronglyMeasurable] at hL1
          exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hL1 bot_le) (by positivity)
      _ = ENNReal.ofReal (Cσ * (6 : ℝ) ^ d *
            (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (1 - r.toReal⁻¹))) := by
          rw [← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity),
              show (r.toReal - 1) * r.toReal⁻¹ = 1 - r.toReal⁻¹ by field_simp [hr_pos.ne']]
          have hpow_comb :
              (Cσ * (6 : ℝ) ^ d) ^ (1 - r.toReal⁻¹) * (Cσ * (6 : ℝ) ^ d) ^ r.toReal⁻¹ =
                Cσ * (6 : ℝ) ^ d := by
            by_cases h0 : Cσ * (6 : ℝ) ^ d = 0
            · rw [h0]; simp [Real.zero_rpow (inv_ne_zero hr_pos.ne')]
            · rw [← Real.rpow_add (lt_of_le_of_ne (by positivity) (Ne.symm h0)),
                  sub_add_cancel, Real.rpow_one]
          have h2_eq : ((2 : ℝ) ^ (j * d)) ^ (1 - r.toReal⁻¹) =
              (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (1 - r.toReal⁻¹)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (j * d), ← Real.rpow_mul (by norm_num)]
          rw [Real.mul_rpow (by positivity) (by positivity), h2_eq]
          calc (Cσ * (6 : ℝ) ^ d) ^ (1 - r.toReal⁻¹) *
                  (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (1 - r.toReal⁻¹)) *
                  (Cσ * (6 : ℝ) ^ d) ^ r.toReal⁻¹
              = ((Cσ * (6 : ℝ) ^ d) ^ (1 - r.toReal⁻¹) * (Cσ * (6 : ℝ) ^ d) ^ r.toReal⁻¹) *
                  (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (1 - r.toReal⁻¹)) := by ring
            _ = Cσ * (6 : ℝ) ^ d * (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (1 - r.toReal⁻¹)) := by
                rw [hpow_comb]

/-! ## Torus Convolution and Young's Inequality (`1 ≤ p ≤ q ≤ ∞`) -/

/-- Periodic convolution `(K ⋆ f)(x) = ∫ y : 𝕋^d, K (x - y) * f y`. -/
def torusConv {d : ℕ} (K f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∫ y : UnitAddTorus (Fin d), K (x - y) * f y

theorem mFourierCoeff_torusConv {d : ℕ} {K f : UnitAddTorus (Fin d) → ℂ}
    (hK : Continuous K) (hf : Integrable f volume) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusConv K f) k =
      UnitAddTorus.mFourierCoeff K k * UnitAddTorus.mFourierCoeff f k := by
  unfold UnitAddTorus.mFourierCoeff torusConv
  simp_rw [smul_eq_mul, ← MeasureTheory.integral_const_mul]
  have hint : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-k) p.1 * (K (p.1 - p.2) * f p.2)) (volume.prod volume) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
    have hmeas : AEStronglyMeasurable
        (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
          UnitAddTorus.mFourier (-k) p.1 * (K (p.1 - p.2) * f p.2)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable
          (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
            UnitAddTorus.mFourier (-k) p.1 * K (p.1 - p.2)) (volume.prod volume) :=
        (((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).mul
          (hK.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      exact (h1.mul hf.aestronglyMeasurable.comp_snd).congr
        (ae_of_all _ fun p => by dsimp only [Pi.mul_apply]; ring)
    refine (Integrable.comp_snd (μ := volume) hf).norm.const_mul (max M 0) |>.mono' hmeas ?_
    refine ae_of_all _ fun p => ?_
    rw [norm_mul, norm_mul, norm_mFourier_apply, one_mul]
    exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _)
  rw [MeasureTheory.integral_integral_swap hint]
  calc ∫ y, ∫ x, UnitAddTorus.mFourier (-k) x * (K (x - y) * f y)
      = ∫ y, (UnitAddTorus.mFourier (-k) y * f y) *
          ∫ z, UnitAddTorus.mFourier (-k) z * K z := by
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
        have hmp := measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin d))) (-y)
        have hemb := (Homeomorph.addRight (-y)).measurableEmbedding
        have hcomp := hmp.integral_comp hemb (fun z =>
          UnitAddTorus.mFourier (-k) (z + y) * (K z * f y))
        have hrew : (∫ x, UnitAddTorus.mFourier (-k) x * (K (x - y) * f y)) =
            ∫ z, UnitAddTorus.mFourier (-k) (z + y) * (K z * f y) := by
          have := hmp.integral_comp hemb (fun z =>
            UnitAddTorus.mFourier (-k) (z + y) * (K z * f y))
          simpa [sub_eq_add_neg, add_assoc] using this
        dsimp only
        rw [hrew, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z => ?_)
        have hm : UnitAddTorus.mFourier (-k) (z + y) =
            UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier (-k) y := by
          simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by
            simp [fourier_apply, AddCircle.toCircle_add]
        dsimp only
        rw [hm]; ring
    _ = (∫ z, UnitAddTorus.mFourier (-k) z * K z) *
          ∫ y, UnitAddTorus.mFourier (-k) y * f y := by
        rw [MeasureTheory.integral_mul_const, mul_comm]
    _ = ∫ y, (∫ z, UnitAddTorus.mFourier (-k) z * K z) *
          (UnitAddTorus.mFourier (-k) y * f y) :=
        (MeasureTheory.integral_const_mul _ _).symm

/-- Young's convolution inequality on `UnitAddTorus (Fin d)` for continuous kernel `K` and
`f ∈ L^p(𝕋^d)` with `1 ≤ p ≤ q ≤ ∞`, `1 ≤ r`, and `1 / p + 1 / r = 1 + 1 / q`. -/
theorem eLpNorm_torusConv_le {d : ℕ} {K f : UnitAddTorus (Fin d) → ℂ}
    (hK : Continuous K) (hf : AEStronglyMeasurable f volume)
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hrel : p.toReal⁻¹ + r.toReal⁻¹ = 1 + q.toReal⁻¹) :
    eLpNorm (torusConv K f) q volume ≤ eLpNorm K r volume * eLpNorm f p volume := by
  have hconv_meas : AEStronglyMeasurable (torusConv K f) volume := by
    have hprod : AEStronglyMeasurable
        (fun xy : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => K (xy.1 - xy.2) * f xy.2)
        (volume.prod volume) :=
      (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hf.comp_snd
    exact hprod.integral_prod_right'
  have hshift_eLp : ∀ (x : UnitAddTorus (Fin d)) (s : ℝ≥0∞),
      eLpNorm (fun y : UnitAddTorus (Fin d) => K (x - y)) s volume = eLpNorm K s volume := by
    intro x s
    have hmp : MeasurePreserving (fun y : UnitAddTorus (Fin d) => x - y) volume volume := by
      have h1 := Measure.measurePreserving_neg (volume : Measure (UnitAddTorus (Fin d)))
      have h2 := measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) x
      simpa [sub_eq_add_neg, Function.comp_def] using h2.comp h1
    exact eLpNorm_comp_measurePreserving hK.aestronglyMeasurable hmp
  have hpt_enorm : ∀ x : UnitAddTorus (Fin d),
      ‖torusConv K f x‖ₑ ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ := fun x => by
    calc ‖∫ y, K (x - y) * f y‖ₑ
        ≤ ∫⁻ y, ‖K (x - y) * f y‖ₑ := MeasureTheory.enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ := by simp_rw [enorm_mul]
  by_cases hqt : q = ⊤
  · subst hqt
    have hrel' : p.toReal⁻¹ + r.toReal⁻¹ = 1 := by simpa using hrel
    rw [eLpNorm_exponent_top hconv_meas]
    refine eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => ?_)
    have hKmx : AEMeasurable (fun y => ‖K (x - y)‖ₑ) volume :=
      (hK.comp (continuous_const.sub continuous_id)).enorm.measurable.aemeasurable
    have hfm : AEMeasurable (fun y => ‖f y‖ₑ) volume := hf.enorm
    by_cases hpt : p = ⊤
    · subst hpt
      have hr1 : r = 1 := by
        simp only [ENNReal.toReal_top, inv_zero, zero_add] at hrel'
        have hr_to : r.toReal = 1 := inv_eq_one.mp hrel'
        have hrt : r ≠ ⊤ := by intro h; rw [h] at hr_to; norm_num at hr_to
        rw [← ENNReal.ofReal_toReal hrt, hr_to, ENNReal.ofReal_one]
      subst hr1
      calc ‖torusConv K f x‖ₑ
          ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ := hpt_enorm x
        _ ≤ ∫⁻ y, ‖K (x - y)‖ₑ * eLpNorm f ⊤ volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
            rw [eLpNorm_exponent_top hf]
            exact mul_le_mul_of_nonneg_left hy bot_le
        _ = (∫⁻ y, ‖K (x - y)‖ₑ) * eLpNorm f ⊤ volume := lintegral_mul_const'' _ hKmx
        _ = eLpNorm K 1 volume * eLpNorm f ⊤ volume := by
            congr 1
            have hKxm : AEStronglyMeasurable (fun y => K (x - y)) volume :=
              (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
            have h1 := hshift_eLp x 1
            rw [eLpNorm_one_eq_lintegral_enorm hKxm,
                eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable] at h1
            rw [eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable]
            exact h1
    · by_cases hrt : r = ⊤
      · subst hrt
        have hp1 : p = 1 := by
          simp only [ENNReal.toReal_top, inv_zero, add_zero] at hrel'
          have hp_to : p.toReal = 1 := inv_eq_one.mp hrel'
          have hpt : p ≠ ⊤ := by intro h; rw [h] at hp_to; norm_num at hp_to
          rw [← ENNReal.ofReal_toReal hpt, hp_to, ENNReal.ofReal_one]
        subst hp1
        calc ‖torusConv K f x‖ₑ
            ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ := hpt_enorm x
          _ ≤ ∫⁻ y, eLpNorm K ⊤ volume * ‖f y‖ₑ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_le_eLpNormEssSup (f := fun y => K (x - y)) (μ := volume)] with y hy
              have hKxm : AEStronglyMeasurable (fun y => K (x - y)) volume :=
                (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
              have htop : eLpNormEssSup (fun y => K (x - y)) volume = eLpNorm K ⊤ volume := by
                rw [← hshift_eLp x ⊤, eLpNorm_exponent_top hKxm]
              exact mul_le_mul_of_nonneg_right (htop ▸ hy) bot_le
          _ = eLpNorm K ⊤ volume * ∫⁻ y, ‖f y‖ₑ := lintegral_const_mul'' _ hfm
          _ = eLpNorm K ⊤ volume * eLpNorm f 1 volume := by rw [eLpNorm_one_eq_lintegral_enorm hf]
      · have hconj : r.toReal.HolderConjugate p.toReal := by
          rw [Real.holderConjugate_iff]
          have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpt
          have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hr).ne' hrt
          refine ⟨?_, by linarith⟩
          have : r.toReal⁻¹ < 1 := by linarith [inv_pos.mpr hp_pos]
          exact (inv_lt_one_iff₀.mp this).resolve_left (not_le.mpr hr_pos)
        calc ‖torusConv K f x‖ₑ
            ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ := hpt_enorm x
          _ ≤ (∫⁻ y, ‖K (x - y)‖ₑ ^ r.toReal) ^ r.toReal⁻¹ *
                (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ p.toReal⁻¹ :=
              by simpa only [Pi.mul_apply, one_div] using
                ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hKmx hfm
          _ = eLpNorm K r volume * eLpNorm f p volume := by
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hr).ne' hrt hK.aestronglyMeasurable,
                  eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp).ne' hpt hf]
              simp_rw [one_div]
              have hKr : ∫⁻ y, ‖K (x - y)‖ₑ ^ r.toReal = ∫⁻ y, ‖K y‖ₑ ^ r.toReal := by
                have hmp : MeasurePreserving (fun y : UnitAddTorus (Fin d) => x - y) volume volume := by
                  have h1 := Measure.measurePreserving_neg (volume : Measure (UnitAddTorus (Fin d)))
                  have h2 := measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) x
                  simpa [sub_eq_add_neg, Function.comp_def] using h2.comp h1
                exact hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding (fun z => ‖K z‖ₑ ^ r.toReal)
              rw [hKr]
  · -- Finite `q < ∞`.
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
    have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
    have hpt_ne : p ≠ ⊤ := by
      intro h; subst h
      simp only [ENNReal.toReal_top, inv_zero, zero_add] at hrel
      have hr_pos : 0 ≤ r.toReal⁻¹ := by positivity
      have hr_le : r.toReal⁻¹ ≤ 1 := by
        by_cases hrt : r = ⊤
        · simp [hrt]
        · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hrt hr)
      linarith [inv_pos.mpr hq_pos]
    have hrt_ne : r ≠ ⊤ := by
      intro h; subst h
      simp only [ENNReal.toReal_top, inv_zero, add_zero] at hrel
      have hp_le : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt_ne hp)
      linarith [inv_pos.mpr hq_pos]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpt_ne
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hr).ne' hrt_ne
    have hp_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt_ne hp
    have hr_ge : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt_ne hr
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hq).ne' hqt hconv_meas,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hr).ne' hrt_ne hK.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp).ne' hpt_ne hf]
    simp_rw [one_div]
    -- Show `∫_x (∫_y |K(x-y)| |f(y)| dy)^q dx ≤ (∫ |K|^r)^{q/r} * (∫ |f|^p)^{q/p}`.
    have hcore : ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ) ^ q.toReal ≤
        (∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal / r.toReal) *
          (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal) := by
      have hK_mp : ∀ y, ∫⁻ x, ‖K (x - y)‖ₑ ^ r.toReal = ∫⁻ z, ‖K z‖ₑ ^ r.toReal := fun y => by
        simpa [sub_eq_add_neg] using
          (measurePreserving_add_right volume (-y)).lintegral_comp_emb
            (Homeomorph.addRight (-y)).measurableEmbedding (fun z => ‖K z‖ₑ ^ r.toReal)
      by_cases hq1 : q.toReal = 1
      · have hp1 : p.toReal = 1 := by
          have h2 : p.toReal⁻¹ + r.toReal⁻¹ = 2 := by rw [hq1] at hrel; norm_num at hrel; linarith
          have h1 : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_ge
          have h2' : r.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge
          exact inv_eq_one.mp (by linarith)
        have hr1 : r.toReal = 1 := by
          have h2 : p.toReal⁻¹ + r.toReal⁻¹ = 2 := by rw [hq1] at hrel; norm_num at hrel; linarith
          rw [hp1] at h2; norm_num at h2; exact inv_eq_one.mp (by linarith)
        simp only [hq1, hp1, hr1, div_one, ENNReal.rpow_one]
        rw [lintegral_lintegral_swap
          (((hK.comp (continuous_fst.sub continuous_snd)).enorm.measurable.aemeasurable).mul
            hf.enorm.comp_snd)]
        refine le_of_eq ?_
        calc ∫⁻ y, ∫⁻ x, ‖K (x - y)‖ₑ * ‖f y‖ₑ
            = ∫⁻ y, (∫⁻ x, ‖K (x - y)‖ₑ) * ‖f y‖ₑ := by
              refine lintegral_congr fun y => lintegral_mul_const'' _
                (hK.comp (continuous_id.sub continuous_const)).enorm.measurable.aemeasurable
          _ = ∫⁻ y, (∫⁻ z, ‖K z‖ₑ) * ‖f y‖ₑ := by
              refine lintegral_congr fun y => by
                congr 1; simpa [hr1] using hK_mp y
          _ = (∫⁻ z, ‖K z‖ₑ) * ∫⁻ y, ‖f y‖ₑ := lintegral_const_mul'' _ hf.enorm
      · have hq_gt1 : 1 < q.toReal := lt_of_le_of_ne hq_ge (Ne.symm hq1)
        have hqconj : q.toReal.HolderConjugate (q.toReal / (q.toReal - 1)) := by
          rw [Real.holderConjugate_iff]
          exact ⟨hq_gt1, by field_simp [show q.toReal - 1 ≠ 0 by linarith]; ring⟩
        let q' : ℝ := q.toReal / (q.toReal - 1)
        have hq'_pos : 0 < q' := by dsimp [q']; exact div_pos hq_pos (by linarith)
        have hinner : ∀ x : UnitAddTorus (Fin d),
            (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ) ^ q.toReal ≤
              (∫⁻ y, ‖K (x - y)‖ₑ ^ r.toReal * ‖f y‖ₑ ^ p.toReal) *
                (∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹)) *
                (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹)) := by
          intro x
          have hKx_m : AEMeasurable (fun y => ‖K (x - y)‖ₑ) volume :=
            (hK.comp (continuous_const.sub continuous_id)).enorm.measurable.aemeasurable
          have hf_m : AEMeasurable (fun y => ‖f y‖ₑ) volume := hf.enorm
          have ha_nn : 0 ≤ 1 - r.toReal / q.toReal := by
            have : r.toReal⁻¹ - q.toReal⁻¹ = 1 - p.toReal⁻¹ := by linarith
            have : 0 ≤ 1 - p.toReal⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp_ge)
            have : r.toReal / q.toReal = 1 - r.toReal * (1 - p.toReal⁻¹) := by
              have h' : r.toReal⁻¹ - q.toReal⁻¹ = 1 - p.toReal⁻¹ := by linarith
              calc r.toReal / q.toReal = r.toReal * q.toReal⁻¹ := div_eq_mul_inv _ _
                _ = r.toReal * (r.toReal⁻¹ - (1 - p.toReal⁻¹)) := by congr 1; linarith
                _ = r.toReal * r.toReal⁻¹ - r.toReal * (1 - p.toReal⁻¹) := by ring
                _ = 1 - r.toReal * (1 - p.toReal⁻¹) := by rw [mul_inv_cancel₀ hr_pos.ne']
            nlinarith [mul_nonneg hr_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp_ge))]
          have hb_nn : 0 ≤ 1 - p.toReal / q.toReal := by
            have : p.toReal / q.toReal = 1 - p.toReal * (1 - r.toReal⁻¹) := by
              have h' : p.toReal⁻¹ - q.toReal⁻¹ = 1 - r.toReal⁻¹ := by linarith
              calc p.toReal / q.toReal = p.toReal * q.toReal⁻¹ := div_eq_mul_inv _ _
                _ = p.toReal * (p.toReal⁻¹ - (1 - r.toReal⁻¹)) := by congr 1; linarith
                _ = p.toReal * p.toReal⁻¹ - p.toReal * (1 - r.toReal⁻¹) := by ring
                _ = 1 - p.toReal * (1 - r.toReal⁻¹) := by rw [mul_inv_cancel₀ hp_pos.ne']
            nlinarith [mul_nonneg hp_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr_ge))]
          have hfac : ∀ y,
              ‖K (x - y)‖ₑ * ‖f y‖ₑ =
                (‖K (x - y)‖ₑ ^ (r.toReal / q.toReal) * ‖f y‖ₑ ^ (p.toReal / q.toReal)) *
                  (‖K (x - y)‖ₑ ^ (1 - r.toReal / q.toReal) *
                    ‖f y‖ₑ ^ (1 - p.toReal / q.toReal)) := by
            intro y
            have hk1 : ‖K (x - y)‖ₑ ^ (r.toReal / q.toReal) *
                ‖K (x - y)‖ₑ ^ (1 - r.toReal / q.toReal) = ‖K (x - y)‖ₑ := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) ha_nn, add_sub_cancel,
                  ENNReal.rpow_one]
            have hf1 : ‖f y‖ₑ ^ (p.toReal / q.toReal) *
                ‖f y‖ₑ ^ (1 - p.toReal / q.toReal) = ‖f y‖ₑ := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hb_nn, add_sub_cancel,
                  ENNReal.rpow_one]
            calc ‖K (x - y)‖ₑ * ‖f y‖ₑ
                = (‖K (x - y)‖ₑ ^ (r.toReal / q.toReal) * ‖K (x - y)‖ₑ ^ (1 - r.toReal / q.toReal)) *
                    (‖f y‖ₑ ^ (p.toReal / q.toReal) * ‖f y‖ₑ ^ (1 - p.toReal / q.toReal)) := by
                  rw [hk1, hf1]
              _ = _ := by ring
          have hh1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqconj
            (f := fun y => ‖K (x - y)‖ₑ ^ (r.toReal / q.toReal) * ‖f y‖ₑ ^ (p.toReal / q.toReal))
            (g := fun y => ‖K (x - y)‖ₑ ^ (1 - r.toReal / q.toReal) * ‖f y‖ₑ ^ (1 - p.toReal / q.toReal))
            ((hKx_m.pow_const _).mul (hf_m.pow_const _))
            ((hKx_m.pow_const _).mul (hf_m.pow_const _))
          simp_rw [hfac]
          have hstep1 : (∫⁻ y,
              (‖K (x - y)‖ₑ ^ (r.toReal / q.toReal) * ‖f y‖ₑ ^ (p.toReal / q.toReal)) *
                (‖K (x - y)‖ₑ ^ (1 - r.toReal / q.toReal) *
                  ‖f y‖ₑ ^ (1 - p.toReal / q.toReal))) ^ q.toReal ≤
              (∫⁻ y, ‖K (x - y)‖ₑ ^ r.toReal * ‖f y‖ₑ ^ p.toReal) *
                (∫⁻ y, ‖K (x - y)‖ₑ ^ (q' * (1 - r.toReal / q.toReal)) *
                  ‖f y‖ₑ ^ (q' * (1 - p.toReal / q.toReal))) ^ (q.toReal / q') := by
            have h := ENNReal.rpow_le_rpow hh1 hq_pos.le
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
                ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
                one_div_mul_eq_div] at h
            refine h.trans_eq ?_
            congr 1
            · exact lintegral_congr fun y => by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
                    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                    div_mul_cancel₀ _ hq_pos.ne', div_mul_cancel₀ _ hq_pos.ne']
            · congr 1; exact lintegral_congr fun y => by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
                    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm _ q', mul_comm _ q']
          -- Apply second Hölder (or degenerate case `p = 1` or `r = 1`).
          have hstep2 : (∫⁻ y, ‖K (x - y)‖ₑ ^ (q' * (1 - r.toReal / q.toReal)) *
                ‖f y‖ₑ ^ (q' * (1 - p.toReal / q.toReal))) ^ (q.toReal / q') ≤
              (∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹)) *
                (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹)) := by
            have hexp1 : q' * (1 - r.toReal / q.toReal) = q' * r.toReal * (1 - p.toReal⁻¹) := by
              have hrel' : r.toReal⁻¹ - q.toReal⁻¹ = 1 - p.toReal⁻¹ := by linarith
              rw [show 1 - r.toReal / q.toReal = r.toReal * (r.toReal⁻¹ - q.toReal⁻¹) by
                    field_simp [hr_pos.ne', hq_pos.ne'], hrel']; ring
            have hexp2 : q' * (1 - p.toReal / q.toReal) = q' * p.toReal * (1 - r.toReal⁻¹) := by
              have hrel' : p.toReal⁻¹ - q.toReal⁻¹ = 1 - r.toReal⁻¹ := by linarith
              rw [show 1 - p.toReal / q.toReal = p.toReal * (p.toReal⁻¹ - q.toReal⁻¹) by
                    field_simp [hp_pos.ne', hq_pos.ne'], hrel']; ring
            rw [hexp1, hexp2]
            by_cases hp1 : p.toReal = 1
            · have hrq : r.toReal = q.toReal := by
                rw [hp1] at hrel; norm_num at hrel; exact hrel
              have h1r : q' * (1 - r.toReal⁻¹) = 1 := by
                rw [hrq]; dsimp [q']; field_simp [hq_pos.ne', show q.toReal - 1 ≠ 0 by linarith]
              rw [hp1]
              simp only [inv_one, sub_self, mul_zero, ENNReal.rpow_zero, one_mul, mul_one, ENNReal.rpow_one]
              rw [h1r]
              simp_rw [ENNReal.rpow_one]
              rw [show q.toReal * (1 - r.toReal⁻¹) = q.toReal / q' by
                have : q.toReal * (1 - r.toReal⁻¹) = q.toReal - 1 := by
                  rw [hrq]; field_simp [hq_pos.ne']
                rw [this]; dsimp [q']; field_simp [hq_pos.ne', show q.toReal - 1 ≠ 0 by linarith]]
            · by_cases hr1 : r.toReal = 1
              · have hpq : p.toReal = q.toReal := by
                  rw [hr1] at hrel; norm_num at hrel; exact inv_injective (by linarith)
                have h1p : q' * (1 - p.toReal⁻¹) = 1 := by
                  rw [hpq]; dsimp [q']; field_simp [hq_pos.ne', show q.toReal - 1 ≠ 0 by linarith]
                rw [hr1]
                simp only [inv_one, sub_self, mul_zero, ENNReal.rpow_zero, mul_one, ENNReal.rpow_one]
                rw [h1p]
                simp_rw [ENNReal.rpow_one]
                rw [show q.toReal * (1 - p.toReal⁻¹) = q.toReal / q' by
                  have : q.toReal * (1 - p.toReal⁻¹) = q.toReal - 1 := by
                    rw [hpq]; field_simp [hq_pos.ne']
                  rw [this]; dsimp [q']; field_simp [hq_pos.ne', show q.toReal - 1 ≠ 0 by linarith]]
                have hmp_sub : MeasurePreserving (fun y : UnitAddTorus (Fin d) => x - y) volume volume := by
                  have h1 := Measure.measurePreserving_neg (volume : Measure (UnitAddTorus (Fin d)))
                  have h2 := measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) x
                  simpa [sub_eq_add_neg, Function.comp_def] using h2.comp h1
                have hsh := hmp_sub.lintegral_comp_emb
                  (Homeomorph.subLeft x).measurableEmbedding (fun z => ‖K z‖ₑ)
                rw [hsh]
              · have hp_gt1 : 1 < p.toReal := lt_of_le_of_ne hp_ge (Ne.symm hp1)
                have hr_gt1 : 1 < r.toReal := lt_of_le_of_ne hr_ge (Ne.symm hr1)
                let α : ℝ := (q' * (1 - p.toReal⁻¹))⁻¹
                let β : ℝ := (q' * (1 - r.toReal⁻¹))⁻¹
                have hsum_inv : α⁻¹ + β⁻¹ = 1 := by
                  dsimp [α, β, q']
                  simp only [inv_inv]
                  have : 1 - p.toReal⁻¹ + (1 - r.toReal⁻¹) = 1 - q.toReal⁻¹ := by linarith
                  rw [← mul_add, this]
                  field_simp [hq_pos.ne', show q.toReal - 1 ≠ 0 by linarith]
                have hαβ : α.HolderConjugate β := by
                  rw [Real.holderConjugate_iff]
                  have hαi_pos : 0 < α⁻¹ := by
                    dsimp [α]; rw [inv_inv]
                    exact mul_pos hq'_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1))
                  have hβi_pos : 0 < β⁻¹ := by
                    dsimp [β]; rw [inv_inv]
                    exact mul_pos hq'_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt1))
                  exact ⟨(inv_lt_one_iff₀.mp (by linarith)).resolve_left
                    (not_le.mpr (inv_pos.mp hαi_pos)), hsum_inv⟩
                have hh2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hαβ
                  (f := fun y => ‖K (x - y)‖ₑ ^ (q' * r.toReal * (1 - p.toReal⁻¹)))
                  (g := fun y => ‖f y‖ₑ ^ (q' * p.toReal * (1 - r.toReal⁻¹)))
                  (hKx_m.pow_const _) (hf_m.pow_const _)
                have hα_mul : q' * r.toReal * (1 - p.toReal⁻¹) * α = r.toReal := by
                  dsimp [α]; field_simp [hq'_pos.ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)).ne']
                have hβ_mul : q' * p.toReal * (1 - r.toReal⁻¹) * β = p.toReal := by
                  dsimp [β]; field_simp [hq'_pos.ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt1)).ne']
                have h := ENNReal.rpow_le_rpow hh2 (div_nonneg hq_pos.le hq'_pos.le)
                rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hq_pos.le hq'_pos.le),
                    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
                refine h.trans_eq ?_
                have h1e : 1 / α * (q.toReal / q') = q.toReal * (1 - p.toReal⁻¹) := by
                  dsimp [α]; field_simp [hq'_pos.ne']
                have h2e : 1 / β * (q.toReal / q') = q.toReal * (1 - r.toReal⁻¹) := by
                  dsimp [β]; field_simp [hq'_pos.ne']
                rw [h1e, h2e]
                congr 1
                · congr 1
                  have hmp_sub : MeasurePreserving (fun y : UnitAddTorus (Fin d) => x - y) volume volume := by
                    have h1 := Measure.measurePreserving_neg (volume : Measure (UnitAddTorus (Fin d)))
                    have h2 := measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) x
                    simpa [sub_eq_add_neg, Function.comp_def] using h2.comp h1
                  have hsh := hmp_sub.lintegral_comp_emb
                    (Homeomorph.subLeft x).measurableEmbedding (fun z => ‖K z‖ₑ ^ r.toReal)
                  rw [← hsh]
                  refine lintegral_congr fun y => ?_
                  rw [← ENNReal.rpow_mul, hα_mul]
                · congr 1; refine lintegral_congr fun y => ?_
                  rw [← ENNReal.rpow_mul, hβ_mul]
          exact hstep1.trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hstep2 bot_le)
        calc ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ) ^ q.toReal
            ≤ ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ ^ r.toReal * ‖f y‖ₑ ^ p.toReal) *
                ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹)) *
                  (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹))) :=
              lintegral_mono fun x => by simpa only [mul_assoc] using hinner x
          _ = (∫⁻ x, ∫⁻ y, ‖K (x - y)‖ₑ ^ r.toReal * ‖f y‖ₑ ^ p.toReal) *
                ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹)) *
                  (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹))) :=
              lintegral_mul_const'' _ ((((hK.comp (continuous_fst.sub continuous_snd)).enorm.measurable.aemeasurable.pow_const _).mul
                (hf.enorm.comp_snd.pow_const _)).lintegral_prod_right')
          _ = ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) * ∫⁻ y, ‖f y‖ₑ ^ p.toReal) *
                ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹)) *
                  (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹))) := by
              congr 1
              rw [lintegral_lintegral_swap
                (((hK.comp (continuous_fst.sub continuous_snd)).enorm.measurable.aemeasurable.pow_const _).mul
                  (hf.enorm.comp_snd.pow_const _))]
              have heq1 : (∫⁻ y, ∫⁻ x, ‖K (x - y)‖ₑ ^ r.toReal * ‖f y‖ₑ ^ p.toReal) =
                  ∫⁻ y, (∫⁻ z, ‖K z‖ₑ ^ r.toReal) * ‖f y‖ₑ ^ p.toReal := by
                refine lintegral_congr fun y => ?_
                have hKm : Measurable (fun x : UnitAddTorus (Fin d) => ‖K (x - y)‖ₑ ^ r.toReal) :=
                  (hK.comp (continuous_id.sub continuous_const)).enorm.measurable.pow_const _
                rw [lintegral_mul_const _ hKm, hK_mp y]
              rw [heq1, lintegral_const_mul'' _ (hf.enorm.pow_const _)]
          _ = (∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal / r.toReal) *
                (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal) := by
              have hKexp : 1 + q.toReal * (1 - p.toReal⁻¹) = q.toReal / r.toReal := by
                calc 1 + q.toReal * (1 - p.toReal⁻¹)
                    = q.toReal * (q.toReal⁻¹ + (1 - p.toReal⁻¹)) := by
                      rw [mul_add, mul_inv_cancel₀ hq_pos.ne']
                  _ = q.toReal * r.toReal⁻¹ := by congr 1; linarith
                  _ = q.toReal / r.toReal := (div_eq_mul_inv _ _).symm
              have hfexp : 1 + q.toReal * (1 - r.toReal⁻¹) = q.toReal / p.toReal := by
                calc 1 + q.toReal * (1 - r.toReal⁻¹)
                    = q.toReal * (q.toReal⁻¹ + (1 - r.toReal⁻¹)) := by
                      rw [mul_add, mul_inv_cancel₀ hq_pos.ne']
                  _ = q.toReal * p.toReal⁻¹ := by congr 1; linarith
                  _ = q.toReal / p.toReal := (div_eq_mul_inv _ _).symm
              calc ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) * ∫⁻ y, ‖f y‖ₑ ^ p.toReal) *
                      ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹)) *
                        (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹)))
                  = ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (1 : ℝ) *
                        (∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal * (1 - p.toReal⁻¹))) *
                      ((∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (1 : ℝ) *
                        (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal * (1 - r.toReal⁻¹))) := by
                      rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
                _ = _ := by
                    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one
                          (mul_nonneg hq_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp_ge))),
                        ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one
                          (mul_nonneg hq_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr_ge))),
                        hKexp, hfexp]
    calc (∫⁻ x, ‖torusConv K f x‖ₑ ^ q.toReal) ^ q.toReal⁻¹
        ≤ (∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ) ^ q.toReal) ^ q.toReal⁻¹ :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt_enorm x) hq_pos.le)
            (by positivity)
      _ ≤ ((∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ (q.toReal / r.toReal) *
            (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal)) ^ q.toReal⁻¹ :=
          ENNReal.rpow_le_rpow hcore (by positivity)
      _ = (∫⁻ z, ‖K z‖ₑ ^ r.toReal) ^ r.toReal⁻¹ * (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ p.toReal⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hq_pos.ne']

/-! ## Uniform `L^p` Boundedness of `Δ_j`, `S_j`, and Full Bernstein Inequalities -/

/-- Periodic convolution kernel of the Littlewood–Paley block `Δ_j`. -/
def dyadicKernel (d : ℕ) (j : ℤ) : C(UnitAddTorus (Fin d), ℂ) :=
  if j < -1 then 0
  else if j = -1 then torusKernel (fun ξ => (lpCutoff d ξ : ℂ)) 0
  else torusKernel (fun ξ => (lpShell d ξ : ℂ)) j.toNat

/-- Periodic convolution kernel of the low-frequency sum `S_j`. -/
def lowKernel (d : ℕ) (j : ℤ) : C(UnitAddTorus (Fin d), ℂ) :=
  if j ≤ -1 then 0 else torusKernel (fun ξ => (lpCutoff d ξ : ℂ)) j.toNat

/-- Thickened periodic kernel equal to `1` on the support of `S_j` (for `j ≥ 0`). -/
def thickLowKernel (d : ℕ) (j : ℕ) : C(UnitAddTorus (Fin d), ℂ) :=
  torusKernel (fun ξ => (thickLowCutoff d ξ : ℂ)) j

/-- Thickened periodic kernel equal to `1` on the support of `Δ_j` (for `j ≥ 0`). -/
def thickShellKernel (d : ℕ) (j : ℕ) : C(UnitAddTorus (Fin d), ℂ) :=
  torusKernel (fun ξ => (thickShellCutoff d ξ : ℂ)) j

private theorem continuousMap_eq_of_mFourierCoeff_eq {d : ℕ}
    {f g : C(UnitAddTorus (Fin d), ℂ)}
    (h : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (⇑f) k = UnitAddTorus.mFourierCoeff (⇑g) k) :
    f = g := by
  have hlp : ContinuousMap.toLp 2 volume ℂ f = ContinuousMap.toLp 2 volume ℂ g := by
    apply (PeriodicSobolev.toL2Equiv d).symm.injective
    apply PeriodicSobolev.ext_coeff; intro k
    rw [PeriodicSobolev.coeff_toL2Equiv_symm, PeriodicSobolev.coeff_toL2Equiv_symm,
        UnitAddTorus.mFourierCoeff_toLp, UnitAddTorus.mFourierCoeff_toLp, h k]
  have hae : (⇑f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] ⇑g := by
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume f,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g,
      show (⇑(ContinuousMap.toLp 2 volume ℂ f) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          ⇑(ContinuousMap.toLp 2 volume ℂ g) from by rw [hlp]] with x h1 h2 h3
    exact h1.symm.trans (h3.trans h2)
  exact ContinuousMap.ext fun x => congr_fun (f.continuous.ae_eq_iff_eq volume g.continuous |>.mp hae) x

/-- Convolution identity for `Δ_j`: `blockPoly d j (mFourierCoeff f) = dyadicKernel d j ⋆ f`. -/
theorem blockPoly_mFourierCoeff_eq_conv {d : ℕ} (j : ℤ) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f volume) (x : UnitAddTorus (Fin d)) :
    blockPoly d j (UnitAddTorus.mFourierCoeff f) x = torusConv (⇑(dyadicKernel d j)) f x := by
  have hcoeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (⇑(blockPoly d j (UnitAddTorus.mFourierCoeff f))) k =
        UnitAddTorus.mFourierCoeff (torusConv (⇑(dyadicKernel d j)) f) k := by
    intro k
    rw [mFourierCoeff_blockPoly,
        mFourierCoeff_torusConv (dyadicKernel d j).continuous hf k]
    congr 1
    unfold dyadicKernel
    split_ifs with h1 h2
    · simp [dyadicSymbol_of_lt h1, UnitAddTorus.mFourierCoeff]
    · subst h2
      rw [mFourierCoeff_torusKernel (R := 3 / 2) (by norm_num)
            (fun ξ hξ => by simp [lpCutoff_eq_zero_of_norm_ge hξ])]
      simp [dyadicSymbol_neg_one]
    · rw [mFourierCoeff_torusKernel (R := 3) (by norm_num)
            (fun ξ hξ => by simp [lpShell_eq_zero_of_norm_ge hξ])]
      rw [dyadicSymbol_of_nonneg (by omega)]
      simp [Int.toNat_of_nonneg (by omega : 0 ≤ j)]
  have hconv_cont : Continuous (torusConv (⇑(dyadicKernel d j)) f) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (dyadicKernel d j).continuous.continuousOn
    refine continuous_iff_continuousAt.mpr fun x₀ =>
      MeasureTheory.continuousAt_of_dominated (bound := fun y => max M 0 * ‖f y‖)
        (Filter.Eventually.of_forall fun x =>
          ((dyadicKernel d j).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hf.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ae_of_all _ fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _))
        (hf.norm.const_mul (max M 0))
        (ae_of_all _ fun y => ((dyadicKernel d j).continuous.comp
          (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const)
  exact congr_arg (fun g : C(UnitAddTorus (Fin d), ℂ) => g x)
    (continuousMap_eq_of_mFourierCoeff_eq (f := blockPoly d j (UnitAddTorus.mFourierCoeff f))
      (g := ⟨torusConv (⇑(dyadicKernel d j)) f, hconv_cont⟩) hcoeff)

/-- Convolution identity for `S_j`: `lowPoly d j (mFourierCoeff f) = lowKernel d j ⋆ f`. -/
theorem lowPoly_mFourierCoeff_eq_conv {d : ℕ} (j : ℤ) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f volume) (x : UnitAddTorus (Fin d)) :
    lowPoly d j (UnitAddTorus.mFourierCoeff f) x = torusConv (⇑(lowKernel d j)) f x := by
  have hcoeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (⇑(lowPoly d j (UnitAddTorus.mFourierCoeff f))) k =
        UnitAddTorus.mFourierCoeff (torusConv (⇑(lowKernel d j)) f) k := by
    intro k
    rw [mFourierCoeff_lowPoly,
        mFourierCoeff_torusConv (lowKernel d j).continuous hf k]
    congr 1
    unfold lowKernel
    split_ifs with h1
    · simp [lowSymbol_of_le h1, UnitAddTorus.mFourierCoeff]
    · rw [mFourierCoeff_torusKernel (R := 3 / 2) (by norm_num)
            (fun ξ hξ => by simp [lpCutoff_eq_zero_of_norm_ge hξ])]
      rw [lowSymbol_of_nonneg (by omega)]
      simp [Int.toNat_of_nonneg (by omega : 0 ≤ j)]
  have hconv_cont : Continuous (torusConv (⇑(lowKernel d j)) f) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (lowKernel d j).continuous.continuousOn
    refine continuous_iff_continuousAt.mpr fun x₀ =>
      MeasureTheory.continuousAt_of_dominated (bound := fun y => max M 0 * ‖f y‖)
        (Filter.Eventually.of_forall fun x =>
          ((lowKernel d j).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hf.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ae_of_all _ fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _))
        (hf.norm.const_mul (max M 0))
        (ae_of_all _ fun y => ((lowKernel d j).continuous.comp
          (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const)
  exact congr_arg (fun g : C(UnitAddTorus (Fin d), ℂ) => g x)
    (continuousMap_eq_of_mFourierCoeff_eq (f := lowPoly d j (UnitAddTorus.mFourierCoeff f))
      (g := ⟨torusConv (⇑(lowKernel d j)) f, hconv_cont⟩) hcoeff)

/-- Uniform Littlewood–Paley `L^p` multiplier constant `C_LP(d)`. -/
def lpKernelConst (d : ℕ) : ℝ :=
  max
    (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (lpCutoff d ξ : ℂ)) (R := 3 / 2)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_lpCutoff d))
      (fun _ h => by simp [lpCutoff_eq_zero_of_norm_ge h])).choose
    (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (lpShell d ξ : ℂ)) (R := 3)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_lpShell d))
      (fun _ h => by simp [lpShell_eq_zero_of_norm_ge h])).choose

theorem lpKernelConst_nonneg (d : ℕ) : 0 ≤ lpKernelConst d :=
  le_trans (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (lpCutoff d ξ : ℂ)) (R := 3 / 2)
    (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_lpCutoff d))
    (fun _ h => by simp [lpCutoff_eq_zero_of_norm_ge h])).choose_spec.1 (le_max_left _ _)

theorem eLpNorm_dyadicKernel_one_le (d : ℕ) (j : ℤ) :
    eLpNorm (⇑(dyadicKernel d j)) 1 volume ≤ ENNReal.ofReal (lpKernelConst d) := by
  unfold dyadicKernel
  split_ifs with h1 h2
  · simp
  · have h := (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (lpCutoff d ξ : ℂ)) (R := 3 / 2)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_lpCutoff d))
      (fun _ h => by simp [lpCutoff_eq_zero_of_norm_ge h])).choose_spec.2 0 1 le_rfl
    simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero, mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · have h := (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (lpShell d ξ : ℂ)) (R := 3)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_lpShell d))
      (fun _ h => by simp [lpShell_eq_zero_of_norm_ge h])).choose_spec.2 j.toNat 1 le_rfl
    simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero, mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem eLpNorm_lowKernel_one_le (d : ℕ) (j : ℤ) :
    eLpNorm (⇑(lowKernel d j)) 1 volume ≤ ENNReal.ofReal (lpKernelConst d) := by
  unfold lowKernel
  split_ifs with h1
  · simp
  · have h := (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (lpCutoff d ξ : ℂ)) (R := 3 / 2)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_lpCutoff d))
      (fun _ h => by simp [lpCutoff_eq_zero_of_norm_ge h])).choose_spec.2 j.toNat 1 le_rfl
    simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero, mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- **Uniform `L^p` boundedness of `Δ_j`** (`1 ≤ p ≤ ∞`, all `j : ℤ`):
`‖Δ_j f‖_{L^p} ≤ lpKernelConst d * ‖f‖_{L^p}`. -/
theorem eLpNorm_blockPoly_mFourierCoeff_le {d : ℕ} (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f p volume) :
    eLpNorm (⇑(blockPoly d j (UnitAddTorus.mFourierCoeff f))) p volume ≤
      ENNReal.ofReal (lpKernelConst d) * eLpNorm f p volume := by
  have hf1 : Integrable f volume := hf.integrable hp
  have heq : (⇑(blockPoly d j (UnitAddTorus.mFourierCoeff f))) =
      torusConv (⇑(dyadicKernel d j)) f :=
    funext (blockPoly_mFourierCoeff_eq_conv j hf1)
  rw [heq]
  exact (eLpNorm_torusConv_le (dyadicKernel d j).continuous hf.aestronglyMeasurable
    hp hp le_rfl (by simp [add_comm])).trans
    (mul_le_mul_of_nonneg_right (eLpNorm_dyadicKernel_one_le d j) bot_le)

/-- **Uniform `L^p` boundedness of `S_j`** (`1 ≤ p ≤ ∞`, all `j : ℤ`):
`‖S_j f‖_{L^p} ≤ lpKernelConst d * ‖f‖_{L^p}`. -/
theorem eLpNorm_lowPoly_mFourierCoeff_le {d : ℕ} (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f p volume) :
    eLpNorm (⇑(lowPoly d j (UnitAddTorus.mFourierCoeff f))) p volume ≤
      ENNReal.ofReal (lpKernelConst d) * eLpNorm f p volume := by
  have hf1 : Integrable f volume := hf.integrable hp
  have heq : (⇑(lowPoly d j (UnitAddTorus.mFourierCoeff f))) =
      torusConv (⇑(lowKernel d j)) f :=
    funext (lowPoly_mFourierCoeff_eq_conv j hf1)
  rw [heq]
  exact (eLpNorm_torusConv_le (lowKernel d j).continuous hf.aestronglyMeasurable
    hp hp le_rfl (by simp [add_comm])).trans
    (mul_le_mul_of_nonneg_right (eLpNorm_lowKernel_one_le d j) bot_le)

/-- Universal Bernstein `L^p → L^q` constant `C_B(d)`. -/
def bernsteinConst (d : ℕ) : ℝ :=
  (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (thickLowCutoff d ξ : ℂ)) (R := 2)
    (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_thickLowCutoff d))
    (fun _ h => by simp [thickLowCutoff_eq_zero_of_norm_ge h])).choose

theorem bernsteinConst_nonneg (d : ℕ) : 0 ≤ bernsteinConst d :=
  (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (thickLowCutoff d ξ : ℂ)) (R := 2)
    (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_thickLowCutoff d))
    (fun _ h => by simp [thickLowCutoff_eq_zero_of_norm_ge h])).choose_spec.1

/-- **Bernstein `L^p → L^q` inequality** for any continuous function `g` with Fourier support in
`{‖k‖ ≤ (3/2) * 2^j}` (`j : ℕ`, `1 ≤ p ≤ q ≤ ∞`). -/
theorem eLpNorm_le_bernstein_of_fourier_supp {d : ℕ} (j : ℕ)
    {g : C(UnitAddTorus (Fin d), ℂ)}
    (hsupp : ∀ k : Fin d → ℤ, (3 / 2 : ℝ) * (2 : ℝ) ^ j < ‖intFreq k‖ →
      UnitAddTorus.mFourierCoeff (⇑g) k = 0)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    eLpNorm (⇑g) q volume ≤
      ENNReal.ofReal (bernsteinConst d *
        (2 : ℝ) ^ (((j * d : ℕ) : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
        eLpNorm (⇑g) p volume := by
  have hconv_eq : ⇑g = torusConv (⇑(thickLowKernel d j)) (⇑g) := by
    have hg_int : Integrable (⇑g) volume :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcoeff : ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff (⇑g) k =
          UnitAddTorus.mFourierCoeff (torusConv (⇑(thickLowKernel d j)) (⇑g)) k := by
      intro k
      rw [mFourierCoeff_torusConv (thickLowKernel d j).continuous hg_int k]
      unfold thickLowKernel
      rw [mFourierCoeff_torusKernel (R := 2) (by norm_num)
            (fun ξ hξ => by simp [thickLowCutoff_eq_zero_of_norm_ge hξ])]
      by_cases hk : ‖intFreq k‖ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ j
      · have hle : ‖(2 : ℝ) ^ (-(j : ℤ)) • intFreq k‖ ≤ 3 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (2 : ℝ) ^ (-(j : ℤ)) * ‖intFreq k‖
              ≤ (2 : ℝ) ^ (-(j : ℤ)) * ((3 / 2 : ℝ) * (2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hk (by positivity)
            _ = 3 / 2 := by
                rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(j : ℤ))) (3 / 2), mul_assoc,
                    zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), mul_one]
        rw [thickLowCutoff_eq_one_of_norm_le hle, Complex.ofReal_one, one_mul]
      · rw [hsupp k (lt_of_not_ge hk), mul_zero]
    have hconv_cont : Continuous (torusConv (⇑(thickLowKernel d j)) (⇑g)) := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
        (thickLowKernel d j).continuous.continuousOn
      refine continuous_iff_continuousAt.mpr fun x₀ =>
        MeasureTheory.continuousAt_of_dominated (bound := fun y => max M 0 * ‖g y‖)
          (Filter.Eventually.of_forall fun x =>
            ((thickLowKernel d j).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              hg_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ae_of_all _ fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _))
          (hg_int.norm.const_mul (max M 0))
          (ae_of_all _ fun y => ((thickLowKernel d j).continuous.comp
            (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const)
    exact funext fun x => congr_arg (fun h : C(UnitAddTorus (Fin d), ℂ) => h x)
      (continuousMap_eq_of_mFourierCoeff_eq (f := g)
        (g := ⟨torusConv (⇑(thickLowKernel d j)) (⇑g), hconv_cont⟩) hcoeff)
  have hdiff_nn : 0 ≤ p.toReal⁻¹ - q.toReal⁻¹ := by
    by_cases hqt : q = ⊤
    · subst hqt; simp
    · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top hqt hpq
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpt
      exact sub_nonneg.mpr (inv_anti₀ hp_pos (ENNReal.toReal_mono hqt hpq))
  have hdiff_le : p.toReal⁻¹ - q.toReal⁻¹ ≤ 1 := by
    have h1 : p.toReal⁻¹ ≤ 1 := by
      by_cases hpt : p = ⊤
      · subst hpt; norm_num
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
    linarith [show 0 ≤ q.toReal⁻¹ by positivity]
  -- Handle `p = 1, q = ∞` separately so `r = ⊤` cleanly!
  by_cases hp1_qt : p = 1 ∧ q = ⊤
  · obtain ⟨hp1, hqt⟩ := hp1_qt
    subst hp1; subst hqt
    have hKtop := (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (thickLowCutoff d ξ : ℂ)) (R := 2)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_thickLowCutoff d))
      (fun _ h => by simp [thickLowCutoff_eq_zero_of_norm_ge h])).choose_spec.2 j ⊤ le_top
    simp only [ENNReal.toReal_top, inv_zero, sub_zero, mul_one, ENNReal.toReal_one, inv_one] at hKtop ⊢
    conv_lhs => rw [hconv_eq]
    rw [show thickLowKernel d j =
      torusKernel (fun ξ => (thickLowCutoff d ξ : ℂ)) j from rfl]
    exact (eLpNorm_torusConv_le (torusKernel _ j).continuous g.continuous.aestronglyMeasurable
      le_rfl le_top le_top (by simp)).trans (mul_le_mul_of_nonneg_right hKtop bot_le)
  · have hstrict : 0 < 1 - (p.toReal⁻¹ - q.toReal⁻¹) := by
      by_contra hle; push Not at hle
      have heq : p.toReal⁻¹ - q.toReal⁻¹ = 1 := le_antisymm hdiff_le (by linarith)
      have hqt : q = ⊤ := by
        by_contra hqne
        have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (hp.trans hpq)).ne' hqne
        have hp1le : p.toReal⁻¹ ≤ 1 := by
          by_cases hpt : p = ⊤
          · subst hpt; norm_num
          · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
        linarith [inv_pos.mpr hqpos]
      have hp1 : p = 1 := by
        rw [hqt, ENNReal.toReal_top, inv_zero, sub_zero] at heq
        have hpt : p ≠ ⊤ := by intro h; rw [h] at heq; norm_num at heq
        rw [← ENNReal.ofReal_toReal hpt, inv_eq_one.mp heq, ENNReal.ofReal_one]
      exact hp1_qt ⟨hp1, hqt⟩
    let r' : ℝ≥0∞ := ENNReal.ofReal (1 - (p.toReal⁻¹ - q.toReal⁻¹))⁻¹
    have hr'_ge : 1 ≤ r' := by
      dsimp only [r']; rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_inv₀ hstrict |>.mpr (by linarith))
    have hr'_val : r'.toReal = (1 - (p.toReal⁻¹ - q.toReal⁻¹))⁻¹ :=
      ENNReal.toReal_ofReal (inv_nonneg.mpr hstrict.le)
    have hrel' : p.toReal⁻¹ + r'.toReal⁻¹ = 1 + q.toReal⁻¹ := by
      rw [hr'_val, inv_inv]; ring
    have hKbound := (exists_torusKernel_Lr_bound (d := d) (σ := fun ξ => (thickLowCutoff d ξ : ℂ)) (R := 2)
      (by norm_num) (by norm_num) (Complex.ofRealCLM.contDiff.comp (contDiff_thickLowCutoff d))
      (fun _ h => by simp [thickLowCutoff_eq_zero_of_norm_ge h])).choose_spec.2 j r' hr'_ge
    rw [hr'_val, inv_inv, show 1 - (1 - (p.toReal⁻¹ - q.toReal⁻¹)) = p.toReal⁻¹ - q.toReal⁻¹ by ring]
      at hKbound
    conv_lhs => rw [hconv_eq]
    rw [show thickLowKernel d j =
      torusKernel (fun ξ => (thickLowCutoff d ξ : ℂ)) j from rfl]
    exact (eLpNorm_torusConv_le (torusKernel _ j).continuous g.continuous.aestronglyMeasurable
      hp (hp.trans hpq) hr'_ge hrel').trans (mul_le_mul_of_nonneg_right hKbound bot_le)

/-- **Full Bernstein `L^p → L^q` inequality for `Δ_j`** (`1 ≤ p ≤ q ≤ ∞`, all `j ≥ -1`). -/
theorem eLpNorm_blockPoly_le_bernstein {d : ℕ} {j : ℤ} (hj : -1 ≤ j)
    (c : (Fin d → ℤ) → ℂ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    eLpNorm (⇑(blockPoly d j c)) q volume ≤
      ENNReal.ofReal (bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
        (2 : ℝ) ^ ((max j 0 : ℝ) * (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
        eLpNorm (⇑(blockPoly d j c)) p volume := by
  let j0 : ℕ := (j + 1).toNat
  have hj0_eq : (j0 : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
  have hsupp : ∀ k : Fin d → ℤ, (3 / 2 : ℝ) * (2 : ℝ) ^ j0 < ‖intFreq k‖ →
      UnitAddTorus.mFourierCoeff (⇑(blockPoly d j c)) k = 0 := by
    intro k hk
    rw [mFourierCoeff_blockPoly]
    have hz : dyadicSymbol d j (intFreq k) = 0 := by
      apply dyadicSymbol_eq_zero_of_norm_ge hj
      have hpow : (3 / 2 : ℝ) * (2 : ℝ) ^ j0 = 3 * (2 : ℝ) ^ j := by
        rw [← zpow_natCast, hj0_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      linarith
    simp [hz]
  have hb := eLpNorm_le_bernstein_of_fourier_supp j0 hsupp hp hpq
  refine hb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  have hdiff_nn : 0 ≤ p.toReal⁻¹ - q.toReal⁻¹ := by
    by_cases hqt : q = ⊤
    · subst hqt; simp
    · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top hqt hpq
      exact sub_nonneg.mpr (inv_anti₀
        (ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpt) (ENNReal.toReal_mono hqt hpq))
  have hdiff_le : p.toReal⁻¹ - q.toReal⁻¹ ≤ 1 := by
    have h1 : p.toReal⁻¹ ≤ 1 := by
      by_cases hpt : p = ⊤
      · subst hpt; norm_num
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
    linarith [show 0 ≤ q.toReal⁻¹ by positivity]
  have hjeq : (j0 : ℝ) ≤ (max j 0 : ℝ) + 1 := by
    have : (j0 : ℤ) ≤ max j 0 + 1 := by omega
    exact_mod_cast this
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (bernsteinConst_nonneg d)
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  calc (j0 : ℝ) * (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)
      ≤ ((max j 0 : ℝ) + 1) * (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) := by gcongr
    _ = (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) + (max j 0 : ℝ) * (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) := by ring
    _ ≤ (d : ℝ) + (max j 0 : ℝ) * (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Full Bernstein `L^p → L^q` inequality for `S_j`** (`1 ≤ p ≤ q ≤ ∞`, all `j : ℤ`). -/
theorem eLpNorm_lowPoly_le_bernstein {d : ℕ} (j : ℤ) (c : (Fin d → ℤ) → ℂ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    eLpNorm (⇑(lowPoly d j c)) q volume ≤
      ENNReal.ofReal (bernsteinConst d *
        (2 : ℝ) ^ ((max j 0 : ℝ) * (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
        eLpNorm (⇑(lowPoly d j c)) p volume := by
  by_cases hj : j ≤ -1
  · have hz : lowPoly d j c = 0 := by
      ext x; simp [lowPoly, lowSymbol_of_le hj]
    simp [hz]
  · have hj0 : 0 ≤ j := by omega
    have hsupp : ∀ k : Fin d → ℤ, (3 / 2 : ℝ) * (2 : ℝ) ^ j.toNat < ‖intFreq k‖ →
        UnitAddTorus.mFourierCoeff (⇑(lowPoly d j c)) k = 0 := by
      intro k hk
      rw [mFourierCoeff_lowPoly]
      have hz : lowSymbol d j (intFreq k) = 0 := by
        apply lowSymbol_eq_zero_of_norm_ge
        rw [← zpow_natCast, Int.toNat_of_nonneg hj0] at hk
        exact hk.le
      simp [hz]
    have hb := eLpNorm_le_bernstein_of_fourier_supp j.toNat hsupp hp hpq
    have hmax : ((j.toNat * d : ℕ) : ℝ) = (max j 0 : ℝ) * (d : ℝ) := by
      have : (j.toNat : ℤ) = max j 0 := by omega
      push_cast; rw [show (j.toNat : ℝ) = (max j 0 : ℝ) by exact_mod_cast this]
    rwa [hmax] at hb

/-! ## Multi-Index Derivative Bernstein Inequalities (`1 ≤ p ≤ ∞`) -/

/-- Spectral multi-index partial derivative `∂^α` of a frequency block `Δ_j c`, with Fourier
symbol `∏ i : Fin d, (2π i k_i)^(α i)`. -/
def iterDerivBlock (d : ℕ) (α : Fin d → ℕ) (j : ℤ) (c : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k ∈ blockCube d j,
    ((∏ i : Fin d, (Complex.I * (torusFreq k i : ℂ)) ^ α i) *
      (dyadicSymbol d j (intFreq k) : ℂ) * c k) • UnitAddTorus.mFourier k

/-- Order `|α| = ∑ i : Fin d, α i` of a multi-index `α : Fin d → ℕ`. -/
def multiIdxOrder {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, α i

def derivLowSymbol (d : ℕ) (α : Fin d → ℕ) (ξ : Space d) : ℂ :=
  (∏ i : Fin d, (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ α i) * (thickLowCutoff d ξ : ℂ)

def invDerivSymbol (d : ℕ) (m : ℕ) (i : Fin d) (ξ : Space d) : ℂ :=
  let denom : ℝ := ∑ r : Fin d, (2 * Real.pi * ξ r) ^ (2 * m)
  if denom = 0 then 0
  else (((-1 : ℂ) ^ m) * (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m / (denom : ℂ)) *
    (thickShellCutoff d ξ : ℂ)

theorem contDiff_derivLowSymbol (d : ℕ) (α : Fin d → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (derivLowSymbol d α) := by
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Space d =>
      ∏ i : Fin d, (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ α i) := by
    have haux : ∀ S : Finset (Fin d), ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Space d =>
        ∏ i ∈ S, (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ α i) := by
      intro S
      induction S using Finset.induction with
      | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space d => (1 : ℂ)))
      | @insert i S hi ih =>
        have heq : (fun ξ : Space d => ∏ j ∈ insert i S, (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ α j) =
            fun ξ => ((2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ α i) *
              ∏ j ∈ S, (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ α j :=
          funext fun ξ => Finset.prod_insert hi
        rw [heq]
        exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (PiLp.proj 2 (fun _ : Fin d => ℝ) i).contDiff)).pow (α i)).mul ih
    exact haux Finset.univ
  exact hprod.mul (Complex.ofRealCLM.contDiff.comp (contDiff_thickLowCutoff d))

/-- Upper `L^p` Bernstein derivative constant `C_{d,α}`. -/
def bernsteinDerivConst (d : ℕ) (α : Fin d → ℕ) : ℝ :=
  (exists_torusKernel_Lr_bound (d := d) (σ := derivLowSymbol d α) (R := 2)
    (by norm_num) (by norm_num) (contDiff_derivLowSymbol d α)
    (fun _ h => by simp [derivLowSymbol, thickLowCutoff_eq_zero_of_norm_ge h])).choose

/-- **Upper `L^p` Bernstein Derivative Inequality** (all `d : ℕ`, all `1 ≤ p ≤ ∞`, all `α : Fin d → ℕ`,
all `j ≥ -1`):
`‖∂^α Δ_j c‖_{L^p} ≤ bernsteinDerivConst d α * 2^(|α|) * 2^(max j 0 * |α|) * ‖Δ_j c‖_{L^p}`. -/
theorem eLpNorm_iterDerivBlock_le {d : ℕ} (α : Fin d → ℕ) {j : ℤ} (hj : -1 ≤ j)
    (c : (Fin d → ℤ) → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (⇑(iterDerivBlock d α j c)) p volume ≤
      ENNReal.ofReal (bernsteinDerivConst d α * (2 : ℝ) ^ (multiIdxOrder α) *
        (2 : ℝ) ^ (max j 0 * (multiIdxOrder α : ℤ))) *
        eLpNorm (⇑(blockPoly d j c)) p volume := by
  let j0 : ℕ := (j + 1).toNat
  have hj0_eq : (j0 : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
  have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) (derivLowSymbol d α) := contDiff_derivLowSymbol d α
  have hσ_supp : ∀ ξ : Space d, 2 ≤ ‖ξ‖ → derivLowSymbol d α ξ = 0 :=
    fun _ h => by simp [derivLowSymbol, thickLowCutoff_eq_zero_of_norm_ge h]
  let K : C(UnitAddTorus (Fin d), ℂ) := torusKernel (derivLowSymbol d α) j0
  have hconv : (⇑(iterDerivBlock d α j c)) =
      fun x => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) * torusConv (⇑K) (⇑(blockPoly d j c)) x := by
    have hbg_int : Integrable (⇑(blockPoly d j c)) volume :=
      (blockPoly d j c).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcont_rhs : Continuous (fun x =>
        ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) * torusConv (⇑K) (⇑(blockPoly d j c)) x) := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x₀ =>
        MeasureTheory.continuousAt_of_dominated (bound := fun y => max M 0 * ‖blockPoly d j c y‖)
          (Filter.Eventually.of_forall fun x =>
            (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              hbg_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ae_of_all _ fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _))
          (hbg_int.norm.const_mul (max M 0))
          (ae_of_all _ fun y => (K.continuous.comp
            (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const))
    refine funext fun x => congr_arg (fun h : C(UnitAddTorus (Fin d), ℂ) => h x)
      (continuousMap_eq_of_mFourierCoeff_eq (f := iterDerivBlock d α j c)
        (g := ⟨_, hcont_rhs⟩) fun k => ?_)
    have hrhs_c : UnitAddTorus.mFourierCoeff
        (fun y => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) * torusConv (⇑K) (⇑(blockPoly d j c)) y) k =
        ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) *
          (UnitAddTorus.mFourierCoeff (⇑K) k *
            UnitAddTorus.mFourierCoeff (⇑(blockPoly d j c)) k) := by
      rw [show (fun y => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) * torusConv (⇑K) (⇑(blockPoly d j c)) y) =
            fun y => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) • torusConv (⇑K) (⇑(blockPoly d j c)) y from rfl]
      rw [UnitAddTorus.mFourierCoeff, show (∫ t, UnitAddTorus.mFourier (-k) t •
          (((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) • torusConv (⇑K) (⇑(blockPoly d j c)) t)) =
          ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) *
            ∫ t, UnitAddTorus.mFourier (-k) t • torusConv (⇑K) (⇑(blockPoly d j c)) t by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => by simp [smul_eq_mul]; ring)]
      exact congr_arg _ (mFourierCoeff_torusConv K.continuous hbg_int k)
    change UnitAddTorus.mFourierCoeff (⇑(iterDerivBlock d α j c)) k =
      UnitAddTorus.mFourierCoeff
        (fun y => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) * torusConv (⇑K) (⇑(blockPoly d j c)) y) k
    rw [hrhs_c, mFourierCoeff_torusKernel (R := 2) (by norm_num) hσ_supp j0 k,
        mFourierCoeff_blockPoly]
    unfold iterDerivBlock
    rw [mFourierCoeff_finset_sum_mFourier]
    by_cases hdy : dyadicSymbol d j (intFreq k) = 0
    · simp [hdy]
    · have hkmem : k ∈ blockCube d j := mem_blockCube_of_dyadicSymbol_ne_zero hj hdy
      rw [ite_eq_left hkmem]
      have hle : ‖(2 : ℝ) ^ (-(j0 : ℤ)) • intFreq k‖ ≤ 3 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hlt := norm_lt_of_dyadicSymbol_ne_zero hj hdy
        calc (2 : ℝ) ^ (-(j0 : ℤ)) * ‖intFreq k‖
            ≤ (2 : ℝ) ^ (-(j0 : ℤ)) * (3 * (2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hlt.le (by positivity)
          _ = 3 / 2 := by
              rw [hj0_eq, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
              rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-j) * (2 : ℝ)⁻¹) 3, mul_assoc,
                  mul_assoc, mul_comm (2 : ℝ)⁻¹ ((2 : ℝ) ^ j), ← mul_assoc ((2 : ℝ) ^ (-j)),
                  ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]
              norm_num
      simp only [derivLowSymbol, thickLowCutoff_eq_one_of_norm_le hle, Complex.ofReal_one, mul_one]
      have hprod_eq :
          ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) *
            ∏ i : Fin d, (2 * Real.pi * Complex.I * (((2 : ℝ) ^ (-(j0 : ℤ)) • intFreq k) i : ℂ)) ^ α i =
          ∏ i : Fin d, (Complex.I * (torusFreq k i : ℂ)) ^ α i := by
        have h2 : ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) =
            ∏ i : Fin d, (((2 : ℝ) ^ j0 : ℂ) ^ α i) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]; rfl
        rw [h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← mul_pow]; congr 1
        simp only [PiLp.smul_apply, smul_eq_mul, intFreq_apply, torusFreq_apply]
        have hcancel : (2 : ℝ) ^ j0 * (2 : ℝ) ^ (-(j0 : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        push_cast
        have hcancel_c : ((2 : ℝ) ^ j0 : ℂ) * ((2 : ℝ) ^ (-(j0 : ℤ)) : ℂ) = 1 := by
          exact_mod_cast hcancel
        calc ((2 : ℝ) ^ j0 : ℂ) *
                (2 * Real.pi * Complex.I * (((2 : ℝ) ^ (-(j0 : ℤ)) : ℂ) * (k i : ℂ)))
            = (((2 : ℝ) ^ j0 : ℂ) * ((2 : ℝ) ^ (-(j0 : ℤ)) : ℂ)) *
                (Complex.I * (2 * Real.pi * (k i : ℂ))) := by ring
          _ = Complex.I * (2 * Real.pi * (k i : ℂ)) := by rw [hcancel_c, one_mul]
      rw [← mul_assoc, ← mul_assoc, hprod_eq]
  rw [hconv]
  have hK1 := (exists_torusKernel_Lr_bound (d := d) (σ := derivLowSymbol d α) (R := 2)
    (by norm_num) (by norm_num) hσ_cd hσ_supp).choose_spec.2 j0 1 le_rfl
  simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero, mul_one] at hK1
  have hscale :
      eLpNorm (fun x => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) *
          torusConv (⇑K) (⇑(blockPoly d j c)) x) p volume =
        ENNReal.ofReal ((2 : ℝ) ^ (j0 * multiIdxOrder α)) *
          eLpNorm (torusConv (⇑K) (⇑(blockPoly d j c))) p volume := by
    rw [show (fun x => ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) *
          torusConv (⇑K) (⇑(blockPoly d j c)) x) =
          ((2 : ℝ) ^ (j0 * multiIdxOrder α) : ℂ) • torusConv (⇑K) (⇑(blockPoly d j c)) from rfl,
        eLpNorm_const_smul, ← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_ofNat]
  rw [hscale]
  have hY := (eLpNorm_torusConv_le K.continuous (blockPoly d j c).continuous.aestronglyMeasurable
    hp hp le_rfl (by simp [add_comm])).trans (mul_le_mul_of_nonneg_right hK1 bot_le)
  refine (mul_le_mul_of_nonneg_left hY bot_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
  have hpow_le : (2 : ℝ) ^ (j0 * multiIdxOrder α) ≤
      (2 : ℝ) ^ multiIdxOrder α * (2 : ℝ) ^ (max j 0 * (multiIdxOrder α : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast (2 : ℝ) (multiIdxOrder α), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have : (j0 : ℤ) ≤ max j 0 + 1 := by omega
    push_cast; nlinarith
  have hC_nn : 0 ≤ bernsteinDerivConst d α :=
    (exists_torusKernel_Lr_bound (d := d) (σ := derivLowSymbol d α) (R := 2)
      (by norm_num) (by norm_num) hσ_cd hσ_supp).choose_spec.1
  calc (2 : ℝ) ^ (j0 * multiIdxOrder α) * bernsteinDerivConst d α
      = bernsteinDerivConst d α * (2 : ℝ) ^ (j0 * multiIdxOrder α) := mul_comm _ _
    _ ≤ bernsteinDerivConst d α *
          ((2 : ℝ) ^ multiIdxOrder α * (2 : ℝ) ^ (max j 0 * (multiIdxOrder α : ℤ))) :=
        mul_le_mul_of_nonneg_left hpow_le hC_nn
    _ = bernsteinDerivConst d α * (2 : ℝ) ^ multiIdxOrder α *
          (2 : ℝ) ^ (max j 0 * (multiIdxOrder α : ℤ)) := by ring

theorem contDiff_invDerivSymbol (d m : ℕ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (invDerivSymbol d m i) := by
  let denom : Space d → ℝ := fun ξ => ∑ r : Fin d, (2 * Real.pi * ξ r) ^ (2 * m)
  have hdenom_cd : ContDiff ℝ (⊤ : ℕ∞) denom :=
    ContDiff.sum fun r _ =>
      (contDiff_const.mul (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) r).contDiff).pow (2 * m)
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h0 : ‖ξ‖ < 1 / 2
  · have hev : invDerivSymbol d m i =ᶠ[𝓝 ξ] fun _ => 0 := by
      have hopen : IsOpen {η : Space d | ‖η‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
      exact Filter.eventually_of_mem (hopen.mem_nhds h0) fun η hη => by
        simp [invDerivSymbol, thickShellCutoff_eq_zero_of_norm_le hη.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at h0
    have hpos : 0 < denom ξ := by
      have hne : ξ ≠ 0 := by intro hz; rw [hz, norm_zero] at h0; norm_num at h0
      obtain ⟨r, hr⟩ : ∃ r : Fin d, ξ r ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by ext r; exact hall r)
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun s => (2 * Real.pi * ξ s) ^ (2 * m))
        (fun s _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) (Finset.mem_univ r))
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (mul_ne_zero (by positivity) hr)) m
    have hopen : IsOpen {η : Space d | 0 < denom η} :=
      isOpen_lt continuous_const hdenom_cd.continuous
    have hev : invDerivSymbol d m i =ᶠ[𝓝 ξ] fun η =>
        (((-1 : ℂ) ^ m) * (2 * Real.pi * Complex.I * (η i : ℂ)) ^ m / (denom η : ℂ)) *
          (thickShellCutoff d η : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hpos) fun η hη => by
        change (if denom η = 0 then 0 else _) = _
        rw [ite_eq_right (ne_of_gt hη)]
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun η =>
        (((-1 : ℂ) ^ m) * (2 * Real.pi * Complex.I * (η i : ℂ)) ^ m * (((denom η)⁻¹ : ℝ) : ℂ)) *
          (thickShellCutoff d η : ℂ)) ξ := by
      refine (((contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).contDiff)).pow m)).contDiffAt).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (hdenom_cd.contDiffAt.inv hpos.ne'))).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_thickShellCutoff d)).contDiffAt)
    exact hcd.congr_of_eventuallyEq (hev.mono fun η hη => by
      rw [hη]; dsimp only
      rw [div_eq_mul_inv, Complex.ofReal_inv])

/-- Lower `L^p` Bernstein derivative constant `C'_{d,m}`. -/
def bernsteinLowerDerivConst (d m : ℕ) : ℝ :=
  ∑ i : Fin d,
    (exists_torusKernel_Lr_bound (d := d) (σ := invDerivSymbol d m i) (R := 4)
      (by norm_num) le_rfl (contDiff_invDerivSymbol d m i)
      (fun _ h => by simp [invDerivSymbol, thickShellCutoff_eq_zero_of_norm_ge h])).choose

/-- **Lower `L^p` Bernstein Derivative Inequality** (all `d : ℕ`, all `m : ℕ`, all `1 ≤ p ≤ ∞`,
all `j ≥ 0`):
`2^(j * m) * ‖Δ_j c‖_{L^p} ≤ bernsteinLowerDerivConst d m * ∑ i : Fin d, ‖∂_i^m Δ_j c‖_{L^p}`. -/
theorem eLpNorm_blockPoly_le_sum_iterDeriv {d : ℕ} (m : ℕ) {j : ℤ} (hj : 0 ≤ j)
    (c : (Fin d → ℤ) → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal ((2 : ℝ) ^ (j.toNat * m)) * eLpNorm (⇑(blockPoly d j c)) p volume ≤
      ENNReal.ofReal (bernsteinLowerDerivConst d m) *
        ∑ i : Fin d, eLpNorm (⇑(iterDerivBlock d (Pi.single i m) j c)) p volume := by
  let jn : ℕ := j.toNat
  have hjn_eq : (jn : ℤ) = j := Int.toNat_of_nonneg hj
  let Ki : Fin d → C(UnitAddTorus (Fin d), ℂ) := fun i => torusKernel (invDerivSymbol d m i) jn
  have hsum_eq : (fun x => ((2 : ℝ) ^ (jn * m) : ℂ) * blockPoly d j c x) =
      fun x => ∑ i : Fin d, torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) x := by
    have hcont_r : Continuous (fun x =>
        ∑ i : Fin d, torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) x) := by
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hgi : Integrable (⇑(iterDerivBlock d (Pi.single i m) j c)) volume :=
        (iterDerivBlock d (Pi.single i m) j c).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (Ki i).continuous.continuousOn
      exact continuous_iff_continuousAt.mpr fun x₀ =>
        MeasureTheory.continuousAt_of_dominated (bound := fun y => max M 0 * ‖iterDerivBlock d (Pi.single i m) j c y‖)
          (Filter.Eventually.of_forall fun x =>
            ((Ki i).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              hgi.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ae_of_all _ fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _))
          (hgi.norm.const_mul (max M 0))
          (ae_of_all _ fun y => ((Ki i).continuous.comp
            (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const)
    refine funext fun x => congr_arg (fun h : C(UnitAddTorus (Fin d), ℂ) => h x)
      (continuousMap_eq_of_mFourierCoeff_eq (f := ((2 : ℝ) ^ (jn * m) : ℂ) • blockPoly d j c)
        (g := ⟨_, hcont_r⟩) fun k => ?_)
    have hL : UnitAddTorus.mFourierCoeff (⇑(((2 : ℝ) ^ (jn * m) : ℂ) • blockPoly d j c)) k =
        ((2 : ℝ) ^ (jn * m) : ℂ) * ((dyadicSymbol d j (intFreq k) : ℂ) * c k) := by
      rw [← mFourierCoeff_blockPoly j c k]
      unfold UnitAddTorus.mFourierCoeff
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => by simp [smul_eq_mul]; ring)
    have hR : UnitAddTorus.mFourierCoeff
        (fun y => ∑ i : Fin d, torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) y) k =
        ∑ i : Fin d, UnitAddTorus.mFourierCoeff (⇑(Ki i)) k *
          UnitAddTorus.mFourierCoeff (⇑(iterDerivBlock d (Pi.single i m) j c)) k := by
      unfold UnitAddTorus.mFourierCoeff
      simp_rw [smul_eq_mul, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ => ?_]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact mFourierCoeff_torusConv (Ki i).continuous
          ((iterDerivBlock d (Pi.single i m) j c).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) k
      · have hgi : Integrable (⇑(iterDerivBlock d (Pi.single i m) j c)) volume :=
          (iterDerivBlock d (Pi.single i m) j c).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (Ki i).continuous.continuousOn
        have hcont_i : Continuous (torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c))) :=
          continuous_iff_continuousAt.mpr fun x₀ =>
            MeasureTheory.continuousAt_of_dominated (bound := fun y => max M 0 * ‖iterDerivBlock d (Pi.single i m) j c y‖)
              (Filter.Eventually.of_forall fun x =>
                ((Ki i).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                  hgi.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => ae_of_all _ fun y => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _))
              (hgi.norm.const_mul (max M 0))
              (ae_of_all _ fun y => ((Ki i).continuous.comp
                (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const)
        exact ((UnitAddTorus.mFourier (-k)).continuous.mul hcont_i).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    change UnitAddTorus.mFourierCoeff (⇑(((2 : ℝ) ^ (jn * m) : ℂ) • blockPoly d j c)) k =
      UnitAddTorus.mFourierCoeff
        (fun y => ∑ i : Fin d, torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) y) k
    rw [hL, hR]
    by_cases hdy : dyadicSymbol d j (intFreq k) = 0
    · simp only [hdy, Complex.ofReal_zero, zero_mul, mul_zero]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      unfold iterDerivBlock
      rw [mFourierCoeff_finset_sum_mFourier]
      split_ifs <;> simp [hdy]
    · have hkmem : k ∈ blockCube d j := mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hdy
      have hgt : (2 : ℝ) ^ j < ‖intFreq k‖ := norm_gt_of_dyadicSymbol_ne_zero hj hdy
      have hlt : ‖intFreq k‖ < 3 * (2 : ℝ) ^ j := norm_lt_of_dyadicSymbol_ne_zero (by omega) hdy
      have hξ_lo : 1 ≤ ‖(2 : ℝ) ^ (-(jn : ℤ)) • intFreq k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hjn_eq]
        calc (1 : ℝ) = (2 : ℝ) ^ (-j) * (2 : ℝ) ^ j := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
          _ ≤ (2 : ℝ) ^ (-j) * ‖intFreq k‖ := mul_le_mul_of_nonneg_left hgt.le (by positivity)
      have hξ_hi : ‖(2 : ℝ) ^ (-(jn : ℤ)) • intFreq k‖ ≤ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hjn_eq]
        calc (2 : ℝ) ^ (-j) * ‖intFreq k‖
            ≤ (2 : ℝ) ^ (-j) * (3 * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hlt.le (by positivity)
          _ = 3 := by
              rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-j)) 3, mul_assoc,
                  ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
      let ξ : Space d := (2 : ℝ) ^ (-(jn : ℤ)) • intFreq k
      let denom : ℝ := ∑ r : Fin d, (2 * Real.pi * ξ r) ^ (2 * m)
      have hdenom_pos : 0 < denom := by
        have hne : ξ ≠ 0 := by
          intro hz; change 1 ≤ ‖ξ‖ at hξ_lo; rw [hz, norm_zero] at hξ_lo; norm_num at hξ_lo
        obtain ⟨r, hr⟩ : ∃ r : Fin d, ξ r ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (by ext r; exact hall r)
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun s => (2 * Real.pi * ξ s) ^ (2 * m))
          (fun s _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) (Finset.mem_univ r))
        rw [pow_mul]
        exact pow_pos (sq_pos_of_ne_zero (mul_ne_zero (by positivity) hr)) m
      have hterm : ∀ i : Fin d,
          UnitAddTorus.mFourierCoeff (⇑(Ki i)) k *
            UnitAddTorus.mFourierCoeff (⇑(iterDerivBlock d (Pi.single i m) j c)) k =
          ((((2 * Real.pi * ξ i) ^ (2 * m) : ℝ) : ℂ) / (denom : ℂ)) *
            (((2 : ℝ) ^ (jn * m) : ℂ) * ((dyadicSymbol d j (intFreq k) : ℂ) * c k)) := by
        intro i
        rw [mFourierCoeff_torusKernel (R := 4) le_rfl
              (fun _ h => by simp [invDerivSymbol, thickShellCutoff_eq_zero_of_norm_ge h]) jn k]
        unfold iterDerivBlock
        rw [mFourierCoeff_finset_sum_mFourier, ite_eq_left hkmem]
        have hprod_single :
            ∏ r : Fin d, (Complex.I * (torusFreq k r : ℂ)) ^ (Pi.single i m r) =
              (Complex.I * (torusFreq k i : ℂ)) ^ m := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hprod_single]
        simp only [invDerivSymbol, thickShellCutoff_eq_one_of_mem hξ_lo hξ_hi, Complex.ofReal_one,
          mul_one]
        change (if denom = 0 then 0 else
            ((-1 : ℂ) ^ m * (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m / (denom : ℂ))) *
          ((Complex.I * (torusFreq k i : ℂ)) ^ m * (dyadicSymbol d j (intFreq k) : ℂ) * c k) = _
        rw [ite_eq_right hdenom_pos.ne']
        have hrel : Complex.I * (torusFreq k i : ℂ) =
            ((2 : ℝ) ^ jn : ℂ) * (2 * Real.pi * Complex.I * (ξ i : ℂ)) := by
          simp only [ξ, PiLp.smul_apply, smul_eq_mul, intFreq_apply, torusFreq_apply]
          have hcancel : ((2 : ℂ) ^ jn) * ((2 : ℂ) ^ (-(jn : ℤ))) = 1 := by
            rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by norm_num)]
          push_cast
          calc Complex.I * (2 * Real.pi * (k i : ℂ))
              = ((2 : ℂ) ^ jn * (2 : ℂ) ^ (-(jn : ℤ))) *
                  (2 * Real.pi * Complex.I * (k i : ℂ)) := by rw [hcancel, one_mul]; ring
            _ = _ := by ring
        rw [hrel, show (((2 : ℝ) ^ jn : ℂ) * (2 * Real.pi * Complex.I * (ξ i : ℂ))) ^ m =
              ((2 : ℝ) ^ (jn * m) : ℂ) * (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m by
                rw [mul_pow, ← pow_mul]]
        have hnegI : (-1 : ℂ) ^ m * ((2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m *
            (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m) =
            (((2 * Real.pi * ξ i) ^ (2 * m) : ℝ) : ℂ) := by
          rw [← mul_pow, ← mul_pow]
          have : (-1 : ℂ) * ((2 * Real.pi * Complex.I * (ξ i : ℂ)) *
              (2 * Real.pi * Complex.I * (ξ i : ℂ))) =
              (((2 * Real.pi * ξ i) ^ 2 : ℝ) : ℂ) := by
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            push_cast; ring_nf; rw [hI]; ring
          rw [this, pow_mul]; push_cast; rfl
        calc (-1 : ℂ) ^ m * (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m / (denom : ℂ) *
                (((2 : ℝ) ^ (jn * m) : ℂ) * (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m *
                  (dyadicSymbol d j (intFreq k) : ℂ) * c k)
            = ((-1 : ℂ) ^ m * ((2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m *
                (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ m) / (denom : ℂ)) *
                (((2 : ℝ) ^ (jn * m) : ℂ) * ((dyadicSymbol d j (intFreq k) : ℂ) * c k)) := by ring
          _ = _ := by rw [hnegI]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, ← Complex.ofReal_sum]
      change _ = ((denom : ℂ) / (denom : ℂ)) * _
      rw [div_self (Complex.ofReal_ne_zero.mpr hdenom_pos.ne'), one_mul]
  have hscale :
      ENNReal.ofReal ((2 : ℝ) ^ (jn * m)) * eLpNorm (⇑(blockPoly d j c)) p volume =
        eLpNorm (fun x => ((2 : ℝ) ^ (jn * m) : ℂ) * blockPoly d j c x) p volume := by
    rw [show (fun x => ((2 : ℝ) ^ (jn * m) : ℂ) * blockPoly d j c x) =
          ((2 : ℝ) ^ (jn * m) : ℂ) • ⇑(blockPoly d j c) from rfl,
        eLpNorm_const_smul, ← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_ofNat]
  rw [hscale, hsum_eq]
  have htri : eLpNorm (fun x => ∑ i : Fin d,
      torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) x) p volume ≤
      ∑ i : Fin d, eLpNorm (torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c))) p volume := by
    rw [show (fun x => ∑ i : Fin d,
        torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) x) =
        ∑ i : Fin d, torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c)) by
      ext x; simp [Finset.sum_apply]]
    exact eLpNorm_sum_le hp
  let Ci : Fin d → ℝ := fun i =>
    (exists_torusKernel_Lr_bound (d := d) (σ := invDerivSymbol d m i) (R := 4)
      (by norm_num) le_rfl (contDiff_invDerivSymbol d m i)
      (fun _ h => by simp [invDerivSymbol, thickShellCutoff_eq_zero_of_norm_ge h])).choose
  have hCi_nn : ∀ i, 0 ≤ Ci i := fun i =>
    (exists_torusKernel_Lr_bound (d := d) (σ := invDerivSymbol d m i) (R := 4)
      (by norm_num) le_rfl (contDiff_invDerivSymbol d m i)
      (fun _ h => by simp [invDerivSymbol, thickShellCutoff_eq_zero_of_norm_ge h])).choose_spec.1
  refine htri.trans ?_
  calc ∑ i : Fin d, eLpNorm (torusConv (⇑(Ki i)) (⇑(iterDerivBlock d (Pi.single i m) j c))) p volume
      ≤ ∑ i : Fin d, ENNReal.ofReal (Ci i) *
          eLpNorm (⇑(iterDerivBlock d (Pi.single i m) j c)) p volume := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hK1 := (exists_torusKernel_Lr_bound (d := d) (σ := invDerivSymbol d m i) (R := 4)
          (by norm_num) le_rfl (contDiff_invDerivSymbol d m i)
          (fun _ h => by simp [invDerivSymbol, thickShellCutoff_eq_zero_of_norm_ge h])).choose_spec.2 jn 1 le_rfl
        simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero, mul_one] at hK1
        exact (eLpNorm_torusConv_le (Ki i).continuous
          (iterDerivBlock d (Pi.single i m) j c).continuous.aestronglyMeasurable
          hp hp le_rfl (by simp [add_comm])).trans (mul_le_mul_of_nonneg_right hK1 bot_le)
    _ ≤ ∑ i : Fin d, ENNReal.ofReal (bernsteinLowerDerivConst d m) *
          eLpNorm (⇑(iterDerivBlock d (Pi.single i m) j c)) p volume := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (Finset.single_le_sum (fun r _ => hCi_nn r) (Finset.mem_univ i))) bot_le
    _ = ENNReal.ofReal (bernsteinLowerDerivConst d m) *
          ∑ i : Fin d, eLpNorm (⇑(iterDerivBlock d (Pi.single i m) j c)) p volume :=
        (Finset.mul_sum _ _ _).symm

end

end TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley
