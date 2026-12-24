module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Bounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import Mathlib.MeasureTheory.Constructions.Pi
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.FourierSeed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators SchwartzMap

open Filter Set LineDeriv
open scoped SchwartzMap ContDiff Topology BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivatives in the actual Schwartz space commute by the
real C² Schwarz lemma, not by assuming analytic test functions. -/
theorem schwartz_directional_comm (v w : E) (f : 𝓢(E,ℂ)) :
    ∂_{v} (∂_{w} f) = ∂_{w} (∂_{v} f) := by
  ext x
  have he (u : E) : ((∂_{u} f : 𝓢(E,ℂ)) : E → ℂ) = fun y => fderiv ℝ (f : E → ℂ) y u :=
    funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv u f y
  have hs := f.smooth'.fderiv_right (m := (1:ℕ∞ω)) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : E → ℂ)) x :=
    (hs.differentiable (by norm_num)).differentiableAt
  have hcalc (u : E) :
      fderiv ℝ (fun y => fderiv ℝ (f : E → ℂ) y u) x =
        (fderiv ℝ (fderiv ℝ (f : E → ℂ)) x).flip u := by
    rw [fderiv_clm_apply hd (differentiableAt_const u), (hasFDerivAt_const u x).fderiv,
      ContinuousLinearMap.comp_zero,
      zero_add]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    he, he, hcalc, hcalc]
  exact second_derivative_symmetric f.hasFDerivAt hd.hasFDerivAt v w

theorem schwartz_directional_comm_iterated {n : ℕ} (v : E) (m : Fin n → E) (f : 𝓢(E,ℂ)) :
    ∂^{m} (∂_{v} f) = ∂_{v} (∂^{m} f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
      schwartz_directional_comm (m 0) v]

/-- Differentiating the test in a fixed direction and differentiating its
whole j-th jet along that direction are the same, including when the
multilinear arguments are arbitrary. -/
theorem jet_directional_eq {n : ℕ} (m : Fin n → E) (v x : E) (f : 𝓢(E,ℂ)) :
    iteratedFDeriv ℝ n ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) x m =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n (f : E → ℂ) y m) x v := by
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, schwartz_directional_comm_iterated,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [show ((∂^{m} f : 𝓢(E,ℂ)) : E → ℂ) = fun y => iteratedFDeriv ℝ n (f : E → ℂ) y m from
    funext fun y => SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

private theorem testedJetTranslation_hasDerivAt (f : 𝓢(E,ℂ)) (j : ℕ) (v x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => iteratedFDeriv ℝ j (f : E → ℂ) (x-u•v))
      (-(iteratedFDeriv ℝ j ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) (x-t•v))) t := by
  let U := iteratedFDeriv ℝ j (f : E → ℂ)
  have hj : ContDiff ℝ ((j+1 : ℕ):ℕ∞ω) (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hU : Differentiable ℝ U := hj.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _)
  have harg : HasDerivAt (fun u : ℝ => x-u•v) (-v) t := by
    change HasDerivAt ((fun _ : ℝ => x) - (fun u => u•v)) (-v) t
    simpa only [id_eq, one_smul, zero_sub] using
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const v)
  have h := (hU (x-t•v)).hasFDerivAt.comp_hasDerivAt t harg
  have he : fderiv ℝ U (x-t•v) v =
      iteratedFDeriv ℝ j ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) (x-t•v) := by
    ext m
    rw [jet_directional_eq, fderiv_continuousMultilinear_apply_const_apply (hU _)]
  change HasDerivAt (U ∘ (fun u : ℝ => x-u•v))
    (-(iteratedFDeriv ℝ j ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) (x-t•v))) t
  rwa [map_neg, he] at h

/-- Quadratic remainder of the actual Schwartz translation curve in each
seminorm. Hence composing with any fixed tempered functional commutes
with the directional derivative. -/
theorem translation_seminorm_quadratic_remainder (f : 𝓢(E,ℂ)) (k j : ℕ)
    (v : E) (t : ℝ) (ht : ‖t‖ * ‖v‖ ≤ 1) :
    let g : 𝓢(E,ℂ) := ∂_{v} f
    let B := 2^k * (SchwartzMap.seminorm ℂ 0 (j+1) g + SchwartzMap.seminorm ℂ k (j+1) g)
    SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ (t•v) - f + t•g) ≤ B*‖v‖*‖t‖^2 := by
  intro g B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let w := ‖x‖^k
  let U := iteratedFDeriv ℝ j (f : E → ℂ)
  let V := iteratedFDeriv ℝ j (g : E → ℂ)
  let R := w • ((fun u : ℝ => U (x-u•v)-U x) + fun u : ℝ => u•V x)
  have hR (u : ℝ) : HasDerivAt R (w • (V x - V (x-u•v))) u := by
    have hp := testedJetTranslation_hasDerivAt f j v x u
    have he := ((hp.sub_const (U x)).add ((hasDerivAt_id u).smul_const (V x))).const_smul w
    simpa only [R,U,V,g,one_smul,id_eq,neg_add_eq_sub] using he
  let I : Set ℝ := Metric.closedBall 0 ‖t‖
  have hbound (u : ℝ) (hu : u ∈ I) :
      ‖w • (V x - V (x-u•v))‖ ≤ B*‖v‖*‖t‖ := by
    have hu' : ‖u‖ ≤ ‖t‖ := by simpa only [I,Metric.mem_closedBall,dist_zero_right] using hu
    have hnorm : ‖u•v‖ ≤ 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hu' (norm_nonneg _)).trans ht
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [w]; positivity), norm_sub_rev]
    have hh := (SchwartzMap.le_seminorm ℂ k j (g.compSubConstCLM ℂ (u•v) - g) x).trans
      (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.translation_seminorm_at_zero g k j (u•v) hnorm)
    have hG : ((g.compSubConstCLM ℂ (u•v)-g : 𝓢(E,ℂ)) : E → ℂ) =
        (fun y => g (y-u•v))-(g : E→ℂ) := rfl
    have hSmooth : ContDiff ℝ j (g : E → ℂ) := g.smooth'.of_le (by simp)
    rw [hG, iteratedFDeriv_sub (f := fun y => g (y-u•v)) (g := (g : E → ℂ))
      (hSmooth.comp (contDiff_id.sub contDiff_const)) hSmooth, Pi.sub_apply,
      iteratedFDeriv_comp_sub, norm_smul] at hh
    change w * ‖V (x-u•v)-V x‖ ≤ B*(‖u‖*‖v‖) at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu' (norm_nonneg v)) hB).trans_eq (by ring))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hR u).hasDerivWithinAt) hbound (convex_closedBall (0:ℝ) ‖t‖)
    (Metric.mem_closedBall_self (norm_nonneg t))
    (show t ∈ I by simp [I,Metric.mem_closedBall,dist_zero_right])
  have h0 : R 0 = 0 := by simp [R,Pi.smul_apply,Pi.add_apply]
  rw [h0, sub_zero, sub_zero, mul_assoc, ← pow_two] at hMV
  have hF : ((f.compSubConstCLM ℂ (t•v) - f + t•g : 𝓢(E,ℂ)) : E → ℂ) =
    ((fun y => f (y-t•v)) - (f : E→ℂ)) + t • (g : E→ℂ) := rfl
  have hf : ContDiff ℝ j (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hg : ContDiff ℝ j (g : E → ℂ) := g.smooth'.of_le (by simp)
  have hft : ContDiff ℝ j (fun y => f (y-t•v)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [hF, iteratedFDeriv_add (f := (fun y => f (y-t•v)) - (f : E→ℂ))
    (g := t • (g : E→ℂ)) (hft.sub hf) (hg.const_smul t),
    iteratedFDeriv_sub (f := fun y => f (y-t•v)) (g := (f : E→ℂ)) hft hf,
    Pi.add_apply, Pi.sub_apply,
    iteratedFDeriv_const_smul_apply (f := (g : E→ℂ)) (a := t) (x := x) hg.contDiffAt,
    iteratedFDeriv_comp_sub]
  simpa only [R, U, V, Pi.smul_apply, Pi.add_apply, norm_smul, Real.norm_of_nonneg (show 0 ≤ w by dsimp [w]; positivity)] using hMV

/-- Translating a Schwartz test differentiates under any genuine tempered
functional. The proof uses the scalar slope, not a nonexistent Schwartz
space norm or a choice of product tests. -/
theorem tested_translation_hasDerivAt_zero
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ)) (v : E) :
    HasDerivAt (fun t : ℝ => T (f.compSubConstCLM ℂ (t•v))) (-(T (∂_{v} f))) 0 := by
  let g : 𝓢(E,ℂ) := ∂_{v} f
  let Q (t : ℝ) := t⁻¹ • (f.compSubConstCLM ℂ (t•v)-f+t•g)
  have hQ : Tendsto Q (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ 0).2
    rintro ⟨k,j⟩ ε hε
    let B := 2^k * (SchwartzMap.seminorm ℂ 0 (j+1) g + SchwartzMap.seminorm ℂ k (j+1) g)
    have hn0 : Tendsto (fun t : ℝ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun t : ℝ => ‖t‖ * ‖v‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hn0.mul tendsto_const_nhds
    have ht1 : Tendsto (fun t : ℝ => (B*‖v‖)*‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hn0
    filter_upwards [ht0.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
      ht1.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t ht hs hnt
    have ht' : t ≠ 0 := hnt
    change SchwartzMap.seminorm ℂ k j (Q t - 0) < ε
    rw [sub_zero, show Q t = ((t⁻¹:ℝ):ℂ) • (f.compSubConstCLM ℂ (t•v)-f+t•g) from rfl,
      map_smul_eq_mul, Complex.norm_real, norm_inv]
    have hbound := translation_seminorm_quadratic_remainder f k j v t ht.le
    change SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ (t•v)-f+t•g) ≤
      B*‖v‖*‖t‖^2 at hbound
    refine ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_).trans_lt hs
    have hn : ‖t‖ ≠ 0 := by simpa using ht'
    field_simp
  let Tℝ := T.restrictScalars ℝ
  have hT : Tendsto (fun t : ℝ => Tℝ (Q t)-T g) (𝓝[≠] 0) (𝓝 (-(T g))) := by
    simpa only [map_zero, zero_sub, Function.comp_apply] using ((Tℝ.continuous.tendsto 0).comp hQ).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => T g) (𝓝[≠] 0) (𝓝 (T g)))
  apply hasDerivAt_iff_tendsto_slope_zero.2
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  have he : Tℝ (Q t)-T g = t⁻¹ • (T (f.compSubConstCLM ℂ (t•v))-T f) := by
    change Tℝ (t⁻¹ • (f.compSubConstCLM ℂ (t•v)-f+t•g))-Tℝ g = _
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht', one_smul, map_add, add_sub_cancel_right,
      map_smul, map_sub]
    rfl
  simpa only [zero_add, zero_smul, SchwartzMap.compSubConstCLM_zero,
    ContinuousLinearMap.id_apply] using he

/-- At every real shift, the physical translated test derivative is
the corresponding translated Schwartz derivative. -/
theorem tested_translation_hasDerivAt (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ))
    (v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => T (f.compSubConstCLM ℂ (r•v)))
      (-(T ((∂_{v} f : 𝓢(E,ℂ)).compSubConstCLM ℂ (t•v)))) t := by
  let Tt := T.comp (SchwartzMap.compSubConstCLM ℂ (t•v))
  have h := (tested_translation_hasDerivAt_zero Tt f v).tendsto_slope_zero
  apply hasDerivAt_iff_tendsto_slope_zero.2
  change Tendsto _ _ (𝓝 (-(Tt (∂_{v} f))))
  convert h using 1
  funext u
  simp only [Tt, ContinuousLinearMap.comp_apply, zero_add, zero_smul,
    SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply,
    SchwartzMap.compSubConstCLM_comp, ← add_smul, add_comm t u]

/-- Exact identification in every order of real Cauchy derivatives with
tested directional powers of the original Schwartz data. -/
theorem tested_translation_iteratedDeriv (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ))
    (v : E) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun r : ℝ => T (f.compSubConstCLM ℂ (r•v))) t =
      (-1:ℂ)^n * T (((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[n] f).compSubConstCLM ℂ (t•v)) := by
  let D : 𝓢(E,ℂ) → 𝓢(E,ℂ) := fun g => ∂_{v} g
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h : iteratedDeriv n (fun r : ℝ => T (f.compSubConstCLM ℂ (r•v))) =
        fun t => (-1:ℂ)^n * T ((D^[n] f).compSubConstCLM ℂ (t•v)) := funext ih
    rw [iteratedDeriv_succ, h]
    have ht' := (tested_translation_hasDerivAt T (D^[n] f) v t).const_smul ((-1:ℂ)^n)
    change deriv (((-1:ℂ)^n) • fun t => T ((D^[n] f).compSubConstCLM ℂ (t•v))) t =
      (-1:ℂ)^(n+1) * T ((D^[n+1] f).compSubConstCLM ℂ (t•v))
    rw [ht'.deriv, Function.iterate_succ_apply', pow_succ]
    simp only [smul_eq_mul, D]
    ring

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Complex derivatives of a true central-gap continuation agree with the
signed original tested directional derivatives on the positive real axis. -/
theorem complex_cut_derivative_eq_tested
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ)) (v : E) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H openHalf)
    (hReal : ∀ t : ℝ, 0 < t → H t = T (f.compSubConstCLM ℂ (t•v))) (n : ℕ) :
    ∀ t : ℝ, 0 < t →
      iteratedDeriv n H (t:ℂ) =
        (-1:ℂ)^n * T (((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[n] f).compSubConstCLM ℂ (t•v)) := by
  let D : 𝓢(E,ℂ) → 𝓢(E,ℂ) := fun g => ∂_{v} g
  have hA (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k H) openHalf := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using
        hH.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    | succ k hk =>
      rw [iteratedDeriv_succ]
      exact hk.deriv
  induction n with
  | zero => intro t ht; simpa using hReal t ht
  | succ n ih =>
    intro t ht
    have htC : (t:ℂ) ∈ openHalf := by simpa [openHalf] using ht
    have hd : DifferentiableAt ℂ (iteratedDeriv n H) (t:ℂ) :=
      (hA n (t:ℂ) htC).differentiableAt
    have hL := hd.hasDerivAt.comp_ofReal
    have hE : (fun y : ℝ => iteratedDeriv n H (y:ℂ)) =ᶠ[𝓝 t]
        (((-1:ℂ)^n) • fun y => T ((D^[n] f).compSubConstCLM ℂ (y•v))) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact ih y hy
    have hR := (tested_translation_hasDerivAt T (D^[n] f) v t).const_smul ((-1:ℂ)^n)
    rw [iteratedDeriv_succ, ← hL.deriv, hE.deriv_eq, hR.deriv,
      Function.iterate_succ_apply', pow_succ]
    simp only [smul_eq_mul, D]
    ring

theorem complex_cut_derivative_bounds_tested
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ)) (v : E) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H openHalf)
    (hReal : ∀ t : ℝ, 0 < t → H t = T (f.compSubConstCLM ℂ (t•v)))
    {M t r : ℝ} (hM : ∀ z ∈ closedHalf, ‖H z‖ ≤ M) (hr : 0 < r) (hrt : r < t)
    (n : ℕ) :
    ‖T (((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[n] f).compSubConstCLM ℂ (t•v))‖ ≤
      n.factorial*M/r^n := by
  have hb := cauchy_derivative_real_cut_center hH hr hrt hM n
  rwa [complex_cut_derivative_eq_tested T f v hH hReal n t (hr.trans hrt),
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hb

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open scoped NNReal

private theorem physical_shift_eq_smul (m n : ℕ) (t : ℝ) :
    shiftSecondBlock m n t = t • shiftSecondBlock m n 1 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [shiftSecondBlock, Fin.append_left]
  · intro j
    simp only [shiftSecondBlock, Fin.append_right, Pi.smul_apply]
    ext k
    by_cases hk : k = 0
    · subst k
      simp [timeVector, EuclideanSpace.single]
    · simp [timeVector, EuclideanSpace.single, hk]

/-- Cauchy's actual cut estimate controls tested powers of the original
physical right-block derivative, with one finite Schwartz cost for all
tests in the chart, and no assumption of product structure. -/
theorem physical_cut_tested_directional_bound {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsCompact K)
    (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∃ A : Test (m+n) →L[ℂ] 𝓢(Eucl ((m+n)*4),ℂ),
        ∀ (φ : Test (m+n)), tsupport (φ : Tuples (m+n) → ℂ) ⊆ K →
        ∀ (t r : ℝ), 0 < r → r < t → ∀ j : ℕ,
          ‖F (m+n) (fun _ => PUnit.unit)
              (((fun g : Test (m+n) => ∂_{shiftSecondBlock m n 1} g)^[j] φ).compSubConstCLM ℂ
                (shiftSecondBlock m n t))‖ ≤
            j.factorial*(C*weightedTorusCost (A φ) p)/r^j := by
  obtain ⟨p,C,hC,A,J,hHol,_,hReal,hBound⟩ := continuous_linear_analytic_cut h K hK hKU
  refine ⟨p,C,hC,A,fun φ hφ t r hr hrt j => ?_⟩
  let ψ : cutTests (m := m) (n := n) K hK.isClosed := ⟨φ,hφ⟩
  let H := fun z => J z ψ
  let L := F (m+n) (fun _ => PUnit.unit)
  let v := shiftSecondBlock m n 1
  have hL (s : ℝ) (hs : 0 < s) : H s = L (φ.compSubConstCLM ℂ (s•v)) := by
    let s' : ℝ≥0 := ⟨s,hs.le⟩
    change J (realComplex s') ψ = _
    rw [hReal, jointAdvance]
    change L (φ.compSubConstCLM ℂ (shiftSecondBlock m n s)) = _
    rw [physical_shift_eq_smul]
  rw [physical_shift_eq_smul]
  exact complex_cut_derivative_bounds_tested L φ v (hHol ψ) hL
    (fun z hz => hBound z hz ψ) hr hrt j

/-- The global translation directions of an absolute-coordinate ordering
patch have zero tested derivatives. Thus the local analytic seed can work in
absolute slots, without first integrating out a pinned Euclidean anchor. -/
theorem corrected_tested_global_direction_zero {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (φ : Test n) (hp : CollisionFlat φ)
    (w : Fin n → PUnit) (v : Euclidean4) {j : ℕ} (hj : 0 < j) :
    F n w ((fun g : Test n => ∂_{fun _ : Fin n => v} g)^[j] φ) = 0 := by
  let u : Fin n → Euclidean4 := fun _ => v
  let L := F n w
  have he : (fun t : ℝ => L (φ.compSubConstCLM ℂ (t•u))) = fun _ => L φ := by
    funext t
    have hφ : φ.compSubConstCLM ℂ (t•u) = translationTest n (-t•v) φ := by
      ext x
      rw [SchwartzMap.compSubConstCLM_apply, translationTest_apply]
      congr 1
      funext i
      change x i - t•v = x i + (-t)•v
      rw [neg_smul, sub_eq_add_neg]
    rw [hφ]
    exact (h.translations n w φ hp (-t•v)).symm
  have hj' := tested_translation_iteratedDeriv L φ u j 0
  have hc := congrArg (fun G : ℝ → ℂ => iteratedDeriv j G 0) he
  change iteratedDeriv j (fun t : ℝ => L (φ.compSubConstCLM ℂ (t•u))) 0 =
    iteratedDeriv j (fun _ : ℝ => L φ) 0 at hc
  rw [iteratedDeriv_const, ite_eq_right hj.ne'] at hc
  have hz := hc.symm.trans hj'
  rw [zero_smul, SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by norm_num))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation
