module

public import TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip.CauchyRiemann
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-end Dirichlet problem with a harmonic conjugate

For smooth odd 2π-periodic boundary data the two families of decaying
Fourier modes solve the two-end system frequency by frequency. Equivalently
the imaginary-part coefficients are the usual sine-sinh ratios. The scaled
cutoff outside the strip gives a smooth function on the entire ambient
plane, including at both ends and at the four corners of its half-period
rectangle.

See V. Ivrii, *Partial Differential Equations*, §6.2.4, equation (6.2.36).
-/

@[expose] public noncomputable section
open scoped ContDiff Topology
open Set Filter Function Complex ContinuousLinearMap

namespace TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip

private def q (μ τ : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-(frequency n : ℝ)*μ*τ)

private def leftCoeff (μ τ : ℝ) (a b : ℤ → ℝ) (n : ℤ) : ℝ :=
  (q μ τ n * b n - a n) / (1 - q μ τ n ^ 2)

private def rightCoeff (μ τ : ℝ) (a b : ℤ → ℝ) (n : ℤ) : ℝ :=
  -leftCoeff μ τ b a n

private theorem q_pos (μ τ : ℝ) (n : ℤ) : 0 < q μ τ n :=
  Real.exp_pos _

private theorem q_le {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (n : ℤ) :
    q μ τ n ≤ Real.exp (-μ*τ) := by
  apply Real.exp_le_exp.mpr
  have hn : (1 : ℝ) ≤ (frequency n : ℝ) := by exact_mod_cast frequency_pos n
  calc
    _ ≤ -(1 : ℝ)*μ*τ := by gcongr
    _ = _ := by ring

private theorem q_lt_one {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (n : ℤ) :
    q μ τ n < 1 :=
  (q_le hμ hτ n).trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hμ hτ]))

private theorem leftCoeff_rapid {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) : Rapid (leftCoeff μ τ a b) := by
  let d := 1 - Real.exp (-μ*τ)^2
  have hexp : Real.exp (-μ*τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hμ hτ])
  have hd : 0 < d := by
    dsimp [d]
    have h := Real.exp_pos (-μ*τ)
    nlinarith
  intro k
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (((ha k).add (hb k)).mul_left (1/d))
  intro n
  have hden : d ≤ 1 - q μ τ n ^ 2 := by
    dsimp [d]
    have H := pow_le_pow_left₀ (q_pos μ τ n).le (q_le hμ hτ n) 2
    linarith
  have hnum : |q μ τ n * b n - a n| ≤ |a n| + |b n| := by
    calc
      _ ≤ |q μ τ n * b n| + |a n| := abs_sub _ _
      _ = q μ τ n * |b n| + |a n| := by rw [abs_mul, abs_of_pos (q_pos μ τ n)]
      _ ≤ 1 * |b n| + |a n| :=
        add_le_add (mul_le_mul_of_nonneg_right (q_lt_one hμ hτ n).le (abs_nonneg _)) le_rfl
      _ = _ := by ring
  have hbd : |leftCoeff μ τ a b n| ≤ (|a n|+|b n|)/d := by
    rw [leftCoeff, abs_div, abs_of_pos (hd.trans_le hden)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hd hden).trans
      (div_le_div_of_nonneg_right hnum hd.le)
  calc
    _ ≤ (frequency n : ℝ)^k * ((|a n|+|b n|)/d) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

private theorem rightCoeff_rapid {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) : Rapid (rightCoeff μ τ a b) := by
  intro k
  simpa only [rightCoeff, abs_neg] using leftCoeff_rapid hμ hτ hb ha k

private theorem left_eq {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (a b : ℤ → ℝ) (n : ℤ) :
    -leftCoeff μ τ a b n + q μ τ n * rightCoeff μ τ a b n = a n := by
  have hn : 1 - q μ τ n ^ 2 ≠ 0 := by
    have h := q_pos μ τ n
    have h' := q_lt_one hμ hτ n
    nlinarith
  unfold rightCoeff leftCoeff
  field_simp
  ring

private theorem right_eq {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (a b : ℤ → ℝ) (n : ℤ) :
    -q μ τ n * leftCoeff μ τ a b n + rightCoeff μ τ a b n = b n := by
  have hn : 1 - q μ τ n ^ 2 ≠ 0 := by
    have h := q_pos μ τ n
    have h' := q_lt_one hμ hτ n
    nlinarith
  unfold rightCoeff leftCoeff
  field_simp
  ring

private theorem wave_im_hasSum (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) (p : Plane) :
    HasSum (fun n : ℤ => -a n * decay ((frequency n : ℝ)*μ*p.1) *
      Real.sin ((frequency n : ℝ)*p.2)) (wave μ a p).im := by
  have H := Complex.imCLM.hasSum (wave_summable μ a ha p).hasSum
  simp only [Complex.imCLM_apply] at H
  change HasSum _ (wave μ a p).im at H
  convert H using 1
  funext n
  simp only [mode, phase, Complex.real_smul, Complex.mul_im,
    Complex.mul_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_sub]
  ring

private theorem wave_re_hasSum (μ : ℝ) (a : ℤ → ℝ) (ha : Rapid a) (p : Plane) :
    HasSum (fun n : ℤ => a n * decay ((frequency n : ℝ)*μ*p.1) *
      Real.cos ((frequency n : ℝ)*p.2)) (wave μ a p).re := by
  have H := Complex.reCLM.hasSum (wave_summable μ a ha p).hasSum
  simp only [Complex.reCLM_apply] at H
  change HasSum _ (wave μ a p).re at H
  convert H using 1
  funext n
  simp only [mode, phase, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    mul_one, add_zero, sub_zero]
  ring

private theorem wave_im_odd (μ : ℝ) {a : ℤ → ℝ} (ha : Rapid a) (x y : ℝ) :
    (wave μ a (x,-y)).im = -(wave μ a (x,y)).im := by
  have h := (wave_im_hasSum μ a ha (x,y)).neg
  have h' := wave_im_hasSum μ a ha (x,-y)
  apply h'.unique
  convert h using 1
  funext n
  simp [mul_neg,Real.sin_neg]

private theorem wave_re_even (μ : ℝ) {a : ℤ → ℝ} (ha : Rapid a) (x y : ℝ) :
    (wave μ a (x,-y)).re = (wave μ a (x,y)).re := by
  apply (wave_re_hasSum μ a ha (x,-y)).unique
  convert wave_re_hasSum μ a ha (x,y) using 1
  funext n
  simp [mul_neg,Real.cos_neg]

private theorem wave_periodic (μ : ℝ) (a : ℤ → ℝ) (x : ℝ) :
    Periodic (fun y => wave μ a (x,y)) (2 * Real.pi) := by
  intro y
  change (∑' n : ℤ, a n • mode μ (frequency n) (x,y+2*Real.pi)) =
    ∑' n : ℤ, a n • mode μ (frequency n) (x,y)
  apply tsum_congr
  intro n
  rw [mode, mode]
  simp only [mul_add, phase, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private def stripSolution (μ τ : ℝ) (a b : ℤ → ℝ) (p : Plane) : ℂ :=
  wave μ (leftCoeff μ τ a b) p + reflectedWave τ μ (rightCoeff μ τ a b) p

private theorem stripSolution_smooth {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) :
    ContDiff ℝ ∞ (stripSolution μ τ a b) :=
  (wave_smooth μ _ (leftCoeff_rapid hμ hτ ha hb)).add
    (reflectedWave_smooth τ μ _ (rightCoeff_rapid hμ hτ ha hb))

private theorem stripSolution_left {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) {f : ℝ → ℝ}
    (hf : ∀ y, HasSum (fun n => a n * Real.sin ((frequency n : ℝ)*y)) (f y)) (y : ℝ) :
    (stripSolution μ τ a b (0,y)).im = f y := by
  have hA := wave_im_hasSum μ _ (leftCoeff_rapid hμ hτ ha hb) (0,y)
  have hB := wave_im_hasSum μ _ (rightCoeff_rapid hμ hτ ha hb) (τ,-y)
  have H := hA.add hB
  rw [stripSolution,reflectedWave,Complex.add_im]
  simp only [sub_zero]
  apply H.unique
  convert hf y using 1
  funext n
  have hq : decay ((frequency n : ℝ)*μ*τ) = q μ τ n := by
    rw [decay_eq (by positivity : 0 ≤ (frequency n : ℝ)*μ*τ),q]
    congr 1
    ring
  simp only [mul_zero, decay_eq le_rfl, neg_zero, Real.exp_zero, mul_one, mul_neg,
    Real.sin_neg,hq]
  calc
    _ = (-leftCoeff μ τ a b n + q μ τ n * rightCoeff μ τ a b n) *
        Real.sin ((frequency n : ℝ)*y) := by ring
    _ = _ := by rw [left_eq hμ hτ]

private theorem stripSolution_right {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) {f : ℝ → ℝ}
    (hf : ∀ y, HasSum (fun n => b n * Real.sin ((frequency n : ℝ)*y)) (f y)) (y : ℝ) :
    (stripSolution μ τ a b (τ,y)).im = f y := by
  have hA := wave_im_hasSum μ _ (leftCoeff_rapid hμ hτ ha hb) (τ,y)
  have hB := wave_im_hasSum μ _ (rightCoeff_rapid hμ hτ ha hb) (0,-y)
  have H := hA.add hB
  rw [stripSolution,reflectedWave,Complex.add_im]
  simp only [sub_self]
  apply H.unique
  convert hf y using 1
  funext n
  have hq : decay ((frequency n : ℝ)*μ*τ) = q μ τ n := by
    rw [decay_eq (by positivity : 0 ≤ (frequency n : ℝ)*μ*τ),q]
    congr 1
    ring
  simp only [mul_zero, decay_eq le_rfl, neg_zero, Real.exp_zero, mul_one, mul_neg,
    Real.sin_neg,hq]
  calc
    _ = (-q μ τ n * leftCoeff μ τ a b n + rightCoeff μ τ a b n) *
        Real.sin ((frequency n : ℝ)*y) := by ring
    _ = _ := by rw [right_eq hμ hτ]

private theorem stripSolution_im_odd {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) (x y : ℝ) :
    (stripSolution μ τ a b (x,-y)).im = -(stripSolution μ τ a b (x,y)).im := by
  simp only [stripSolution,reflectedWave,neg_neg,Complex.add_im]
  rw [wave_im_odd μ (leftCoeff_rapid hμ hτ ha hb), wave_im_odd μ (rightCoeff_rapid hμ hτ ha hb)]
  ring

private theorem stripSolution_re_even {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) (x y : ℝ) :
    (stripSolution μ τ a b (x,-y)).re = (stripSolution μ τ a b (x,y)).re := by
  simp only [stripSolution,reflectedWave,neg_neg,Complex.add_re]
  rw [wave_re_even μ (leftCoeff_rapid hμ hτ ha hb), wave_re_even μ (rightCoeff_rapid hμ hτ ha hb)]

private theorem stripSolution_periodic (μ τ : ℝ) (a b : ℤ → ℝ) (x : ℝ) :
    Periodic (fun y => stripSolution μ τ a b (x,y)) (2 * Real.pi) := by
  intro y
  change wave μ (leftCoeff μ τ a b) (x,y+2*Real.pi) +
    wave μ (rightCoeff μ τ a b) (τ-x,-(y+2*Real.pi)) =
    wave μ (leftCoeff μ τ a b) (x,y) + wave μ (rightCoeff μ τ a b) (τ-x,-y)
  rw [show -(y+2*Real.pi) = -y - 2*Real.pi by ring]
  have hA := wave_periodic μ (leftCoeff μ τ a b) x y
  have hB := (wave_periodic μ (rightCoeff μ τ a b) (τ-x)).sub_eq (-y)
  change wave μ (leftCoeff μ τ a b) (x,y+2*Real.pi) = wave μ (leftCoeff μ τ a b) (x,y) at hA
  change wave μ (rightCoeff μ τ a b) (τ-x,-y-2*Real.pi) = wave μ (rightCoeff μ τ a b) (τ-x,-y) at hB
  rw [hA,hB]

private theorem stripSolution_cr {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {a b : ℤ → ℝ} (ha : Rapid a) (hb : Rapid b) {p : Plane}
    (hp : p.1 ∈ Icc 0 τ) :
    dx (stripSolution μ τ a b) p = (μ : ℂ) * (-I) * dy (stripSolution μ τ a b) p := by
  have hA := wave_cr μ _ (leftCoeff_rapid hμ hτ ha hb) hμ.le hp.1
  have hB := reflectedWave_cr τ μ _ (rightCoeff_rapid hμ hτ ha hb) hμ.le hp.2
  have hAd := (wave_smooth μ _ (leftCoeff_rapid hμ hτ ha hb)).differentiable (by simp) p
  have hBd := (reflectedWave_smooth τ μ _ (rightCoeff_rapid hμ hτ ha hb)).differentiable (by simp) p
  unfold stripSolution dx dy at *
  have H := hAd.hasFDerivAt.add hBd.hasFDerivAt
  change HasFDerivAt (fun p => wave μ (leftCoeff μ τ a b) p + reflectedWave τ μ (rightCoeff μ τ a b) p) _ p at H
  rw [H.fderiv]
  simp only [add_apply]
  rw [hA,hB]
  ring

/-- The physical horizontal derivative is measured in the scaled metric. -/
def d0 (μ : ℝ) (f : Plane → ℝ) (p : Plane) : ℝ := μ⁻¹ * dx f p

/-- The physical angular derivative. -/
def d1 (f : Plane → ℝ) (p : Plane) : ℝ := dy f p

/-- The scaled flat Laplace operator. -/
def laplace (μ : ℝ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  d0 μ (d0 μ f) p + d1 (d1 f) p

private theorem partial_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp))

private theorem partial_second {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (v w p : Plane) :
    fderiv ℝ (fun p => fderiv ℝ f p v) p w = fderiv ℝ (fderiv ℝ f) p w v := by
  have H := ((hf.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).differentiable (by simp) p).hasFDerivAt
  exact congrFun (congrArg DFunLike.coe
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p H).fderiv) w

private theorem mixed_partial_comm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (p : Plane) :
    dx (dy f) p = dy (dx f) p := by
  unfold dx dy
  rw [partial_second hf,partial_second hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem cr_harmonic {μ τ : ℝ} (hτ : 0 < τ)
    {u η : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hη : ContDiff ℝ ∞ η)
    (hcr : ∀ p, p.1 ∈ Icc 0 τ → d0 μ u p = d1 η p ∧ d1 u p = -d0 μ η p) :
    ∀ p, p.1 ∈ Icc 0 τ → laplace μ η p = 0 := by
  let S : Set Plane := Ioo 0 τ ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hs1 : EqOn (d0 μ u) (d1 η) S := fun p hp => (hcr p (mem_Icc_of_Ioo hp.1)).1
  have hs2 : EqOn (d1 u) (fun p => -d0 μ η p) S :=
    fun p hp => (hcr p (mem_Icc_of_Ioo hp.1)).2
  have h0smooth (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (d0 μ f) := contDiff_const.mul (partial_smooth hf _)
  have h1smooth (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (d1 f) := partial_smooth hf _
  have hmix : ∀ p, d1 (d0 μ u) p = d0 μ (d1 u) p := by
    intro p
    unfold d0 d1 dy
    have h := ((partial_smooth hu (1,0)).differentiable (by simp) p).hasFDerivAt.const_mul μ⁻¹
    change HasFDerivAt (fun p => μ⁻¹ * dx u p) _ p at h
    rw [h.fderiv, smul_apply, smul_eq_mul]
    exact congrArg (μ⁻¹ * ·) (mixed_partial_comm hu p).symm
  have hz : EqOn (laplace μ η) (fun _ => (0 : ℝ)) S := by
    intro p hp
    have e1 : (d0 μ u) =ᶠ[𝓝 p] d1 η := by
      filter_upwards [hS.mem_nhds hp] with q hq
      exact hs1 hq
    have e2 : (d1 u) =ᶠ[𝓝 p] (fun q => -d0 μ η q) := by
      filter_upwards [hS.mem_nhds hp] with q hq
      exact hs2 hq
    have h1 : d1 (d0 μ u) p = d1 (d1 η) p := by
      change fderiv ℝ (d0 μ u) p (0,1) = fderiv ℝ (d1 η) p (0,1)
      rw [e1.fderiv_eq]
    have h2 : d0 μ (d1 u) p = -d0 μ (d0 μ η) p := by
      change μ⁻¹ * fderiv ℝ (d1 u) p (1,0) = -(μ⁻¹ * fderiv ℝ (d0 μ η) p (1,0))
      have H := ((h0smooth η hη).differentiable (by simp) p).hasFDerivAt.neg
      change HasFDerivAt (fun p => -d0 μ η p) _ p at H
      rw [e2.fderiv_eq,H.fderiv]
      simp [mul_neg]
    unfold laplace
    linarith [hmix p, h1, h2]
  have hzs := hz.closure ((h0smooth _ (h0smooth η hη)).continuous.add
    (h1smooth _ (h1smooth η hη)).continuous) continuous_const
  have hclosure : closure S = Icc 0 τ ×ˢ univ := by
    rw [show S = Ioo 0 τ ×ˢ univ from rfl, closure_prod_eq, closure_Ioo hτ.ne, closure_univ]
  rw [hclosure] at hzs
  exact fun p hp => hzs ⟨hp,mem_univ _⟩

private theorem real_cr {μ : ℝ} (hμ : 0 < μ) {F : Plane → ℂ} {p : Plane}
    (hF : DifferentiableAt ℝ F p)
    (h : dx F p = (μ : ℂ) * (-I) * dy F p) (c : ℝ) :
    d0 μ (fun p => (F p).re + c) p = d1 (fun p => (F p).im) p ∧
    d1 (fun p => (F p).re + c) p = -d0 μ (fun p => (F p).im) p := by
  have hr := (Complex.reCLM.hasFDerivAt.comp p hF.hasFDerivAt).add_const c
  have hi := Complex.imCLM.hasFDerivAt.comp p hF.hasFDerivAt
  change HasFDerivAt (fun q => (F q).re + c) _ p at hr
  change HasFDerivAt (fun q => (F q).im) _ p at hi
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp [Complex.mul_re,Complex.mul_im] at hx hy
  unfold d0 d1 dx dy at *
  rw [hr.fderiv,hi.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  constructor <;> field_simp [hμ.ne'] <;> linarith

/-- Two-end Dirichlet data with a conjugate on a genuine closed strip.
Both functions have an ambient smooth extension; their physical
Cauchy-Riemann equations and harmonicity hold at every point of the
closed strip, not merely in its interior. Their parity and period are
global in the angular variable, and the real part's constant is free. -/
theorem exists_harmonic_conjugate_strip {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Periodic f (2*Real.pi)) (hgp : Periodic g (2*Real.pi))
    (hfo : ∀ y, f (-y) = -f y) (hgo : ∀ y, g (-y) = -g y) (c : ℝ) :
    ∃ u η : Plane → ℝ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ η ∧ u (0,0) = c ∧
      (∀ y, η (0,y) = f y ∧ η (τ,y) = g y) ∧
      (∀ x, η (x,0) = 0 ∧ η (x,Real.pi) = 0) ∧
      (∀ x y, u (x,-y) = u (x,y) ∧ η (x,-y) = -η (x,y)) ∧
      (∀ x, Periodic (fun y => u (x,y)) (2*Real.pi) ∧
        Periodic (fun y => η (x,y)) (2*Real.pi)) ∧
      ∀ p, p.1 ∈ Icc 0 τ →
        d0 μ u p = d1 η p ∧ d1 u p = -d0 μ η p ∧ laplace μ η p = 0 := by
  obtain ⟨a,ha,hAs⟩ := exists_sine_expansion hf hfp hfo
  obtain ⟨b,hb,hBs⟩ := exists_sine_expansion hg hgp hgo
  let F := stripSolution μ τ a b
  let u : Plane → ℝ := fun p => (F p).re + (c-(F (0,0)).re)
  let η : Plane → ℝ := fun p => (F p).im
  have hF : ContDiff ℝ ∞ F := stripSolution_smooth hμ hτ ha hb
  have hu : ContDiff ℝ ∞ u := (Complex.reCLM.contDiff.comp hF).add contDiff_const
  have hη : ContDiff ℝ ∞ η := Complex.imCLM.contDiff.comp hF
  have hodd (x y : ℝ) : η (x,-y) = -η (x,y) := stripSolution_im_odd hμ hτ ha hb x y
  have hper (x : ℝ) : Periodic (fun y => η (x,y)) (2*Real.pi) :=
    fun y => congrArg Complex.im (stripSolution_periodic μ τ a b x y)
  have hcr p hp : d0 μ u p = d1 η p ∧ d1 u p = -d0 μ η p :=
    real_cr hμ (hF.differentiable (by simp) p) (stripSolution_cr hμ hτ ha hb hp) _
  refine ⟨u,η,hu,hη,by dsimp [u]; ring,fun y => ⟨stripSolution_left hμ hτ ha hb hAs y,
    stripSolution_right hμ hτ ha hb hBs y⟩,fun x => ?_,fun x y => ?_,fun x => ?_,
    fun p hp => ⟨(hcr p hp).1,(hcr p hp).2,cr_harmonic hτ hu hη hcr p hp⟩⟩
  · have h0 := hodd x 0
    rw [neg_zero] at h0
    have hπ := hper x (-Real.pi)
    rw [show -Real.pi + 2*Real.pi = Real.pi by ring] at hπ
    constructor <;> linarith [hodd x Real.pi]
  · exact ⟨congrArg (fun z => z+(c-(F (0,0)).re)) (stripSolution_re_even hμ hτ ha hb x y),hodd x y⟩
  · exact ⟨fun y => congrArg (fun z : ℂ => z.re+(c-(F (0,0)).re))
      (stripSolution_periodic μ τ a b x y),hper x⟩

end TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip
