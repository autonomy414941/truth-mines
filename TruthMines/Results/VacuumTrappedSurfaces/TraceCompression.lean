module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Results.VacuumTrappedSurfaces.DiffeoPullback

/-!
# 4D-to-3D hyperplane trace inequalities on `ℝ³ × ℝ`

This module establishes the 4D-to-3D hyperplane Fourier trace inequalities used downstream by
`NeckDecay.lean` to bound the `H^{1/2}(ℝ³)` and `H^{3/2}(ℝ³)` norms of 3D slices `x ↦ F (x, 0)`
in terms of whole-space `L²(ℝ³ × ℝ)` integrals of Cartesian partial derivatives of `F`:

1. **`H^{1/2}(ℝ³)` trace bound (`memH12_3_of_lift4`)**:
   For every `C¹` function `F : ℝ³ × ℝ → ℝ` vanishing whenever `15/8 ≤ ‖p.1‖` or `15/8 ≤ |p.2|`
   (so `F` is supported in the open box `B(0, 15/8) × (-15/8, 15/8)`), the `w = 0` slice
   `x ↦ F (x, 0)` satisfies `MemH12_3` with
   `h12NormSq3 (fun x => F (x, 0)) ≤ ∫ p : Vec3 × ℝ, lift4Energy1 F p`,
   where `lift4Energy1 F = F² + ∑ᵢ (∂_{xᵢ} F)² + (∂_w F)²`.
2. **`H^{3/2}(ℝ³)` trace bound (`memH32_3_of_lift4`)**:
   For every `C²` function `F : ℝ³ × ℝ → ℝ` vanishing whenever `7/4 ≤ ‖p.1‖` or `7/4 ≤ |p.2|`
   (so `F` is supported in the open box `B(0, 7/4) × (-7/4, 7/4)`), the `w = 0` slice
   `x ↦ F (x, 0)` satisfies `MemH32_3` with
   `h32NormSq3 (fun x => F (x, 0)) ≤ ∫ p : Vec3 × ℝ, lift4Energy2 F p`,
   where `lift4Energy2 F = lift4Energy1 F + ∑ₖ lift4Energy1 (∂_{xₖ} F)`.
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap LineDeriv

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Classical vs. `L²`-Plancherel Fourier transform and derivative multiplier on `ℝ³` -/

/-- On `L¹(ℝ³) ∩ L²(ℝ³)`, `l2Fourier3 f` agrees almost everywhere with the classical Fourier
integral `𝓕 (fun x => (f x : ℂ))`. -/
lemma ae_l2Fourier3_eq_fourier {f : Vec3 → ℝ}
    (hf1 : Integrable f (volume : Measure Vec3))
    (hf2 : MemLp f 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 f ξ = 𝓕 (fun x : Vec3 => (f x : ℂ)) ξ := by
  rw [l2Fourier3_eq_of_memLp hf2]
  let fC : Vec3 → ℂ := fun x => (f x : ℂ)
  have hfC1 : Integrable fC volume := Complex.ofRealCLM.integrable_comp hf1
  have hfC2 : MemLp fC 2 volume := Complex.ofRealCLM.comp_memLp' hf2
  have hchar : ∀ (h : Vec3 → ℂ) (y : Vec3),
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Vec3) h y = 𝓕 h y := by
    intro h y
    simp [VectorFourier.fourierIntegral, Real.fourier_eq]
  have hcont : Continuous (𝓕 fC) := by
    have heq : 𝓕 fC = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Vec3) fC :=
      funext (fun y => (hchar fC y).symm)
    rw [heq]
    exact VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar continuous_inner hfC1
  have hloc1 : LocallyIntegrable (𝓕 (hfC2.toLp fC) : L2Vec3C) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hloc2 : LocallyIntegrable (𝓕 fC) volume := hcont.locallyIntegrable
  have hzero : ∀ᵐ ξ : Vec3 ∂volume,
      ((𝓕 (hfC2.toLp fC) : L2Vec3C) - 𝓕 fC) ξ = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc1.sub hloc2)
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    let φ : 𝓢(Vec3, ℂ) := hg₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smooth)
    have hφ_eq : ∀ x : Vec3, φ x = (g x : ℂ) := fun _ => rfl
    have h1 : ∫ ξ : Vec3, g ξ • ((𝓕 (hfC2.toLp fC) : L2Vec3C) ξ) =
        ∫ x : Vec3, (𝓕 φ) x * fC x := by
      have h1a : ∫ ξ : Vec3, g ξ • ((𝓕 (hfC2.toLp fC) : L2Vec3C) ξ) =
          ∫ ξ : Vec3, (φ ξ) • ((𝓕 (hfC2.toLp fC) : L2Vec3C) ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [hφ_eq ξ, Complex.real_smul, ← smul_eq_mul]
      have h1b : ∫ ξ : Vec3, (φ ξ) • ((𝓕 (hfC2.toLp fC) : L2Vec3C) ξ) =
          ((hfC2.toLp fC : L2Vec3C) : 𝓢'(Vec3, ℂ)) (𝓕 φ) := by
        rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq]
        rfl
      rw [h1a, h1b, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hfC2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    have h2 : ∫ ξ : Vec3, g ξ • 𝓕 fC ξ = ∫ x : Vec3, (𝓕 φ) x * fC x := by
      have hL_cont : Continuous fun p : Vec3 × Vec3 => ((innerₗ Vec3) p.1) p.2 :=
        continuous_inner
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (e := Real.fourierChar) (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
        (L := innerₗ Vec3) Real.continuous_fourierChar hL_cont hfC1 φ.integrable
      have hfl : (innerₗ Vec3).flip = innerₗ Vec3 := by
        ext u v
        simp
      have h2a : ∫ ξ : Vec3, g ξ • 𝓕 fC ξ =
          ∫ ξ : Vec3, VectorFourier.fourierIntegral Real.fourierChar volume
            (innerₗ Vec3) fC ξ • (φ ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        simp [hchar fC ξ, hφ_eq ξ, Complex.real_smul, smul_eq_mul, mul_comm]
      rw [h2a, hflip]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hfl, hchar (φ : Vec3 → ℂ) x, ← SchwartzMap.fourier_coe,
        smul_eq_mul, mul_comm]
    have hsub : (fun ξ : Vec3 => g ξ • ((𝓕 (hfC2.toLp fC) : L2Vec3C) - 𝓕 fC) ξ) =
        fun ξ => g ξ • ((𝓕 (hfC2.toLp fC) : L2Vec3C) ξ) - g ξ • 𝓕 fC ξ := by
      ext ξ
      simp [Pi.sub_apply, smul_sub]
    have hint1 : Integrable (fun ξ : Vec3 => g ξ • ((𝓕 (hfC2.toLp fC) : L2Vec3C) ξ)) :=
      hloc1.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hint2 : Integrable (fun ξ : Vec3 => g ξ • 𝓕 fC ξ) :=
      hloc2.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    rw [hsub, integral_sub hint1 hint2, h1, h2, sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- Fourier derivative multiplier identity on `L²(ℝ³)`: for any `C¹` function `h : ℝ³ → ℝ` in
`L²(ℝ³)` whose `k`-th partial derivative `∂_k h` also lies in `L²(ℝ³)`,
`𝓕(∂_k h)(ξ) = (2π i ξ_k) 𝓕 h(ξ)` almost everywhere. -/
theorem l2Fourier3_pderiv3_ae (k : Fin 3) {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h)
    (hh_L2 : MemLp h 2 (volume : Measure Vec3))
    (hdh_L2 : MemLp (pderiv3 k h) 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (pderiv3 k h) ξ =
        (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 h ξ := by
  let hhC : MemLp (fun x : Vec3 => (h x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hh_L2
  let hdhC : MemLp (fun x : Vec3 => (pderiv3 k h x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hdh_L2
  obtain ⟨uh, huh⟩ : ∃ uh : L2Vec3C, uh = hhC.toLp (fun x : Vec3 => (h x : ℂ)) := ⟨_, rfl⟩
  obtain ⟨udh, hudh⟩ : ∃ udh : L2Vec3C, udh = hdhC.toLp (fun x : Vec3 => (pderiv3 k h x : ℂ)) :=
    ⟨_, rfl⟩
  have hdist_eq : (udh : 𝓢'(Vec3, ℂ)) = ∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ)) := by
    ext φ
    rw [Lp.toTemperedDistribution_apply]
    have hline_apply : (∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ))) φ =
        - ((uh : 𝓢'(Vec3, ℂ)) (∂_{basisVec3 k} φ)) := by
      simp [TemperedDistribution.lineDerivOp_apply_apply, integral_neg]
    rw [hline_apply, Lp.toTemperedDistribution_apply]
    have h1 : (∫ x : Vec3, φ x • udh x) =
        ∫ x : Vec3, φ x * (pderiv3 k h x : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hudh ▸ hdhC.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    have h2 : (∫ x : Vec3, (∂_{basisVec3 k} φ) x • uh x) =
        ∫ x : Vec3, (fderiv ℝ (φ : Vec3 → ℂ) x (basisVec3 k)) * (h x : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [huh ▸ hhC.coeFn_toLp] with x hx
      rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    rw [h1, h2]
    have hfderiv_hC : ∀ x : Vec3,
        fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 k) = (pderiv3 k h x : ℂ) := by
      intro x
      change fderiv ℝ (Complex.ofRealCLM ∘ h) x (basisVec3 k) = _
      rw [(Complex.ofRealCLM.hasFDerivAt.comp x
        (hh.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      rfl
    have hint_fg : Integrable (fun x : Vec3 => φ x * (h x : ℂ)) :=
      (φ.memLp 2 volume).integrable_mul hhC
    have hint_f'g : Integrable
        (fun x : Vec3 => fderiv ℝ (φ : Vec3 → ℂ) x (basisVec3 k) * (h x : ℂ)) := by
      have heq : ∀ x : Vec3, fderiv ℝ (φ : Vec3 → ℂ) x (basisVec3 k) =
          (∂_{basisVec3 k} φ : 𝓢(Vec3, ℂ)) x := fun x =>
        (SchwartzMap.lineDerivOp_apply_eq_fderiv (basisVec3 k) φ x).symm
      simp_rw [heq]
      exact ((∂_{basisVec3 k} φ).memLp 2 volume).integrable_mul hhC
    have hint_fg' : Integrable
        (fun x : Vec3 => φ x * fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 k)) := by
      simp_rw [hfderiv_hC]
      exact (φ.memLp 2 volume).integrable_mul hdhC
    simpa only [hfderiv_hC] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint_f'g hint_fg' hint_fg
        (fun x _ => φ.differentiableAt)
        (fun x _ => Complex.ofRealCLM.differentiableAt.comp x (hh.differentiable one_ne_zero x))
  have hfour_dist :
      ((𝓕 udh : L2Vec3C) : 𝓢'(Vec3, ℂ)) =
        (2 * Real.pi * Complex.I) •
          TemperedDistribution.smulLeftCLM ℂ (fun ξ : Vec3 => (inner ℝ ξ (basisVec3 k) : ℂ))
            ((𝓕 uh : L2Vec3C) : 𝓢'(Vec3, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq udh, hdist_eq,
      TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq uh]
  have hloc_lhs : LocallyIntegrable (l2Fourier3 (pderiv3 k h)) volume :=
    (memLp_l2Fourier3 _).locallyIntegrable (by norm_num)
  have hloc_rhs : LocallyIntegrable
      (fun ξ : Vec3 => (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 h ξ) volume := by
    have h1 : LocallyIntegrable (fun ξ : Vec3 => l2Fourier3 h ξ) volume :=
      (memLp_l2Fourier3 _).locallyIntegrable (by norm_num)
    have hcont : Continuous (fun ξ : Vec3 => 2 * Real.pi * Complex.I * (ξ k : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (coordCLM3 k).continuous)
    exact h1.continuous_mul hcont
  let rhs : Vec3 → ℂ := fun ξ => (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 h ξ
  have hzero : ∀ᵐ ξ : Vec3 ∂volume,
      (l2Fourier3 (pderiv3 k h) - rhs) ξ = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_lhs.sub hloc_rhs)
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    let ψ : 𝓢(Vec3, ℂ) := hg₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smooth)
    have hψ_eq : ∀ ξ : Vec3, ψ ξ = (g ξ : ℂ) := fun _ => rfl
    have hl : ((𝓕 udh : L2Vec3C) : 𝓢'(Vec3, ℂ)) ψ =
        ∫ ξ : Vec3, g ξ • l2Fourier3 (pderiv3 k h) ξ := by
      rw [Lp.toTemperedDistribution_apply, l2Fourier3_eq_of_memLp hdh_L2, ← hudh]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hψ_eq ξ, Complex.real_smul, smul_eq_mul]
    have hr : ((𝓕 udh : L2Vec3C) : 𝓢'(Vec3, ℂ)) ψ =
        ∫ ξ : Vec3, g ξ • rhs ξ := by
      rw [hfour_dist]
      change (2 * Real.pi * Complex.I) •
          ((TemperedDistribution.smulLeftCLM ℂ (fun ξ : Vec3 => (inner ℝ ξ (basisVec3 k) : ℂ))
            ((𝓕 uh : L2Vec3C) : 𝓢'(Vec3, ℂ))) ψ) = _
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [rhs]
      have hfour_uh : ((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 h ξ := by
        rw [l2Fourier3_eq_of_memLp hh_L2, ← huh]
      have hinner : inner ℝ ξ (basisVec3 k) = ξ k := by
        simp [basisVec3, PiLp.inner_apply]
      have htemp : (fun y : Vec3 => (inner ℝ y (basisVec3 k) : ℂ)).HasTemperateGrowth := by
        fun_prop
      rw [hfour_uh, SchwartzMap.smulLeftCLM_apply_apply htemp, hinner, hψ_eq ξ,
        Complex.real_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hsub : (fun ξ : Vec3 => g ξ • (l2Fourier3 (pderiv3 k h) - rhs) ξ) =
        fun ξ => g ξ • l2Fourier3 (pderiv3 k h) ξ - g ξ • rhs ξ := by
      ext ξ; simp [Pi.sub_apply, smul_sub]
    have hInt1 : Integrable (fun ξ : Vec3 => g ξ • l2Fourier3 (pderiv3 k h) ξ) :=
      hloc_lhs.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hInt2 : Integrable (fun ξ : Vec3 => g ξ • rhs ξ) :=
      hloc_rhs.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    rw [hsub, integral_sub hInt1 hInt2, ← hl, hr, sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

/-! ### 2. 4D-to-3D hyperplane trace bounds into `H^{1/2}(ℝ³)` and `H^{3/2}(ℝ³)` -/

/-- Partial derivative along `xᵢ` (`i : Fin 3`) of a function `F : ℝ³ × ℝ → ℝ`. -/
def pderiv4_x (i : Fin 3) (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) : ℝ :=
  pderiv3 i (fun x => F (x, p.2)) p.1

/-- Partial derivative along `w ∈ ℝ` of a function `F : ℝ³ × ℝ → ℝ`. -/
def pderiv4_w (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) : ℝ :=
  deriv (fun w => F (p.1, w)) p.2

lemma contDiff_pderiv4_x {k n : ℕ∞ω} (i : Fin 3) {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ k F) (hm : n + 1 ≤ k) :
    ContDiff ℝ n (pderiv4_x i F) := by
  have heq : pderiv4_x i F = fun p : Vec3 × ℝ => fderiv ℝ F p (basisVec3 i, (0 : ℝ)) := by
    ext ⟨x, w⟩
    unfold pderiv4_x pderiv3
    dsimp only
    have hd : HasFDerivAt (fun y : Vec3 => (y, w))
        (ContinuousLinearMap.inl ℝ Vec3 ℝ) x :=
      (ContinuousLinearMap.inl ℝ Vec3 ℝ).hasFDerivAt.add_const (0, w) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp)
    have hF_diff : DifferentiableAt ℝ F (x, w) :=
      (hF.of_le (le_trans (by norm_num : (1 : ℕ∞ω) ≤ n + 1) hm)).differentiable one_ne_zero (x, w)
    change fderiv ℝ (F ∘ fun y : Vec3 => (y, w)) x (basisVec3 i) = _
    rw [(hF_diff.hasFDerivAt.comp x hd).fderiv]
    rfl
  rw [heq]
  let ev : ((Vec3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (basisVec3 i, (0 : ℝ))
  exact ev.contDiff.comp (hF.fderiv_right (m := n) hm)

lemma contDiff_pderiv4_w {k n : ℕ∞ω} {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ k F) (hm : n + 1 ≤ k) :
    ContDiff ℝ n (pderiv4_w F) := by
  have heq : pderiv4_w F = fun p : Vec3 × ℝ => fderiv ℝ F p ((0 : Vec3), (1 : ℝ)) := by
    ext ⟨x, w⟩
    unfold pderiv4_w
    have hd : HasDerivAt (fun t : ℝ => (x, t)) ((0 : Vec3), (1 : ℝ)) w :=
      (hasDerivAt_const w x).prodMk (hasDerivAt_id w)
    have hF_diff : DifferentiableAt ℝ F (x, w) :=
      (hF.of_le (le_trans (by norm_num : (1 : ℕ∞ω) ≤ n + 1) hm)).differentiable one_ne_zero (x, w)
    exact (hF_diff.hasFDerivAt.comp_hasDerivAt w hd).deriv
  rw [heq]
  let ev : ((Vec3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : Vec3), (1 : ℝ))
  exact ev.contDiff.comp (hF.fderiv_right (m := n) hm)

lemma vanish_two_of_vanish_seven_fourths_x {F : Vec3 × ℝ → ℝ} (i : Fin 3)
    (hsupp : ∀ p : Vec3 × ℝ, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → F p = 0) :
    ∀ p : Vec3 × ℝ, (7 / 4 : ℝ) < ‖p.1‖ ∨ (7 / 4 : ℝ) < |p.2| → pderiv4_x i F p = 0 := by
  rintro ⟨x, w⟩ (hx | hw)
  · have hev : (fun y : Vec3 => F (y, w)) =ᶠ[nhds x] 0 := by
      have hopen : IsOpen {y : Vec3 | (7 / 4 : ℝ) < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hsupp (y, w) (Or.inl (le_of_lt hy))
    unfold pderiv4_x pderiv3
    rw [hev.fderiv_eq]
    simp
  · have hev : (fun y : Vec3 => F (y, w)) = 0 :=
      funext fun y => hsupp (y, w) (Or.inr (le_of_lt hw))
    unfold pderiv4_x pderiv3
    rw [hev]
    simp

lemma hasCompactSupport_slice3_of_vanish_two {g : Vec3 → ℝ}
    (hg : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → g x = 0) :
    HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 2) fun x hx => ?_
  apply hg x
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact le_of_lt hx

/-- Classical 3D Fourier integral of the `w`-slice `x ↦ F (x, w)`. -/
def classicalSliceFourier3 (F : Vec3 × ℝ → ℝ) (ξ : Vec3) (w : ℝ) : ℂ :=
  𝓕 (fun x : Vec3 => (F (x, w) : ℂ)) ξ

lemma classicalSliceFourier3_eq_integral (F : Vec3 × ℝ → ℝ) (ξ : Vec3) (w : ℝ) :
    classicalSliceFourier3 F ξ w =
      ∫ x : Vec3, (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * (F (x, w) : ℂ) := by
  simp [classicalSliceFourier3, Real.fourier_eq, Circle.smul_def]

lemma continuous_classicalSliceFourier3 {F : Vec3 × ℝ → ℝ}
    (hF_cont : Continuous F)
    (hsupp : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → F (x, w) = 0) :
    Continuous (fun q : Vec3 × ℝ => classicalSliceFourier3 F q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨ξ₀, w₀⟩
  let S : Set (Vec3 × ℝ) := Metric.closedBall ξ₀ 1 ×ˢ Metric.closedBall w₀ 1
  let K : Set (Vec3 × (Vec3 × ℝ)) := Metric.closedBall (0 : Vec3) 2 ×ˢ S
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : Vec3) 2).prod
      ((isCompact_closedBall ξ₀ 1).prod (isCompact_closedBall w₀ 1))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (Continuous.continuousOn (by fun_prop : Continuous fun p : Vec3 × (Vec3 × ℝ) => F (p.1, p.2.2)))
  let bound : Vec3 → ℝ := (Metric.closedBall (0 : Vec3) 2).indicator (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hfun : (fun q : Vec3 × ℝ => classicalSliceFourier3 F q.1 q.2) =
      fun q : Vec3 × ℝ =>
        ∫ x : Vec3, (Real.fourierChar (-(inner ℝ x q.1)) : ℂ) * (F (x, q.2) : ℂ) := by
    ext ⟨ξ, w⟩; exact classicalSliceFourier3_eq_integral F ξ w
  rw [hfun]
  have hS_nhds : S ∈ nhds (ξ₀, w₀) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds ξ₀ zero_lt_one)
      (Metric.closedBall_mem_nhds w₀ zero_lt_one)
  refine continuousAt_of_dominated
    (bound := bound)
    (Eventually.of_forall fun q => ?_)
    (Filter.eventually_of_mem hS_nhds fun q hq => Eventually.of_forall fun x => ?_)
    hbound_int
    (Eventually.of_forall fun x => ?_)
  · have hcont_x : Continuous (fun x : Vec3 =>
        (Real.fourierChar (-(inner ℝ x q.1)) : ℂ) * (F (x, q.2) : ℂ)) := by
      have hc1 : Continuous (fun x : Vec3 => (Real.fourierChar (-(inner ℝ x q.1)) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
      have hc2 : Continuous (fun x : Vec3 => (F (x, q.2) : ℂ)) :=
        Complex.continuous_ofReal.comp (hF_cont.comp (continuous_id.prodMk continuous_const))
      exact hc1.mul hc2
    exact hcont_x.aestronglyMeasurable
  · simp only [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) 2
    · simp only [bound, Set.indicator_of_mem hx]
      exact le_trans (hM (x, q) ⟨hx, hq⟩) (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hx]
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hsupp x q.2 (le_of_lt hx)]
  · have hc1 : Continuous (fun q : Vec3 × ℝ => (Real.fourierChar (-(inner ℝ x q.1)) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst).neg)
    have hc2 : Continuous (fun q : Vec3 × ℝ => (F (x, q.2) : ℂ)) :=
      Complex.continuous_ofReal.comp (hF_cont.comp (continuous_const.prodMk continuous_snd))
    exact (hc1.mul hc2).continuousAt

lemma hasDerivAt_classicalSliceFourier3 {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0)
    (ξ : Vec3) {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Icc (0 : ℝ) 2) :
    HasDerivAt (classicalSliceFourier3 F ξ) (classicalSliceFourier3 (pderiv4_w F) ξ w₀) w₀ := by
  have hF_cont : Continuous F := hF.continuous
  have hFw_cont : Continuous (pderiv4_w F) :=
    (contDiff_pderiv4_w (n := 0) hF (by norm_num)).continuous
  have hsupp_F : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → F (x, w) = 0 :=
    fun x w h => hsupp (x, w) (Or.inl (by linarith))
  have hsupp_Fw : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → pderiv4_w F (x, w) = 0 := by
    intro x w hx
    have hev : (fun t : ℝ => F (x, t)) = 0 :=
      funext fun t => hsupp (x, t) (Or.inl (by linarith))
    unfold pderiv4_w; rw [hev]; simp
  let K : Set (Vec3 × ℝ) := Metric.closedBall (0 : Vec3) 2 ×ˢ Set.Icc (-1 : ℝ) 3
  have hK : IsCompact K := (isCompact_closedBall (0 : Vec3) 2).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFw_cont.continuousOn
  let bound : Vec3 → ℝ := (Metric.closedBall (0 : Vec3) 2).indicator (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hfn : classicalSliceFourier3 F ξ =
      fun w => ∫ x : Vec3, (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * (F (x, w) : ℂ) :=
    funext (classicalSliceFourier3_eq_integral F ξ)
  rw [hfn, classicalSliceFourier3_eq_integral]
  have hs_nhds : Set.Ioo (-1 : ℝ) 3 ∈ nhds w₀ :=
    Ioo_mem_nhds (by linarith [hw₀.1]) (by linarith [hw₀.2])
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * (F (x, w) : ℂ))
    (F' := fun w x => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * (pderiv4_w F (x, w) : ℂ))
    (bound := bound)
    hs_nhds
    (Eventually.of_forall fun w => ?_)
    ?_
    ?_
    (Eventually.of_forall fun x w hw => ?_)
    hbound_int
    (Eventually.of_forall fun x w _ => ?_)).2
  · have hc1 : Continuous (fun x : Vec3 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    have hc2 : Continuous (fun x : Vec3 => (F (x, w) : ℂ)) :=
      Complex.continuous_ofReal.comp (hF_cont.comp (continuous_id.prodMk continuous_const))
    exact (hc1.mul hc2).aestronglyMeasurable
  · have hc1 : Continuous (fun x : Vec3 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    have hc2 : Continuous (fun x : Vec3 => (F (x, w₀) : ℂ)) :=
      Complex.continuous_ofReal.comp (hF_cont.comp (continuous_id.prodMk continuous_const))
    have hcpt : HasCompactSupport
        (fun x : Vec3 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * (F (x, w₀) : ℂ)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 2) fun x hx => ?_
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hsupp_F x w₀ (le_of_lt hx)]
    exact (hc1.mul hc2).integrable_of_hasCompactSupport hcpt
  · have hc1 : Continuous (fun x : Vec3 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    have hc2 : Continuous (fun x : Vec3 => (pderiv4_w F (x, w₀) : ℂ)) :=
      Complex.continuous_ofReal.comp (hFw_cont.comp (continuous_id.prodMk continuous_const))
    exact (hc1.mul hc2).aestronglyMeasurable
  · simp only [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) 2
    · simp only [bound, Set.indicator_of_mem hx]
      exact le_trans (hM (x, w) ⟨hx, ⟨le_of_lt hw.1, le_of_lt hw.2⟩⟩) (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hx]
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hsupp_Fw x w (le_of_lt hx)]
  · have hF_diff : DifferentiableAt ℝ F (x, w) :=
      hF.differentiable one_ne_zero (x, w)
    have hd_real : HasDerivAt (fun t : ℝ => F (x, t)) (pderiv4_w F (x, w)) w := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ => F (x, t)) w :=
        hF_diff.comp w ((differentiableAt_const x).prodMk differentiableAt_id)
      exact h1.hasDerivAt
    have hd_C : HasDerivAt (fun t : ℝ => (F (x, t) : ℂ)) (pderiv4_w F (x, w) : ℂ) w :=
      hd_real.ofReal_comp
    exact hd_C.const_mul (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)

private lemma young_complex_re_im (z w : ℂ) {α : ℝ} (hα : 0 < α) :
    -2 * (z.re * w.re + z.im * w.im) ≤ α * ‖z‖ ^ 2 + α⁻¹ * ‖w‖ ^ 2 := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hz, hw]
  let s := Real.sqrt α
  have hs2 : s ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have hsinv2 : (s⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hs2]
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hα))
  have hsq1 : 0 ≤ (s * z.re + s⁻¹ * w.re) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (s * z.im + s⁻¹ * w.im) ^ 2 := sq_nonneg _
  linarith [show (s * z.re + s⁻¹ * w.re) ^ 2 + (s * z.im + s⁻¹ * w.im) ^ 2 =
      α * (z.re ^ 2 + z.im ^ 2) + α⁻¹ * (w.re ^ 2 + w.im ^ 2) +
      2 * (z.re * w.re + z.im * w.im) by
    calc (s * z.re + s⁻¹ * w.re) ^ 2 + (s * z.im + s⁻¹ * w.im) ^ 2
        = s ^ 2 * (z.re ^ 2 + z.im ^ 2) + (s⁻¹) ^ 2 * (w.re ^ 2 + w.im ^ 2) +
          2 * (s * s⁻¹) * (z.re * w.re + z.im * w.im) := by ring
      _ = α * (z.re ^ 2 + z.im ^ 2) + α⁻¹ * (w.re ^ 2 + w.im ^ 2) +
          2 * (z.re * w.re + z.im * w.im) := by rw [hs2, hsinv2, hss]; ring]

private lemma hasDerivAt_re_im_of_complex {Φ : ℝ → ℂ} {z' : ℂ} {w : ℝ}
    (hd : HasDerivAt Φ z' w) :
    HasDerivAt (fun t => (Φ t).re) z'.re w ∧ HasDerivAt (fun t => (Φ t).im) z'.im w := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ⟨?_, ?_⟩
  · refine ((Complex.continuous_re.tendsto z').comp hd).congr fun t => ?_
    dsimp only [Function.comp_apply]
    by_cases ht : t = 0
    · simp [ht]
    · simp [Complex.real_smul, Complex.mul_re, Complex.inv_re, Complex.inv_im,
        Complex.normSq_ofReal]
  · refine ((Complex.continuous_im.tendsto z').comp hd).congr fun t => ?_
    dsimp only [Function.comp_apply]
    by_cases ht : t = 0
    · simp [ht]
    · simp [Complex.real_smul, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq_ofReal]

private lemma norm_sq_zero_le_integral_of_hasDerivAt {Φ Ψ : ℝ → ℂ}
    (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hderiv : ∀ w ∈ Set.Icc (0 : ℝ) 2, HasDerivAt Φ (Ψ w) w)
    (hΦ2 : Φ 2 = 0) {α : ℝ} (hα : 0 < α) :
    ‖Φ 0‖ ^ 2 ≤
      ∫ w in Set.Ioc (0 : ℝ) 2, (α * ‖Φ w‖ ^ 2 + α⁻¹ * ‖Ψ w‖ ^ 2) := by
  have hnorm_sq_eq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hderiv_sq : ∀ w ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun t => ‖Φ t‖ ^ 2)
        (2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) w := by
    intro w hw
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hw
    obtain ⟨hd_re, hd_im⟩ := hasDerivAt_re_im_of_complex (hderiv w hw)
    have hfn : (fun t => ‖Φ t‖ ^ 2) = fun t => (Φ t).re ^ 2 + (Φ t).im ^ 2 :=
      funext fun t => hnorm_sq_eq (Φ t)
    rw [hfn]
    convert (hd_re.pow 2).add (hd_im.pow 2) using 1
    ring
  have hint_lhs : IntervalIntegrable
      (fun w => 2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) volume 0 2 := by
    have hc : Continuous (fun w => 2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) :=
      continuous_const.mul
        (((Complex.continuous_re.comp hΦ_cont).mul (Complex.continuous_re.comp hΨ_cont)).add
         ((Complex.continuous_im.comp hΦ_cont).mul (Complex.continuous_im.comp hΨ_cont)))
    exact hc.intervalIntegrable 0 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq hint_lhs
  rw [hΦ2, norm_zero, zero_pow two_ne_zero, zero_sub] at hftc
  have hneg : ‖Φ 0‖ ^ 2 =
      ∫ w in (0 : ℝ)..2, (-2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) := by
    have h1 : (∫ w in (0 : ℝ)..2, (-2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im))) =
        - ∫ w in (0 : ℝ)..2, (2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) := by
      have : (fun w => -2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) =
          fun w => - (2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) := by
        ext w; ring
      rw [this, intervalIntegral.integral_neg]
    linarith
  have hint_rhs : IntervalIntegrable
      (fun w => α * ‖Φ w‖ ^ 2 + α⁻¹ * ‖Ψ w‖ ^ 2) volume 0 2 := by
    have hc : Continuous (fun w => α * ‖Φ w‖ ^ 2 + α⁻¹ * ‖Ψ w‖ ^ 2) :=
      (continuous_const.mul ((continuous_norm.comp hΦ_cont).pow 2)).add
        (continuous_const.mul ((continuous_norm.comp hΨ_cont).pow 2))
    exact hc.intervalIntegrable 0 2
  have hmono : (∫ w in (0 : ℝ)..2, (-2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im))) ≤
      ∫ w in (0 : ℝ)..2, (α * ‖Φ w‖ ^ 2 + α⁻¹ * ‖Ψ w‖ ^ 2) := by
    have hc_neg : Continuous (fun w => -2 * ((Φ w).re * (Ψ w).re + (Φ w).im * (Ψ w).im)) :=
      continuous_const.mul
        (((Complex.continuous_re.comp hΦ_cont).mul (Complex.continuous_re.comp hΨ_cont)).add
         ((Complex.continuous_im.comp hΦ_cont).mul (Complex.continuous_im.comp hΨ_cont)))
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hc_neg.intervalIntegrable 0 2) hint_rhs fun w _ =>
      young_complex_re_im (Φ w) (Ψ w) hα
  rw [hneg]
  simpa [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] using hmono

lemma pointwise_classicalSliceFourier3_norm_sq_le {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0)
    (ξ : Vec3) {α : ℝ} (hα : 0 < α) :
    ‖classicalSliceFourier3 F ξ 0‖ ^ 2 ≤
      ∫ w in Set.Ioc (0 : ℝ) 2,
        (α * ‖classicalSliceFourier3 F ξ w‖ ^ 2 +
         α⁻¹ * ‖classicalSliceFourier3 (pderiv4_w F) ξ w‖ ^ 2) := by
  have hF_cont : Continuous F := hF.continuous
  have hFw_cont : Continuous (pderiv4_w F) :=
    (contDiff_pderiv4_w (n := 0) hF (by norm_num)).continuous
  have hsupp_F : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → F (x, w) = 0 :=
    fun x w h => hsupp (x, w) (Or.inl (by linarith))
  have hsupp_Fw : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → pderiv4_w F (x, w) = 0 := by
    intro x w hx
    have hev : (fun t : ℝ => F (x, t)) = 0 :=
      funext fun t => hsupp (x, t) (Or.inl (by linarith))
    unfold pderiv4_w; rw [hev]; simp
  have hcF : Continuous (classicalSliceFourier3 F ξ) := by
    have h1 := (continuous_classicalSliceFourier3 hF_cont hsupp_F).comp
      ((continuous_const : Continuous fun _ : ℝ => ξ).prodMk continuous_id)
    have heq : ((fun q : Vec3 × ℝ => classicalSliceFourier3 F q.1 q.2) ∘
        fun w : ℝ => (ξ, id w)) = classicalSliceFourier3 F ξ :=
      funext fun _ => rfl
    rwa [heq] at h1
  have hcFw : Continuous (classicalSliceFourier3 (pderiv4_w F) ξ) := by
    have h1 := (continuous_classicalSliceFourier3 hFw_cont hsupp_Fw).comp
      ((continuous_const : Continuous fun _ : ℝ => ξ).prodMk continuous_id)
    have heq : ((fun q : Vec3 × ℝ => classicalSliceFourier3 (pderiv4_w F) q.1 q.2) ∘
        fun w : ℝ => (ξ, id w)) = classicalSliceFourier3 (pderiv4_w F) ξ :=
      funext fun _ => rfl
    rwa [heq] at h1
  refine norm_sq_zero_le_integral_of_hasDerivAt hcF hcFw
    (fun w hw => hasDerivAt_classicalSliceFourier3 hF hsupp ξ hw)
    ?_ hα
  rw [classicalSliceFourier3_eq_integral]
  have h0 : ∀ x : Vec3, F (x, 2) = 0 :=
    fun x => hsupp (x, 2) (Or.inr (by norm_num))
  simp [h0]

lemma vec3_norm_sq_eq_sum (ξ : Vec3) :
    ‖ξ‖ ^ 2 = ∑ k : Fin 3, (ξ k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sq]

/-- 4D `H¹` energy density `F(p)² + ∑ᵢ (∂_{xᵢ} F(p))² + (∂_w F(p))²` on `ℝ³ × ℝ`. -/
def lift4Energy1 (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) : ℝ :=
  (F p) ^ 2 + (∑ i : Fin 3, (pderiv4_x i F p) ^ 2) + (pderiv4_w F p) ^ 2

lemma lift4Energy1_nonneg (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) :
    0 ≤ lift4Energy1 F p := by
  unfold lift4Energy1
  positivity

lemma continuous_lift4Energy1 {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (lift4Energy1 F) := by
  unfold lift4Energy1
  have hc0 : Continuous F := hF.continuous
  have hcx : ∀ i : Fin 3, Continuous (pderiv4_x i F) :=
    fun i => (contDiff_pderiv4_x (n := 0) i hF (by norm_num)).continuous
  have hcw : Continuous (pderiv4_w F) :=
    (contDiff_pderiv4_w (n := 0) hF (by norm_num)).continuous
  exact ((hc0.pow 2).add (continuous_finsetSum _ fun i _ => (hcx i).pow 2)).add (hcw.pow 2)

lemma lift4Energy1_eq_zero_of_outside_two {F : Vec3 × ℝ → ℝ}
    (hsupp : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0)
    {p : Vec3 × ℝ} (hp : (2 : ℝ) ≤ ‖p.1‖ ∨ (2 : ℝ) ≤ |p.2|) :
    lift4Energy1 F p = 0 := by
  rcases p with ⟨x, w⟩
  have hF0 : F (x, w) = 0 := by
    rcases hp with hx | hw
    · exact hsupp (x, w) (Or.inl (by linarith))
    · exact hsupp (x, w) (Or.inr (by linarith))
  have hFx0 : ∀ i : Fin 3, pderiv4_x i F (x, w) = 0 := by
    intro i
    rcases hp with hx | hw
    · have hev : (fun y : Vec3 => F (y, w)) =ᶠ[nhds x] 0 := by
        have hopen : IsOpen {y : Vec3 | (15 / 8 : ℝ) < ‖y‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by dsimp at hx ⊢; linarith)] with y hy
        exact hsupp (y, w) (Or.inl (le_of_lt hy))
      unfold pderiv4_x pderiv3
      rw [hev.fderiv_eq]; simp
    · have hev : (fun y : Vec3 => F (y, w)) = 0 :=
        funext fun y => hsupp (y, w) (Or.inr (by dsimp at hw; linarith))
      unfold pderiv4_x pderiv3
      rw [hev]; simp
  have hFw0 : pderiv4_w F (x, w) = 0 := by
    rcases hp with hx | hw
    · have hev : (fun t : ℝ => F (x, t)) = 0 :=
        funext fun t => hsupp (x, t) (Or.inl (by dsimp at hx; linarith))
      unfold pderiv4_w
      rw [hev]; simp
    · have hev : (fun t : ℝ => F (x, t)) =ᶠ[nhds w] 0 := by
        have hopen : IsOpen {t : ℝ | (15 / 8 : ℝ) < |t|} :=
          isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (by dsimp at hw ⊢; linarith)] with t ht
        exact hsupp (x, t) (Or.inr (le_of_lt ht))
      unfold pderiv4_w
      rw [hev.deriv_eq]; simp
  unfold lift4Energy1
  simp [hF0, hFx0, hFw0]

lemma integrable_lift4Energy1 {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0) :
    Integrable (lift4Energy1 F) (volume : Measure (Vec3 × ℝ)) := by
  refine (continuous_lift4Energy1 hF).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro
    ((isCompact_closedBall (0 : Vec3) 2).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
    fun p hp => ?_
  apply lift4Energy1_eq_zero_of_outside_two hsupp
  simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc, not_and_or,
    not_le] at hp
  rcases hp with hx | (hw1 | hw2)
  · exact Or.inl (le_of_lt hx)
  · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
  · exact Or.inr (le_trans (by linarith) (le_abs_self _))

private lemma memLp12_slice_of_cont_vanish {g : Vec3 → ℝ}
    (hg_cont : Continuous g) (hg_supp : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → g x = 0) :
    Integrable g (volume : Measure Vec3) ∧ MemLp g 2 (volume : Measure Vec3) := by
  have hcpt : HasCompactSupport g := hasCompactSupport_slice3_of_vanish_two hg_supp
  refine ⟨hg_cont.integrable_of_hasCompactSupport hcpt, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
  have hcpt2 : HasCompactSupport (fun x : Vec3 => ‖g x‖ ^ 2) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 2) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [hg_supp x (le_of_lt hx)]
  exact ((continuous_norm.comp hg_cont).pow 2).integrable_of_hasCompactSupport hcpt2

private def traceSliceDensity4 (F : Vec3 × ℝ → ℝ) (ξ : Vec3) (w : ℝ) : ℝ :=
  (1 + ‖ξ‖ ^ 2) * ‖classicalSliceFourier3 F ξ w‖ ^ 2 +
    ‖classicalSliceFourier3 (pderiv4_w F) ξ w‖ ^ 2

private lemma continuous_traceSliceDensity4 {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0) :
    Continuous (fun q : Vec3 × ℝ => traceSliceDensity4 F q.1 q.2) := by
  have hF_cont : Continuous F := hF.continuous
  have hFw_cont : Continuous (pderiv4_w F) :=
    (contDiff_pderiv4_w (n := 0) hF (by norm_num)).continuous
  have hsupp_F : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → F (x, w) = 0 :=
    fun x w h => hsupp (x, w) (Or.inl (by linarith))
  have hsupp_Fw : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → pderiv4_w F (x, w) = 0 := by
    intro x w hx
    have hev : (fun t : ℝ => F (x, t)) = 0 :=
      funext fun t => hsupp (x, t) (Or.inl (by linarith))
    unfold pderiv4_w; rw [hev]; simp
  unfold traceSliceDensity4
  have hc1 := continuous_classicalSliceFourier3 hF_cont hsupp_F
  have hc2 := continuous_classicalSliceFourier3 hFw_cont hsupp_Fw
  exact ((continuous_const.add ((continuous_norm.comp continuous_fst).pow 2)).mul
    ((continuous_norm.comp hc1).pow 2)).add ((continuous_norm.comp hc2).pow 2)

private lemma alpha_mul_young_eq {α s : ℝ} (hα : 0 < α) (hα_sq : α * α = s) (a b : ℝ) :
    α * (α * a + α⁻¹ * b) = s * a + b := by
  have hα_inv : α * α⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hα)
  calc α * (α * a + α⁻¹ * b)
      = (α * α) * a + (α * α⁻¹) * b := by ring
    _ = s * a + b := by rw [hα_sq, hα_inv, one_mul]

/-- **4D-to-3D `H^{1/2}(ℝ³)` hyperplane trace inequality**:
for any `C¹` function `F : ℝ³ × ℝ → ℝ` vanishing outside `B(0, 15/8) × (-15/8, 15/8)`,
the `w = 0` slice `x ↦ F(x, 0)` belongs to `H^{1/2}(ℝ³)` (`MemH12_3`) with squared norm bounded by
`∫_{ℝ³ × ℝ} (F² + |∇_x F|² + (∂_w F)²)`. -/
theorem memH12_3_of_lift4 {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0) :
    MemH12_3 (fun x : Vec3 => F (x, 0)) ∧
      h12NormSq3 (fun x : Vec3 => F (x, 0)) ≤ ∫ p : Vec3 × ℝ, lift4Energy1 F p := by
  have hf_cont : Continuous (fun x : Vec3 => F (x, 0)) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hf_supp : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → F (x, 0) = 0 :=
    fun x hx => hsupp (x, 0) (Or.inl (by linarith))
  obtain ⟨hf_L1, hf_L2⟩ := memLp12_slice_of_cont_vanish hf_cont hf_supp
  have hg_nonneg : ∀ ξ : Vec3,
      0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2 :=
    fun _ => by positivity
  have hwt_cont : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun _ => Or.inr (by norm_num))
  have hg_meas : AEStronglyMeasurable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2)
      volume :=
    hwt_cont.aestronglyMeasurable.mul
      (integrable_norm_sq_l2Fourier3 (fun x => F (x, 0))).aestronglyMeasurable
  have hFw_cont : Continuous (pderiv4_w F) :=
    (contDiff_pderiv4_w (n := 0) hF (by norm_num)).continuous
  have hsupp_F : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → F (x, w) = 0 :=
    fun x w h => hsupp (x, w) (Or.inl (by linarith))
  have hsupp_Fw : ∀ x : Vec3, ∀ w : ℝ, (2 : ℝ) ≤ ‖x‖ → pderiv4_w F (x, w) = 0 := by
    intro x w hx
    have hev : (fun t : ℝ => F (x, t)) = 0 :=
      funext fun t => hsupp (x, t) (Or.inl (by linarith))
    unfold pderiv4_w; rw [hev]; simp
  have hM_cont : Continuous (fun q : Vec3 × ℝ => traceSliceDensity4 F q.1 q.2) :=
    continuous_traceSliceDensity4 hF hsupp
  have hM_nonneg : ∀ ξ w, 0 ≤ traceSliceDensity4 F ξ w := fun ξ w => by
    unfold traceSliceDensity4; positivity
  have hae_f0 : ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (fun x => F (x, 0)) ξ = classicalSliceFourier3 F ξ 0 :=
    ae_l2Fourier3_eq_fourier hf_L1 hf_L2
  have hpw_ξ : ∀ᵐ ξ : Vec3 ∂volume,
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2) ≤
        ∫⁻ w in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (traceSliceDensity4 F ξ w) := by
    filter_upwards [hae_f0] with ξ hξ
    rw [hξ]
    have hα : 0 < (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by positivity
    have hα_sq : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) = 1 + ‖ξ‖ ^ 2 := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have htr := pointwise_classicalSliceFourier3_norm_sq_le hF hsupp ξ hα
    have hmul := mul_le_mul_of_nonneg_left htr (le_of_lt hα)
    rw [← integral_const_mul] at hmul
    have heq_int : (∫ w in Set.Ioc (0 : ℝ) 2,
        (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖classicalSliceFourier3 F ξ w‖ ^ 2 +
           ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹ * ‖classicalSliceFourier3 (pderiv4_w F) ξ w‖ ^ 2)) =
        ∫ w in Set.Ioc (0 : ℝ) 2, traceSliceDensity4 F ξ w := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      exact alpha_mul_young_eq hα hα_sq _ _
    rw [heq_int] at hmul
    have hMw_cont : Continuous (traceSliceDensity4 F ξ) := by
      have h1 := hM_cont.comp ((continuous_const : Continuous fun _ : ℝ => ξ).prodMk continuous_id)
      have heq : ((fun q : Vec3 × ℝ => traceSliceDensity4 F q.1 q.2) ∘
          fun w : ℝ => (ξ, id w)) = traceSliceDensity4 F ξ :=
        funext fun _ => rfl
      rwa [heq] at h1
    have hMw_int : IntegrableOn (traceSliceDensity4 F ξ) (Set.Ioc (0 : ℝ) 2) volume :=
      hMw_cont.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hMw_int
      (Eventually.of_forall fun w => hM_nonneg ξ w)]
    exact ENNReal.ofReal_le_ofReal hmul
  have hinner_w : ∀ w : ℝ,
      (∫⁻ ξ : Vec3, ENNReal.ofReal (traceSliceDensity4 F ξ w)) ≤
        ENNReal.ofReal (∫ x : Vec3, lift4Energy1 F (x, w)) := by
    intro w
    have hfw_cd : ContDiff ℝ 1 (fun x : Vec3 => F (x, w)) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨hfw_L1, hfw_L2⟩ :=
      memLp12_slice_of_cont_vanish (g := fun x : Vec3 => F (x, w)) hfw_cd.continuous
        (fun x => hsupp_F x w)
    obtain ⟨hfww_L1, hfww_L2⟩ := memLp12_slice_of_cont_vanish
      (g := fun x : Vec3 => pderiv4_w F (x, w))
      (by fun_prop : Continuous fun x : Vec3 => pderiv4_w F (x, w))
      (fun x => hsupp_Fw x w)
    have hfwx_L2 : ∀ i : Fin 3, MemLp (pderiv3 i fun x : Vec3 => F (x, w)) 2 volume := by
      intro i
      have hc : Continuous (pderiv3 i fun x : Vec3 => F (x, w)) := by
        have hcx : Continuous (pderiv4_x i F) :=
          (contDiff_pderiv4_x (n := 0) i hF (by norm_num)).continuous
        change Continuous (fun x : Vec3 => pderiv4_x i F (x, w))
        fun_prop
      have hs : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → pderiv3 i (fun y : Vec3 => F (y, w)) x = 0 := by
        intro x hx
        have h0 := lift4Energy1_eq_zero_of_outside_two hsupp (p := (x, w)) (Or.inl hx)
        unfold lift4Energy1 at h0
        have hi_le : (pderiv4_x i F (x, w)) ^ 2 ≤ ∑ j : Fin 3, (pderiv4_x j F (x, w)) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 3 => (pderiv4_x j F (x, w)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq0 : (pderiv4_x i F (x, w)) ^ 2 = 0 := by
          linarith [sq_nonneg (pderiv4_x i F (x, w)), sq_nonneg (F (x, w)),
            sq_nonneg (pderiv4_w F (x, w))]
        exact sq_eq_zero_iff.mp hsq0
      exact (memLp12_slice_of_cont_vanish hc hs).2
    have hDom_int : Integrable (fun ξ : Vec3 =>
        ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2 +
          (∑ i : Fin 3, ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2) +
          ‖l2Fourier3 (fun x => pderiv4_w F (x, w)) ξ‖ ^ 2) volume :=
      ((integrable_norm_sq_l2Fourier3 _).add
        (integrable_finsetSum _ fun i _ => integrable_norm_sq_l2Fourier3 _)).add
        (integrable_norm_sq_l2Fourier3 _)
    have hae_all : ∀ᵐ ξ : Vec3 ∂volume,
        traceSliceDensity4 F ξ w ≤
          ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2 +
            (∑ i : Fin 3, ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2) +
            ‖l2Fourier3 (fun x => pderiv4_w F (x, w)) ξ‖ ^ 2 := by
      have hae1 := ae_l2Fourier3_eq_fourier hfw_L1 hfw_L2
      have hae2 := ae_l2Fourier3_eq_fourier hfww_L1 hfww_L2
      have haed0 := l2Fourier3_pderiv3_ae 0 hfw_cd hfw_L2 (hfwx_L2 0)
      have haed1 := l2Fourier3_pderiv3_ae 1 hfw_cd hfw_L2 (hfwx_L2 1)
      have haed2 := l2Fourier3_pderiv3_ae 2 hfw_cd hfw_L2 (hfwx_L2 2)
      filter_upwards [hae1, hae2, haed0, haed1, haed2] with ξ h1 h2 hd0 hd1 hd2
      have hd : ∀ i : Fin 3,
          (ξ i) ^ 2 * ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2 ≤
            ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2 := by
        intro i
        have hdi : l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ =
            (2 * Real.pi * Complex.I * (ξ i : ℂ)) * l2Fourier3 (fun x => F (x, w)) ξ := by
          fin_cases i
          · exact hd0
          · exact hd1
          · exact hd2
        rw [hdi, norm_mul, mul_pow]
        have hnorm_c : ‖2 * Real.pi * Complex.I * (ξ i : ℂ)‖ ^ 2 =
            (2 * Real.pi) ^ 2 * (ξ i) ^ 2 := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_pow, sq_abs]
        rw [hnorm_c]
        have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
        calc (ξ i) ^ 2 * ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2
            = 1 * ((ξ i) ^ 2 * ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2) := (one_mul _).symm
          _ ≤ (2 * Real.pi) ^ 2 * ((ξ i) ^ 2 * ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hpi (by positivity)
          _ = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2 :=
              (mul_assoc _ _ _).symm
      unfold traceSliceDensity4 classicalSliceFourier3
      rw [← h1, ← h2, vec3_norm_sq_eq_sum ξ, add_mul, one_mul, Finset.sum_mul]
      have hsum_le : (∑ i : Fin 3, (ξ i) ^ 2 * ‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2) ≤
          ∑ i : Fin 3, ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hd i
      linarith
    have hlint_le : (∫⁻ ξ : Vec3, ENNReal.ofReal (traceSliceDensity4 F ξ w)) ≤
        ∫⁻ ξ : Vec3, ENNReal.ofReal
          (‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2 +
            (∑ i : Fin 3, ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2) +
            ‖l2Fourier3 (fun x => pderiv4_w F (x, w)) ξ‖ ^ 2) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_all] with ξ hξ
      exact ENNReal.ofReal_le_ofReal hξ
    rw [← ofReal_integral_eq_lintegral_ofReal hDom_int
      (Eventually.of_forall fun _ => by positivity)] at hlint_le
    have hDom_val : (∫ ξ : Vec3,
          (‖l2Fourier3 (fun x => F (x, w)) ξ‖ ^ 2 +
            (∑ i : Fin 3, ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2) +
            ‖l2Fourier3 (fun x => pderiv4_w F (x, w)) ξ‖ ^ 2)) =
        ∫ x : Vec3, lift4Energy1 F (x, w) := by
      have hi1 := integrable_norm_sq_l2Fourier3 (fun x => F (x, w))
      have hi2 : ∀ i : Fin 3, Integrable
          (fun ξ : Vec3 => ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2) volume :=
        fun i => integrable_norm_sq_l2Fourier3 _
      have hi3 := integrable_norm_sq_l2Fourier3 (fun x => pderiv4_w F (x, w))
      have hsplit1 := integral_add (hi1.add (integrable_finsetSum Finset.univ fun i _ => hi2 i)) hi3
      have hsplit2 := integral_add hi1 (integrable_finsetSum Finset.univ fun i _ => hi2 i)
      have hsplit3 := integral_finsetSum Finset.univ (fun i _ => hi2 i)
      have hpl1 := integral_norm_sq_l2Fourier3 hfw_L2
      have hpl3 := integral_norm_sq_l2Fourier3 hfww_L2
      have hpl2 : (∑ i : Fin 3, ∫ ξ : Vec3,
            ‖l2Fourier3 (pderiv3 i fun x => F (x, w)) ξ‖ ^ 2) =
          ∑ i : Fin 3, ∫ x : Vec3, (pderiv4_x i F (x, w)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact integral_norm_sq_l2Fourier3 (hfwx_L2 i)
      have hint_fw2 : Integrable (fun x : Vec3 => (F (x, w)) ^ 2) volume :=
        by simpa [Real.norm_eq_abs, sq_abs] using hfw_L2.integrable_norm_pow (by norm_num)
      have hint_fww2 : Integrable (fun x : Vec3 => (pderiv4_w F (x, w)) ^ 2) volume :=
        by simpa [Real.norm_eq_abs, sq_abs] using hfww_L2.integrable_norm_pow (by norm_num)
      have hint_fwx2 : ∀ i : Fin 3, Integrable (fun x : Vec3 => (pderiv4_x i F (x, w)) ^ 2) volume :=
        fun i => by simpa [pderiv4_x, Real.norm_eq_abs, sq_abs] using (hfwx_L2 i).integrable_norm_pow (by norm_num)
      have hr1 := integral_add (hint_fw2.add (integrable_finsetSum Finset.univ fun i _ => hint_fwx2 i)) hint_fww2
      have hr2 := integral_add hint_fw2 (integrable_finsetSum Finset.univ fun i _ => hint_fwx2 i)
      have hr3 := integral_finsetSum Finset.univ (fun i _ => hint_fwx2 i)
      dsimp only [Pi.add_apply] at hsplit1 hsplit2 hr1 hr2
      unfold lift4Energy1
      linarith
    rwa [hDom_val] at hlint_le
  have hE_int : Integrable (lift4Energy1 F) (volume : Measure (Vec3 × ℝ)) :=
    integrable_lift4Energy1 hF hsupp
  have hEw_int : Integrable (fun w : ℝ => ∫ x : Vec3, lift4Energy1 F (x, w)) volume :=
    hE_int.integral_prod_right
  have hEw_nonneg : ∀ w : ℝ, 0 ≤ ∫ x : Vec3, lift4Energy1 F (x, w) :=
    fun w => integral_nonneg fun x => lift4Energy1_nonneg F (x, w)
  have hM_aemeas : AEMeasurable (fun q : Vec3 × ℝ => ENNReal.ofReal (traceSliceDensity4 F q.1 q.2))
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 2))) :=
    (ENNReal.continuous_ofReal.comp hM_cont).aemeasurable
  have htonelli :
      (∫⁻ ξ : Vec3, ENNReal.ofReal
        ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2)) ≤
        ENNReal.ofReal (∫ p : Vec3 × ℝ, lift4Energy1 F p) := by
    calc
      (∫⁻ ξ : Vec3, ENNReal.ofReal
          ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2))
          ≤ ∫⁻ ξ : Vec3, ∫⁻ w in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (traceSliceDensity4 F ξ w) :=
            lintegral_mono_ae hpw_ξ
      _ = ∫⁻ w in Set.Ioc (0 : ℝ) 2, ∫⁻ ξ : Vec3, ENNReal.ofReal (traceSliceDensity4 F ξ w) :=
            lintegral_lintegral_swap hM_aemeas
      _ ≤ ∫⁻ w in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (∫ x : Vec3, lift4Energy1 F (x, w)) :=
            lintegral_mono hinner_w
      _ ≤ ∫⁻ w : ℝ, ENNReal.ofReal (∫ x : Vec3, lift4Energy1 F (x, w)) :=
            lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ w : ℝ, ∫ x : Vec3, lift4Energy1 F (x, w)) :=
            (ofReal_integral_eq_lintegral_ofReal hEw_int (Eventually.of_forall hEw_nonneg)).symm
      _ = ENNReal.ofReal (∫ p : Vec3 × ℝ, lift4Energy1 F p) :=
            congr_arg ENNReal.ofReal (MeasureTheory.integral_prod_symm _ hE_int).symm
  have hg_int : Integrable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2)
      volume := by
    refine ⟨hg_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nonneg)]
    exact lt_of_le_of_lt htonelli ENNReal.ofReal_lt_top
  refine ⟨⟨hf_L2, hg_int⟩, ?_⟩
  unfold h12NormSq3
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg_meas]
  have hE_tot_nonneg : 0 ≤ ∫ p : Vec3 × ℝ, lift4Energy1 F p :=
    integral_nonneg (lift4Energy1_nonneg F)
  calc
    (∫⁻ ξ : Vec3, ENNReal.ofReal
        ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (fun x => F (x, 0)) ξ‖ ^ 2)).toReal
        ≤ (ENNReal.ofReal (∫ p : Vec3 × ℝ, lift4Energy1 F p)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top htonelli
    _ = ∫ p : Vec3 × ℝ, lift4Energy1 F p :=
          ENNReal.toReal_ofReal hE_tot_nonneg

/-- 4D `H²` slice-trace energy density `lift4Energy1 F + ∑ₖ lift4Energy1 (∂_{xₖ} F)` on `ℝ³ × ℝ`. -/
def lift4Energy2 (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) : ℝ :=
  lift4Energy1 F p + ∑ k : Fin 3, lift4Energy1 (pderiv4_x k F) p

lemma lift4Energy2_nonneg (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) :
    0 ≤ lift4Energy2 F p :=
  add_nonneg (lift4Energy1_nonneg F p) (Finset.sum_nonneg fun _ _ => lift4Energy1_nonneg _ p)

/-- **4D-to-3D `H^{3/2}(ℝ³)` hyperplane trace inequality**:
for any `C²` function `F : ℝ³ × ℝ → ℝ` vanishing outside `B(0, 7/4) × (-7/4, 7/4)`,
the `w = 0` slice `x ↦ F(x, 0)` belongs to `H^{3/2}(ℝ³)` (`MemH32_3`) with squared norm bounded by
`∫_{ℝ³ × ℝ} lift4Energy2 F`. -/
theorem memH32_3_of_lift4 {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F)
    (hsupp : ∀ p : Vec3 × ℝ, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → F p = 0) :
    MemH32_3 (fun x : Vec3 => F (x, 0)) ∧
      h32NormSq3 (fun x : Vec3 => F (x, 0)) ≤ ∫ p : Vec3 × ℝ, lift4Energy2 F p := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le one_le_two
  have hsupp15 : ∀ p : Vec3 × ℝ, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0 := by
    rintro p (hx | hw)
    · exact hsupp p (Or.inl (by linarith))
    · exact hsupp p (Or.inr (by linarith))
  obtain ⟨hH12_f, hbound_f⟩ := memH12_3_of_lift4 hF1 hsupp15
  have hFx_cd : ∀ k : Fin 3, ContDiff ℝ 1 (pderiv4_x k F) :=
    fun k => contDiff_pderiv4_x k hF (by norm_num)
  have hFx_supp : ∀ k : Fin 3, ∀ p : Vec3 × ℝ,
      (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → pderiv4_x k F p = 0 := by
    intro k p hp
    apply vanish_two_of_vanish_seven_fourths_x k hsupp p
    rcases hp with hx | hw
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hH12_df : ∀ k : Fin 3,
      MemH12_3 (pderiv3 k fun x : Vec3 => F (x, 0)) ∧
        h12NormSq3 (pderiv3 k fun x : Vec3 => F (x, 0)) ≤
          ∫ p : Vec3 × ℝ, lift4Energy1 (pderiv4_x k F) p :=
    fun k => memH12_3_of_lift4 (hFx_cd k) (hFx_supp k)
  let f : Vec3 → ℝ := fun x => F (x, 0)
  have hf_cd : ContDiff ℝ 1 f := hF1.comp (contDiff_id.prodMk contDiff_const)
  have hae0 := l2Fourier3_pderiv3_ae 0 hf_cd hH12_f.1 (hH12_df 0).1.1
  have hae1 := l2Fourier3_pderiv3_ae 1 hf_cd hH12_f.1 (hH12_df 1).1.1
  have hae2 := l2Fourier3_pderiv3_ae 2 hf_cd hH12_f.1 (hH12_df 2).1.1
  let rhs : Vec3 → ℝ := fun ξ =>
    (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2 +
      ((2 * Real.pi) ^ 2)⁻¹ *
        ∑ k : Fin 3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2
  have hrhs_int : Integrable rhs volume :=
    hH12_f.2.add ((integrable_finsetSum _ fun k _ => (hH12_df k).1.2).const_mul _)
  have hae_eq : ∀ᵐ ξ : Vec3 ∂volume,
      rhs ξ = (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2 := by
    filter_upwards [hae0, hae1, hae2] with ξ hd0 hd1 hd2
    have hdk : ∀ k : Fin 3,
        ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 =
          (2 * Real.pi) ^ 2 * ((ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) := by
      intro k
      have h1 : l2Fourier3 (pderiv3 k f) ξ =
          (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 f ξ := by
        fin_cases k
        · exact hd0
        · exact hd1
        · exact hd2
      rw [h1, norm_mul, mul_pow]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_pow, sq_abs]
      ring
    dsimp only [rhs]
    simp_rw [hdk]
    have hpi_ne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    have h32 : (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) = (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) := by
      have : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [this, Real.rpow_add (by positivity), Real.rpow_one]
    rw [h32, vec3_norm_sq_eq_sum ξ]
    simp only [Fin.sum_univ_three]
    field_simp [hpi_ne]
  have hint32 : Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)
      volume :=
    hrhs_int.congr hae_eq
  refine ⟨⟨hH12_f.1, hint32⟩, ?_⟩
  unfold h32NormSq3
  change (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) ≤ _
  rw [← integral_congr_ae hae_eq]
  dsimp only [rhs]
  rw [integral_add hH12_f.2 ((integrable_finsetSum _ fun k _ => (hH12_df k).1.2).const_mul _),
      integral_const_mul,
      integral_finsetSum _ (fun k _ => (hH12_df k).1.2)]
  have hpi_inv_le : ((2 * Real.pi) ^ 2)⁻¹ ≤ (1 : ℝ) := by
    rw [inv_le_one₀ (by positivity)]
    nlinarith [Real.two_le_pi]
  have hsum_nonneg : 0 ≤ ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun ξ => by positivity
  have h1 : h12NormSq3 f + ((2 * Real.pi) ^ 2)⁻¹ * ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) ≤
      h12NormSq3 f + ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) := by
    calc h12NormSq3 f + ((2 * Real.pi) ^ 2)⁻¹ * ∑ k : Fin 3, h12NormSq3 (pderiv3 k f)
        ≤ h12NormSq3 f + 1 * ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hpi_inv_le hsum_nonneg) _
      _ = h12NormSq3 f + ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) := by rw [one_mul]
  have h2 : h12NormSq3 f + ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) ≤
      (∫ p : Vec3 × ℝ, lift4Energy1 F p) +
        ∑ k : Fin 3, ∫ p : Vec3 × ℝ, lift4Energy1 (pderiv4_x k F) p :=
    add_le_add hbound_f (Finset.sum_le_sum fun k _ => (hH12_df k).2)
  have h3 : (∫ p : Vec3 × ℝ, lift4Energy1 F p) +
        ∑ k : Fin 3, ∫ p : Vec3 × ℝ, lift4Energy1 (pderiv4_x k F) p =
      ∫ p : Vec3 × ℝ, lift4Energy2 F p := by
    unfold lift4Energy2
    rw [integral_add (integrable_lift4Energy1 hF1 hsupp15)
        (integrable_finsetSum _ fun k _ => integrable_lift4Energy1 (hFx_cd k) (hFx_supp k)),
      integral_finsetSum _ (fun k _ => integrable_lift4Energy1 (hFx_cd k) (hFx_supp k))]
  calc
    (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) +
        ((2 * Real.pi) ^ 2)⁻¹ *
          ∑ k : Fin 3, ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2
        = h12NormSq3 f + ((2 * Real.pi) ^ 2)⁻¹ * ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) := rfl
    _ ≤ h12NormSq3 f + ∑ k : Fin 3, h12NormSq3 (pderiv3 k f) := h1
    _ ≤ (∫ p : Vec3 × ℝ, lift4Energy1 F p) +
          ∑ k : Fin 3, ∫ p : Vec3 × ℝ, lift4Energy1 (pderiv4_x k F) p := h2
    _ = ∫ p : Vec3 × ℝ, lift4Energy2 F p := h3

end TruthMines.VacuumTrappedSurfaces
