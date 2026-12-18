module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TruthMines.YangMills4DMassGap.LinkReflectionPositivity
public import TruthMines.YangMills4DMassGap.HypercubicSymmetryAndRungCoercivity
public import TruthMines.YangMills4DMassGap.ContinuumSpectralAndOctahedral
public import TruthMines.YangMills4DMassGap.TwoSliceAndReferenceScaleBridge
public import TruthMines.YangMills4DMassGap.SUNLieBallAndExactFreeEnergy

/-!
# 4D Periodic Block-Link Chessboard Reflection Positivity, Balaban Large-Field Peierls Concentration, and Gaussian Bochner–Fourier Elimination of the Weak-Coupling $e^{-c\beta}$ Correlator Collapse

Eliminates the catastrophic weak-coupling ($\beta \to \infty$) exponential decay factor
$e^{-12 |\iota| \beta}$ in positive-time gauge-invariant two-point correlator lower bounds on 4D
periodic $SU(N)$ ($N \ge 2$) Wilson lattice gauge theory, establishing **unconditional,
4D-volume-uniform polynomial-in-$\beta$ positive-time correlator survival** and **$\beta$-independent
Balaban large-field Peierls exponential concentration**:

1. **1D Complex & Real Gaussian Bochner–Fourier Representation & Sharp $L^2(\rho_\alpha^{-1})$
   Dual-Kernel Bounds ($\beta \ge 2$)**:
   - Represents the Euclidean mid-plane crossing Gaussian kernel
     $\exp(-\alpha (x - y)^2)$ ($\alpha = \beta / (2 N)$) as a positive 1D Bochner integral over
     planar phases $e^{i \xi (x - y)}$ against $\rho_\alpha(\xi) = (4 \pi \alpha)^{-1/2} e^{-\xi^2 / (4 \alpha)}$.
   - Dualizes the $SU(N)$ sphere-regularized coordinate factors $e^{-\varepsilon x^2}$ and
     $x e^{-\varepsilon x^2}$ ($\varepsilon = 1 / N$) with $L^2(\rho_\alpha^{-1})$ norms bounded by
     $\sqrt{\beta}$ and $2 N \sqrt{\beta}$ for all $\beta \ge 2$.

2. **Unitary Sphere Identity & Coordinate-by-Coordinate 1D Inductive Bochner Transfer**:
   - Uses $\sum_{\gamma \in \mathrm{SubCrossEntryIdx}(S)} X_\gamma(u)^2 = N |S|$ on $SU(N)^{E_+(\Lambda)}$
     to rewrite $\exp(-S_{\mathrm{cross}, S}(u, v))$ as an exact product of $2 N^2 |S|$ 1D Gaussian
     difference kernels with **zero** $e^{-\beta |S|}$ prefactor.
   - Inducts one coordinate $\gamma \in R$ at a time to avoid $\mathbb{R}^D$ integration and $2^D$
     trigonometric sums, proving the $e^{-c\beta}$-free master bound
     $(C_O(0))^2 \le e^{2 |S|} (2 + 8192 N^{10}) \beta^{N^2 |S|} \cdot \mathrm{restPair}_S(\beta; 1, 1) \cdot C_O(1)$
     for every finite zero-slice spatial plaquette average $O$ and every $\beta \ge 2$.

3. **4D Periodic Block-Link Chessboard Reflection Positivity, Balaban Large-Field Peierls
   Exponential Concentration, and Polynomial / $O_N(1)$ Bounds on $\mathrm{restPair}_S(\beta; 1, 1)$**:
   - Proves a general 1D block-link reflection-positivity chessboard theorem (with automatic
     symmetrization requiring no reflection symmetry of the seed block) and lifts it across all four
     spacetime axes via $S_4$ hypercubic symmetry (`pullPermute`).
   - Combines 4D chessboard replication with Stage-1 triangular Haar peeling and the exact
     $-((N^2 - 1)/4) \ln \beta$ free-energy lower bound from `SUNLieBallAndExactFreeEnergy` to prove:
     * **Balaban Large-Field Peierls Exponential Concentration**:
       $\langle \exp(\gamma (1 - \operatorname{Re}\operatorname{Tr}(U_p)/N)) \rangle_\beta \le C_{\mathrm{Peierls}}(N)$
       uniformly in $\beta \ge 1$, $0 \le \gamma \le \beta$, and 4D volume ($L_\mu = 2 M_\mu \ge \ln \beta$)
       for **every** plaquette $p \in \mathrm{Plaquette4D}(L)$, yielding the full-rate Markov large-field tail
       $\mathbb{P}_\beta(1 - \operatorname{Re}\operatorname{Tr}(U_p)/N \ge \delta) \le C_{\mathrm{Peierls}}(N) e^{-\beta \delta}$.
     * **4D-Volume-Uniform Polynomial (and $O_N(1)$ Constant) Bounds on $\mathrm{restPair}_S(\beta; 1, 1)$**:
       replaces the naive $\mathrm{restPair}_S(\beta; 1, 1) \le e^{2 \beta |S|}$ bound by an
       unconditional polynomial bound $C_{\mathrm{rest}}(N) \beta^{P_{\mathrm{rest}}(N)}$ for all
       $\beta \ge 2$ (and a $\beta$-independent $O_N(1)$ constant for single spatial plaquettes when
       $\ln \beta \le L_3$).

4. **Unconditional $e^{-c\beta}$-Free 4D-Volume-Uniform Polynomial Positive-Time Correlator Lower
   Bounds, $O_N(\ln \beta)$ Effective-Mass Ceiling, and Logarithmic Continuum UV Contact-Horizon**:
   - Proves $(C_O(0))^2 \le C_{\mathrm{poly}}(N) \beta^{P(N)} C_O(1)$ across all $\beta \ge 2$ and
     even 4D tori for `zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`, and
     `zeroSliceOctahedralScalarPlaquette`, upgrades the lattice effective-mass ceiling from
     $O_N(\beta)$ to $O_N(\ln \beta)$ under polynomial variance survival, and relaxes the continuum
     UV contact-horizon temporal schedule from $(m_k^2 \beta_k)/M_k \to 0$ to
     $(m_k^2 \ln \beta_k)/M_k \to 0$.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix

/-! ## Section 1: 1D Complex & Real Gaussian Bochner–Fourier Identities and Sharp $L^2(\rho_\alpha^{-1})$ Bounds -/

/-- Positive 1D Gaussian Bochner Fourier density
`ρ_α(ξ) = (4 π α)^{-1/2} exp(-ξ² / (4 α))` whose inverse Fourier transform is `exp(-α s²)`. -/
noncomputable def gaussBochnerDensity (α ξ : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * α)) * Real.exp (-(ξ ^ 2 / (4 * α)))

/-- Odd 1D Gaussian Fourier weight `v₁(ε, ξ) = (ξ / (2 ε)) * ρ_ε(ξ)` generating `x * exp(-ε x²)`. -/
noncomputable def gaussMode1Weight (ε ξ : ℝ) : ℝ :=
  (ξ / (2 * ε)) * gaussBochnerDensity ε ξ

/-- Unified real Fourier mode weight: `gaussBochnerDensity ε` for `m = false`,
`gaussMode1Weight ε` for `m = true`. -/
noncomputable def gaussModeWeightReal (ε : ℝ) (m : Bool) (ξ : ℝ) : ℝ :=
  if m then gaussMode1Weight ε ξ else gaussBochnerDensity ε ξ

/-- Unified complex Fourier mode weight: `(gaussBochnerDensity ε ξ : ℂ)` for `m = false`,
`-I * (gaussMode1Weight ε ξ : ℂ)` for `m = true`. -/
noncomputable def gaussModeWeightC (ε : ℝ) (m : Bool) (ξ : ℝ) : ℂ :=
  if m then -Complex.I * (gaussMode1Weight ε ξ : ℂ) else (gaussBochnerDensity ε ξ : ℂ)

/-- Unified sphere-regularized coordinate test factor: `exp(-ε x²)` for `m = false`,
`x * exp(-ε x²)` for `m = true`. -/
noncomputable def gaussCoordFactor (ε : ℝ) (m : Bool) (x : ℝ) : ℝ :=
  if m then x * Real.exp (-ε * x ^ 2) else Real.exp (-ε * x ^ 2)

theorem gaussBochnerDensity_pos {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    0 < gaussBochnerDensity α ξ := by
  unfold gaussBochnerDensity
  have hpi : 0 < 4 * Real.pi * α := by positivity
  positivity

theorem continuous_gaussBochnerDensity (α : ℝ) :
    Continuous (gaussBochnerDensity α) := by
  unfold gaussBochnerDensity
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_id.pow 2).div_const (4 * α)).neg))

theorem continuous_gaussMode1Weight (ε : ℝ) :
    Continuous (gaussMode1Weight ε) := by
  unfold gaussMode1Weight
  exact (continuous_id.div_const (2 * ε)).mul (continuous_gaussBochnerDensity ε)

theorem integrable_gaussBochnerDensity {α : ℝ} (hα : 0 < α) :
    Integrable (gaussBochnerDensity α) := by
  have hb : 0 < 1 / (4 * α) := by positivity
  have heq : gaussBochnerDensity α =
      fun ξ : ℝ => (1 / Real.sqrt (4 * Real.pi * α)) * Real.exp (-(1 / (4 * α)) * ξ ^ 2) := by
    funext ξ; unfold gaussBochnerDensity; congr 2; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

theorem integrable_gaussMode1Weight {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussMode1Weight ε) := by
  have hb : 0 < 1 / (4 * ε) := by positivity
  have heq : gaussMode1Weight ε =
      fun ξ : ℝ =>
        ((1 / (2 * ε)) * (1 / Real.sqrt (4 * Real.pi * ε))) *
          (ξ * Real.exp (-(1 / (4 * ε)) * ξ ^ 2)) := by
    funext ξ; unfold gaussMode1Weight gaussBochnerDensity; ring_nf
  rw [heq]
  exact (integrable_mul_exp_neg_mul_sq hb).const_mul _

theorem integrable_gaussModeWeightReal {ε : ℝ} (hε : 0 < ε) (m : Bool) :
    Integrable (gaussModeWeightReal ε m) := by
  cases m
  · exact integrable_gaussBochnerDensity hε
  · exact integrable_gaussMode1Weight hε

theorem norm_gaussModeWeightC (ε : ℝ) (m : Bool) (ξ : ℝ) :
    ‖gaussModeWeightC ε m ξ‖ = |gaussModeWeightReal ε m ξ| := by
  cases m
  · simp [gaussModeWeightC, gaussModeWeightReal]
  · simp [gaussModeWeightC, gaussModeWeightReal]

private theorem cpow_pi_div_ofReal_half {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ((Real.pi : ℂ) / (b₀ : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / b₀) : ℝ) : ℂ) := by
  have hre : 0 < ((b₀ : ℂ)).re := by simpa using hb₀
  rw [← integral_gaussian_complex hre]
  have hpt : (fun x : ℝ => Complex.exp (-(b₀ : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ => Complex.ofRealCLM (Real.exp (-b₀ * x ^ 2)) := by
    funext x
    change Complex.exp (-(b₀ : ℂ) * (x : ℂ) ^ 2) = ((Real.exp (-b₀ * x ^ 2) : ℝ) : ℂ)
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq hb₀)]
  change ((∫ x : ℝ, Real.exp (-b₀ * x ^ 2) : ℝ) : ℂ) = _
  rw [integral_gaussian]

/-- **1D Complex Gaussian Bochner–Fourier Identity**:
For every `α > 0` and `s ∈ ℝ`,
`((Real.exp (-α * s ^ 2) : ℝ) : ℂ) = ∫ ξ : ℝ, (gaussBochnerDensity α ξ : ℂ) * exp(I * ξ * s)`. -/
theorem cexp_neg_mul_sq_eq_integral_gaussBochnerDensity {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ((Real.exp (-α * s ^ 2) : ℝ) : ℂ) =
      ∫ ξ : ℝ, (gaussBochnerDensity α ξ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)) := by
  set b₀ : ℝ := 1 / (4 * α)
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have hre : 0 < ((b₀ : ℂ)).re := by simpa using hb₀
  have hfour := fourierIntegral_gaussian (b := (b₀ : ℂ)) hre (s : ℂ)
  rw [cpow_pi_div_ofReal_half hb₀] at hfour
  have hpi_eq : Real.pi / b₀ = 4 * Real.pi * α := by
    dsimp only [b₀]; field_simp [ne_of_gt hα]
  rw [hpi_eq] at hfour
  have hexp_rhs : Complex.exp (-(s : ℂ) ^ 2 / (4 * (b₀ : ℂ))) =
      ((Real.exp (-α * s ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [b₀]
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
    push_cast
    field_simp [hα_ne]
  rw [hexp_rhs] at hfour
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * α) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsqrt_ne : ((Real.sqrt (4 * Real.pi * α) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos)
  have hpt :
      (fun ξ : ℝ => (gaussBochnerDensity α ξ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) =
      fun ξ : ℝ => (((1 / Real.sqrt (4 * Real.pi * α) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)) *
          Complex.exp (-(b₀ : ℂ) * (ξ : ℂ) ^ 2)) := by
    funext ξ
    unfold gaussBochnerDensity
    dsimp only [b₀]
    have h1 : (((1 / Real.sqrt (4 * Real.pi * α) * Real.exp (-(ξ ^ 2 / (4 * α))) : ℝ)) : ℂ) =
        (((1 / Real.sqrt (4 * Real.pi * α) : ℝ) : ℂ)) *
          Complex.exp (-(1 / (4 * (α : ℂ))) * (ξ : ℂ) ^ 2) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    rw [h1]
    have h2 : Complex.I * (ξ : ℂ) * (s : ℂ) = Complex.I * (s : ℂ) * (ξ : ℂ) := by ring
    have h3 : -((1 / (4 * α) : ℝ) : ℂ) * (ξ : ℂ) ^ 2 =
        -(1 / (4 * (α : ℂ))) * (ξ : ℂ) ^ 2 := by push_cast; ring
    rw [h2, h3]
    ring
  rw [hpt, integral_const_mul, hfour]
  push_cast
  field_simp [hsqrt_ne]

/-- **Real Cosine Fourier Representation of `exp(-ε x²)`**:
`∫ ξ : ℝ, gaussBochnerDensity ε ξ * Real.cos (ξ * x) = Real.exp (-ε * x ^ 2)`. -/
theorem integral_gaussBochnerDensity_mul_cos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ ξ : ℝ, gaussBochnerDensity ε ξ * Real.cos (ξ * x)) = Real.exp (-ε * x ^ 2) := by
  have hC := congrArg Complex.re (cexp_neg_mul_sq_eq_integral_gaussBochnerDensity hε x)
  simp only [Complex.ofReal_re] at hC
  rw [hC]
  have hint_c : Integrable (fun ξ : ℝ =>
      (gaussBochnerDensity ε ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) := by
    refine (integrable_gaussBochnerDensity hε).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_gaussBochnerDensity ε)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (gaussBochnerDensity_pos hε ξ)]
      have hexp : Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre_int := Complex.reCLM.integral_comp_comm hint_c
  change (∫ ξ : ℝ, gaussBochnerDensity ε ξ * Real.cos (ξ * x)) =
    Complex.reCLM (∫ ξ : ℝ, (gaussBochnerDensity ε ξ : ℂ) *
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
  rw [← hre_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change gaussBochnerDensity ε ξ * Real.cos (ξ * x) =
    ((gaussBochnerDensity ε ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).re
  have hexp : Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]

/-- **Real Sine Fourier Representation of `x * exp(-ε x²)`** (via global integration by parts on `ℝ`):
`∫ ξ : ℝ, gaussMode1Weight ε ξ * Real.sin (ξ * x) = x * Real.exp (-ε * x ^ 2)`. -/
theorem integral_gaussMode1Weight_mul_sin {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ ξ : ℝ, gaussMode1Weight ε ξ * Real.sin (ξ * x)) = x * Real.exp (-ε * x ^ 2) := by
  let c₀ : ℝ := 1 / Real.sqrt (4 * Real.pi * ε)
  let G : ℝ → ℝ := fun ξ => -c₀ * Real.exp (-(ξ ^ 2 / (4 * ε))) * Real.sin (ξ * x)
  let G' : ℝ → ℝ := fun ξ =>
    gaussMode1Weight ε ξ * Real.sin (ξ * x) -
      x * (gaussBochnerDensity ε ξ * Real.cos (ξ * x))
  have hderiv : ∀ ξ : ℝ, HasDerivAt G (G' ξ) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / (4 * ε))) (-(2 * ξ / (4 * ε))) ξ := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ξ) ξ := by
        simpa using (hasDerivAt_pow 2 ξ)
      exact (hp.div_const (4 * ε)).neg
    have h2 : HasDerivAt (fun t : ℝ => -c₀ * Real.exp (-(t ^ 2 / (4 * ε))))
        (-c₀ * (Real.exp (-(ξ ^ 2 / (4 * ε))) * (-(2 * ξ / (4 * ε))))) ξ :=
      (h1.exp).const_mul (-c₀)
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (t * x)) (Real.cos (ξ * x) * x) ξ := by
      have hm : HasDerivAt (fun t : ℝ => t * x) (1 * x) ξ := (hasDerivAt_id ξ).mul_const x
      simpa only [one_mul] using hm.sin
    refine (h2.mul h3).congr_deriv ?_
    dsimp only [G', gaussMode1Weight, gaussBochnerDensity, c₀]
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    field_simp [hε_ne]
    ring
  have hint1 : Integrable (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.sin (ξ * x)) := by
    have hcont1 : Continuous (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.sin (ξ * x)) :=
      (continuous_gaussMode1Weight ε).mul
        (Real.continuous_sin.comp (continuous_id.mul continuous_const))
    refine (integrable_gaussMode1Weight hε).norm.mono' hcont1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |gaussMode1Weight ε ξ| * |Real.sin (ξ * x)|
        ≤ |gaussMode1Weight ε ξ| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |gaussMode1Weight ε ξ| := mul_one _
  have hint2 : Integrable (fun ξ : ℝ => x * (gaussBochnerDensity ε ξ * Real.cos (ξ * x))) := by
    have hcont2 : Continuous (fun ξ : ℝ => gaussBochnerDensity ε ξ * Real.cos (ξ * x)) :=
      (continuous_gaussBochnerDensity ε).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    refine ((integrable_gaussBochnerDensity hε).mono' hcont2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)).const_mul x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussBochnerDensity_pos hε ξ)]
    calc gaussBochnerDensity ε ξ * |Real.cos (ξ * x)|
        ≤ gaussBochnerDensity ε ξ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (le_of_lt (gaussBochnerDensity_pos hε ξ))
      _ = gaussBochnerDensity ε ξ := mul_one _
  have hintG' : Integrable G' := hint1.sub hint2
  have hbound_tendsto :
      Tendsto (fun ξ : ℝ => c₀ * Real.exp (-(ξ ^ 2 / (4 * ε)))) atTop (nhds 0) := by
    have hsq : Tendsto (fun ξ : ℝ => ξ ^ 2 / (4 * ε)) atTop atTop :=
      (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by positivity)
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul c₀)
  have hG_abs : ∀ ξ : ℝ, |G ξ| ≤ c₀ * Real.exp (-(ξ ^ 2 / (4 * ε))) := by
    intro ξ
    dsimp only [G, c₀]
    have hc₀_nn : 0 ≤ 1 / Real.sqrt (4 * Real.pi * ε) := by positivity
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc₀_nn, abs_of_pos (Real.exp_pos _)]
    calc (1 / Real.sqrt (4 * Real.pi * ε)) * Real.exp (-(ξ ^ 2 / (4 * ε))) * |Real.sin (ξ * x)|
        ≤ (1 / Real.sqrt (4 * Real.pi * ε)) * Real.exp (-(ξ ^ 2 / (4 * ε))) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = (1 / Real.sqrt (4 * Real.pi * ε)) * Real.exp (-(ξ ^ 2 / (4 * ε))) := mul_one _
  have htop : Tendsto G atTop (nhds 0) :=
    squeeze_zero_norm' (Filter.Eventually.of_forall fun ξ => by
      simpa only [Real.norm_eq_abs] using hG_abs ξ) hbound_tendsto
  have hbot : Tendsto G atBot (nhds 0) := by
    have hb2 : Tendsto (fun ξ : ℝ => c₀ * Real.exp (-((-ξ) ^ 2 / (4 * ε)))) atBot (nhds 0) :=
      hbound_tendsto.comp tendsto_neg_atBot_atTop
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun ξ => ?_) hb2
    simpa only [Real.norm_eq_abs, neg_sq] using hG_abs ξ
  have hzero : (∫ ξ : ℝ, G' ξ) = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto hderiv hintG' hbot htop
  dsimp only [G'] at hzero
  rw [integral_sub hint1 hint2, integral_const_mul,
    integral_gaussBochnerDensity_mul_cos hε x, sub_self] at hzero
  linarith

/-- **Unified Complex Fourier Representation of `gaussCoordFactor ε m x`** (`m ∈ {false, true}`):
`((gaussCoordFactor ε m x : ℝ) : ℂ) = ∫ ξ : ℝ, gaussModeWeightC ε m ξ * exp(I * ξ * x)`. -/
theorem cexp_gaussCoordFactor_eq_integral {ε : ℝ} (hε : 0 < ε) (m : Bool) (x : ℝ) :
    ((gaussCoordFactor ε m x : ℝ) : ℂ) =
      ∫ ξ : ℝ, gaussModeWeightC ε m ξ *
        Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  cases m
  · unfold gaussCoordFactor gaussModeWeightC
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact cexp_neg_mul_sq_eq_integral_gaussBochnerDensity hε x
  · unfold gaussCoordFactor gaussModeWeightC
    simp only [↓reduceIte]
    have hexp_pt : ∀ ξ : ℝ,
        (-Complex.I * (gaussMode1Weight ε ξ : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
        Complex.ofRealCLM (gaussMode1Weight ε ξ * Real.sin (ξ * x)) -
          Complex.I * Complex.ofRealCLM (gaussMode1Weight ε ξ * Real.cos (ξ * x)) := by
      intro ξ
      change (-Complex.I * (gaussMode1Weight ε ξ : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
        ((gaussMode1Weight ε ξ * Real.sin (ξ * x) : ℝ) : ℂ) -
          Complex.I * ((gaussMode1Weight ε ξ * Real.cos (ξ * x) : ℝ) : ℂ)
      have hexp : Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [hexp_pt]
    have hint_sin_r : Integrable (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.sin (ξ * x)) := by
      have hcont_s : Continuous (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.sin (ξ * x)) :=
        (continuous_gaussMode1Weight ε).mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const))
      refine (integrable_gaussMode1Weight hε).norm.mono' hcont_s.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |gaussMode1Weight ε ξ| * |Real.sin (ξ * x)|
          ≤ |gaussMode1Weight ε ξ| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |gaussMode1Weight ε ξ| := mul_one _
    have hint_sin : Integrable (fun ξ : ℝ =>
        Complex.ofRealCLM (gaussMode1Weight ε ξ * Real.sin (ξ * x))) :=
      Complex.ofRealCLM.integrable_comp hint_sin_r
    have hint_cos_r : Integrable (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.cos (ξ * x)) := by
      have hcont_c : Continuous (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.cos (ξ * x)) :=
        (continuous_gaussMode1Weight ε).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))
      refine (integrable_gaussMode1Weight hε).norm.mono' hcont_c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |gaussMode1Weight ε ξ| * |Real.cos (ξ * x)|
          ≤ |gaussMode1Weight ε ξ| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |gaussMode1Weight ε ξ| := mul_one _
    have hint_cos : Integrable (fun ξ : ℝ =>
        Complex.I * Complex.ofRealCLM (gaussMode1Weight ε ξ * Real.cos (ξ * x))) :=
      (Complex.ofRealCLM.integrable_comp hint_cos_r).const_mul Complex.I
    rw [integral_sub hint_sin hint_cos, integral_const_mul,
      Complex.ofRealCLM.integral_comp_comm hint_sin_r,
      Complex.ofRealCLM.integral_comp_comm hint_cos_r]
    change ((x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) =
      ((∫ ξ : ℝ, gaussMode1Weight ε ξ * Real.sin (ξ * x) : ℝ) : ℂ) -
        Complex.I * ((∫ ξ : ℝ, gaussMode1Weight ε ξ * Real.cos (ξ * x) : ℝ) : ℂ)
    rw [integral_gaussMode1Weight_mul_sin hε x]
    have hodd : (∫ ξ : ℝ, gaussMode1Weight ε ξ * Real.cos (ξ * x)) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun ξ : ℝ => gaussMode1Weight ε ξ * Real.cos (ξ * x)) (volume : Measure ℝ)
      have hpt_odd : (fun ξ : ℝ => gaussMode1Weight ε (-ξ) * Real.cos ((-ξ) * x)) =
          fun ξ : ℝ => -(gaussMode1Weight ε ξ * Real.cos (ξ * x)) := by
        funext ξ
        unfold gaussMode1Weight gaussBochnerDensity
        rw [neg_mul, Real.cos_neg, neg_sq, neg_div]
        ring
      rw [hpt_odd, integral_neg] at hneg
      linarith
    rw [hodd]
    simp

/-- Upper bound constant on `∫ ξ, |gaussModeWeightReal (1/N) m ξ|² / gaussBochnerDensity (β/(2N)) ξ`
for `β ≥ 2`: `√β` for `m = false` and `2 N √β` for `m = true`. -/
noncomputable def bochnerModeL2Bound (N : ℕ) (β : ℝ) (m : Bool) : ℝ :=
  if m then 2 * (N : ℝ) * Real.sqrt β else Real.sqrt β

theorem bochnerModeL2Bound_nonneg (N : ℕ) (β : ℝ) (m : Bool) :
    0 ≤ bochnerModeL2Bound N β m := by
  unfold bochnerModeL2Bound
  cases m <;> positivity

/-- **Sharp Weak-Coupling ($\beta \ge 2$) $L^2(\rho_\alpha^{-1})$ Dual-Kernel Bound**:
At $\alpha = \beta / (2 N)$ and $\varepsilon = 1 / N$ ($N \ge 1$, $\beta \ge 2$), the weighted
$L^2$ norm $\int_{\mathbb{R}} |v_m(\varepsilon, \xi)|^2 / \rho_\alpha(\xi)\,d\xi$ is integrable and
bounded above by $\sqrt{\beta}$ for $m = \mathrm{false}$ and by $2 N \sqrt{\beta}$ for
$m = \mathrm{true}$. -/
theorem integral_gaussModeWeight_sq_div_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 2 ≤ β)
    (m : Bool) :
    let α : ℝ := β / (2 * (N : ℝ))
    let ε : ℝ := 1 / (N : ℝ)
    Integrable (fun ξ : ℝ =>
        (gaussModeWeightReal ε m ξ) ^ 2 / gaussBochnerDensity α ξ) ∧
      (∫ ξ : ℝ, (gaussModeWeightReal ε m ξ) ^ 2 / gaussBochnerDensity α ξ) ≤
        bochnerModeL2Bound N β m := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  set α : ℝ := β / (2 * (N : ℝ))
  set ε : ℝ := 1 / (N : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  set c : ℝ := (N : ℝ) * (β - 1) / (2 * β)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_eq : 2 / (4 * ε) - 1 / (4 * α) = c := by
    dsimp only [α, ε, c]
    field_simp [hNr_ne, ne_of_gt hβ_pos]
    ring
  have hbase_pt : ∀ ξ : ℝ,
      (gaussBochnerDensity ε ξ) ^ 2 / gaussBochnerDensity α ξ =
        (Real.sqrt (4 * Real.pi * α) / (4 * Real.pi * ε)) * Real.exp (-c * ξ ^ 2) := by
    intro ξ
    unfold gaussBochnerDensity
    have hsε_pos : 0 < Real.sqrt (4 * Real.pi * ε) := Real.sqrt_pos.mpr (by positivity)
    have hsα_pos : 0 < Real.sqrt (4 * Real.pi * α) := Real.sqrt_pos.mpr (by positivity)
    have hexp :
        (Real.exp (-(ξ ^ 2 / (4 * ε)))) ^ 2 / Real.exp (-(ξ ^ 2 / (4 * α))) =
          Real.exp (-c * ξ ^ 2) := by
      rw [sq, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      rw [← hc_eq]
      ring
    have hcoef :
        (1 / Real.sqrt (4 * Real.pi * ε)) ^ 2 / (1 / Real.sqrt (4 * Real.pi * α)) =
          Real.sqrt (4 * Real.pi * α) / (4 * Real.pi * ε) := by
      have hsqε : (Real.sqrt (4 * Real.pi * ε)) ^ 2 = 4 * Real.pi * ε :=
        Real.sq_sqrt (by positivity)
      field_simp [ne_of_gt hsε_pos, ne_of_gt hsα_pos]
      rw [hsqε]
    calc ((1 / Real.sqrt (4 * Real.pi * ε) * Real.exp (-(ξ ^ 2 / (4 * ε)))) ^ 2) /
          (1 / Real.sqrt (4 * Real.pi * α) * Real.exp (-(ξ ^ 2 / (4 * α))))
        = ((1 / Real.sqrt (4 * Real.pi * ε)) ^ 2 / (1 / Real.sqrt (4 * Real.pi * α))) *
            ((Real.exp (-(ξ ^ 2 / (4 * ε)))) ^ 2 / Real.exp (-(ξ ^ 2 / (4 * α)))) := by
          rw [mul_pow, mul_div_mul_comm]
      _ = (Real.sqrt (4 * Real.pi * α) / (4 * Real.pi * ε)) * Real.exp (-c * ξ ^ 2) := by
          rw [hcoef, hexp]
  cases m
  · unfold gaussModeWeightReal bochnerModeL2Bound
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp_rw [hbase_pt]
    refine ⟨(integrable_exp_neg_mul_sq hc_pos).const_mul _, ?_⟩
    rw [integral_const_mul, integral_gaussian c]
    have hval_nn : 0 ≤ (Real.sqrt (4 * Real.pi * α) / (4 * Real.pi * ε)) *
        Real.sqrt (Real.pi / c) := by positivity
    rw [← Real.sqrt_sq hval_nn]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp only [α, ε, c]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hcalc :
        4 * Real.pi * (β / (2 * (N : ℝ))) / (4 * Real.pi * (1 / (N : ℝ))) ^ 2 *
          (Real.pi / ((N : ℝ) * (β - 1) / (2 * β))) =
        β ^ 2 / (4 * (β - 1)) := by
      field_simp [hpi_ne, hNr_ne, ne_of_gt hβ_pos, ne_of_gt hβ1_pos]
    rw [hcalc, div_le_iff₀ (by positivity)]
    nlinarith
  · unfold gaussModeWeightReal bochnerModeL2Bound
    simp only [↓reduceIte]
    have hm1_pt : ∀ ξ : ℝ,
        (gaussMode1Weight ε ξ) ^ 2 / gaussBochnerDensity α ξ =
          (Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3)) *
            (ξ ^ 2 * Real.exp (-c * ξ ^ 2)) := by
      intro ξ
      have h1 : (gaussMode1Weight ε ξ) ^ 2 / gaussBochnerDensity α ξ =
          (ξ / (2 * ε)) ^ 2 * ((gaussBochnerDensity ε ξ) ^ 2 / gaussBochnerDensity α ξ) := by
        unfold gaussMode1Weight
        rw [mul_pow, mul_div_assoc]
      rw [h1, hbase_pt ξ]
      ring
    simp_rw [hm1_pt]
    have hdom_pt : ∀ ξ : ℝ,
        ξ ^ 2 * Real.exp (-c * ξ ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * ξ ^ 2) := by
      intro ξ
      have hexp_ge : (c / 2) * ξ ^ 2 ≤ Real.exp ((c / 2) * ξ ^ 2) := by
        linarith [Real.add_one_le_exp ((c / 2) * ξ ^ 2)]
      have hsq_le : ξ ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * ξ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 2 / c)
        have hcancel : (2 / c) * ((c / 2) * ξ ^ 2) = ξ ^ 2 := by
          field_simp [ne_of_gt hc_pos]
        rwa [hcancel] at hm
      calc ξ ^ 2 * Real.exp (-c * ξ ^ 2)
          ≤ ((2 / c) * Real.exp ((c / 2) * ξ ^ 2)) * Real.exp (-c * ξ ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_le (le_of_lt (Real.exp_pos _))
        _ = (2 / c) * Real.exp (-(c / 2) * ξ ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
    have hint_dom : Integrable (fun ξ : ℝ => (2 / c) * Real.exp (-(c / 2) * ξ ^ 2)) :=
      (integrable_exp_neg_mul_sq (half_pos hc_pos)).const_mul _
    have hint_sq : Integrable (fun ξ : ℝ => ξ ^ 2 * Real.exp (-c * ξ ^ 2)) := by
      refine hint_dom.mono'
        (((continuous_id.pow 2).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_id.pow 2))))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ξ) (le_of_lt (Real.exp_pos _)))]
      exact hdom_pt ξ
    refine ⟨hint_sq.const_mul _, ?_⟩
    have hcoef_nn : 0 ≤ Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3) := by positivity
    calc (∫ ξ : ℝ, (Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3)) *
            (ξ ^ 2 * Real.exp (-c * ξ ^ 2)))
        ≤ ∫ ξ : ℝ, (Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3)) *
            ((2 / c) * Real.exp (-(c / 2) * ξ ^ 2)) :=
          integral_mono (hint_sq.const_mul _) (hint_dom.const_mul _)
            fun ξ => mul_le_mul_of_nonneg_left (hdom_pt ξ) hcoef_nn
      _ = (Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3)) *
            ((2 / c) * Real.sqrt (Real.pi / (c / 2))) := by
          rw [integral_const_mul, integral_const_mul, integral_gaussian (c / 2)]
      _ ≤ 2 * (N : ℝ) * Real.sqrt β := by
          have hlhs_nn : 0 ≤ (Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3)) *
              ((2 / c) * Real.sqrt (Real.pi / (c / 2))) := by positivity
          have hrhs_nn : 0 ≤ 2 * (N : ℝ) * Real.sqrt β := by positivity
          rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
          apply Real.sqrt_le_sqrt
          have hrhs_sq : (2 * (N : ℝ) * Real.sqrt β) ^ 2 = 4 * (N : ℝ) ^ 2 * β := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hβ_pos)]; ring
          have hlhs_sq :
              ((Real.sqrt (4 * Real.pi * α) / (16 * Real.pi * ε ^ 3)) *
                ((2 / c) * Real.sqrt (Real.pi / (c / 2)))) ^ 2 =
              (4 * Real.pi * α / (16 * Real.pi * ε ^ 3) ^ 2) *
                ((2 / c) ^ 2 * (Real.pi / (c / 2))) := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by positivity),
              mul_pow (2 / c), Real.sq_sqrt (by positivity)]
          rw [hrhs_sq, hlhs_sq]
          dsimp only [α, ε, c]
          have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hcalc :
              4 * Real.pi * (β / (2 * (N : ℝ))) / (16 * Real.pi * (1 / (N : ℝ)) ^ 3) ^ 2 *
                ((2 / ((N : ℝ) * (β - 1) / (2 * β))) ^ 2 *
                  (Real.pi / ((N : ℝ) * (β - 1) / (2 * β) / 2))) =
              ((N : ℝ) ^ 2 / 2) * (β ^ 4 / (β - 1) ^ 3) := by
            field_simp [hpi_ne, hNr_ne, ne_of_gt hβ_pos, ne_of_gt hβ1_pos]
            ring
          rw [hcalc]
          have hβ_cube : β ^ 3 ≤ 8 * (β - 1) ^ 3 := by
            have hle : β ≤ 2 * (β - 1) := by linarith
            calc β ^ 3 ≤ (2 * (β - 1)) ^ 3 := pow_le_pow_left₀ (le_of_lt hβ_pos) hle 3
              _ = 8 * (β - 1) ^ 3 := by ring
          have hfrac : β ^ 4 / (β - 1) ^ 3 ≤ 8 * β := by
            rw [div_le_iff₀ (pow_pos hβ1_pos 3)]
            calc β ^ 4 = β ^ 3 * β := by ring
              _ ≤ (8 * (β - 1) ^ 3) * β := mul_le_mul_of_nonneg_right hβ_cube (le_of_lt hβ_pos)
              _ = 8 * β * (β - 1) ^ 3 := by ring
          nlinarith [sq_nonneg (N : ℝ)]

/-! ## Section 2: Unitary Sphere Identity, 1D Inductive Bochner Kernel Transfer, and $e^{-c\beta}$-Free Master Positive-Time Correlator Bound -/

/-- **Unitary Sphere Identity on Localized Mid-Plane Crossing Matrix Entries**:
For every configuration `uP : LinkPosSub M L → SUN N` and every subset
`S : Finset (CrossingPlaqSub M L)`,
`∑ γ : SubCrossEntryIdx N M L S, (subCrossEntryFn heven hM2 γ uP) ^ 2 = (S.card : ℝ) * (N : ℝ)`. -/
theorem sum_subCrossEntryFn_sq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (uP : LinkPosSub M L → SUN N) :
    (∑ γ : SubCrossEntryIdx N M L S, (subCrossEntryFn heven hM2 γ uP) ^ 2) =
      (S.card : ℝ) * (N : ℝ) := by
  simp_rw [sq]
  rw [sum_subCrossEntryIdx_eq heven hM2 S uP uP]
  have hpc : ∀ pc : CrossingPlaqSub M L,
      (∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
        crossEntryFn heven hM2 (pc, a, b, s) uP *
          crossEntryFn heven hM2 (pc, a, b, s) uP) = (N : ℝ) := by
    intro pc
    let W : SUN N := uP (crossPosLink heven hM2 pc)
    have htr := (re_trace_mul_inv_eq_sum_cPart W W).symm
    change (∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
      cPart s (W.1 a b) * cPart s (W.1 a b)) = (N : ℝ)
    rw [htr, mul_inv_cancel]
    have h1 : (1 : SUN N).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [h1, Matrix.trace_one, Fintype.card_fin]
    simp
  simp_rw [hpc]
  simp

/-- Sphere-regularized coordinate product identity at `ε = 1 / N`:
`∏ γ : SubCrossEntryIdx N M L S, gaussCoordFactor (1 / N) (decide (γ ∈ J)) (X_γ uP) = exp(-|S|) * ∏ γ ∈ J, X_γ uP`. -/
theorem prod_gaussCoordFactor_eq_exp_neg_card_mul_prod {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    (J : Finset (SubCrossEntryIdx N M L S))
    (uP : LinkPosSub M L → SUN N) :
    (∏ γ : SubCrossEntryIdx N M L S,
      gaussCoordFactor (1 / (N : ℝ)) (decide (γ ∈ J))
        (subCrossEntryFn heven hM2 γ uP)) =
      Real.exp (-(S.card : ℝ)) *
        ∏ γ ∈ J, subCrossEntryFn heven hM2 γ uP := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ∀ γ : SubCrossEntryIdx N M L S,
      gaussCoordFactor (1 / (N : ℝ)) (decide (γ ∈ J)) (subCrossEntryFn heven hM2 γ uP) =
        (if γ ∈ J then subCrossEntryFn heven hM2 γ uP else 1) *
          Real.exp (-(1 / (N : ℝ)) * (subCrossEntryFn heven hM2 γ uP) ^ 2) := by
    intro γ
    unfold gaussCoordFactor
    by_cases hγ : γ ∈ J
    · simp [hγ]
    · simp [hγ]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hprodJ :
      (∏ γ : SubCrossEntryIdx N M L S,
        if γ ∈ J then subCrossEntryFn heven hM2 γ uP else 1) =
      ∏ γ ∈ J, subCrossEntryFn heven hM2 γ uP := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ : Finset (SubCrossEntryIdx N M L S)).filter (· ∈ J) = J := by
      ext γ; simp
    rw [hfilt]
  have hsum_exp :
      (∑ γ : SubCrossEntryIdx N M L S,
        -(1 / (N : ℝ)) * (subCrossEntryFn heven hM2 γ uP) ^ 2) = -(S.card : ℝ) := by
    rw [← Finset.mul_sum, sum_subCrossEntryFn_sq heven hM2 S uP]
    field_simp [hNr_ne]
  rw [hprodJ, hsum_exp, mul_comm]

/-- Partial mid-plane Gaussian difference kernel coupling the subset `T` of crossing matrix entries. -/
noncomputable def bochnerPartKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S))
    (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  restKernel heven hM2 S β uP vP *
    ∏ γ ∈ T, Real.exp (-((β / (2 * (N : ℝ))) *
      (subCrossEntryFn heven hM2 γ uP - subCrossEntryFn heven hM2 γ vP) ^ 2))

theorem continuous_bochnerPartKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S)) :
    Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      bochnerPartKernel heven hM2 S β T q.1 q.2) := by
  unfold bochnerPartKernel
  refine (continuous_restKernel heven hM2 S β).mul (continuous_finsetProd _ fun γ _ => ?_)
  refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
  exact (((continuous_subCrossEntryFn heven hM2 γ).comp continuous_fst).sub
    ((continuous_subCrossEntryFn heven hM2 γ).comp continuous_snd)).pow 2

theorem bochnerPartKernel_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S))
    (uP vP : LinkPosSub M L → SUN N) :
    bochnerPartKernel heven hM2 S β T vP uP = bochnerPartKernel heven hM2 S β T uP vP := by
  unfold bochnerPartKernel
  rw [restKernel_symm]
  congr 1
  refine Finset.prod_congr rfl fun γ _ => ?_
  congr 2
  ring

theorem bochnerPartKernel_univ_eq_boltzmannWeight {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) :
    bochnerPartKernel heven hM2 S β Finset.univ uP vP =
      boltzmannWeight β (pairLinkCfg heven hM2 uP vP) := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold bochnerPartKernel restKernel boltzmannWeight
  rw [← Real.exp_sum, ← Real.exp_add, wilsonAction_pairLinkCfg_eq_rest_add_sub heven hM2 S β uP vP]
  congr 1
  have hsq_expand :
      (∑ γ : SubCrossEntryIdx N M L S,
        -((β / (2 * (N : ℝ))) *
          (subCrossEntryFn heven hM2 γ uP - subCrossEntryFn heven hM2 γ vP) ^ 2)) =
      -(β / (2 * (N : ℝ))) *
        ((∑ γ : SubCrossEntryIdx N M L S, (subCrossEntryFn heven hM2 γ uP) ^ 2) +
         (∑ γ : SubCrossEntryIdx N M L S, (subCrossEntryFn heven hM2 γ vP) ^ 2) -
         2 * ∑ γ : SubCrossEntryIdx N M L S,
           subCrossEntryFn heven hM2 γ uP * subCrossEntryFn heven hM2 γ vP) := by
    have hpt : ∀ γ : SubCrossEntryIdx N M L S,
        -((β / (2 * (N : ℝ))) *
          (subCrossEntryFn heven hM2 γ uP - subCrossEntryFn heven hM2 γ vP) ^ 2) =
        -(β / (2 * (N : ℝ))) *
          (((subCrossEntryFn heven hM2 γ uP) ^ 2 + (subCrossEntryFn heven hM2 γ vP) ^ 2) -
            2 * (subCrossEntryFn heven hM2 γ uP * subCrossEntryFn heven hM2 γ vP)) :=
      fun _ => by ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsq_expand, sum_subCrossEntryFn_sq heven hM2 S uP, sum_subCrossEntryFn_sq heven hM2 S vP]
  unfold actionCrossSub linkCrossSubSum
  field_simp [hNr_ne]
  ring

/-- Complex Hermitian pairing associated with `bochnerPartKernel heven hM2 S β T`. -/
noncomputable def bochnerPairC {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S))
    (F G : (LinkPosSub M L → SUN N) → ℂ) : ℂ :=
  (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
    ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (F q.2) * G q.1)
    ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
      (Measure.pi fun _ : LinkPosSub M L => sunHaar N))) /
    (partitionFunction N L β : ℂ)

/-- Real diagonal quadratic form `(bochnerPairC heven hM2 S β T F F).re`. -/
noncomputable def bochnerNormSq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S))
    (F : (LinkPosSub M L → SUN N) → ℂ) : ℝ :=
  (bochnerPairC heven hM2 S β T F F).re

theorem bochnerPairC_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S))
    (F G : (LinkPosSub M L → SUN N) → ℂ) :
    bochnerPairC heven hM2 S β T G F = star (bochnerPairC heven hM2 S β T F G) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let eSwap := MeasurableEquiv.prodComm
    (α := LinkPosSub M L → SUN N) (β := LinkPosSub M L → SUN N)
  have hswap : MeasurePreserving eSwap (μP.prod μP) (μP.prod μP) :=
    ⟨eSwap.measurable, Measure.prod_swap⟩
  unfold bochnerPairC
  rw [star_div₀, Complex.star_def, ← integral_conj]
  change (∫ q, ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) *
      (star (G q.2) * F q.1) ∂(μP.prod μP)) / (partitionFunction N L β : ℂ) =
    (∫ x, (starRingEnd ℂ)
      (((bochnerPartKernel heven hM2 S β T x.1 x.2 : ℝ) : ℂ) *
        (star (F x.2) * G x.1)) ∂(μP.prod μP)) /
      (starRingEnd ℂ) (partitionFunction N L β : ℂ)
  rw [Complex.conj_ofReal]
  apply congrArg (· / (partitionFunction N L β : ℂ))
  rw [← hswap.integral_comp' (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
    ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (G q.2) * F q.1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
  change ((bochnerPartKernel heven hM2 S β T vP uP : ℝ) : ℂ) * (star (G uP) * F vP) =
    (starRingEnd ℂ) (((bochnerPartKernel heven hM2 S β T uP vP : ℝ) : ℂ) * (star (F vP) * G uP))
  rw [bochnerPartKernel_symm heven hM2 S β T vP uP]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
  ring

theorem bochnerPairC_self_eq_ofReal_normSq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (T : Finset (SubCrossEntryIdx N M L S))
    (F : (LinkPosSub M L → SUN N) → ℂ) :
    bochnerPairC heven hM2 S β T F F = ((bochnerNormSq heven hM2 S β T F : ℝ) : ℂ) := by
  have hsym := bochnerPairC_symm heven hM2 S β T F F
  unfold bochnerNormSq
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hsym
    simp only [Complex.star_def, Complex.conj_im] at him
    simp; linarith

theorem bochnerPairC_empty_ofReal {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    {f g : (LinkPosSub M L → SUN N) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bochnerPairC heven hM2 S β ∅ (fun u => (f u : ℂ)) (fun u => (g u : ℂ)) =
      ((restPair heven hM2 S β f g : ℝ) : ℂ) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  unfold bochnerPairC restPair
  have hpt :
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        ((bochnerPartKernel heven hM2 S β ∅ q.1 q.2 : ℝ) : ℂ) *
          (star (f q.2 : ℂ) * (g q.1 : ℂ))) =
      fun q => Complex.ofRealCLM (restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1)) := by
    funext ⟨uP, vP⟩
    change ((bochnerPartKernel heven hM2 S β ∅ uP vP : ℝ) : ℂ) *
        (star (f vP : ℂ) * (g uP : ℂ)) =
      ((restKernel heven hM2 S β uP vP * (f vP * g uP) : ℝ) : ℂ)
    unfold bochnerPartKernel
    simp [Complex.conj_ofReal]
  have hint_r : Integrable
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1)) (μP.prod μP) :=
    ((continuous_restKernel heven hM2 S β).mul
      ((hf.comp continuous_snd).mul (hg.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, ((bochnerPartKernel heven hM2 S β ∅ q.1 q.2 : ℝ) : ℂ) *
      (star (f q.2 : ℂ) * (g q.1 : ℂ)) ∂(μP.prod μP)) / (partitionFunction N L β : ℂ) = _
  rw [hpt, Complex.ofRealCLM.integral_comp_comm hint_r]
  change ((∫ q, restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1) ∂(μP.prod μP) : ℝ) : ℂ) /
      (partitionFunction N L β : ℂ) = _
  push_cast
  rfl

theorem bochnerNormSq_empty_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β)
    {F : (LinkPosSub M L → SUN N) → ℂ} (hF : Continuous F) :
    0 ≤ bochnerNormSq heven hM2 S β ∅ F := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let fR : (LinkPosSub M L → SUN N) → ℝ := fun u => (F u).re
  let fI : (LinkPosSub M L → SUN N) → ℝ := fun u => (F u).im
  have hfR : Continuous fR := Complex.continuous_re.comp hF
  have hfI : Continuous fI := Complex.continuous_im.comp hF
  have hker := continuous_restKernel (N := N) heven hM2 S β
  have heq : bochnerNormSq heven hM2 S β ∅ F =
      restPair heven hM2 S β fR fR + restPair heven hM2 S β fI fI := by
    unfold bochnerNormSq bochnerPairC restPair
    have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
    have hintC : Integrable
        (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          ((bochnerPartKernel heven hM2 S β ∅ q.1 q.2 : ℝ) : ℂ) *
            (star (F q.2) * F q.1)) (μP.prod μP) :=
      ((Complex.continuous_ofReal.comp (continuous_bochnerPartKernel heven hM2 S β ∅)).mul
        ((continuous_star.comp (hF.comp continuous_snd)).mul
          (hF.comp continuous_fst))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdiv_re : ∀ z : ℂ, (z / (partitionFunction N L β : ℂ)).re =
        z.re / partitionFunction N L β := by
      intro z
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
        mul_comm, ← div_eq_mul_inv]
    change ((∫ q, ((bochnerPartKernel heven hM2 S β ∅ q.1 q.2 : ℝ) : ℂ) *
        (star (F q.2) * F q.1) ∂(μP.prod μP)) / (partitionFunction N L β : ℂ)).re = _
    rw [hdiv_re]
    have hre_comm := Complex.reCLM.integral_comp_comm hintC
    change (Complex.reCLM (∫ q, ((bochnerPartKernel heven hM2 S β ∅ q.1 q.2 : ℝ) : ℂ) *
        (star (F q.2) * F q.1) ∂(μP.prod μP))) / partitionFunction N L β = _
    rw [← hre_comm, ← add_div]
    apply congrArg (· / partitionFunction N L β)
    have hint1 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (fR q.2 * fR q.1)) (μP.prod μP) :=
      (hker.mul ((hfR.comp continuous_snd).mul (hfR.comp continuous_fst))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (fI q.2 * fI q.1)) (μP.prod μP) :=
      (hker.mul ((hfI.comp continuous_snd).mul (hfI.comp continuous_fst))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
    change (((bochnerPartKernel heven hM2 S β ∅ uP vP : ℝ) : ℂ) *
        (star (F vP) * F uP)).re =
      restKernel heven hM2 S β uP vP * (fR vP * fR uP) +
        restKernel heven hM2 S β uP vP * (fI vP * fI uP)
    unfold bochnerPartKernel
    simp only [Finset.prod_empty, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, fR, fI]
    ring
  rw [heq]
  exact add_nonneg (restPair_self_nonneg heven hM2 S hβ hfR)
    (restPair_self_nonneg heven hM2 S hβ hfI)

theorem bochnerNormSq_univ_eq_correlator_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
      O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
        wilsonExpectation N L β O
    bochnerNormSq heven hM2 S β Finset.univ (fun uP => (H uP : ℂ)) =
      sliceConnectedCorrelator N L β O 1 := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
      wilsonExpectation N L β O
  have hH_cont : Continuous H :=
    (hO_cont.comp ((continuous_timeShiftConfig 1).comp
      (continuous_pairLinkCfg_one heven hM2))).sub continuous_const
  rw [sliceConnectedCorrelator_one_eq_pairIntegral heven hM2 β hO hO_gauge hO_cont]
  dsimp only
  unfold bochnerNormSq bochnerPairC
  have hpt :
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        ((bochnerPartKernel heven hM2 S β Finset.univ q.1 q.2 : ℝ) : ℂ) *
          (star (H q.2 : ℂ) * (H q.1 : ℂ))) =
      fun q => Complex.ofRealCLM
        (boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)) := by
    funext ⟨uP, vP⟩
    change ((bochnerPartKernel heven hM2 S β Finset.univ uP vP : ℝ) : ℂ) *
        (star (H vP : ℂ) * (H uP : ℂ)) =
      ((boltzmannWeight β (pairLinkCfg heven hM2 uP vP) * (H vP * H uP) : ℝ) : ℂ)
    rw [bochnerPartKernel_univ_eq_boltzmannWeight hN heven hM2 S β uP vP]
    simp [Complex.conj_ofReal]
  have hint_r : Integrable
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)) (μP.prod μP) :=
    (((continuous_boltzmannWeight β).comp (continuous_pairLinkCfg heven hM2)).mul
      ((hH_cont.comp continuous_snd).mul (hH_cont.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ((∫ q, ((bochnerPartKernel heven hM2 S β Finset.univ q.1 q.2 : ℝ) : ℂ) *
      (star (H q.2 : ℂ) * (H q.1 : ℂ)) ∂(μP.prod μP)) / (partitionFunction N L β : ℂ)).re = _
  rw [hpt, Complex.ofRealCLM.integral_comp_comm hint_r]
  change (((∫ q, boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)
      ∂(μP.prod μP) : ℝ) : ℂ) / (partitionFunction N L β : ℂ)).re = _
  rw [← Complex.ofReal_div, Complex.ofReal_re]

/-- Planar phase twist `exp(I * ξ * X_γ(uP))` along a single mid-plane crossing matrix coordinate. -/
noncomputable def bochnerPhase {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (γ : SubCrossEntryIdx N M L S)
    (ξ : ℝ) (uP : LinkPosSub M L → SUN N) : ℂ :=
  Complex.exp (Complex.I * (ξ : ℂ) * (subCrossEntryFn heven hM2 γ uP : ℂ))

theorem continuous_bochnerPhase_joint {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (γ : SubCrossEntryIdx N M L S) :
    Continuous (fun p : ℝ × (LinkPosSub M L → SUN N) => bochnerPhase heven hM2 γ p.1 p.2) := by
  unfold bochnerPhase
  refine Complex.continuous_exp.comp ?_
  exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
    (Complex.continuous_ofReal.comp ((continuous_subCrossEntryFn heven hM2 γ).comp continuous_snd))

theorem continuous_bochnerPhase {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (γ : SubCrossEntryIdx N M L S) (ξ : ℝ) :
    Continuous (bochnerPhase heven hM2 γ ξ) :=
  (continuous_bochnerPhase_joint heven hM2 γ).comp (continuous_const.prodMk continuous_id)

theorem norm_bochnerPhase {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (γ : SubCrossEntryIdx N M L S)
    (ξ : ℝ) (uP : LinkPosSub M L → SUN N) :
    ‖bochnerPhase heven hM2 γ ξ uP‖ = 1 := by
  unfold bochnerPhase
  have hexp : Complex.I * (ξ : ℂ) * (subCrossEntryFn heven hM2 γ uP : ℂ) =
      ((ξ * subCrossEntryFn heven hM2 γ uP : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

theorem star_bochnerPhase_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (γ : SubCrossEntryIdx N M L S)
    (ξ : ℝ) (uP vP : LinkPosSub M L → SUN N) :
    star (bochnerPhase heven hM2 γ ξ vP) * bochnerPhase heven hM2 γ ξ uP =
      Complex.exp (Complex.I * (ξ : ℂ) *
        ((subCrossEntryFn heven hM2 γ uP - subCrossEntryFn heven hM2 γ vP : ℝ) : ℂ)) := by
  unfold bochnerPhase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- **Exact 1-Coordinate Bochner Kernel Insertion Identity**:
For `γ₀ ∉ T`, `1 ≤ N`, and `0 < β`, inserting `γ₀` into `bochnerNormSq` equals the 1D Gaussian
Bochner integral over `ξ ∈ ℝ` of the phase-twisted `T`-quadratic form. -/
theorem bochnerNormSq_insert_eq {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    {β : ℝ} (hβ : 0 < β)
    {T : Finset (SubCrossEntryIdx N M L S)} {γ₀ : SubCrossEntryIdx N M L S} (hγ₀ : γ₀ ∉ T)
    {F : (LinkPosSub M L → SUN N) → ℂ} (hF : Continuous F) :
    let α : ℝ := β / (2 * (N : ℝ))
    Integrable (fun ξ : ℝ =>
        gaussBochnerDensity α ξ *
          bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP)) ∧
      bochnerNormSq heven hM2 S β (insert γ₀ T) F =
        ∫ ξ : ℝ, gaussBochnerDensity α ξ *
          bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP) := by
  let Ω := LinkPosSub M L → SUN N
  let μP : Measure Ω := Measure.pi fun _ => sunHaar N
  let μQ : Measure (Ω × Ω) := μP.prod μP
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := β / (2 * (N : ℝ))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let baseQ : Ω × Ω → ℂ := fun q =>
    ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (F q.2) * F q.1)
  have hbaseQ_cont : Continuous baseQ :=
    (Complex.continuous_ofReal.comp (continuous_bochnerPartKernel heven hM2 S β T)).mul
      ((continuous_star.comp (hF.comp continuous_snd)).mul (hF.comp continuous_fst))
  let Φ : (Ω × Ω) → ℝ → ℂ := fun q ξ =>
    (gaussBochnerDensity α ξ : ℂ) *
      (baseQ q * (star (bochnerPhase heven hM2 γ₀ ξ q.2) * bochnerPhase heven hM2 γ₀ ξ q.1))
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    refine (Complex.continuous_ofReal.comp
      ((continuous_gaussBochnerDensity α).comp continuous_snd)).mul ?_
    refine (hbaseQ_cont.comp continuous_fst).mul ?_
    have hp2 : Continuous (fun p : (Ω × Ω) × ℝ => bochnerPhase heven hM2 γ₀ p.2 p.1.2) :=
      (continuous_bochnerPhase_joint heven hM2 γ₀).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have hp1 : Continuous (fun p : (Ω × Ω) × ℝ => bochnerPhase heven hM2 γ₀ p.2 p.1.1) :=
      (continuous_bochnerPhase_joint heven hM2 γ₀).comp
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    exact (continuous_star.comp hp2).mul hp1
  have hΦ_int : Integrable (Function.uncurry Φ) (μQ.prod (volume : Measure ℝ)) := by
    rw [integrable_prod_iff' hΦ_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun ξ => ?_, ?_⟩
    · have hcξ : Continuous (fun q : Ω × Ω => Φ q ξ) :=
        hΦ_cont.comp (continuous_id.prodMk continuous_const)
      exact hcξ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · let C₀ : ℝ := ∫ q : Ω × Ω, ‖baseQ q‖ ∂μQ
      have hpt_norm : (fun ξ : ℝ => ∫ q : Ω × Ω, ‖Φ q ξ‖ ∂μQ) =
          fun ξ : ℝ => gaussBochnerDensity α ξ * C₀ := by
        funext ξ
        have hnorm_q : ∀ q : Ω × Ω, ‖Φ q ξ‖ = gaussBochnerDensity α ξ * ‖baseQ q‖ := by
          intro q
          dsimp only [Φ]
          rw [norm_mul, norm_mul (baseQ q),
            norm_mul (star (bochnerPhase heven hM2 γ₀ ξ q.2)),
            norm_star, norm_bochnerPhase, norm_bochnerPhase,
            mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (gaussBochnerDensity_pos hα_pos ξ)]
        simp_rw [hnorm_q]
        exact integral_const_mul (gaussBochnerDensity α ξ) _
      change Integrable (fun ξ : ℝ => ∫ q : Ω × Ω, ‖Φ q ξ‖ ∂μQ) (volume : Measure ℝ)
      rw [hpt_norm]
      exact (integrable_gaussBochnerDensity hα_pos).mul_const C₀
  have hswap := integral_integral_swap hΦ_int
  -- Left side of `hswap`: `∫ q, (∫ ξ, Φ q ξ)`
  have hLHS :
      (∫ q : Ω × Ω, (∫ ξ : ℝ, Φ q ξ) ∂μQ) =
        ∫ q : Ω × Ω,
          ((bochnerPartKernel heven hM2 S β (insert γ₀ T) q.1 q.2 : ℝ) : ℂ) *
            (star (F q.2) * F q.1) ∂μQ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
    dsimp only
    have hpt_ξ : (fun ξ : ℝ => Φ (uP, vP) ξ) =
        fun ξ : ℝ => baseQ (uP, vP) *
          ((gaussBochnerDensity α ξ : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) *
              ((subCrossEntryFn heven hM2 γ₀ uP - subCrossEntryFn heven hM2 γ₀ vP : ℝ) : ℂ))) := by
      funext ξ
      dsimp only [Φ]
      rw [star_bochnerPhase_mul]
      ring
    rw [hpt_ξ, integral_const_mul,
      ← cexp_neg_mul_sq_eq_integral_gaussBochnerDensity hα_pos
        (subCrossEntryFn heven hM2 γ₀ uP - subCrossEntryFn heven hM2 γ₀ vP)]
    dsimp only [baseQ, α]
    unfold bochnerPartKernel
    rw [Finset.prod_insert hγ₀]
    push_cast
    ring_nf
  -- Right side of `hswap` divided by `partitionFunction N L β`
  let innerC : ℝ → ℂ := fun ξ =>
    bochnerPairC heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP)
      (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP)
  have hRHS_pt : ∀ ξ : ℝ,
      ((∫ q : Ω × Ω, Φ q ξ ∂μQ) / (partitionFunction N L β : ℂ)) =
        Complex.ofRealCLM (gaussBochnerDensity α ξ *
          bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP)) := by
    intro ξ
    have hq_pt : (fun q : Ω × Ω => Φ q ξ) =
        fun q : Ω × Ω => (gaussBochnerDensity α ξ : ℂ) *
          (((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) *
            (star (bochnerPhase heven hM2 γ₀ ξ q.2 * F q.2) *
              (bochnerPhase heven hM2 γ₀ ξ q.1 * F q.1))) := by
      funext q
      dsimp only [Φ, baseQ]
      simp only [star_mul']
      ring
    rw [hq_pt, integral_const_mul, mul_div_assoc]
    change (gaussBochnerDensity α ξ : ℂ) * innerC ξ = _
    dsimp only [innerC]
    rw [bochnerPairC_self_eq_ofReal_normSq]
    change (gaussBochnerDensity α ξ : ℂ) *
        ((bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP) : ℝ) : ℂ) =
      ((gaussBochnerDensity α ξ *
        bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP) : ℝ) : ℂ)
    push_cast
    rfl
  have hint_RHS_C : Integrable (fun ξ : ℝ =>
      (∫ q : Ω × Ω, Φ q ξ ∂μQ) / (partitionFunction N L β : ℂ)) :=
    (hΦ_int.integral_prod_right).div_const _
  rw [show (fun ξ : ℝ => (∫ q : Ω × Ω, Φ q ξ ∂μQ) / (partitionFunction N L β : ℂ)) =
      fun ξ : ℝ => Complex.ofRealCLM (gaussBochnerDensity α ξ *
        bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP))
      from funext hRHS_pt] at hint_RHS_C
  have hint_real : Integrable (fun ξ : ℝ =>
      gaussBochnerDensity α ξ *
        bochnerNormSq heven hM2 S β T (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * F uP)) :=
    Complex.reCLM.integrable_comp hint_RHS_C
  refine ⟨hint_real, ?_⟩
  unfold bochnerNormSq bochnerPairC
  change ((∫ q : Ω × Ω,
      ((bochnerPartKernel heven hM2 S β (insert γ₀ T) q.1 q.2 : ℝ) : ℂ) *
        (star (F q.2) * F q.1) ∂μQ) / (partitionFunction N L β : ℂ)).re = _
  rw [← hLHS, hswap, ← integral_div]
  simp_rw [hRHS_pt]
  rw [Complex.ofRealCLM.integral_comp_comm hint_real]
  rfl

/-- Positive semidefiniteness of `bochnerNormSq` for every subset `T` (`1 ≤ N`, `0 < β`). -/
theorem bochnerNormSq_nonneg {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    {β : ℝ} (hβ : 0 < β)
    (T : Finset (SubCrossEntryIdx N M L S))
    {F : (LinkPosSub M L → SUN N) → ℂ} (hF : Continuous F) :
    0 ≤ bochnerNormSq heven hM2 S β T F := by
  induction T using Finset.induction_on generalizing F with
  | empty => exact bochnerNormSq_empty_nonneg heven hM2 S (le_of_lt hβ) hF
  | @insert γ₀ T' hγ₀ ih =>
      rw [(bochnerNormSq_insert_eq hN heven hM2 S hβ hγ₀ hF).2]
      refine integral_nonneg fun ξ => ?_
      have hα : 0 < β / (2 * (N : ℝ)) := by
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      exact mul_nonneg (le_of_lt (gaussBochnerDensity_pos hα ξ))
        (ih ((continuous_bochnerPhase heven hM2 γ₀ ξ).mul hF))

/-- Complex Cauchy–Schwarz inequality for `bochnerPairC` across every subset `T`. -/
theorem bochnerPairC_cauchy_schwarz {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    {β : ℝ} (hβ : 0 < β)
    (T : Finset (SubCrossEntryIdx N M L S))
    {F G : (LinkPosSub M L → SUN N) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    ‖bochnerPairC heven hM2 S β T F G‖ ^ 2 ≤
      bochnerNormSq heven hM2 S β T F * bochnerNormSq heven hM2 S β T G := by
  let Ω := LinkPosSub M L → SUN N
  let μP : Measure Ω := Measure.pi fun _ => sunHaar N
  let μQ : Measure (Ω × Ω) := μP.prod μP
  set z : ℂ := bochnerPairC heven hM2 S β T F G
  have hFF_nn : 0 ≤ bochnerNormSq heven hM2 S β T F :=
    bochnerNormSq_nonneg hN heven hM2 S hβ T hF
  have hGG_nn : 0 ≤ bochnerNormSq heven hM2 S β T G :=
    bochnerNormSq_nonneg hN heven hM2 S hβ T hG
  by_cases hz : z = 0
  · rw [hz, norm_zero, sq, zero_mul]
    exact mul_nonneg hFF_nn hGG_nn
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let ω : ℂ := star z / (‖z‖ : ℂ)
    have hω_norm_sq : star ω * ω = 1 := by
      dsimp only [ω]
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        div_mul_div_comm, mul_comm z, TruthMines.Core.complex_star_mul_eq_norm_sq z,
        sq, Complex.ofReal_mul]
      have hne : (‖z‖ : ℂ) * (‖z‖ : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hnz))
          (Complex.ofReal_ne_zero.mpr (ne_of_gt hnz))
      exact div_self hne
    have hω_z : ω * z = (‖z‖ : ℂ) := by
      dsimp only [ω]
      rw [div_mul_eq_mul_div, TruthMines.Core.complex_star_mul_eq_norm_sq z, sq,
        Complex.ofReal_mul]
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnz)
      exact mul_div_cancel_left₀ (‖z‖ : ℂ) hne
    have hker := Complex.continuous_ofReal.comp (continuous_bochnerPartKernel (N := N) heven hM2 S β T)
    have hquad : ∀ t : ℝ,
        0 ≤ bochnerNormSq heven hM2 S β T F + 2 * t * ‖z‖ +
          t ^ 2 * bochnerNormSq heven hM2 S β T G := by
      intro t
      let c : ℂ := (t : ℂ) * ω
      have hFG : Continuous (fun u : Ω => F u + c * G u) :=
        hF.add (continuous_const.mul hG)
      have hnn := bochnerNormSq_nonneg hN heven hM2 S hβ T hFG
      have hpair_exp :
          bochnerPairC heven hM2 S β T (fun u => F u + c * G u) (fun u => F u + c * G u) =
            bochnerPairC heven hM2 S β T F F + c * z + star c * star z +
              (star c * c) * bochnerPairC heven hM2 S β T G G := by
        have hGF : bochnerPairC heven hM2 S β T G F = star z :=
          bochnerPairC_symm heven hM2 S β T F G
        unfold bochnerPairC at *
        have hint : ∀ {h : Ω × Ω → ℂ}, Continuous h → Integrable h μQ := fun hh =>
          hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        let kFF : Ω × Ω → ℂ := fun q =>
          ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (F q.2) * F q.1)
        let kFG : Ω × Ω → ℂ := fun q =>
          ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (F q.2) * G q.1)
        let kGF : Ω × Ω → ℂ := fun q =>
          ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (G q.2) * F q.1)
        let kGG : Ω × Ω → ℂ := fun q =>
          ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) * (star (G q.2) * G q.1)
        have hcFF : Continuous kFF :=
          hker.mul ((continuous_star.comp (hF.comp continuous_snd)).mul (hF.comp continuous_fst))
        have hcFG : Continuous kFG :=
          hker.mul ((continuous_star.comp (hF.comp continuous_snd)).mul (hG.comp continuous_fst))
        have hcGF : Continuous kGF :=
          hker.mul ((continuous_star.comp (hG.comp continuous_snd)).mul (hF.comp continuous_fst))
        have hcGG : Continuous kGG :=
          hker.mul ((continuous_star.comp (hG.comp continuous_snd)).mul (hG.comp continuous_fst))
        have hpt :
            (fun q : Ω × Ω =>
              ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) *
                (star (F q.2 + c * G q.2) * (F q.1 + c * G q.1))) =
            fun q => ((kFF q + c * kFG q) + star c * kGF q) + (star c * c) * kGG q := by
          funext q
          dsimp only [kFF, kFG, kGF, kGG]
          simp only [star_add, star_mul']
          ring
        have hi1 : Integrable (fun q : Ω × Ω =>
            (kFF q + c * kFG q) + star c * kGF q) μQ :=
          hint ((hcFF.add (continuous_const.mul hcFG)).add (continuous_const.mul hcGF))
        have hi2 : Integrable (fun q : Ω × Ω => (star c * c) * kGG q) μQ :=
          hint (continuous_const.mul hcGG)
        have hi3 : Integrable (fun q : Ω × Ω => kFF q + c * kFG q) μQ :=
          hint (hcFF.add (continuous_const.mul hcFG))
        have hi4 : Integrable (fun q : Ω × Ω => star c * kGF q) μQ :=
          hint (continuous_const.mul hcGF)
        have hi5 : Integrable kFF μQ := hint hcFF
        have hi6 : Integrable (fun q : Ω × Ω => c * kFG q) μQ :=
          hint (continuous_const.mul hcFG)
        change (∫ q, ((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) *
            (star (F q.2 + c * G q.2) * (F q.1 + c * G q.1)) ∂μQ) /
          (partitionFunction N L β : ℂ) = _
        rw [hpt, integral_add hi1 hi2, integral_add hi3 hi4, integral_add hi5 hi6,
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hz_eq : (∫ q, kFG q ∂μQ) / (partitionFunction N L β : ℂ) = z := rfl
        have hsz_eq : (∫ q, kGF q ∂μQ) / (partitionFunction N L β : ℂ) = star z := hGF
        rw [add_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc,
          hz_eq, hsz_eq]
      have hre_eq :
          bochnerNormSq heven hM2 S β T (fun u => F u + c * G u) =
            bochnerNormSq heven hM2 S β T F + 2 * t * ‖z‖ +
              t ^ 2 * bochnerNormSq heven hM2 S β T G := by
        unfold bochnerNormSq
        rw [hpair_exp]
        have hcz : c * z = ((t * ‖z‖ : ℝ) : ℂ) := by
          dsimp only [c]
          rw [mul_assoc, hω_z, ← Complex.ofReal_mul]
        have hscz : star c * star z = ((t * ‖z‖ : ℝ) : ℂ) := by
          rw [mul_comm (star c) (star z), ← star_mul c z, hcz, Complex.star_def,
            Complex.conj_ofReal]
        have hscc : star c * c = ((t ^ 2 : ℝ) : ℂ) := by
          dsimp only [c]
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
          calc star ω * (t : ℂ) * ((t : ℂ) * ω)
              = ((t : ℂ) * (t : ℂ)) * (star ω * ω) := by ring
            _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hω_norm_sq, mul_one]; push_cast; ring
        rw [hcz, hscz, hscc]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        ring
      linarith
    by_cases hGG0 : bochnerNormSq heven hM2 S β T G = 0
    · exfalso
      have h := hquad (-1 / (2 * ‖z‖) * (bochnerNormSq heven hM2 S β T F + 1))
      rw [hGG0, mul_zero, add_zero] at h
      have hmul :
          2 * (-1 / (2 * ‖z‖) * (bochnerNormSq heven hM2 S β T F + 1)) * ‖z‖ =
            -(bochnerNormSq heven hM2 S β T F + 1) := by
        field_simp [ne_of_gt hnz]
      linarith
    · have hGG_pos : 0 < bochnerNormSq heven hM2 S β T G :=
        lt_of_le_of_ne hGG_nn (Ne.symm hGG0)
      have h := hquad (-‖z‖ / bochnerNormSq heven hM2 S β T G)
      have hm := mul_nonneg h (le_of_lt hGG_pos)
      have hsimp :
          (bochnerNormSq heven hM2 S β T F +
            2 * (-‖z‖ / bochnerNormSq heven hM2 S β T G) * ‖z‖ +
            (-‖z‖ / bochnerNormSq heven hM2 S β T G) ^ 2 *
              bochnerNormSq heven hM2 S β T G) *
            bochnerNormSq heven hM2 S β T G =
          bochnerNormSq heven hM2 S β T F * bochnerNormSq heven hM2 S β T G - ‖z‖ ^ 2 := by
        field_simp [hGG0]; ring
      linarith

/-- Elementary weighted 1D Cauchy–Schwarz inequality on `ℝ`:
`(∫ ξ, w ξ * φ ξ)² ≤ (∫ ξ, (w ξ)² / ρ ξ) * (∫ ξ, ρ ξ * (φ ξ)²)` for nonnegative `w, φ` and `ρ > 0`. -/
private theorem sq_integral_mul_le_mul_integral_div
    {w φ ρ : ℝ → ℝ}
    (hw_nn : ∀ ξ, 0 ≤ w ξ) (hφ_nn : ∀ ξ, 0 ≤ φ ξ) (hρ_pos : ∀ ξ, 0 < ρ ξ)
    (hwφ_meas : AEStronglyMeasurable (fun ξ => w ξ * φ ξ) (volume : Measure ℝ))
    (hint_w : Integrable (fun ξ => (w ξ) ^ 2 / ρ ξ))
    (hint_φ : Integrable (fun ξ => ρ ξ * (φ ξ) ^ 2)) :
    (∫ ξ : ℝ, w ξ * φ ξ) ^ 2 ≤
      (∫ ξ : ℝ, (w ξ) ^ 2 / ρ ξ) * (∫ ξ : ℝ, ρ ξ * (φ ξ) ^ 2) := by
  have hpt_amgm : ∀ {t : ℝ}, 0 < t → ∀ ξ : ℝ,
      2 * (w ξ * φ ξ) ≤ t * ((w ξ) ^ 2 / ρ ξ) + (1 / t) * (ρ ξ * (φ ξ) ^ 2) := by
    intro t ht ξ
    have hρξ := hρ_pos ξ
    have htr_pos : 0 < t * ρ ξ := mul_pos ht hρξ
    have hsq : 0 ≤ (t * w ξ - ρ ξ * φ ξ) ^ 2 := sq_nonneg _
    have hrew :
        (t * ((w ξ) ^ 2 / ρ ξ) + (1 / t) * (ρ ξ * (φ ξ) ^ 2) - 2 * (w ξ * φ ξ)) *
          (t * ρ ξ) =
        (t * w ξ - ρ ξ * φ ξ) ^ 2 := by
      field_simp [ne_of_gt ht, ne_of_gt hρξ]
      ring
    nlinarith
  have hint_prod : Integrable (fun ξ : ℝ => w ξ * φ ξ) := by
    refine ((hint_w.add hint_φ).const_mul (1 / 2 : ℝ)).mono' hwφ_meas
      (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn ξ) (hφ_nn ξ))]
    have h1 := hpt_amgm zero_lt_one ξ
    linarith
  set Iw : ℝ := ∫ ξ : ℝ, (w ξ) ^ 2 / ρ ξ
  set Iφ : ℝ := ∫ ξ : ℝ, ρ ξ * (φ ξ) ^ 2
  set Ip : ℝ := ∫ ξ : ℝ, w ξ * φ ξ
  have hIw_nn : 0 ≤ Iw := integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (le_of_lt (hρ_pos ξ))
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun ξ => mul_nonneg (le_of_lt (hρ_pos ξ)) (sq_nonneg _)
  have hIp_nn : 0 ≤ Ip := integral_nonneg fun ξ => mul_nonneg (hw_nn ξ) (hφ_nn ξ)
  have h_eps : ∀ δ : ℝ, 0 < δ → Ip ^ 2 ≤ (Iw + δ) * (Iφ + δ) := by
    intro δ hδ
    have hA : 0 < Iw + δ := by linarith
    have hB : 0 < Iφ + δ := by linarith
    set t : ℝ := Real.sqrt ((Iφ + δ) / (Iw + δ))
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hB hA)
    have hint_le :
        ∫ ξ : ℝ, (2 * (w ξ * φ ξ)) ≤
          ∫ ξ : ℝ, (t * ((w ξ) ^ 2 / ρ ξ) + (1 / t) * (ρ ξ * (φ ξ) ^ 2)) :=
      integral_mono (hint_prod.const_mul 2)
        ((hint_w.const_mul t).add (hint_φ.const_mul (1 / t)))
        (hpt_amgm ht)
    rw [integral_const_mul, integral_add (hint_w.const_mul t) (hint_φ.const_mul (1 / t)),
      integral_const_mul, integral_const_mul] at hint_le
    change 2 * Ip ≤ t * Iw + (1 / t) * Iφ at hint_le
    have hle2 : t * Iw + (1 / t) * Iφ ≤ t * (Iw + δ) + (1 / t) * (Iφ + δ) := by
      have h1 : t * Iw ≤ t * (Iw + δ) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht)
      have h2 : (1 / t) * Iφ ≤ (1 / t) * (Iφ + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hIp_le : 2 * Ip ≤ t * (Iw + δ) + (1 / t) * (Iφ + δ) := le_trans hint_le hle2
    have hsq_le : (2 * Ip) ^ 2 ≤ (t * (Iw + δ) + (1 / t) * (Iφ + δ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hIp_le 2
    have ht_sq : t ^ 2 = (Iφ + δ) / (Iw + δ) := Real.sq_sqrt (le_of_lt (div_pos hB hA))
    have hrhs_eq : (t * (Iw + δ) + (1 / t) * (Iφ + δ)) ^ 2 = 4 * ((Iw + δ) * (Iφ + δ)) := by
      have hexp :
          (t * (Iw + δ) + (1 / t) * (Iφ + δ)) ^ 2 =
            t ^ 2 * (Iw + δ) ^ 2 + 2 * ((Iw + δ) * (Iφ + δ)) + (1 / t ^ 2) * (Iφ + δ) ^ 2 := by
        field_simp [ne_of_gt ht]; ring
      rw [hexp, ht_sq]
      field_simp [ne_of_gt hA, ne_of_gt hB]
      ring
    rw [hrhs_eq] at hsq_le
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := min 1 (ε / (Iw + Iφ + 2))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (Iw + Iφ + 2) := min_le_right _ _
  have h1 := h_eps δ hδ_pos
  have hmul_le : δ * (Iw + Iφ + δ) ≤ ε := by
    have h2 : δ * (Iw + Iφ + δ) ≤ δ * (Iw + Iφ + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
    have h3 : δ * (Iw + Iφ + 2) ≤ (ε / (Iw + Iφ + 2)) * (Iw + Iφ + 2) :=
      mul_le_mul_of_nonneg_right hδ_le2 (by positivity)
    have hcancel : (ε / (Iw + Iφ + 2)) * (Iw + Iφ + 2) = ε :=
      div_mul_cancel₀ ε (by positivity)
    linarith
  nlinarith

/-- **Master 1D Coordinate-by-Coordinate Bochner Induction Theorem**:
For every `N ≥ 1`, `β ≥ 2`, every mode assignment `m : SubCrossEntryIdx N M L S → Bool`,
every `R T : Finset (SubCrossEntryIdx N M L S)` with `Disjoint R T`, and every pair of
continuous functions `A B : (LinkPosSub M L → SUN N) → ℂ`,
`‖bochnerPairC T A ((∏ γ ∈ R, gaussCoordFactor (1/N) (m γ) (X_γ)) * B)‖²`
`≤ (∏ γ ∈ R, bochnerModeL2Bound N β (m γ)) * bochnerNormSq T A * bochnerNormSq (R ∪ T) B`. -/
theorem bochnerPairC_prod_gaussCoordFactor_sq_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    {β : ℝ} (hβ : 2 ≤ β)
    (m : SubCrossEntryIdx N M L S → Bool)
    (R : Finset (SubCrossEntryIdx N M L S)) :
    ∀ (T : Finset (SubCrossEntryIdx N M L S)), Disjoint R T →
      ∀ {A B : (LinkPosSub M L → SUN N) → ℂ}, Continuous A → Continuous B →
        ‖bochnerPairC heven hM2 S β T A
            (fun uP =>
              (∏ γ ∈ R,
                (gaussCoordFactor (1 / (N : ℝ)) (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) *
                B uP)‖ ^ 2 ≤
          (∏ γ ∈ R, bochnerModeL2Bound N β (m γ)) *
            bochnerNormSq heven hM2 S β T A *
            bochnerNormSq heven hM2 S β (R ∪ T) B := by
  have hβ_pos : 0 < β := by linarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := β / (2 * (N : ℝ))
  set ε : ℝ := 1 / (N : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hg_cont : ∀ γ : SubCrossEntryIdx N M L S,
      Continuous (fun uP : LinkPosSub M L → SUN N =>
        (gaussCoordFactor ε (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) := by
    intro γ
    refine Complex.continuous_ofReal.comp ?_
    unfold gaussCoordFactor
    have hX := continuous_subCrossEntryFn (N := N) heven hM2 γ
    cases m γ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Real.continuous_exp.comp (continuous_const.mul (hX.pow 2))
    · simp only [↓reduceIte]
      exact hX.mul (Real.continuous_exp.comp (continuous_const.mul (hX.pow 2)))
  induction R using Finset.induction_on with
  | empty =>
      intro T _ A B hA hB
      simp only [Finset.prod_empty, one_mul, Finset.empty_union]
      exact bochnerPairC_cauchy_schwarz hN heven hM2 S hβ_pos T hA hB
  | @insert γ₀ R' hγ₀ ih =>
      intro T hdisj A B hA hB
      let Ω := LinkPosSub M L → SUN N
      let μP : Measure Ω := Measure.pi fun _ => sunHaar N
      let μQ : Measure (Ω × Ω) := μP.prod μP
      have hdisj' : Disjoint R' T :=
        Finset.disjoint_of_subset_left (Finset.subset_insert γ₀ R') hdisj
      have hγ₀_not_T : γ₀ ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self γ₀ R')
      have hγ₀_not_RT : γ₀ ∉ R' ∪ T := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hγ₀ h1
        · exact hγ₀_not_T h2
      let PR' : Ω → ℂ := fun uP =>
        ∏ γ ∈ R', (gaussCoordFactor ε (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)
      have hPR'_cont : Continuous PR' := continuous_finsetProd _ fun γ _ => hg_cont γ
      -- Fubini representation of `bochnerPairC T A (g_{γ₀} * PR' * B)`
      let Ψ : (Ω × Ω) → ℝ → ℂ := fun q ξ =>
        gaussModeWeightC ε (m γ₀) ξ *
          (((bochnerPartKernel heven hM2 S β T q.1 q.2 : ℝ) : ℂ) *
            (star (A q.2) * (PR' q.1 * (bochnerPhase heven hM2 γ₀ ξ q.1 * B q.1))))
      have hΨ_cont : Continuous (Function.uncurry Ψ) := by
        have hw_c : Continuous (gaussModeWeightC ε (m γ₀)) := by
          unfold gaussModeWeightC
          cases m γ₀
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Complex.continuous_ofReal.comp (continuous_gaussBochnerDensity ε)
          · simp only [↓reduceIte]
            exact continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_gaussMode1Weight ε))
        refine (hw_c.comp continuous_snd).mul ?_
        refine ((Complex.continuous_ofReal.comp
          (continuous_bochnerPartKernel heven hM2 S β T)).comp continuous_fst).mul ?_
        refine (continuous_star.comp (hA.comp (continuous_snd.comp continuous_fst))).mul ?_
        refine (hPR'_cont.comp (continuous_fst.comp continuous_fst)).mul ?_
        have hp1 : Continuous (fun p : (Ω × Ω) × ℝ => bochnerPhase heven hM2 γ₀ p.2 p.1.1) :=
          (continuous_bochnerPhase_joint heven hM2 γ₀).comp
            (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
        exact hp1.mul (hB.comp (continuous_fst.comp continuous_fst))
      have hΨ_int : Integrable (Function.uncurry Ψ) (μQ.prod (volume : Measure ℝ)) := by
        rw [integrable_prod_iff' hΨ_cont.aestronglyMeasurable]
        refine ⟨Filter.Eventually.of_forall fun ξ => ?_, ?_⟩
        · have hcξ : Continuous (fun q : Ω × Ω => Ψ q ξ) :=
            hΨ_cont.comp (continuous_id.prodMk continuous_const)
          exact hcξ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        · let baseK : Ω × Ω → ℝ := fun q =>
            |bochnerPartKernel heven hM2 S β T q.1 q.2| *
              (‖A q.2‖ * (‖PR' q.1‖ * ‖B q.1‖))
          let C₁ : ℝ := ∫ q : Ω × Ω, baseK q ∂μQ
          have hpt_norm : (fun ξ : ℝ => ∫ q : Ω × Ω, ‖Ψ q ξ‖ ∂μQ) =
              fun ξ : ℝ => |gaussModeWeightReal ε (m γ₀) ξ| * C₁ := by
            funext ξ
            have hnorm_q : ∀ q : Ω × Ω,
                ‖Ψ q ξ‖ = |gaussModeWeightReal ε (m γ₀) ξ| * baseK q := by
              intro q
              dsimp only [Ψ, baseK]
              rw [norm_mul, norm_gaussModeWeightC, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, norm_mul, norm_star, norm_mul, norm_mul,
                norm_bochnerPhase, one_mul]
            simp_rw [hnorm_q]
            exact integral_const_mul _ _
          change Integrable (fun ξ : ℝ => ∫ q : Ω × Ω, ‖Ψ q ξ‖ ∂μQ) (volume : Measure ℝ)
          rw [hpt_norm]
          have hint_abs : Integrable (fun ξ : ℝ => |gaussModeWeightReal ε (m γ₀) ξ|) := by
            simpa only [Real.norm_eq_abs] using (integrable_gaussModeWeightReal hε_pos (m γ₀)).norm
          exact hint_abs.mul_const C₁
      let innerPair : ℝ → ℂ := fun ξ =>
        bochnerPairC heven hM2 S β T A
          (fun uP => PR' uP * (bochnerPhase heven hM2 γ₀ ξ uP * B uP))
      have hRHS_eq :
          (fun ξ : ℝ => gaussModeWeightC ε (m γ₀) ξ * innerPair ξ) =
            fun ξ : ℝ => (∫ q : Ω × Ω, Ψ q ξ ∂μQ) / (partitionFunction N L β : ℂ) := by
        funext ξ
        dsimp only [innerPair, Ψ]
        unfold bochnerPairC
        rw [integral_const_mul, mul_div_assoc]
      have hpair_fubini :
          bochnerPairC heven hM2 S β T A
            (fun uP =>
              (∏ γ ∈ insert γ₀ R',
                (gaussCoordFactor ε (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) * B uP) =
          ∫ ξ : ℝ, gaussModeWeightC ε (m γ₀) ξ * innerPair ξ := by
        simp_rw [hRHS_eq]
        unfold bochnerPairC
        rw [integral_div, ← integral_integral_swap hΨ_int]
        apply congrArg (· / (partitionFunction N L β : ℂ))
        refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
        change ((bochnerPartKernel heven hM2 S β T uP vP : ℝ) : ℂ) *
            (star (A vP) *
              ((∏ γ ∈ insert γ₀ R',
                (gaussCoordFactor ε (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) * B uP)) =
          ∫ ξ : ℝ, Ψ (uP, vP) ξ
        rw [Finset.prod_insert hγ₀]
        have hpt_ξ : (fun ξ : ℝ => Ψ (uP, vP) ξ) =
            fun ξ : ℝ =>
              (((bochnerPartKernel heven hM2 S β T uP vP : ℝ) : ℂ) *
                (star (A vP) * (PR' uP * B uP))) *
              (gaussModeWeightC ε (m γ₀) ξ *
                Complex.exp (Complex.I * (ξ : ℂ) * (subCrossEntryFn heven hM2 γ₀ uP : ℂ))) := by
          funext ξ
          dsimp only [Ψ, bochnerPhase]
          ring
        rw [hpt_ξ, integral_const_mul, ← cexp_gaussCoordFactor_eq_integral hε_pos (m γ₀)]
        dsimp only [PR']
        ring
      change ‖bochnerPairC heven hM2 S β T A
          (fun uP =>
            (∏ γ ∈ insert γ₀ R',
              (gaussCoordFactor ε (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) * B uP)‖ ^ 2 ≤ _
      rw [hpair_fubini]
      -- Norm bound + inductive hypothesis on `R'`
      let normRT : ℝ → ℝ := fun ξ =>
        bochnerNormSq heven hM2 S β (R' ∪ T) (fun uP => bochnerPhase heven hM2 γ₀ ξ uP * B uP)
      set CR' : ℝ := (∏ γ ∈ R', bochnerModeL2Bound N β (m γ)) * bochnerNormSq heven hM2 S β T A
      have hCR'_nn : 0 ≤ CR' :=
        mul_nonneg (Finset.prod_nonneg fun γ _ => bochnerModeL2Bound_nonneg N β (m γ))
          (bochnerNormSq_nonneg hN heven hM2 S hβ_pos T hA)
      have hnormRT_nn : ∀ ξ : ℝ, 0 ≤ normRT ξ := fun ξ =>
        bochnerNormSq_nonneg hN heven hM2 S hβ_pos (R' ∪ T)
          ((continuous_bochnerPhase heven hM2 γ₀ ξ).mul hB)
      have hih_pt : ∀ ξ : ℝ, ‖innerPair ξ‖ ≤ Real.sqrt CR' * Real.sqrt (normRT ξ) := by
        intro ξ
        have hsq := ih T hdisj' hA ((continuous_bochnerPhase heven hM2 γ₀ ξ).mul hB)
        change ‖innerPair ξ‖ ^ 2 ≤ CR' * normRT ξ at hsq
        rw [← Real.sqrt_sq (norm_nonneg (innerPair ξ)), ← Real.sqrt_mul hCR'_nn]
        exact Real.sqrt_le_sqrt hsq
      have hins := bochnerNormSq_insert_eq hN heven hM2 S hβ_pos hγ₀_not_RT hB
      have hL2 := integral_gaussModeWeight_sq_div_le hN hβ (m γ₀)
      let wAbs : ℝ → ℝ := fun ξ => |gaussModeWeightReal ε (m γ₀) ξ|
      let φSqrt : ℝ → ℝ := fun ξ => Real.sqrt (normRT ξ)
      have hwAbs_cont : Continuous wAbs := by
        dsimp only [wAbs]; unfold gaussModeWeightReal
        cases m γ₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact continuous_abs.comp (continuous_gaussBochnerDensity ε)
        · simp only [↓reduceIte]
          exact continuous_abs.comp (continuous_gaussMode1Weight ε)
      have hnormRT_meas : AEStronglyMeasurable normRT (volume : Measure ℝ) := by
        have hinv_cont : Continuous (fun ξ : ℝ => (gaussBochnerDensity α ξ)⁻¹) :=
          (continuous_gaussBochnerDensity α).inv₀ fun ξ =>
            ne_of_gt (gaussBochnerDensity_pos hα_pos ξ)
        have hpt_inv : normRT =
            fun ξ : ℝ => (gaussBochnerDensity α ξ)⁻¹ * (gaussBochnerDensity α ξ * normRT ξ) := by
          funext ξ
          exact (inv_mul_cancel_left₀ (ne_of_gt (gaussBochnerDensity_pos hα_pos ξ)) (normRT ξ)).symm
        rw [hpt_inv]
        exact hinv_cont.aestronglyMeasurable.mul hins.1.aestronglyMeasurable
      have hφ_meas : AEStronglyMeasurable φSqrt (volume : Measure ℝ) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hnormRT_meas
      have hwφ_meas : AEStronglyMeasurable (fun ξ : ℝ => wAbs ξ * φSqrt ξ) (volume : Measure ℝ) :=
        hwAbs_cont.aestronglyMeasurable.mul hφ_meas
      have hint_wAbs : Integrable (fun ξ : ℝ => (wAbs ξ) ^ 2 / gaussBochnerDensity α ξ) := by
        simpa only [wAbs, sq_abs] using hL2.1
      have hint_φ : Integrable (fun ξ : ℝ => gaussBochnerDensity α ξ * (φSqrt ξ) ^ 2) := by
        have hpt_φ : (fun ξ : ℝ => gaussBochnerDensity α ξ * (φSqrt ξ) ^ 2) =
            fun ξ : ℝ => gaussBochnerDensity α ξ * normRT ξ := by
          funext ξ; dsimp only [φSqrt]; rw [Real.sq_sqrt (hnormRT_nn ξ)]
        rw [hpt_φ]
        exact hins.1
      have hint_dom_rhs : Integrable (fun ξ : ℝ => Real.sqrt CR' * (wAbs ξ * φSqrt ξ)) := by
        have hpt_amgm : ∀ ξ : ℝ,
            wAbs ξ * φSqrt ξ ≤
              (1 / 2 : ℝ) *
                ((wAbs ξ) ^ 2 / gaussBochnerDensity α ξ +
                  gaussBochnerDensity α ξ * (φSqrt ξ) ^ 2) := by
          intro ξ
          have hρ := gaussBochnerDensity_pos hα_pos ξ
          have hsq : 0 ≤ (wAbs ξ - gaussBochnerDensity α ξ * φSqrt ξ) ^ 2 := sq_nonneg _
          have hrew :
              (((wAbs ξ) ^ 2 / gaussBochnerDensity α ξ +
                gaussBochnerDensity α ξ * (φSqrt ξ) ^ 2) -
                2 * (wAbs ξ * φSqrt ξ)) * gaussBochnerDensity α ξ =
              (wAbs ξ - gaussBochnerDensity α ξ * φSqrt ξ) ^ 2 := by
            field_simp [ne_of_gt hρ]; ring
          nlinarith
        refine (((hint_wAbs.add hint_φ).const_mul (1 / 2 : ℝ)).mono'
          hwφ_meas
          (Filter.Eventually.of_forall fun ξ => ?_)).const_mul (Real.sqrt CR')
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
        exact hpt_amgm ξ
      have hint_lhs : Integrable (fun ξ : ℝ => ‖gaussModeWeightC ε (m γ₀) ξ * innerPair ξ‖) := by
        have hint_c : Integrable (fun ξ : ℝ => gaussModeWeightC ε (m γ₀) ξ * innerPair ξ) := by
          rw [hRHS_eq]
          exact (hΨ_int.integral_prod_right).div_const _
        exact hint_c.norm
      have hnorm_int_le :
          ‖∫ ξ : ℝ, gaussModeWeightC ε (m γ₀) ξ * innerPair ξ‖ ≤
            Real.sqrt CR' * ∫ ξ : ℝ, wAbs ξ * φSqrt ξ := by
        calc ‖∫ ξ : ℝ, gaussModeWeightC ε (m γ₀) ξ * innerPair ξ‖
            ≤ ∫ ξ : ℝ, ‖gaussModeWeightC ε (m γ₀) ξ * innerPair ξ‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ξ : ℝ, Real.sqrt CR' * (wAbs ξ * φSqrt ξ) := by
              refine integral_mono hint_lhs hint_dom_rhs fun ξ => ?_
              rw [norm_mul, norm_gaussModeWeightC]
              calc wAbs ξ * ‖innerPair ξ‖
                  ≤ wAbs ξ * (Real.sqrt CR' * φSqrt ξ) :=
                    mul_le_mul_of_nonneg_left (hih_pt ξ) (abs_nonneg _)
                _ = Real.sqrt CR' * (wAbs ξ * φSqrt ξ) := by ring
          _ = Real.sqrt CR' * ∫ ξ : ℝ, wAbs ξ * φSqrt ξ := integral_const_mul _ _
      have hcs_1d := sq_integral_mul_le_mul_integral_div
        (fun ξ => abs_nonneg _) (fun ξ => Real.sqrt_nonneg _)
        (fun ξ => gaussBochnerDensity_pos hα_pos ξ)
        hwφ_meas hint_wAbs hint_φ
      have hφ_int_eq :
          (∫ ξ : ℝ, gaussBochnerDensity α ξ * (φSqrt ξ) ^ 2) =
            bochnerNormSq heven hM2 S β (insert γ₀ (R' ∪ T)) B := by
        have hpt_φ : (fun ξ : ℝ => gaussBochnerDensity α ξ * (φSqrt ξ) ^ 2) =
            fun ξ : ℝ => gaussBochnerDensity α ξ * normRT ξ := by
          funext ξ; dsimp only [φSqrt]; rw [Real.sq_sqrt (hnormRT_nn ξ)]
        rw [hpt_φ, ← hins.2]
      have hw_int_le :
          (∫ ξ : ℝ, (wAbs ξ) ^ 2 / gaussBochnerDensity α ξ) ≤
            bochnerModeL2Bound N β (m γ₀) := by
        simpa only [wAbs, sq_abs] using hL2.2
      have hunion_eq : insert γ₀ R' ∪ T = insert γ₀ (R' ∪ T) :=
        Finset.insert_union γ₀ R' T
      rw [Finset.prod_insert hγ₀, hunion_eq]
      calc ‖∫ ξ : ℝ, gaussModeWeightC ε (m γ₀) ξ * innerPair ξ‖ ^ 2
          ≤ (Real.sqrt CR' * ∫ ξ : ℝ, wAbs ξ * φSqrt ξ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_int_le 2
        _ = CR' * (∫ ξ : ℝ, wAbs ξ * φSqrt ξ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hCR'_nn]
        _ ≤ CR' * ((∫ ξ : ℝ, (wAbs ξ) ^ 2 / gaussBochnerDensity α ξ) *
              bochnerNormSq heven hM2 S β (insert γ₀ (R' ∪ T)) B) := by
            rw [← hφ_int_eq]
            exact mul_le_mul_of_nonneg_left hcs_1d hCR'_nn
        _ ≤ CR' * (bochnerModeL2Bound N β (m γ₀) *
              bochnerNormSq heven hM2 S β (insert γ₀ (R' ∪ T)) B) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hw_int_le
                (bochnerNormSq_nonneg hN heven hM2 S hβ_pos (insert γ₀ (R' ∪ T)) hB))
              hCR'_nn
        _ = (bochnerModeL2Bound N β (m γ₀) * ∏ γ ∈ R', bochnerModeL2Bound N β (m γ)) *
              bochnerNormSq heven hM2 S β T A *
              bochnerNormSq heven hM2 S β (insert γ₀ (R' ∪ T)) B := by
            dsimp only [CR']; ring

/-- **$e^{-c\beta}$-Free Monomial-to-Correlator Transfer Theorem**:
For every `N ≥ 1`, `β ≥ 2`, every localized crossing-plaquette subset `S`, every subset of
matrix-entry indices `J : Finset (SubCrossEntryIdx N M L S)`, and every zero-slice spatial
gauge-invariant continuous observable `O` with shifted centered observable `H`,
`(restPair S β 1 ((∏ γ ∈ J, X_γ) * H))²`
`≤ e^{2|S|} (2N)^{|J|} β^{N²|S|} · restPair S β 1 1 · C_O(1)`. -/
theorem restPair_one_monomial_sq_le_bochner {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    {β : ℝ} (hβ : 2 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (J : Finset (SubCrossEntryIdx N M L S)) :
    let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
      O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
        wilsonExpectation N L β O
    (restPair heven hM2 S β (fun _ => 1)
        (fun uP => (∏ γ ∈ J, subCrossEntryFn heven hM2 γ uP) * H uP)) ^ 2 ≤
      Real.exp (2 * (S.card : ℝ)) * (2 * (N : ℝ)) ^ J.card *
        β ^ (N ^ 2 * S.card) *
        restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
        sliceConnectedCorrelator N L β O 1 := by
  let Ω := LinkPosSub M L → SUN N
  let μP : Measure Ω := Measure.pi fun _ => sunHaar N
  have hβ_nn : 0 ≤ β := by linarith
  let H : Ω → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
      wilsonExpectation N L β O
  have hH_cont : Continuous H :=
    (hO_cont.comp ((continuous_timeShiftConfig 1).comp
      (continuous_pairLinkCfg_one heven hM2))).sub continuous_const
  let m : SubCrossEntryIdx N M L S → Bool := fun γ => decide (γ ∈ J)
  let gProdR : Ω → ℝ := fun uP =>
    ∏ γ : SubCrossEntryIdx N M L S,
      gaussCoordFactor (1 / (N : ℝ)) (m γ) (subCrossEntryFn heven hM2 γ uP)
  have hgProdR_cont : Continuous gProdR := by
    refine continuous_finsetProd _ fun γ _ => ?_
    unfold gaussCoordFactor
    have hX := continuous_subCrossEntryFn (N := N) heven hM2 γ
    cases m γ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Real.continuous_exp.comp (continuous_const.mul (hX.pow 2))
    · simp only [↓reduceIte]
      exact hX.mul (Real.continuous_exp.comp (continuous_const.mul (hX.pow 2)))
  have hboch := bochnerPairC_prod_gaussCoordFactor_sq_le hN heven hM2 S hβ m
    Finset.univ ∅ (Finset.disjoint_empty_right Finset.univ)
    (A := fun _ => (1 : ℂ)) (B := fun uP => (H uP : ℂ))
    continuous_const (Complex.continuous_ofReal.comp hH_cont)
  rw [Finset.union_empty,
    bochnerNormSq_univ_eq_correlator_one hN heven hM2 S β hO hO_gauge hO_cont] at hboch
  have hnorm11 : bochnerNormSq heven hM2 S β ∅ (fun _ : Ω => (1 : ℂ)) =
      restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) := by
    unfold bochnerNormSq
    have h1 := bochnerPairC_empty_ofReal heven hM2 S β
      (f := fun _ : Ω => (1 : ℝ)) (g := fun _ : Ω => (1 : ℝ))
      continuous_const continuous_const
    simp only [Complex.ofReal_one] at h1
    rw [h1, Complex.ofReal_re]
  rw [hnorm11] at hboch
  -- Identify the left-hand side of `hboch` with `exp(-2|S|) * (restPair S β 1 ((∏_J X_γ) * H))^2`
  have hpair_lhs :
      bochnerPairC heven hM2 S β ∅ (fun _ : Ω => (1 : ℂ))
        (fun uP =>
          (∏ γ : SubCrossEntryIdx N M L S,
            (gaussCoordFactor (1 / (N : ℝ)) (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) *
            (H uP : ℂ)) =
      ((Real.exp (-(S.card : ℝ)) *
        restPair heven hM2 S β (fun _ => 1)
          (fun uP => (∏ γ ∈ J, subCrossEntryFn heven hM2 γ uP) * H uP) : ℝ) : ℂ) := by
    have hfn_eq :
        (fun uP : Ω =>
          (∏ γ : SubCrossEntryIdx N M L S,
            (gaussCoordFactor (1 / (N : ℝ)) (m γ) (subCrossEntryFn heven hM2 γ uP) : ℂ)) *
            (H uP : ℂ)) =
        fun uP : Ω => ((gProdR uP * H uP : ℝ) : ℂ) := by
      funext uP
      dsimp only [gProdR]
      push_cast
      rfl
    rw [hfn_eq]
    have h1 := bochnerPairC_empty_ofReal heven hM2 S β
      (f := fun _ : Ω => (1 : ℝ)) (g := fun uP : Ω => gProdR uP * H uP)
      continuous_const (hgProdR_cont.mul hH_cont)
    simp only [Complex.ofReal_one] at h1
    rw [h1]
    apply congrArg Complex.ofReal
    unfold restPair
    have hpt :
        (fun q : Ω × Ω => restKernel heven hM2 S β q.1 q.2 * (1 * (gProdR q.1 * H q.1))) =
        fun q : Ω × Ω =>
          Real.exp (-(S.card : ℝ)) *
            (restKernel heven hM2 S β q.1 q.2 *
              (1 * ((∏ γ ∈ J, subCrossEntryFn heven hM2 γ q.1) * H q.1))) := by
      funext ⟨uP, vP⟩
      dsimp only [gProdR, m]
      rw [prod_gaussCoordFactor_eq_exp_neg_card_mul_prod hN heven hM2 S J uP]
      ring
    rw [hpt, integral_const_mul, mul_div_assoc]
  rw [hpair_lhs, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Real.exp_nat_mul] at hboch
  -- Evaluate `∏ γ : SubCrossEntryIdx N M L S, bochnerModeL2Bound N β (m γ)`
  have hprod_bound :
      (∏ γ : SubCrossEntryIdx N M L S, bochnerModeL2Bound N β (m γ)) =
        (2 * (N : ℝ)) ^ J.card * β ^ (N ^ 2 * S.card) := by
    have hpt_b : ∀ γ : SubCrossEntryIdx N M L S,
        bochnerModeL2Bound N β (m γ) =
          (if γ ∈ J then 2 * (N : ℝ) else 1) * Real.sqrt β := by
      intro γ
      dsimp only [m]
      unfold bochnerModeL2Bound
      by_cases hγ : γ ∈ J <;> simp [hγ]
    simp_rw [hpt_b]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hprodJ :
        (∏ γ : SubCrossEntryIdx N M L S, if γ ∈ J then 2 * (N : ℝ) else 1) =
          (2 * (N : ℝ)) ^ J.card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ : Finset (SubCrossEntryIdx N M L S)).filter (· ∈ J) = J := by
        ext γ; simp
      rw [hfilt]
    have hcard_idx : Fintype.card (SubCrossEntryIdx N M L S) = 2 * (N ^ 2 * S.card) := by
      unfold SubCrossEntryIdx
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      ring
    have hsqrt_pow :
        (Real.sqrt β) ^ Fintype.card (SubCrossEntryIdx N M L S) = β ^ (N ^ 2 * S.card) := by
      rw [hcard_idx, pow_mul, Real.sq_sqrt hβ_nn]
    rw [hprodJ, hsqrt_pow]
  rw [hprod_bound] at hboch
  have hmul := mul_le_mul_of_nonneg_left hboch (le_of_lt (Real.exp_pos (2 * (S.card : ℝ))))
  have hexp_cancel :
      Real.exp (2 * (S.card : ℝ)) * Real.exp ((2 : ℕ) * -(S.card : ℝ)) = 1 := by
    rw [← Real.exp_add]
    have h0 : 2 * (S.card : ℝ) + (2 : ℕ) * -(S.card : ℝ) = 0 := by push_cast; ring
    rw [h0, Real.exp_zero]
  rw [← mul_assoc (Real.exp (2 * (S.card : ℝ))), hexp_cancel, one_mul] at hmul
  calc (restPair heven hM2 S β (fun _ => 1)
          (fun uP => (∏ γ ∈ J, subCrossEntryFn heven hM2 γ uP) * H uP)) ^ 2
      ≤ Real.exp (2 * (S.card : ℝ)) *
          ((2 * (N : ℝ)) ^ J.card * β ^ (N ^ 2 * S.card) *
            restPair heven hM2 S β (fun _ => 1) (fun _ => 1) *
            sliceConnectedCorrelator N L β O 1) := hmul
    _ = Real.exp (2 * (S.card : ℝ)) * (2 * (N : ℝ)) ^ J.card *
          β ^ (N ^ 2 * S.card) *
          restPair heven hM2 S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β O 1 := by ring

/-- Canonical 4-element crossing-plaquette set of a single zero-slice spatial plaquette `q`
(`q.1.1 0 = 0`, `q.1.2.1 ≠ 0`). -/
def singlePlaqCrossSet {L : Fin 4 → ℕ} (M : ℕ) [DecidableEq (CrossingPlaqSub M L)]
    (q : Plaquette4D L) (hq0 : q.1.1 0 = 0) (hqμ : q.1.2.1 ≠ 0) :
    Finset (CrossingPlaqSub M L) :=
  {pcOfZeroSliceLink M q.1.1 hq0 hqμ,
   pcOfZeroSliceLink M (shiftSite q.1.1 q.1.2.1)
     (by unfold shiftSite; rw [Function.update_of_ne (Ne.symm hqμ)]; exact hq0)
     (ne_of_gt (lt_of_le_of_lt (Fin.zero_le q.1.2.1) q.2)),
   pcOfZeroSliceLink M (shiftSite q.1.1 q.1.2.2)
     (by unfold shiftSite; rw [Function.update_of_ne
       (Ne.symm (ne_of_gt (lt_of_le_of_lt (Fin.zero_le q.1.2.1) q.2)))]; exact hq0)
     hqμ,
   pcOfZeroSliceLink M q.1.1 hq0
     (ne_of_gt (lt_of_le_of_lt (Fin.zero_le q.1.2.1) q.2))}

/-- Canonical localized mid-plane crossing-plaquette set `S ⊆ CrossingPlaqSub M L` attached to a
finite family `p : ι → Plaquette4D L` of zero-slice spatial plaquettes (`(p r).1.1 0 = 0`,
`(p r).1.2.1 ≠ 0`). -/
def plaquetteAvgCrossSet {L : Fin 4 → ℕ} (M : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq (CrossingPlaqSub M L)]
    (p : ι → Plaquette4D L) (hp0 : ∀ r, (p r).1.1 0 = 0) (hpμ : ∀ r, (p r).1.2.1 ≠ 0) :
    Finset (CrossingPlaqSub M L) :=
  Finset.univ.biUnion fun r => singlePlaqCrossSet M (p r) (hp0 r) (hpμ r)

theorem card_plaquetteAvgCrossSet_le {L : Fin 4 → ℕ} (M : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq (CrossingPlaqSub M L)]
    (p : ι → Plaquette4D L) (hp0 : ∀ r, (p r).1.1 0 = 0) (hpμ : ∀ r, (p r).1.2.1 ≠ 0) :
    (plaquetteAvgCrossSet M p hp0 hpμ).card ≤ 4 * Fintype.card ι := by
  unfold plaquetteAvgCrossSet singlePlaqCrossSet
  calc (Finset.univ.biUnion _).card
      ≤ ∑ r : ι, ({_, _, _, _} : Finset (CrossingPlaqSub M L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : ι, 4 := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (by simp)) 1)) 1)
    _ = 4 * Fintype.card ι := by simp [mul_comm]

/-- **$e^{-c\beta}$-Free Master Localized Positive-Time Correlator Lower Bound for Zero-Slice
Spatial Plaquette Averages**:
On every 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`, `∀ μ, 2 ≤ L μ`) at weak coupling `β ≥ 2`
and `N ≥ 1`, for any nonempty finite family `p : ι → Plaquette4D L` of zero-slice spatial
plaquettes and any crossing-plaquette set `S` containing `plaquetteAvgCrossSet M p hp0 hpμ`,
the normalized average `O(U) = (∑_{r : ι} Re Tr(U_{p r})) / (|ι| N)` satisfies
`(C_O(0))² ≤ e^{2|S|} (2 + 8192 N¹⁰) β^{N²|S|} · restPair S β 1 1 · C_O(1)`,
completely eliminating the exponential `e^{12|ι|β}` UV growth! -/
theorem plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (hL2 : ∀ μ : Fin 4, 2 ≤ L μ)
    {β : ℝ} (hβ : 2 ≤ β) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [DecidableEq (CrossingPlaqSub M L)]
    (p : ι → Plaquette4D L) (hp0 : ∀ r, (p r).1.1 0 = 0) (hpμ : ∀ r, (p r).1.2.1 ≠ 0)
    (S : Finset (CrossingPlaqSub M L))
    (hS : plaquetteAvgCrossSet M p hp0 hpμ ⊆ S) :
    let O : GaugeConfig N L → ℝ := fun U =>
      (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) /
        ((Fintype.card ι : ℝ) * (N : ℝ))
    (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
      Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) *
        β ^ (N ^ 2 * S.card) *
        restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
        sliceConnectedCorrelator N L β O 1 := by
  classical
  have hβ_pos : 0 < β := by linarith
  have hβ_nn : 0 ≤ β := by linarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let O : GaugeConfig N L → ℝ := fun U =>
    (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) / ((Fintype.card ι : ℝ) * (N : ℝ))
  have hO_cont : Continuous O :=
    (continuous_finsetSum _ fun r _ =>
      Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy (p r)).subtype_val).matrix_trace)).div_const _
  have hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U := by
    intro g U
    dsimp only [O]
    refine congrArg (· / ((Fintype.card ι : ℝ) * (N : ℝ))) (Finset.sum_congr rfl fun r _ => ?_)
    rw [trace_plaquetteHolonomy_gaugeTransform]
  have hO_zero : IsZeroSliceSpatialObservable O := by
    intro U₁ U₂ heq
    dsimp only [O]
    refine congrArg (· / ((Fintype.card ι : ℝ) * (N : ℝ))) (Finset.sum_congr rfl fun r _ => ?_)
    rcases hr : p r with ⟨⟨y, μ, ν⟩, hlt⟩
    have hy0 : y 0 = 0 := by simpa [hr] using hp0 r
    have hμ0 : μ ≠ 0 := by simpa [hr] using hpμ r
    have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    have h1 : U₁ (y, μ) = U₂ (y, μ) := heq _ hμ0 hy0
    have h2 : U₁ (shiftSite y μ, ν) = U₂ (shiftSite y μ, ν) :=
      heq _ hν0 (by simp [shiftSite, Function.update_of_ne (Ne.symm hμ0), hy0])
    have h3 : U₁ (shiftSite y ν, μ) = U₂ (shiftSite y ν, μ) :=
      heq _ hμ0 (by simp [shiftSite, Function.update_of_ne (Ne.symm hν0), hy0])
    have h4 : U₁ (y, ν) = U₂ (y, ν) := heq _ hν0 hy0
    unfold plaquetteHolonomy; dsimp only; rw [h1, h2, h3, h4]
  have hν_ne0 : ∀ r : ι, (p r).1.2.2 ≠ 0 := fun r =>
    ne_of_gt (lt_of_le_of_lt (Fin.zero_le (p r).1.2.1) (p r).2)
  have hsyμ_zero : ∀ r : ι, (shiftSite (p r).1.1 (p r).1.2.1) 0 = 0 := fun r => by
    unfold shiftSite; rw [Function.update_of_ne (Ne.symm (hpμ r))]; exact hp0 r
  have hsyν_zero : ∀ r : ι, (shiftSite (p r).1.1 (p r).1.2.2) 0 = 0 := fun r => by
    unfold shiftSite; rw [Function.update_of_ne (Ne.symm (hν_ne0 r))]; exact hp0 r
  let pc0Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (p r).1.1 (hp0 r) (hpμ r)
  let pc1Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (shiftSite (p r).1.1 (p r).1.2.1) (hsyμ_zero r) (hν_ne0 r)
  let pc2Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (shiftSite (p r).1.1 (p r).1.2.2) (hsyν_zero r) (hpμ r)
  let pc3Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (p r).1.1 (hp0 r) (hν_ne0 r)
  set μO : ℝ := wilsonExpectation N L β O
  have habs_μO : |μO| ≤ 1 := by
    have hO_bd : ∀ U : GaugeConfig N L, -1 ≤ O U ∧ O U ≤ 1 := by
      intro U
      have habs : |O U| ≤ 1 := by
        dsimp only [O]
        rw [abs_div, abs_of_pos (mul_pos hcard_pos hNr_pos),
          div_le_one (mul_pos hcard_pos hNr_pos)]
        calc |∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re|
            ≤ ∑ r : ι, |(plaquetteHolonomy U (p r)).1.trace.re| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : ι, (N : ℝ) :=
              Finset.sum_le_sum fun r _ =>
                abs_re_trace_le_dim_of_mem_unitaryGroup
                  ((Matrix.mem_specialUnitaryGroup_iff.mp
                    (plaquetteHolonomy U (p r)).2).1)
          _ = (Fintype.card ι : ℝ) * (N : ℝ) := by simp
      exact abs_le.mp habs
    have hZ_pos := partitionFunction_pos N L β
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [show (-1 : ℝ) = wilsonExpectation N L β (fun _ => (-1 : ℝ)) from
        (wilsonExpectation_const β (-1)).symm]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      refine integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hO_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hO_bd U).1 (le_of_lt (boltzmannWeight_pos β U))
    · rw [show (1 : ℝ) = wilsonExpectation N L β (fun _ => (1 : ℝ)) from
        (wilsonExpectation_const β 1).symm]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      refine integral_mono
        ((hO_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hO_bd U).2 (le_of_lt (boltzmannWeight_pos β U))
  let O1 : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
  have hO1_cont : Continuous O1 :=
    hO_cont.comp ((continuous_timeShiftConfig 1).comp (continuous_pairLinkCfg_one heven hM2))
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP => O1 uP - μO
  have hH_cont : Continuous H := hO1_cont.sub continuous_const
  have hloc := correlator_zero_and_one_localized_bounds hN heven hM2 S hβ_nn hO_zero hO_gauge hO_cont
  dsimp only at hloc
  have hH2_split :
      restPair heven hM2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) =
        restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP) -
          μO * restPair heven hM2 S β (fun _ => 1) H := by
    let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
    have hker_cont := continuous_restKernel (N := N) heven hM2 S β
    have hi1 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1))) (μP.prod μP) :=
      (hker_cont.mul (continuous_const.mul
        ((hO1_cont.mul hH_cont).comp continuous_fst))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        μO * (restKernel heven hM2 S β q.1 q.2 * (1 * H q.1))) (μP.prod μP) :=
      (continuous_const.mul (hker_cont.mul
        (continuous_const.mul (hH_cont.comp continuous_fst)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt :
        (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (1 * (H q.1) ^ 2)) =
        fun q =>
          restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1)) -
            μO * (restKernel heven hM2 S β q.1 q.2 * (1 * H q.1)) := by
      funext q; dsimp only [H]; ring
    change (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * (H q.1) ^ 2) ∂(μP.prod μP)) /
        partitionFunction N L β =
      (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1)) ∂(μP.prod μP)) /
        partitionFunction N L β -
      μO * ((∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * H q.1) ∂(μP.prod μP)) /
        partitionFunction N L β)
    rw [hpt, integral_sub hi1 hi2, integral_const_mul, sub_div, mul_div_assoc]
  set BaseB : ℝ :=
    Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
      restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
      sliceConnectedCorrelator N L β O 1
  -- `J = ∅` bound on `(restPair S β 1 H)²`
  have h1H_sq : (restPair heven hM2 S β (fun _ => 1) H) ^ 2 ≤ BaseB := by
    have h0 := restPair_one_monomial_sq_le_bochner hN heven hM2 S hβ hO_zero hO_gauge hO_cont
      (∅ : Finset (SubCrossEntryIdx N M L S))
    dsimp only at h0
    simpa only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero, mul_one, BaseB] using h0
  -- `|J| = 4` bound on `(restPair S β 1 (P1 r * H))²` for each `r : ι`
  let P1 : ι → (LinkPosSub M L → SUN N) → ℝ := fun r uP =>
    (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
      (p r)).1.trace.re / (N : ℝ)
  have hP1_cont : ∀ r : ι, Continuous (P1 r) := fun r =>
    (Complex.continuous_re.comp
      ((((continuous_plaquetteHolonomy (p r)).comp
        ((continuous_timeShiftConfig 1).comp
          (continuous_pairLinkCfg_one heven hM2))).subtype_val).matrix_trace)).div_const _
  have hP1_bound : ∀ r : ι,
      (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 ≤
        4096 * (N : ℝ) ^ 10 * BaseB := by
    intro r
    have hmem_base : singlePlaqCrossSet M (p r) (hp0 r) (hpμ r) ⊆ S := by
      refine Finset.Subset.trans ?_ hS
      unfold plaquetteAvgCrossSet
      exact Finset.subset_biUnion_of_mem
        (fun r' => singlePlaqCrossSet M (p r') (hp0 r') (hpμ r')) (Finset.mem_univ r)
    have hpc0 : pc0Of r ∈ S := hmem_base (Finset.mem_insert_self _ _)
    have hpc1 : pc1Of r ∈ S :=
      hmem_base (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hpc2 : pc2Of r ∈ S :=
      hmem_base (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hpc3 : pc3Of r ∈ S :=
      hmem_base (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    let Idx4 := Fin N × Fin N × Fin N × Fin N × (Fin 4 → Fin 2)
    let mkSub : Idx4 → (Fin 4 → SubCrossEntryIdx N M L S) := fun q m =>
      match m with
      | 0 => (⟨pc0Of r, hpc0⟩, q.1, q.2.2.2.1, q.2.2.2.2 0)
      | 1 => (⟨pc1Of r, hpc1⟩, q.2.2.2.1, q.2.2.1, q.2.2.2.2 1)
      | 2 => (⟨pc2Of r, hpc2⟩, q.2.1, q.2.2.1, q.2.2.2.2 2)
      | 3 => (⟨pc3Of r, hpc3⟩, q.1, q.2.1, q.2.2.2.2 3)
    -- Distinctness of the 4 crossing plaquettes of `p r` when `∀ τ, 2 ≤ L τ`
    have hshift_ne : ∀ (y : Site4D L) (τ : Fin 4), shiftSite y τ ≠ y := by
      intro y τ heq
      have : Fact (1 < L τ) := ⟨by have := hL2 τ; omega⟩
      have hτ := congrFun heq τ
      simp only [shiftSite, Function.update_self] at hτ
      have h10 : (1 : ZMod (L τ)) = 0 := by
        have hsub := congrArg (fun z => z - y τ) hτ
        simp at hsub
      exact one_ne_zero h10
    have hμ_ne_ν : (p r).1.2.1 ≠ (p r).1.2.2 := ne_of_lt (p r).2
    have hpc0_ne_pc2 : pc0Of r ≠ pc2Of r := by
      intro heq
      have hsite : (p r).1.1 = shiftSite (p r).1.1 (p r).1.2.2 :=
        congrArg (fun pc : CrossingPlaqSub M L => pc.1.1.1) heq
      exact hshift_ne (p r).1.1 (p r).1.2.2 hsite.symm
    have hpc1_ne_pc3 : pc1Of r ≠ pc3Of r := by
      intro heq
      have hsite : shiftSite (p r).1.1 (p r).1.2.1 = (p r).1.1 :=
        congrArg (fun pc : CrossingPlaqSub M L => pc.1.1.1) heq
      exact hshift_ne (p r).1.1 (p r).1.2.1 hsite
    have hmkSub_m_inj : ∀ q : Idx4, Function.Injective (mkSub q) := by
      intro q m₁ m₂ heq
      have hpc_eq : (mkSub q m₁).1.1 = (mkSub q m₂).1.1 :=
        congrArg (fun γ : SubCrossEntryIdx N M L S => γ.1.1) heq
      have hdir : ∀ pc1 pc2 : CrossingPlaqSub M L, pc1 = pc2 → pc1.1.1.2.2 = pc2.1.1.2.2 :=
        fun _ _ h => congrArg (fun pc : CrossingPlaqSub M L => pc.1.1.2.2) h
      fin_cases m₁ <;> fin_cases m₂
      · rfl
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq)
      · exfalso; exact hpc0_ne_pc2 hpc_eq
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq)
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq).symm
      · rfl
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq).symm
      · exfalso; exact hpc1_ne_pc3 hpc_eq
      · exfalso; exact hpc0_ne_pc2 hpc_eq.symm
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq)
      · rfl
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq)
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq).symm
      · exfalso; exact hpc1_ne_pc3 hpc_eq.symm
      · exfalso; exact hμ_ne_ν (hdir _ _ hpc_eq).symm
      · rfl
    have hP1_expand : ∀ uP : LinkPosSub M L → SUN N,
        P1 r uP * H uP =
          ∑ q : Idx4,
            (coeff4 q.2.2.2.2 / (N : ℝ)) *
              ((∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) := by
      intro uP
      dsimp only [P1]
      have htr :
          (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
            (p r)).1.trace.re =
          ∑ q : Idx4, coeff4 q.2.2.2.2 *
            ∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP := by
        have hhol_eq :
            plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) (p r) =
              uP (crossPosLink heven hM2 (pc0Of r)) *
                uP (crossPosLink heven hM2 (pc1Of r)) *
                (uP (crossPosLink heven hM2 (pc2Of r)))⁻¹ *
                (uP (crossPosLink heven hM2 (pc3Of r)))⁻¹ := by
          unfold plaquetteHolonomy
          dsimp only [pc0Of, pc1Of, pc2Of, pc3Of]
          rw [shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (p r).1.1 (hp0 r) (hpμ r),
            shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (shiftSite (p r).1.1 (p r).1.2.1)
              (hsyμ_zero r) (hν_ne0 r),
            shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (shiftSite (p r).1.1 (p r).1.2.2)
              (hsyν_zero r) (hpμ r),
            shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (p r).1.1 (hp0 r) (hν_ne0 r)]
        rw [hhol_eq, trace_re_four_sun_eq_sum]
        dsimp only [Idx4]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun s _ => ?_
        rw [Fin.prod_univ_four]
        rfl
      rw [htr, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    let aTerm : Idx4 → ℝ := fun q =>
      restPair heven hM2 S β (fun _ => 1)
        (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP)
    have hlin :
        restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP) =
          ∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) * aTerm q := by
      unfold restPair
      have hker_cont := continuous_restKernel (N := N) heven hM2 S β
      have hpt :
          (fun qp : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
            restKernel heven hM2 S β qp.1 qp.2 * (1 * (P1 r qp.1 * H qp.1))) =
          fun qp => ∑ q : Idx4,
            (coeff4 q.2.2.2.2 / (N : ℝ)) *
              (restKernel heven hM2 S β qp.1 qp.2 *
                (1 * ((∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) qp.1) * H qp.1))) := by
        funext qp
        rw [hP1_expand qp.1, mul_comm (1 : ℝ), mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hpt,
        integral_finsetSum _ (fun q _ => by
          have hφH : Continuous (fun uP =>
              (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) :=
            (continuous_finsetProd _ fun m _ =>
              continuous_subCrossEntryFn heven hM2 (mkSub q m)).mul hH_cont
          have hc : Continuous (fun qp : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
              (coeff4 q.2.2.2.2 / (N : ℝ)) *
                (restKernel heven hM2 S β qp.1 qp.2 *
                  (1 * ((∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) qp.1) * H qp.1)))) :=
            continuous_const.mul (hker_cont.mul (continuous_const.mul (hφH.comp continuous_fst)))
          exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, mul_div_assoc]
      rfl
    rw [hlin]
    have hcs_idx :
        (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) * aTerm q) ^ 2 ≤
          (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2) * ∑ q : Idx4, (aTerm q) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcard_idx4 : (Fintype.card Idx4 : ℝ) = 16 * (N : ℝ) ^ 4 := by
      have hc : Fintype.card Idx4 = N * (N * (N * (N * 16))) := by
        dsimp only [Idx4]
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, Finset.card_fin]
        rfl
      rw [hc]; push_cast; ring
    have hcoeff_sum :
        (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2) ≤ 16 * (N : ℝ) ^ 2 := by
      calc (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2)
          ≤ ∑ _q : Idx4, (1 / (N : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [div_pow]
            have hc1 : (coeff4 q.2.2.2.2) ^ 2 ≤ 1 := by
              rw [← sq_abs]
              nlinarith [abs_coeff4_le_one q.2.2.2.2, abs_nonneg (coeff4 q.2.2.2.2)]
            exact div_le_div_of_nonneg_right hc1 (sq_nonneg _)
        _ = (Fintype.card Idx4 : ℝ) * (1 / (N : ℝ) ^ 2) := by simp
        _ = 16 * (N : ℝ) ^ 2 := by rw [hcard_idx4]; field_simp [hNr_ne]
    have haTerm_each : ∀ q : Idx4, (aTerm q) ^ 2 ≤ (2 * (N : ℝ)) ^ 4 * BaseB := by
      intro q
      let Jq : Finset (SubCrossEntryIdx N M L S) := Finset.univ.image (mkSub q)
      have hJq_card : Jq.card = 4 := by
        dsimp only [Jq]
        rw [Finset.card_image_of_injective _ (hmkSub_m_inj q), Finset.card_univ, Fintype.card_fin]
      have ha_eq : aTerm q =
          restPair heven hM2 S β (fun _ => 1)
            (fun uP => (∏ γ ∈ Jq, subCrossEntryFn heven hM2 γ uP) * H uP) := by
        dsimp only [aTerm, Jq]
        congr 1; funext uP; congr 1
        exact (Finset.prod_image (f := fun γ => subCrossEntryFn heven hM2 γ uP)
          (g := mkSub q) (s := Finset.univ) fun m₁ _ m₂ _ h => hmkSub_m_inj q h).symm
      rw [ha_eq]
      have hb := restPair_one_monomial_sq_le_bochner hN heven hM2 S hβ hO_zero hO_gauge hO_cont Jq
      dsimp only at hb
      rw [hJq_card] at hb
      calc (restPair heven hM2 S β (fun _ => 1)
              (fun uP => (∏ γ ∈ Jq, subCrossEntryFn heven hM2 γ uP) * H uP)) ^ 2
          ≤ Real.exp (2 * (S.card : ℝ)) * (2 * (N : ℝ)) ^ 4 *
              β ^ (N ^ 2 * S.card) *
              restPair heven hM2 S β (fun _ => 1) (fun _ => 1) *
              sliceConnectedCorrelator N L β O 1 := hb
        _ = (2 * (N : ℝ)) ^ 4 * BaseB := by dsimp only [BaseB]; ring
    have haTerm_sum :
        (∑ q : Idx4, (aTerm q) ^ 2) ≤ 256 * (N : ℝ) ^ 8 * BaseB := by
      calc (∑ q : Idx4, (aTerm q) ^ 2)
          ≤ ∑ _q : Idx4, ((2 * (N : ℝ)) ^ 4 * BaseB) :=
            Finset.sum_le_sum fun q _ => haTerm_each q
        _ = (Fintype.card Idx4 : ℝ) * ((2 * (N : ℝ)) ^ 4 * BaseB) := by simp
        _ = 256 * (N : ℝ) ^ 8 * BaseB := by rw [hcard_idx4]; ring
    have hBaseB_nn : 0 ≤ BaseB :=
      le_trans (sq_nonneg _) h1H_sq
    calc (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) * aTerm q) ^ 2
        ≤ (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2) * ∑ q : Idx4, (aTerm q) ^ 2 := hcs_idx
      _ ≤ (16 * (N : ℝ) ^ 2) * (256 * (N : ℝ) ^ 8 * BaseB) :=
          mul_le_mul hcoeff_sum haTerm_sum
            (Finset.sum_nonneg fun q _ => sq_nonneg _) (by positivity)
      _ = 4096 * (N : ℝ) ^ 10 * BaseB := by ring
  -- Average `P1 r` over `r : ι`
  have hO1_avg :
      restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP) =
        (∑ r : ι, restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) /
          (Fintype.card ι : ℝ) := by
    unfold restPair
    dsimp only
    have hker_cont := continuous_restKernel (N := N) heven hM2 S β
    have hO1_eq : ∀ uP : LinkPosSub M L → SUN N,
        O1 uP = ((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, P1 r uP := by
      intro uP
      dsimp only [O1, O, P1]
      rw [← Finset.sum_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    have hpt :
        (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1))) =
        fun q => ((Fintype.card ι : ℝ))⁻¹ *
          ∑ r : ι, restKernel heven hM2 S β q.1 q.2 * (1 * (P1 r q.1 * H q.1)) := by
      funext q
      rw [hO1_eq q.1]
      have hsum_mul :
          restKernel heven hM2 S β q.1 q.2 *
            (1 * ((((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, P1 r q.1) * H q.1)) =
          ((Fintype.card ι : ℝ))⁻¹ *
            ((∑ r : ι, P1 r q.1) * (restKernel heven hM2 S β q.1 q.2 * H q.1)) := by
        ring
      rw [hsum_mul, Finset.sum_mul]
      refine congrArg (((Fintype.card ι : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun r _ => by ring)
    rw [hpt, integral_const_mul,
      integral_finsetSum _ (fun r _ => by
        have hc : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
            restKernel heven hM2 S β q.1 q.2 * (1 * (P1 r q.1 * H q.1))) :=
          hker_cont.mul (continuous_const.mul (((hP1_cont r).mul hH_cont).comp continuous_fst))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← Finset.sum_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hO1H_sq :
      (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 ≤
        4096 * (N : ℝ) ^ 10 * BaseB := by
    rw [hO1_avg, div_pow]
    have hcs_r :
        (∑ r : ι, 1 * restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 ≤
          (∑ _r : ι, (1 : ℝ) ^ 2) *
            ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs_r
    have hsum_r :
        ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 ≤
          (Fintype.card ι : ℝ) * (4096 * (N : ℝ) ^ 10 * BaseB) := by
      calc ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2
          ≤ ∑ _r : ι, (4096 * (N : ℝ) ^ 10 * BaseB) := Finset.sum_le_sum fun r _ => hP1_bound r
        _ = (Fintype.card ι : ℝ) * (4096 * (N : ℝ) ^ 10 * BaseB) := by simp
    rw [div_le_iff₀ (sq_pos_of_pos hcard_pos)]
    calc (∑ r : ι, restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2
        ≤ (Fintype.card ι : ℝ) *
            ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 := hcs_r
      _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (4096 * (N : ℝ) ^ 10 * BaseB)) :=
          mul_le_mul_of_nonneg_left hsum_r (le_of_lt hcard_pos)
      _ = (4096 * (N : ℝ) ^ 10 * BaseB) * (Fintype.card ι : ℝ) ^ 2 := by ring
  -- Combine into `(C_O(0))²`
  have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β O 0 :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ_nn hO_zero hO_gauge hO_cont 0
  have hC0_sq_1 :
      (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
        2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 +
          2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := by
    have hle : sliceConnectedCorrelator N L β O 0 ≤
        |restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
          |restPair heven hM2 S β (fun _ => 1) H| := by
      have h1 := hloc.1
      rw [hH2_split] at h1
      have h2 :
          restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP) -
            μO * restPair heven hM2 S β (fun _ => 1) H ≤
          |restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
            |μO| * |restPair heven hM2 S β (fun _ => 1) H| := by
        rw [← abs_mul]
        exact le_trans (le_abs_self _) (abs_sub _ _)
      have h3 : |μO| * |restPair heven hM2 S β (fun _ => 1) H| ≤
          1 * |restPair heven hM2 S β (fun _ => 1) H| :=
        mul_le_mul_of_nonneg_right habs_μO (abs_nonneg _)
      linarith
    have hsq1 :
        (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
          (|restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
            |restPair heven hM2 S β (fun _ => 1) H|) ^ 2 :=
      pow_le_pow_left₀ hC0_nn hle 2
    have hsq2 :
        (|restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
          |restPair heven hM2 S β (fun _ => 1) H|) ^ 2 ≤
        2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 +
          2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := by
      have h := sq_nonneg
        (|restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| -
          |restPair heven hM2 S β (fun _ => 1) H|)
      have ha1 := sq_abs (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP))
      have ha2 := sq_abs (restPair heven hM2 S β (fun _ => 1) H)
      nlinarith
    exact le_trans hsq1 hsq2
  calc (sliceConnectedCorrelator N L β O 0) ^ 2
      ≤ 2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 +
          2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := hC0_sq_1
    _ ≤ 2 * (4096 * (N : ℝ) ^ 10 * BaseB) + 2 * BaseB := by linarith [hO1H_sq, h1H_sq]
    _ = Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) *
          β ^ (N ^ 2 * S.card) *
          restPair heven hM2 S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β O 1 := by
        dsimp only [BaseB]; ring

/-! ## Section 3: 4D Periodic Block-Link Reflection-Positivity Chessboard, Balaban Large-Field Peierls Exponential Concentration, and Polynomial / Constant Bounds on `restPair S β 1 1` -/

/-- Real Osterwalder–Seiler mid-plane reflection positivity for real continuous gauge-invariant
observables supported on `IsLinkPosHalf M`. -/
theorem wilsonExpectation_linkReflect_self_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig N L → ℝ} (hf_cont : Continuous f)
    (hf_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform g U) = f U)
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → f U₁ = f U₂) :
    0 ≤ wilsonExpectation N L β (fun U => f (linkReflectConfig U) * f U) := by
  let F : GaugeConfig N L → ℂ := fun U => (f U : ℂ)
  have hF_cont : Continuous F := Complex.continuous_ofReal.comp hf_cont
  have hpos := (wilsonExpectationC_linkReflect_pos heven hM2 hβ hF_cont
    (fun g U => congrArg Complex.ofReal (hf_gauge g U))
    (fun U₁ U₂ h => congrArg Complex.ofReal (hf_supp U₁ U₂ h))).2
  have hpt : (fun U : GaugeConfig N L => star (F (linkReflectConfig U)) * F U) =
      fun U => ((f (linkReflectConfig U) * f U : ℝ) : ℂ) := by
    funext U
    dsimp only [F]
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [hpt, wilsonExpectationC_ofReal, Complex.ofReal_re] at hpos
  exact hpos

/-- Symmetry of the mid-plane reflection bilinear pairing `⟨(f ∘ linkReflectConfig) * g⟩_β`. -/
theorem wilsonExpectation_linkReflect_symm {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (f g : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => g (linkReflectConfig U) * f U) =
      wilsonExpectation N L β (fun U => f (linkReflectConfig U) * g U) := by
  let eLR : GaugeConfig N L ≃ᵐ GaugeConfig N L :=
    { toEquiv :=
        { toFun := linkReflectConfig
          invFun := linkReflectConfig
          left_inv := linkReflectConfig_involutive
          right_inv := linkReflectConfig_involutive }
      measurable_toFun := continuous_linkReflectConfig.measurable
      measurable_invFun := continuous_linkReflectConfig.measurable }
  have hmp : MeasurePreserving eLR (configHaar N L) (configHaar N L) :=
    measurePreserving_linkReflectConfig N L
  unfold wilsonExpectation
  apply congrArg (· / partitionFunction N L β)
  rw [← hmp.integral_comp' (fun U => (f (linkReflectConfig U) * g U) * boltzmannWeight β U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (g (linkReflectConfig U) * f U) * boltzmannWeight β U =
    (f (linkReflectConfig (linkReflectConfig U)) * g (linkReflectConfig U)) *
      boltzmannWeight β (linkReflectConfig U)
  unfold boltzmannWeight
  rw [linkReflectConfig_involutive, wilsonAction_linkReflectConfig, mul_comm (f U)]

/-- **Real Mid-Plane Link-Reflection Cauchy–Schwarz Inequality**:
For `0 ≤ β` and real continuous gauge-invariant observables `f, g` supported on `IsLinkPosHalf M`,
`⟨(f ∘ Θ) * g⟩_β² ≤ ⟨(f ∘ Θ) * f⟩_β · ⟨(g ∘ Θ) * g⟩_β`. -/
theorem wilsonExpectation_linkReflect_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {f g : GaugeConfig N L → ℝ}
    (hf_cont : Continuous f)
    (hf_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U)
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → f U₁ = f U₂)
    (hg_cont : Continuous g)
    (hg_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → g U₁ = g U₂) :
    (wilsonExpectation N L β (fun U => f (linkReflectConfig U) * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => f (linkReflectConfig U) * f U) *
        wilsonExpectation N L β (fun U => g (linkReflectConfig U) * g U) := by
  set A : ℝ := wilsonExpectation N L β (fun U => f (linkReflectConfig U) * f U)
  set B : ℝ := wilsonExpectation N L β (fun U => f (linkReflectConfig U) * g U)
  set C : ℝ := wilsonExpectation N L β (fun U => g (linkReflectConfig U) * g U)
  have hA_nn : 0 ≤ A :=
    wilsonExpectation_linkReflect_self_nonneg heven hM2 hβ hf_cont hf_gauge hf_supp
  have hC_nn : 0 ≤ C :=
    wilsonExpectation_linkReflect_self_nonneg heven hM2 hβ hg_cont hg_gauge hg_supp
  have hcFF : Continuous (fun U : GaugeConfig N L => f (linkReflectConfig U) * f U) :=
    (hf_cont.comp continuous_linkReflectConfig).mul hf_cont
  have hcFG : Continuous (fun U : GaugeConfig N L => f (linkReflectConfig U) * g U) :=
    (hf_cont.comp continuous_linkReflectConfig).mul hg_cont
  have hcGF : Continuous (fun U : GaugeConfig N L => g (linkReflectConfig U) * f U) :=
    (hg_cont.comp continuous_linkReflectConfig).mul hf_cont
  have hcGG : Continuous (fun U : GaugeConfig N L => g (linkReflectConfig U) * g U) :=
    (hg_cont.comp continuous_linkReflectConfig).mul hg_cont
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    let h : GaugeConfig N L → ℝ := fun U => f U + t * g U
    have hh_nn := wilsonExpectation_linkReflect_self_nonneg heven hM2 hβ
      (f := h)
      (hf_cont.add (continuous_const.mul hg_cont))
      (fun γ U => by change f (gaugeTransform γ U) + t * g (gaugeTransform γ U) = _; rw [hf_gauge, hg_gauge])
      (fun U₁ U₂ heq => by change f U₁ + t * g U₁ = _; rw [hf_supp U₁ U₂ heq, hg_supp U₁ U₂ heq])
    let g1 : GaugeConfig N L → ℝ := fun U => f (linkReflectConfig U) * f U
    let g2 : GaugeConfig N L → ℝ := fun U => t * (f (linkReflectConfig U) * g U)
    let g3 : GaugeConfig N L → ℝ := fun U => t * (g (linkReflectConfig U) * f U)
    let g4 : GaugeConfig N L → ℝ := fun U => t ^ 2 * (g (linkReflectConfig U) * g U)
    have hpt : (fun U : GaugeConfig N L => h (linkReflectConfig U) * h U) =
        fun U => ((g1 U + g2 U) + g3 U) + g4 U := by
      funext U; dsimp only [h, g1, g2, g3, g4]; ring
    have hg12 : Continuous (fun U => g1 U + g2 U) := hcFF.add (continuous_const.mul hcFG)
    have hg123 : Continuous (fun U => (g1 U + g2 U) + g3 U) := hg12.add (continuous_const.mul hcGF)
    rw [hpt,
      wilsonExpectation_add β (f := fun U => (g1 U + g2 U) + g3 U) (g := g4)
        hg123 (continuous_const.mul hcGG),
      wilsonExpectation_add β (f := fun U => g1 U + g2 U) (g := g3)
        hg12 (continuous_const.mul hcGF),
      wilsonExpectation_add β (f := g1) (g := g2) hcFF (continuous_const.mul hcFG)] at hh_nn
    dsimp only [g1, g2, g3, g4] at hh_nn
    rw [wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      wilsonExpectation_linkReflect_symm β f g] at hh_nn
    change 0 ≤ ((A + t * B) + t * B) + t ^ 2 * C at hh_nn
    linarith
  by_cases hC0 : C = 0
  · by_cases hB0 : B = 0
    · rw [hB0, hC0]; norm_num
    · exfalso
      have h := hquad (-(A + 1) / (2 * B))
      rw [hC0, mul_zero, add_zero] at h
      have hmul : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hB0]
      linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have h := mul_nonneg (hquad (-B / C)) (le_of_lt hC_pos)
    have hsimp : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hC0]; ring
    linarith

/-- Specialization of `wilsonExpectation_linkReflect_cauchy_schwarz` to `g = 1`:
`(⟨f⟩_β)² ≤ ⟨(f ∘ linkReflectConfig) * f⟩_β`. -/
theorem wilsonExpectation_sq_le_linkReflect_mul {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig N L → ℝ}
    (hf_cont : Continuous f)
    (hf_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U)
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → f U₁ = f U₂) :
    (wilsonExpectation N L β f) ^ 2 ≤
      wilsonExpectation N L β (fun U => f (linkReflectConfig U) * f U) := by
  have hcs := wilsonExpectation_linkReflect_cauchy_schwarz heven hM2 hβ hf_cont hf_gauge hf_supp
    (g := fun _ => (1 : ℝ)) continuous_const (fun _ _ => rfl) (fun _ _ _ => rfl)
  have h1 : wilsonExpectation N L β (fun U => f (linkReflectConfig U) * 1) =
      wilsonExpectation N L β f := by
    rw [wilsonExpectation_linkReflect_symm β (fun _ => (1 : ℝ)) f]
    simp only [one_mul]
  have h2 : wilsonExpectation N L β (fun _ : GaugeConfig N L => (1 : ℝ) * 1) = 1 := by
    simp only [mul_one, wilsonExpectation_const]
  rw [h1, h2, mul_one] at hcs
  exact hcs

/-- Exponential plaquette-defect observable `exp(∑_p w(p) (1 - Re Tr(U_p) / N))`. -/
noncomputable def plaqWeightExp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) (U : GaugeConfig N L) : ℝ :=
  Real.exp (∑ p : Plaquette4D L,
    w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))

theorem plaqWeightExp_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) (U : GaugeConfig N L) :
    0 < plaqWeightExp w U :=
  Real.exp_pos _

theorem continuous_plaqWeightExp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) :
    Continuous (plaqWeightExp (N := N) w) := by
  unfold plaqWeightExp
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ => ?_)
  exact continuous_const.mul (continuous_const.sub
    ((Complex.continuous_re.comp
      (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _))

theorem wilsonExpectation_plaqWeightExp_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (w : Plaquette4D L → ℝ) :
    0 < wilsonExpectation N L β (plaqWeightExp w) := by
  have hcont : Continuous (plaqWeightExp (N := N) w) := continuous_plaqWeightExp w
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  set c₀ : ℝ := plaqWeightExp w U₀
  have hc₀_pos : 0 < c₀ := plaqWeightExp_pos w U₀
  have hc₀_eq : c₀ = wilsonExpectation N L β (fun _ => c₀) := (wilsonExpectation_const β c₀).symm
  refine lt_of_lt_of_le hc₀_pos ?_
  rw [hc₀_eq]
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  exact integral_mono
    ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hcont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right (hmin (Set.mem_univ U)) (le_of_lt (boltzmannWeight_pos β U))

theorem plaqWeightExp_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    plaqWeightExp w (gaugeTransform g U) = plaqWeightExp w U := by
  unfold plaqWeightExp
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem plaqWeightExp_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : GaugeConfig N L) :
    plaqWeightExp (fun _ : Plaquette4D L => (0 : ℝ)) U = 1 := by
  unfold plaqWeightExp
  simp

theorem plaqWeightExp_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w₁ w₂ : Plaquette4D L → ℝ) (U : GaugeConfig N L) :
    plaqWeightExp w₁ U * plaqWeightExp w₂ U = plaqWeightExp (fun p => w₁ p + w₂ p) U := by
  unfold plaqWeightExp
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

theorem plaqWeightExp_configTranslate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) (w : Plaquette4D L → ℝ) (U : GaugeConfig N L) :
    plaqWeightExp w (configTranslate z U) =
      plaqWeightExp (fun p => w ((plaquetteTranslateEquiv L z).symm p)) U := by
  unfold plaqWeightExp
  congr 1
  simp_rw [plaquetteHolonomy_configTranslate]
  exact Fintype.sum_equiv (plaquetteTranslateEquiv L z) _ _ fun p => by
    rw [Equiv.symm_apply_apply]

theorem plaqWeightExp_linkReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) (U : GaugeConfig N L) :
    plaqWeightExp w (linkReflectConfig U) =
      plaqWeightExp (fun p => w (linkReflectPlaquette p)) U := by
  let eRefl : Plaquette4D L ≃ Plaquette4D L :=
    { toFun := linkReflectPlaquette
      invFun := linkReflectPlaquette
      left_inv := linkReflectPlaquette_involutive
      right_inv := linkReflectPlaquette_involutive }
  unfold plaqWeightExp
  congr 1
  simp_rw [plaquetteHolonomy_linkReflectConfig_re_trace]
  exact Fintype.sum_equiv eRefl _ _ fun p => by
    simp only [eRefl, Equiv.coe_fn_mk, linkReflectPlaquette_involutive]

theorem plaqWeightExp_pullPermute {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (w : Plaquette4D L → ℝ)
    (U' : GaugeConfig N (permuteDim σ L)) :
    plaqWeightExp w (pullPermute N L σ U') =
      plaqWeightExp (fun p' => w ((permutePlaquetteEquiv σ L).symm p')) U' := by
  unfold plaqWeightExp
  congr 1
  simp_rw [re_trace_plaquetteHolonomy_pullPermute σ U']
  exact Fintype.sum_equiv (permutePlaquetteEquiv σ L) _ _ fun p => by
    rw [Equiv.symm_apply_apply]

private theorem zmod_val_add_nat_of_lt {n : ℕ} [NeZero n] (a : ZMod n) (k : ℕ)
    (hlt : a.val + k < n) :
    (a + (k : ZMod n)).val = a.val + k := by
  set r : ℕ := a.val
  have hr : ((r : ZMod n)) = a := ZMod.natCast_zmod_val a
  rw [← hr, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt]

theorem plaqWeightExp_congr_linkPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {w : Plaquette4D L → ℝ}
    (hw_supp : ∀ p : Plaquette4D L, w p ≠ 0 → IsLinkPosPlaquette M p)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) :
    plaqWeightExp w U₁ = plaqWeightExp w U₂ := by
  unfold plaqWeightExp
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hwp : w p = 0
  · simp [hwp]
  · have hp := hw_supp p hwp
    rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
    unfold IsLinkPosPlaquette at hp
    dsimp only at hp
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    have hhol : plaquetteHolonomy U₁ ⟨(x, μ, ν), hlt⟩ =
        plaquetteHolonomy U₂ ⟨(x, μ, ν), hlt⟩ := by
      unfold plaquetteHolonomy
      dsimp only
      by_cases hμ : μ = 0
      · subst hμ
        simp only [↓reduceIte] at hp
        have h1 : U₁ (x, 0) = U₂ (x, 0) :=
          heq (x, 0) (by unfold IsLinkPosHalf; simp [hp])
        have h2 : U₁ (shiftSite x 0, ν) = U₂ (shiftSite x 0, ν) := by
          refine heq (shiftSite x 0, ν) ?_
          unfold IsLinkPosHalf
          simp only [hν, ↓reduceIte, shiftSite, Function.update_self]
          have hval : (x 0 + ((1 : ℕ) : ZMod (L 0))).val = (x 0).val + 1 :=
            zmod_val_add_nat_of_lt (x 0) 1 (by omega)
          rw [Nat.cast_one] at hval
          rw [hval]; omega
        have h3 : U₁ (shiftSite x ν, 0) = U₂ (shiftSite x ν, 0) := by
          refine heq (shiftSite x ν, 0) ?_
          unfold IsLinkPosHalf
          simp [shiftSite, Function.update_of_ne (Ne.symm hν), hp]
        have h4 : U₁ (x, ν) = U₂ (x, ν) := by
          refine heq (x, ν) ?_
          unfold IsLinkPosHalf
          simp only [hν, ↓reduceIte]; omega
        rw [h1, h2, h3, h4]
      · simp only [hμ, ↓reduceIte] at hp
        have h1 : U₁ (x, μ) = U₂ (x, μ) :=
          heq (x, μ) (by unfold IsLinkPosHalf; simp [hμ, hp])
        have h2 : U₁ (shiftSite x μ, ν) = U₂ (shiftSite x μ, ν) :=
          heq (shiftSite x μ, ν) (by
            unfold IsLinkPosHalf
            simp [hν, shiftSite, Function.update_of_ne (Ne.symm hμ), hp])
        have h3 : U₁ (shiftSite x ν, μ) = U₂ (shiftSite x ν, μ) :=
          heq (shiftSite x ν, μ) (by
            unfold IsLinkPosHalf
            simp [hμ, shiftSite, Function.update_of_ne (Ne.symm hν), hp])
        have h4 : U₁ (x, ν) = U₂ (x, ν) :=
          heq (x, ν) (by unfold IsLinkPosHalf; simp [hν, hp])
        rw [h1, h2, h3, h4]
    rw [hhol]

/-- Temporal shift equivalence on `Plaquette4D L` along axis `0`. -/
def timeShiftPlaq {L : Fin 4 → ℕ} (τ : ZMod (L 0)) : Plaquette4D L ≃ Plaquette4D L :=
  plaquetteTranslateEquiv L (Function.update 0 0 τ)

private theorem timeShiftPlaq_time {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (p : Plaquette4D L) :
    (timeShiftPlaq τ p).1.1 0 = p.1.1 0 + τ := by
  change siteTranslate (Function.update 0 0 τ) p.1.1 0 = p.1.1 0 + τ
  simp [siteTranslate]

private theorem timeShiftPlaq_orth {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (p : Plaquette4D L)
    {ν : Fin 4} (hν : ν ≠ 0) :
    (timeShiftPlaq τ p).1.1 ν = p.1.1 ν := by
  change siteTranslate (Function.update 0 0 τ) p.1.1 ν = p.1.1 ν
  simp [siteTranslate, Function.update_of_ne hν]

private theorem timeShiftPlaq_symm_apply {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (p : Plaquette4D L) :
    (timeShiftPlaq τ).symm p = timeShiftPlaq (-τ) p := by
  rcases p with ⟨⟨x, q⟩, hlt⟩
  ext1
  refine Prod.ext ?_ rfl
  funext ν
  by_cases hν : ν = 0
  · subst hν; simp [timeShiftPlaq, plaquetteTranslateEquiv, siteTranslate]
  · simp [timeShiftPlaq, plaquetteTranslateEquiv, siteTranslate, Function.update_of_ne hν]

private theorem timeShiftPlaq_trans_apply {L : Fin 4 → ℕ}
    (τ₁ τ₂ : ZMod (L 0)) (p : Plaquette4D L) :
    timeShiftPlaq τ₁ (timeShiftPlaq τ₂ p) = timeShiftPlaq (τ₁ + τ₂) p := by
  rcases p with ⟨⟨x, q⟩, hlt⟩
  ext1
  refine Prod.ext ?_ rfl
  funext ν
  by_cases hν : ν = 0
  · subst hν; simp [timeShiftPlaq, plaquetteTranslateEquiv, siteTranslate]; ring
  · simp [timeShiftPlaq, plaquetteTranslateEquiv, siteTranslate, Function.update_of_ne hν]

private theorem linkReflectPlaquette_timeShiftPlaq {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (p : Plaquette4D L) :
    linkReflectPlaquette (timeShiftPlaq τ p) = timeShiftPlaq (-τ) (linkReflectPlaquette p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst hμ
    rw [linkReflectPlaquette_apply, linkReflectPlaquette_apply]
    have h1 : (timeShiftPlaq τ ⟨(x, 0, ν), hlt⟩).1.2.1 = 0 := rfl
    simp only [h1, ↓reduceIte]
    ext1
    refine Prod.ext ?_ rfl
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [timeShiftPlaq, plaquetteTranslateEquiv, Equiv.coe_fn_mk, siteReflect,
        siteTranslate, Function.update_self]
      ring
    · simp [timeShiftPlaq, plaquetteTranslateEquiv, siteReflect, siteTranslate,
        Function.update_of_ne hρ]
  · rw [linkReflectPlaquette_apply, linkReflectPlaquette_apply]
    have h1 : (timeShiftPlaq τ ⟨(x, μ, ν), hlt⟩).1.2.1 = μ := rfl
    simp only [h1, hμ, ↓reduceIte]
    ext1
    refine Prod.ext ?_ rfl
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [timeShiftPlaq, plaquetteTranslateEquiv, Equiv.coe_fn_mk, linkReflectSite,
        timeShiftSite, siteReflect, siteTranslate, Function.update_self]
      ring
    · simp [timeShiftPlaq, plaquetteTranslateEquiv, linkReflectSite, timeShiftSite, siteReflect,
        siteTranslate, Function.update_of_ne hρ]

/-- Discrete midpoint log-convexity inequality: if `E 0 = 1`, `E m > 0`, and
`(E (a + c))² ≤ E (2 * a) * E (2 * c)` for all `0 ≤ a, c ≤ K` (`1 ≤ K`), then
`(E 1)^{2 K} ≤ E (2 * K)` for every `K ≥ 1` (odd or even). -/
private theorem pow_le_of_even_midpoint_sq_le {K : ℕ} (hK : 1 ≤ K)
    (E : ℕ → ℝ) (hE0 : E 0 = 1) (hE_pos : ∀ m, 0 < E m)
    (hmid : ∀ a c : ℕ, a ≤ K → c ≤ K → (E (a + c)) ^ 2 ≤ E (2 * a) * E (2 * c)) :
    (E 1) ^ (2 * K) ≤ E (2 * K) := by
  have hadj : ∀ m : ℕ, 1 ≤ m → m < K →
      (E (2 * m)) ^ (m + 1) ≤ (E (2 * (m + 1))) ^ m := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m' ih =>
        intro _ hm'K
        rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
        · have h02 := hmid 0 2 (Nat.zero_le K) (by omega)
          simp only [zero_add, mul_zero, hE0, one_mul, pow_one] at h02 ⊢
          exact h02
        · have hprev := ih hm'_pos (by omega)
          have hstep := hmid m' (m' + 2) (by omega) (by omega)
          have hsum_eq : m' + (m' + 2) = 2 * (m' + 1) := by omega
          rw [hsum_eq] at hstep
          have hpow := pow_le_pow_left₀ (sq_nonneg _) hstep (m' + 1)
          rw [← pow_mul, mul_pow] at hpow
          have hrhs :
              (E (2 * m')) ^ (m' + 1) * (E (2 * (m' + 2))) ^ (m' + 1) ≤
                (E (2 * (m' + 1))) ^ m' * (E (2 * (m' + 2))) ^ (m' + 1) :=
            mul_le_mul_of_nonneg_right hprev (le_of_lt (pow_pos (hE_pos _) _))
          have hcomb := le_trans hpow hrhs
          have hpowL :
              (E (2 * (m' + 1))) ^ (2 * (m' + 1)) =
                (E (2 * (m' + 1))) ^ m' * (E (2 * (m' + 1))) ^ (m' + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hpowL] at hcomb
          exact le_of_mul_le_mul_left hcomb (pow_pos (hE_pos _) m')
  have heven_pow : ∀ m : ℕ, 1 ≤ m → m ≤ K → (E 2) ^ m ≤ E (2 * m) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m' ih =>
        intro _ hm'K
        rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
        · simp
        · have h1 := ih hm'_pos (by omega)
          have h2 := hadj m' hm'_pos (by omega)
          have hpow1 : (((E 2) ^ (m' + 1)) ^ m') ≤ (E (2 * (m' + 1))) ^ m' := by
            calc (((E 2) ^ (m' + 1)) ^ m')
                = ((E 2) ^ m') ^ (m' + 1) := by rw [← pow_mul, mul_comm, pow_mul]
              _ ≤ (E (2 * m')) ^ (m' + 1) :=
                  pow_le_pow_left₀ (le_of_lt (pow_pos (hE_pos 2) m')) h1 (m' + 1)
              _ ≤ (E (2 * (m' + 1))) ^ m' := h2
          by_contra hlt
          have hlt' : E (2 * (m' + 1)) < (E 2) ^ (m' + 1) := lt_of_not_ge hlt
          have hpow_gt : (E (2 * (m' + 1))) ^ m' < ((E 2) ^ (m' + 1)) ^ m' :=
            pow_lt_pow_left₀ hlt' (le_of_lt (hE_pos _)) (by omega)
          linarith
  have h12 : (E 1) ^ 2 ≤ E 2 := by
    have h01 := hmid 0 1 (Nat.zero_le K) hK
    simpa only [zero_add, mul_zero, hE0, one_mul, mul_one] using h01
  calc (E 1) ^ (2 * K)
      = ((E 1) ^ 2) ^ K := pow_mul (E 1) 2 K
    _ ≤ (E 2) ^ K := pow_le_pow_left₀ (sq_nonneg _) h12 K
    _ ≤ E (2 * K) := heven_pow K hK le_rfl

/-- Plaquette block-support predicate along spacetime axis `μ` of side length `b`. -/
def IsAxisBlockPlaquette {L : Fin 4 → ℕ} (μ : Fin 4) (b : ℕ) (p : Plaquette4D L) : Prop :=
  if p.1.2.1 = μ ∨ p.1.2.2 = μ then (p.1.1 μ).val + 1 < b else (p.1.1 μ).val < b

theorem isAxisBlockPlaquette_permutePlaquetteEquiv {L : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (ν' : Fin 4) (b : ℕ) (p : Plaquette4D L) :
    IsAxisBlockPlaquette ν' b (permutePlaquetteEquiv σ L p) ↔
      IsAxisBlockPlaquette (σ.symm ν') b p := by
  unfold IsAxisBlockPlaquette
  have hval : ((permutePlaquetteEquiv σ L p).1.1 ν').val = (p.1.1 (σ.symm ν')).val := rfl
  have hdir :
      ((permutePlaquetteEquiv σ L p).1.2.1 = ν' ∨ (permutePlaquetteEquiv σ L p).1.2.2 = ν') ↔
        (p.1.2.1 = σ.symm ν' ∨ p.1.2.2 = σ.symm ν') := by
    have hne : σ p.1.2.1 ≠ σ p.1.2.2 := fun h => ne_of_lt p.2 (σ.injective h)
    have heq1 : (σ p.1.2.1 = ν' ∨ σ p.1.2.2 = ν') ↔
        (p.1.2.1 = σ.symm ν' ∨ p.1.2.2 = σ.symm ν') := by
      constructor
      · rintro (h | h)
        · left; rw [← h, σ.symm_apply_apply]
        · right; rw [← h, σ.symm_apply_apply]
      · rintro (h | h)
        · left; rw [h, σ.apply_symm_apply]
        · right; rw [h, σ.apply_symm_apply]
    rw [← heq1]
    change (min (σ p.1.2.1) (σ p.1.2.2) = ν' ∨ max (σ p.1.2.1) (σ p.1.2.2) = ν') ↔ _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), or_comm]
  rw [hval]
  by_cases h : p.1.2.1 = σ.symm ν' ∨ p.1.2.2 = σ.symm ν'
  · have h' := hdir.mpr h; simp only [h, h', ↓reduceIte]
  · have h' := mt hdir.mp h; simp only [h, h', ↓reduceIte]

/-- Asymmetric-to-symmetric 1D reflection doubling step along axis `0`:
any plaquette weight `w` supported on `IsAxisBlockPlaquette 0 b` (`1 ≤ b ≤ M`, `L 0 = 2 * M`,
`2 ≤ M`) with `0 ≤ w p ≤ γ` produces a reflection-invariant 2-copy weight `W₁` supported on the
centered `2 b`-window around `x_0 = 1 / 2` satisfying `(⟨plaqWeightExp w⟩_β)² ≤ ⟨plaqWeightExp W₁⟩_β`
and `0 ≤ W₁ p ≤ γ`. -/
private theorem plaqWeightExp_symm_double_axis0 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {M b : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (_hb1 : 1 ≤ b) (hbM : b ≤ M)
    {β γ : ℝ} (hβ : 0 ≤ β)
    (w : Plaquette4D L → ℝ)
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ γ)
    (hw_supp : ∀ p, w p ≠ 0 → IsAxisBlockPlaquette 0 b p) :
    ∃ (w₁ W₁ : Plaquette4D L → ℝ),
      (∀ q, W₁ q = w₁ q + w₁ (linkReflectPlaquette q)) ∧
      (∀ q, W₁ (linkReflectPlaquette q) = W₁ q) ∧
      (wilsonExpectation N L β (plaqWeightExp w)) ^ 2 ≤
        wilsonExpectation N L β (plaqWeightExp W₁) ∧
      (∀ p, 0 ≤ W₁ p) ∧
      (∀ p, W₁ p ≤ γ) ∧
      (∀ p, w₁ p ≠ 0 →
        if p.1.2.1 = 0 then 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < b
        else 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ b) ∧
      (∀ p, W₁ p ≠ 0 → ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν) := by
  let w₁ : Plaquette4D L → ℝ := fun p => w (timeShiftPlaq (-1) p)
  have hw₁_nn : ∀ p, 0 ≤ w₁ p := fun p => hw_nn _
  have hw₁_le : ∀ p, w₁ p ≤ γ := fun p => hw_le _
  have hw₁_exp : wilsonExpectation N L β (plaqWeightExp w₁) =
      wilsonExpectation N L β (plaqWeightExp w) := by
    have htr := wilsonExpectation_configTranslate (N := N) (L := L)
      (Function.update 0 0 (1 : ZMod (L 0))) β (plaqWeightExp w)
    have hpt : (fun U : GaugeConfig N L =>
        plaqWeightExp w (configTranslate (Function.update 0 0 (1 : ZMod (L 0))) U)) =
        plaqWeightExp w₁ := by
      funext U
      rw [plaqWeightExp_configTranslate]
      congr 1; funext p
      change w ((timeShiftPlaq 1).symm p) = w (timeShiftPlaq (-1) p)
      rw [timeShiftPlaq_symm_apply]
    rw [← hpt, htr]
  have hw₁_range : ∀ p : Plaquette4D L, w₁ p ≠ 0 →
      (if p.1.2.1 = 0 then 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < b
       else 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ b) ∧
      ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν := by
    intro p hwp
    let p₀ : Plaquette4D L := timeShiftPlaq (-1) p
    have hp₀_nz : w p₀ ≠ 0 := hwp
    have hp₀_blk := hw_supp p₀ hp₀_nz
    have hp_dir : p.1.2 = p₀.1.2 := rfl
    have hp_orth : ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν := fun ν hν =>
      (timeShiftPlaq_orth (-1) p hν).symm
    have hp_time : p.1.1 0 = p₀.1.1 0 + ((1 : ℕ) : ZMod (L 0)) := by
      have ht := timeShiftPlaq_time (-1) p
      change p₀.1.1 0 = p.1.1 0 + (-1) at ht
      rw [ht, Nat.cast_one]; ring
    have hp2_ne0 : p₀.1.2.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p₀.2)
    refine ⟨?_, ⟨p₀, hp₀_nz, hp_dir, hp_orth⟩⟩
    unfold IsAxisBlockPlaquette at hp₀_blk
    by_cases hμ0 : p.1.2.1 = 0
    · have hp₀_μ0 : p₀.1.2.1 = 0 := hμ0
      simp only [hμ0, hp₀_μ0, true_or, ↓reduceIte] at hp₀_blk ⊢
      have hval : (p.1.1 0).val = (p₀.1.1 0).val + 1 := by
        rw [hp_time]; exact zmod_val_add_nat_of_lt (p₀.1.1 0) 1 (by omega)
      omega
    · have hp₀_μ0 : p₀.1.2.1 ≠ 0 := hμ0
      have hnot : ¬(p₀.1.2.1 = 0 ∨ p₀.1.2.2 = 0) := by
        rintro (h1 | h2); exact hp₀_μ0 h1; exact hp2_ne0 h2
      simp only [hμ0, hnot, ↓reduceIte] at hp₀_blk ⊢
      have hval : (p.1.1 0).val = (p₀.1.1 0).val + 1 := by
        rw [hp_time]; exact zmod_val_add_nat_of_lt (p₀.1.1 0) 1 (by omega)
      omega
  have hw₁_posPlaq : ∀ p : Plaquette4D L, w₁ p ≠ 0 → IsLinkPosPlaquette M p := by
    intro p hwp
    have hr := (hw₁_range p hwp).1
    unfold IsLinkPosPlaquette
    by_cases hμ0 : p.1.2.1 = 0 <;> simp only [hμ0, ↓reduceIte] at hr ⊢ <;> omega
  let W₁ : Plaquette4D L → ℝ := fun p => w₁ p + w₁ (linkReflectPlaquette p)
  have hW₁_symm : ∀ p, W₁ (linkReflectPlaquette p) = W₁ p := fun p => by
    dsimp only [W₁]; rw [linkReflectPlaquette_involutive, add_comm]
  have hW₁_sq :
      (wilsonExpectation N L β (plaqWeightExp w)) ^ 2 ≤
        wilsonExpectation N L β (plaqWeightExp W₁) := by
    rw [← hw₁_exp]
    have hcs := wilsonExpectation_sq_le_linkReflect_mul (N := N) heven hM2 hβ
      (f := plaqWeightExp w₁)
      (continuous_plaqWeightExp w₁) (plaqWeightExp_gaugeTransform w₁)
      (fun U₁ U₂ heq => plaqWeightExp_congr_linkPosHalf heven hM2 hw₁_posPlaq heq)
    have hpt : (fun U : GaugeConfig N L =>
        plaqWeightExp w₁ (linkReflectConfig U) * plaqWeightExp w₁ U) =
        plaqWeightExp W₁ := by
      funext U
      rw [plaqWeightExp_linkReflectConfig, plaqWeightExp_mul]
      congr 1; funext p; dsimp only [W₁]; ring
    rwa [hpt] at hcs
  have hW₁_disj : ∀ p : Plaquette4D L, ¬(w₁ p ≠ 0 ∧ w₁ (linkReflectPlaquette p) ≠ 0) := by
    rintro p ⟨h1, h2⟩
    have hr1 := (hw₁_range p h1).1
    have hr2 := (hw₁_range (linkReflectPlaquette p) h2).1
    set t : ℕ := (p.1.1 0).val
    have ht_cast : ((t : ZMod (L 0))) = p.1.1 0 := ZMod.natCast_zmod_val (p.1.1 0)
    by_cases hμ0 : p.1.2.1 = 0
    · have hrp_μ0 : (linkReflectPlaquette p).1.2.1 = 0 := by
        rw [linkReflectPlaquette_apply]; simp only [hμ0, ↓reduceIte]
      simp only [hμ0, hrp_μ0, ↓reduceIte] at hr1 hr2
      have hrp_t : (linkReflectPlaquette p).1.1 0 = (((L 0 - t : ℕ) : ZMod (L 0))) := by
        rw [linkReflectPlaquette_apply]; simp only [hμ0, ↓reduceIte]
        change -(p.1.1 0) = _
        rw [← ht_cast, Nat.cast_sub (by omega : t ≤ L 0), ZMod.natCast_self, zero_sub]
      have hrp_val : ((linkReflectPlaquette p).1.1 0).val = L 0 - t := by
        rw [hrp_t, ZMod.val_natCast_of_lt (by omega)]
      omega
    · have hrp_μ0 : (linkReflectPlaquette p).1.2.1 ≠ 0 := by
        rw [linkReflectPlaquette_apply]; simp only [hμ0, ↓reduceIte]; exact hμ0
      simp only [hμ0, hrp_μ0, ↓reduceIte] at hr1 hr2
      by_cases ht1 : t = 1
      · have hrp_t : (linkReflectPlaquette p).1.1 0 = 0 := by
          rw [linkReflectPlaquette_apply]; simp only [hμ0, ↓reduceIte]
          change (timeShiftSite 1 (siteReflect p.1.1)) 0 = 0
          simp only [timeShiftSite, siteReflect, Function.update_self]
          rw [← ht_cast, ht1]; norm_num
        rw [hrp_t, ZMod.val_zero] at hr2
        omega
      · have hrp_t : (linkReflectPlaquette p).1.1 0 = (((L 0 + 1 - t : ℕ) : ZMod (L 0))) := by
          rw [linkReflectPlaquette_apply]; simp only [hμ0, ↓reduceIte]
          change (timeShiftSite 1 (siteReflect p.1.1)) 0 = _
          simp only [timeShiftSite, siteReflect, Function.update_self]
          rw [← ht_cast, Nat.cast_sub (by omega : t ≤ L 0 + 1), Nat.cast_add,
            ZMod.natCast_self, zero_add, Nat.cast_one]
          ring
        have hrp_val : ((linkReflectPlaquette p).1.1 0).val = L 0 + 1 - t := by
          rw [hrp_t, ZMod.val_natCast_of_lt (by omega)]
        omega
  have hW₁_nn : ∀ p, 0 ≤ W₁ p := fun p => add_nonneg (hw₁_nn p) (hw₁_nn _)
  have hW₁_le : ∀ p, W₁ p ≤ γ := by
    intro p
    dsimp only [W₁]
    by_cases h1 : w₁ p = 0
    · rw [h1, zero_add]; exact hw₁_le _
    · have h2 : w₁ (linkReflectPlaquette p) = 0 :=
        by_contra fun h2 => hW₁_disj p ⟨h1, h2⟩
      rw [h2, add_zero]; exact hw₁_le p
  have hW₁_anc : ∀ p, W₁ p ≠ 0 →
      ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν := by
    intro p hWp
    have hor : w₁ p ≠ 0 ∨ w₁ (linkReflectPlaquette p) ≠ 0 := by
      by_cases h1 : w₁ p = 0
      · right; intro h2; exact hWp (by dsimp [W₁]; rw [h1, h2, add_zero])
      · exact Or.inl h1
    rcases hor with h1 | h2
    · exact (hw₁_range p h1).2
    · rcases (hw₁_range (linkReflectPlaquette p) h2).2 with ⟨p₀, hp₀, hdir, horth⟩
      refine ⟨p₀, hp₀, ?_, fun ν hν => ?_⟩
      · rw [← hdir]
        rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
        by_cases hμ0 : μ = 0
        · subst hμ0; rw [linkReflectPlaquette_apply]; simp
        · rw [linkReflectPlaquette_apply]; simp [hμ0]
      · rw [← horth ν hν]
        by_cases hμ0 : p.1.2.1 = 0
        · rw [linkReflectPlaquette_apply]; simp [hμ0, siteReflect, Function.update_of_ne hν]
        · rw [linkReflectPlaquette_apply]
          simp [hμ0, linkReflectSite, timeShiftSite, siteReflect, Function.update_of_ne hν]
  exact ⟨w₁, W₁, fun _ => rfl, hW₁_symm, hW₁_sq, hW₁_nn, hW₁_le,
    fun p h => (hw₁_range p h).1, hW₁_anc⟩

/-- Symmetric `2 * K`-step midpoint-convexity replication along axis `0` when `2 * b ≤ M`. -/
private theorem plaqWeightExp_symm_replicate_axis0 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {M b : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hb1 : 1 ≤ b) (h2b_le_M : 2 * b ≤ M)
    {β γ : ℝ} (hβ : 0 ≤ β)
    (w w₁ W₁ : Plaquette4D L → ℝ)
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ γ)
    (hW₁_def : ∀ q, W₁ q = w₁ q + w₁ (linkReflectPlaquette q))
    (hW₁_symm : ∀ q, W₁ (linkReflectPlaquette q) = W₁ q)
    (hW₁_sq : (wilsonExpectation N L β (plaqWeightExp w)) ^ 2 ≤
      wilsonExpectation N L β (plaqWeightExp W₁))
    (hW₁_nn : ∀ p, 0 ≤ W₁ p) (hW₁_le : ∀ p, W₁ p ≤ γ)
    (hw₁_win : ∀ p, w₁ p ≠ 0 →
      if p.1.2.1 = 0 then 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < b
      else 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ b)
    (hW₁_anc : ∀ p, W₁ p ≠ 0 →
      ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν) :
    ∃ (q : ℕ) (w' : Plaquette4D L → ℝ),
      1 ≤ q ∧
      ((2 : ℝ) / (4 * (b : ℝ) - 1)) * (L 0 : ℝ) ≤ (q : ℝ) ∧
      (wilsonExpectation N L β (plaqWeightExp w)) ^ q ≤
        wilsonExpectation N L β (plaqWeightExp w') ∧
      (∀ p, 0 ≤ w' p) ∧
      (∀ p, w' p ≤ γ) ∧
      (∀ p, w' p ≠ 0 → ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν) := by
  have h4b1_pos : (0 : ℝ) < 4 * (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    linarith
  let d : ℕ := 2 * b
  have hd_def : d = 2 * b := rfl
  let K : ℕ := M / d
  have hd_pos : 0 < d := by omega
  have hK1 : 1 ≤ K := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  have hdK_le_M : d * K ≤ M := Nat.mul_div_le M d
  let w₂ : Plaquette4D L → ℝ := fun p => W₁ (timeShiftPlaq (-((b : ℕ) : ZMod (L 0))) p)
  have hw₂_nn : ∀ p, 0 ≤ w₂ p := fun p => hW₁_nn _
  have hw₂_le : ∀ p, w₂ p ≤ γ := fun p => hW₁_le _
  have hw₂_refl : ∀ q : Plaquette4D L,
      w₂ (linkReflectPlaquette q) = w₂ (timeShiftPlaq ((d : ℕ) : ZMod (L 0)) q) := by
    intro q
    dsimp only [w₂, d]
    rw [← linkReflectPlaquette_timeShiftPlaq ((b : ℕ) : ZMod (L 0)) q,
      hW₁_symm, timeShiftPlaq_trans_apply]
    congr 2
    push_cast; ring_nf
  have hw₂_range : ∀ p : Plaquette4D L, w₂ p ≠ 0 →
      (if p.1.2.1 = 0 then 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < d
       else 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ d) ∧
      ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν := by
    intro p hwp
    let q : Plaquette4D L := timeShiftPlaq (-((b : ℕ) : ZMod (L 0))) p
    have hWq : W₁ q ≠ 0 := hwp
    rcases hW₁_anc q hWq with ⟨p₀, hp₀, hdir_q, horth_q⟩
    have hp_q_dir : p.1.2 = q.1.2 := rfl
    have hp_q_orth : ∀ ν, ν ≠ 0 → p.1.1 ν = q.1.1 ν := fun ν hν =>
      (timeShiftPlaq_orth (-((b : ℕ) : ZMod (L 0))) p hν).symm
    have hp_q_time : p.1.1 0 = q.1.1 0 + ((b : ℕ) : ZMod (L 0)) := by
      have ht := timeShiftPlaq_time (-((b : ℕ) : ZMod (L 0))) p
      change q.1.1 0 = p.1.1 0 + (-((b : ℕ) : ZMod (L 0))) at ht
      rw [ht]; ring
    refine ⟨?_, ⟨p₀, hp₀, hp_q_dir.trans hdir_q, fun ν hν => (hp_q_orth ν hν).trans (horth_q ν hν)⟩⟩
    have hor : w₁ q ≠ 0 ∨ w₁ (linkReflectPlaquette q) ≠ 0 := by
      by_cases h1 : w₁ q = 0
      · right; intro h2; exact hWq (by rw [hW₁_def, h1, h2, add_zero])
      · exact Or.inl h1
    rcases hor with h1 | h2
    · have hr1 := hw₁_win q h1
      by_cases hμ0 : p.1.2.1 = 0
      · have hq_μ0 : q.1.2.1 = 0 := hμ0
        simp only [hμ0, hq_μ0, ↓reduceIte] at hr1 ⊢
        have hval : (p.1.1 0).val = (q.1.1 0).val + b := by
          rw [hp_q_time]; exact zmod_val_add_nat_of_lt (q.1.1 0) b (by omega)
        omega
      · have hq_μ0 : q.1.2.1 ≠ 0 := hμ0
        simp only [hμ0, hq_μ0, ↓reduceIte] at hr1 ⊢
        have hval : (p.1.1 0).val = (q.1.1 0).val + b := by
          rw [hp_q_time]; exact zmod_val_add_nat_of_lt (q.1.1 0) b (by omega)
        omega
    · have hr2 := hw₁_win (linkReflectPlaquette q) h2
      set r : ℕ := ((linkReflectPlaquette q).1.1 0).val
      have hr_cast : ((r : ZMod (L 0))) = (linkReflectPlaquette q).1.1 0 :=
        ZMod.natCast_zmod_val _
      by_cases hμ0 : p.1.2.1 = 0
      · have hq_μ0 : q.1.2.1 = 0 := hμ0
        have hrq_μ0 : (linkReflectPlaquette q).1.2.1 = 0 := by
          rw [linkReflectPlaquette_apply]; simp only [hq_μ0, ↓reduceIte]
        simp only [hμ0, hrq_μ0, ↓reduceIte] at hr2 ⊢
        have hq_time : q.1.1 0 = -((r : ZMod (L 0))) := by
          have hinv := linkReflectPlaquette_involutive q
          have h0 : (linkReflectPlaquette (linkReflectPlaquette q)).1.1 0 =
              -((linkReflectPlaquette q).1.1 0) := by
            rw [linkReflectPlaquette_apply]; simp only [hrq_μ0, ↓reduceIte]; rfl
          rw [hinv] at h0; rw [h0, ← hr_cast]
        have hp_eq : p.1.1 0 = (((b - r : ℕ) : ZMod (L 0))) := by
          rw [hp_q_time, hq_time, Nat.cast_sub (by omega : r ≤ b)]
          ring
        have hval : (p.1.1 0).val = b - r := by
          rw [hp_eq, ZMod.val_natCast_of_lt (by omega)]
        omega
      · have hq_μ0 : q.1.2.1 ≠ 0 := hμ0
        have hrq_μ0 : (linkReflectPlaquette q).1.2.1 ≠ 0 := by
          rw [linkReflectPlaquette_apply]; simp only [hq_μ0, ↓reduceIte]; exact hq_μ0
        simp only [hμ0, hrq_μ0, ↓reduceIte] at hr2 ⊢
        have hq_time : q.1.1 0 = 1 - ((r : ZMod (L 0))) := by
          have hinv := linkReflectPlaquette_involutive q
          have h0 : (linkReflectPlaquette (linkReflectPlaquette q)).1.1 0 =
              1 - ((linkReflectPlaquette q).1.1 0) := by
            rw [linkReflectPlaquette_apply]; simp only [hrq_μ0, ↓reduceIte]
            change (timeShiftSite 1 (siteReflect (linkReflectPlaquette q).1.1)) 0 = _
            simp only [timeShiftSite, siteReflect, Function.update_self]; ring
          rw [hinv] at h0; rw [h0, ← hr_cast]
        have hp_eq : p.1.1 0 = (((b + 1 - r : ℕ) : ZMod (L 0))) := by
          rw [hp_q_time, hq_time, Nat.cast_sub (by omega : r ≤ b + 1), Nat.cast_add,
            Nat.cast_one]
          ring
        have hval : (p.1.1 0).val = b + 1 - r := by
          rw [hp_eq, ZMod.val_natCast_of_lt (by omega)]
        omega
  let wCopy : ℕ → Plaquette4D L → ℝ := fun i p =>
    w₂ (timeShiftPlaq (-((d * i : ℕ) : ZMod (L 0))) p)
  let Wsum : ℕ → Plaquette4D L → ℝ := fun m p =>
    ∑ i ∈ Finset.range m, wCopy i p
  let E : ℕ → ℝ := fun m => wilsonExpectation N L β (plaqWeightExp (Wsum m))
  have hE0 : E 0 = 1 := by
    dsimp only [E, Wsum]
    have h0 : (fun p : Plaquette4D L => ∑ i ∈ Finset.range 0, wCopy i p) = fun _ => 0 := by
      funext p; simp
    rw [h0]
    have h1 : plaqWeightExp (N := N) (fun _ : Plaquette4D L => (0 : ℝ)) = fun _ => 1 := by
      funext U; exact plaqWeightExp_zero U
    rw [h1, wilsonExpectation_const]
  have hE1 : E 1 = wilsonExpectation N L β (plaqWeightExp W₁) := by
    dsimp only [E, Wsum, wCopy, w₂]
    have h1 : (fun p : Plaquette4D L =>
        ∑ i ∈ Finset.range 1, W₁ (timeShiftPlaq (-((b : ℕ) : ZMod (L 0)))
          (timeShiftPlaq (-((d * i : ℕ) : ZMod (L 0))) p))) =
        fun p => W₁ ((plaquetteTranslateEquiv L (Function.update 0 0 ((b : ℕ) : ZMod (L 0)))).symm p) := by
      funext p
      rw [Finset.sum_range_one, mul_zero, Nat.cast_zero, neg_zero]
      have hid : timeShiftPlaq (0 : ZMod (L 0)) p = p := by
        rcases p with ⟨⟨x, q⟩, hlt⟩
        ext1; refine Prod.ext ?_ rfl; funext ν
        by_cases hν : ν = 0
        · subst hν; simp [timeShiftPlaq, plaquetteTranslateEquiv, siteTranslate]
        · simp [timeShiftPlaq, plaquetteTranslateEquiv, siteTranslate]
      rw [hid]
      change W₁ (timeShiftPlaq (-((b : ℕ) : ZMod (L 0))) p) =
        W₁ ((timeShiftPlaq ((b : ℕ) : ZMod (L 0))).symm p)
      rw [timeShiftPlaq_symm_apply]
    rw [h1]
    have hpt : plaqWeightExp (N := N)
        (fun p => W₁ ((plaquetteTranslateEquiv L (Function.update 0 0 ((b : ℕ) : ZMod (L 0)))).symm p)) =
        fun U => plaqWeightExp W₁ (configTranslate (Function.update 0 0 ((b : ℕ) : ZMod (L 0))) U) := by
      funext U; exact (plaqWeightExp_configTranslate _ W₁ U).symm
    rw [hpt, wilsonExpectation_configTranslate]
  have hE_pos : ∀ m, 0 < E m := fun m => wilsonExpectation_plaqWeightExp_pos β (Wsum m)
  have hWsum_posPlaq : ∀ {m : ℕ}, m ≤ K → ∀ p : Plaquette4D L, Wsum m p ≠ 0 →
      IsLinkPosPlaquette M p := by
    intro m hmK p hWp
    obtain ⟨i, hi_mem, hi_nz⟩ : ∃ i ∈ Finset.range m, wCopy i p ≠ 0 := by
      by_contra h
      exact hWp (Finset.sum_eq_zero fun j hj => by_contra fun hnz => h ⟨j, hj, hnz⟩)
    have hi_lt : i < m := Finset.mem_range.mp hi_mem
    have hi_K : d * i + d ≤ M := by
      calc d * i + d = d * (i + 1) := by ring
        _ ≤ d * m := Nat.mul_le_mul_left d (by omega)
        _ ≤ d * K := Nat.mul_le_mul_left d hmK
        _ ≤ M := hdK_le_M
    let q : Plaquette4D L := timeShiftPlaq (-((d * i : ℕ) : ZMod (L 0))) p
    have hr := (hw₂_range q hi_nz).1
    have hp_time : p.1.1 0 = q.1.1 0 + ((d * i : ℕ) : ZMod (L 0)) := by
      have ht := timeShiftPlaq_time (-((d * i : ℕ) : ZMod (L 0))) p
      change q.1.1 0 = p.1.1 0 + (-((d * i : ℕ) : ZMod (L 0))) at ht
      rw [ht]; ring
    unfold IsLinkPosPlaquette
    by_cases hμ0 : p.1.2.1 = 0
    · have hq_μ0 : q.1.2.1 = 0 := hμ0
      simp only [hμ0, hq_μ0, ↓reduceIte] at hr ⊢
      have hlt_L0 : (q.1.1 0).val + d * i < L 0 := by omega
      have hval : (p.1.1 0).val = (q.1.1 0).val + d * i := by
        rw [hp_time]; exact zmod_val_add_nat_of_lt (q.1.1 0) (d * i) hlt_L0
      omega
    · have hq_μ0 : q.1.2.1 ≠ 0 := hμ0
      simp only [hμ0, hq_μ0, ↓reduceIte] at hr ⊢
      have hlt_L0 : (q.1.1 0).val + d * i < L 0 := by omega
      have hval : (p.1.1 0).val = (q.1.1 0).val + d * i := by
        rw [hp_time]; exact zmod_val_add_nat_of_lt (q.1.1 0) (d * i) hlt_L0
      omega
  have hmid : ∀ a c : ℕ, a ≤ K → c ≤ K → (E (a + c)) ^ 2 ≤ E (2 * a) * E (2 * c) := by
    intro a c haK hcK
    have hcomb_eq : ∀ u v : ℕ,
        wilsonExpectation N L β
          (fun U => plaqWeightExp (Wsum v) (linkReflectConfig U) * plaqWeightExp (Wsum u) U) =
          E (v + u) := by
      intro u v
      have hpt1 : (fun U : GaugeConfig N L =>
          plaqWeightExp (Wsum v) (linkReflectConfig U) * plaqWeightExp (Wsum u) U) =
          plaqWeightExp (fun q => Wsum v (linkReflectPlaquette q) + Wsum u q) := by
        funext U
        rw [plaqWeightExp_linkReflectConfig, plaqWeightExp_mul]
      rw [hpt1,
        ← wilsonExpectation_configTranslate (N := N) (L := L)
          (Function.update 0 0 ((d * v : ℕ) : ZMod (L 0))) β]
      dsimp only [E]
      congr 1; funext U
      rw [plaqWeightExp_configTranslate]
      congr 1; funext p
      change Wsum v (linkReflectPlaquette ((timeShiftPlaq ((d * v : ℕ) : ZMod (L 0))).symm p)) +
          Wsum u ((timeShiftPlaq ((d * v : ℕ) : ZMod (L 0))).symm p) =
        Wsum (v + u) p
      rw [timeShiftPlaq_symm_apply]
      dsimp only [Wsum]
      have hsum_left :
          (∑ j' ∈ Finset.range v,
            wCopy j' (linkReflectPlaquette (timeShiftPlaq (-((d * v : ℕ) : ZMod (L 0))) p))) =
          ∑ i ∈ Finset.range v, wCopy i p := by
        have hterm_l : ∀ j' ∈ Finset.range v,
            wCopy j' (linkReflectPlaquette (timeShiftPlaq (-((d * v : ℕ) : ZMod (L 0))) p)) =
              wCopy (v - 1 - j') p := by
          intro j' hj'
          have hj'_lt : j' < v := Finset.mem_range.mp hj'
          dsimp only [wCopy]
          rw [← linkReflectPlaquette_timeShiftPlaq ((d * j' : ℕ) : ZMod (L 0)),
            hw₂_refl, timeShiftPlaq_trans_apply, timeShiftPlaq_trans_apply]
          have hnat : d * (v - 1 - j') + d * (j' + 1) = d * v := by
            rw [← Nat.mul_add]; congr 1; omega
          have htau : ((d : ℕ) : ZMod (L 0)) + ((d * j' : ℕ) : ZMod (L 0)) +
              -((d * v : ℕ) : ZMod (L 0)) = -((d * (v - 1 - j') : ℕ) : ZMod (L 0)) := by
            have hc1 : (((d * (v - 1 - j') : ℕ) : ZMod (L 0)) +
                ((d * (j' + 1) : ℕ) : ZMod (L 0))) = ((d * v : ℕ) : ZMod (L 0)) := by
              rw [← Nat.cast_add, hnat]
            have hc2 : ((d * (j' + 1) : ℕ) : ZMod (L 0)) =
                ((d : ℕ) : ZMod (L 0)) + ((d * j' : ℕ) : ZMod (L 0)) := by
              push_cast; ring
            rw [hc2] at hc1
            linear_combination hc1
          rw [htau]
        rw [Finset.sum_congr rfl hterm_l]
        refine Finset.sum_bij (fun j' _ => v - 1 - j') ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j' hj'
          have := Finset.mem_range.mp hj'
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have := Finset.mem_range.mp hj₁
          have := Finset.mem_range.mp hj₂
          omega
        · intro i hi
          have := Finset.mem_range.mp hi
          exact ⟨v - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      have hsum_right :
          (∑ j ∈ Finset.range u, wCopy j (timeShiftPlaq (-((d * v : ℕ) : ZMod (L 0))) p)) =
          ∑ j ∈ Finset.range u, wCopy (v + j) p := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [wCopy]
        rw [timeShiftPlaq_trans_apply]
        have htau : -((d * j : ℕ) : ZMod (L 0)) + -((d * v : ℕ) : ZMod (L 0)) =
            -((d * (v + j) : ℕ) : ZMod (L 0)) := by
          rw [Nat.mul_add]; push_cast; ring
        rw [htau]
      rw [hsum_left, hsum_right, ← Finset.sum_range_add]
    have hcs := wilsonExpectation_linkReflect_cauchy_schwarz (N := N) heven hM2 hβ
      (f := plaqWeightExp (Wsum c))
      (continuous_plaqWeightExp _) (plaqWeightExp_gaugeTransform _)
      (fun U₁ U₂ heq => plaqWeightExp_congr_linkPosHalf heven hM2 (hWsum_posPlaq hcK) heq)
      (g := plaqWeightExp (Wsum a))
      (continuous_plaqWeightExp _) (plaqWeightExp_gaugeTransform _)
      (fun U₁ U₂ heq => plaqWeightExp_congr_linkPosHalf heven hM2 (hWsum_posPlaq haK) heq)
    rw [hcomb_eq a c, hcomb_eq c c, hcomb_eq a a,
      show c + a = a + c by omega, show c + c = 2 * c by omega,
      show a + a = 2 * a by omega, mul_comm (E (2 * c)) (E (2 * a))] at hcs
    exact hcs
  have hE_pow := pow_le_of_even_midpoint_sq_le hK1 E hE0 hE_pos hmid
  have h4K :
      (wilsonExpectation N L β (plaqWeightExp w)) ^ (4 * K) ≤
        wilsonExpectation N L β (plaqWeightExp (Wsum (2 * K))) := by
    have hexp : 4 * K = 2 * (2 * K) := by ring
    rw [hexp, pow_mul]
    calc ((wilsonExpectation N L β (plaqWeightExp w)) ^ 2) ^ (2 * K)
        ≤ (E 1) ^ (2 * K) := by rw [hE1]; exact pow_le_pow_left₀ (sq_nonneg _) hW₁_sq (2 * K)
      _ ≤ E (2 * K) := hE_pow
  have hwCopy_disj : ∀ (p : Plaquette4D L) {i₁ i₂ : ℕ},
      i₁ < 2 * K → i₂ < 2 * K → wCopy i₁ p ≠ 0 → wCopy i₂ p ≠ 0 → i₁ = i₂ := by
    intro p i₁ i₂ hi₁ hi₂ hnz₁ hnz₂
    have hlt_imp : ∀ {a b' : ℕ}, a < b' → b' < 2 * K →
        wCopy a p ≠ 0 → wCopy b' p ≠ 0 → False := by
      intro a b' hab hb'K ha hb'
      let qa := timeShiftPlaq (-((d * a : ℕ) : ZMod (L 0))) p
      let qb := timeShiftPlaq (-((d * b' : ℕ) : ZMod (L 0))) p
      have hra := (hw₂_range qa ha).1
      have hrb := (hw₂_range qb hb').1
      have hqa_le : 1 ≤ (qa.1.1 0).val ∧ (qa.1.1 0).val ≤ d := by
        by_cases hμ0 : qa.1.2.1 = 0 <;> simp only [hμ0, ↓reduceIte] at hra <;> omega
      have hqb_le : 1 ≤ (qb.1.1 0).val ∧ (qb.1.1 0).val ≤ d := by
        by_cases hμ0 : qb.1.2.1 = 0 <;> simp only [hμ0, ↓reduceIte] at hrb <;> omega
      set u : ℕ := d * a + (qa.1.1 0).val
      set v : ℕ := d * b' + (qb.1.1 0).val
      have hu_eq : ((u : ℕ) : ZMod (L 0)) = p.1.1 0 := by
        have ht := timeShiftPlaq_time (-((d * a : ℕ) : ZMod (L 0))) p
        change qa.1.1 0 = p.1.1 0 + (-((d * a : ℕ) : ZMod (L 0))) at ht
        dsimp only [u]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ht]
        ring
      have hv_eq : ((v : ℕ) : ZMod (L 0)) = p.1.1 0 := by
        have ht := timeShiftPlaq_time (-((d * b' : ℕ) : ZMod (L 0))) p
        change qb.1.1 0 = p.1.1 0 + (-((d * b' : ℕ) : ZMod (L 0))) at ht
        dsimp only [v]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ht]
        ring
      have huv_lt : u < v := by
        have : d * a + d ≤ d * b' := by
          calc d * a + d = d * (a + 1) := by ring
            _ ≤ d * b' := Nat.mul_le_mul_left d hab
        omega
      have hv_le_L0 : v ≤ L 0 := by
        have : d * b' + d ≤ 2 * (d * K) := by
          calc d * b' + d = d * (b' + 1) := by ring
            _ ≤ d * (2 * K) := Nat.mul_le_mul_left d hb'K
            _ = 2 * (d * K) := by ring
        omega
      have hdiff_zero : (((v - u : ℕ) : ZMod (L 0))) = 0 := by
        rw [Nat.cast_sub (le_of_lt huv_lt), hv_eq, hu_eq, sub_self]
      have hdiff_val : (((v - u : ℕ) : ZMod (L 0))).val = v - u :=
        ZMod.val_natCast_of_lt (by omega)
      rw [hdiff_zero, ZMod.val_zero] at hdiff_val
      omega
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso; exact hlt_imp hlt hi₂ hnz₁ hnz₂
    · rfl
    · exfalso; exact hlt_imp hgt hi₁ hnz₂ hnz₁
  have hWsum_nn : ∀ p, 0 ≤ Wsum (2 * K) p := fun p =>
    Finset.sum_nonneg fun i _ => hw₂_nn _
  have hWsum_le : ∀ p, Wsum (2 * K) p ≤ γ := by
    intro p
    by_cases hex : ∃ i ∈ Finset.range (2 * K), wCopy i p ≠ 0
    · rcases hex with ⟨i₀, hi₀_mem, hi₀_nz⟩
      have hsingle : Wsum (2 * K) p = wCopy i₀ p := by
        dsimp only [Wsum]
        refine Finset.sum_eq_single i₀ (fun i hi hne => ?_) (fun hnot => absurd hi₀_mem hnot)
        by_contra hnz
        exact hne (hwCopy_disj p (Finset.mem_range.mp hi) (Finset.mem_range.mp hi₀_mem) hnz hi₀_nz)
      rw [hsingle]
      exact hw₂_le _
    · dsimp only [Wsum]
      rw [Finset.sum_eq_zero fun i hi => by_contra fun hnz => hex ⟨i, hi, hnz⟩]
      exact le_trans (hw_nn p) (hw_le p)
  have hWsum_anc : ∀ p, Wsum (2 * K) p ≠ 0 →
      ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν := by
    intro p hWp
    obtain ⟨i, hi_mem, hi_nz⟩ : ∃ i ∈ Finset.range (2 * K), wCopy i p ≠ 0 := by
      by_contra h
      exact hWp (Finset.sum_eq_zero fun j hj => by_contra fun hnz => h ⟨j, hj, hnz⟩)
    let q := timeShiftPlaq (-((d * i : ℕ) : ZMod (L 0))) p
    rcases (hw₂_range q hi_nz).2 with ⟨p₀, hp₀, hdir_q, horth_q⟩
    refine ⟨p₀, hp₀, hdir_q, fun ν hν => ?_⟩
    rw [← horth_q ν hν]
    exact (timeShiftPlaq_orth (-((d * i : ℕ) : ZMod (L 0))) p hν).symm
  have h4K_lb : ((2 : ℝ) / (4 * (b : ℝ) - 1)) * (L 0 : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by
    have hM_lt_next : M + 1 ≤ d * K + d := by
      have hdiv := Nat.div_add_mod M d
      have hmod := Nat.mod_lt M hd_pos
      have hKd : d * (M / d) = d * K := rfl
      omega
    have h2dK : 2 * (d * K) = 4 * b * K := by rw [hd_def]; ring
    have h2d : 2 * d = 4 * b := by rw [hd_def]; ring
    have hL0_nat : L 0 ≤ 4 * b * K + 4 * b - 2 := by
      have hmul2 : 2 * (M + 1) ≤ 2 * (d * K + d) := Nat.mul_le_mul_left 2 hM_lt_next
      omega
    have hb_ge2 : 2 ≤ 4 * b * K + 4 * b := by nlinarith
    have hL0_real : (L 0 : ℝ) ≤ 4 * (b : ℝ) * (K : ℝ) + 4 * (b : ℝ) - 2 := by
      have hcast : ((4 * b * K + 4 * b - 2 : ℕ) : ℝ) =
          4 * (b : ℝ) * (K : ℝ) + 4 * (b : ℝ) - 2 := by
        rw [Nat.cast_sub hb_ge2]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hL0_nat
    rw [div_mul_eq_mul_div, div_le_iff₀ h4b1_pos]
    push_cast
    have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    nlinarith
  exact ⟨4 * K, Wsum (2 * K), by omega, h4K_lb, h4K, hWsum_nn, hWsum_le, hWsum_anc⟩

/-- **1D Axis-0 Periodic Block-Link Chessboard Replication Theorem**:
For any `1 ≤ b ≤ M` on `L 0 = 2 * M` (`2 ≤ M`) and `0 ≤ β`, any plaquette weight `w` supported on
`IsAxisBlockPlaquette 0 b` with `0 ≤ w p ≤ γ` replicates into `q ≥ (2 / (4 b - 1)) L 0` disjoint
copies along axis `0` preserving `0 ≤ w' p ≤ γ`, plaquette plane `p.1.2`, and all orthogonal
coordinates `p.1.1 ν` (`ν ≠ 0`). -/
theorem plaqWeightExp_chessboard_axis0 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {M b : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M)
    {β γ : ℝ} (hβ : 0 ≤ β)
    (w : Plaquette4D L → ℝ)
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ γ)
    (hw_supp : ∀ p, w p ≠ 0 → IsAxisBlockPlaquette 0 b p) :
    ∃ (q : ℕ) (w' : Plaquette4D L → ℝ),
      1 ≤ q ∧
      ((2 : ℝ) / (4 * (b : ℝ) - 1)) * (L 0 : ℝ) ≤ (q : ℝ) ∧
      (wilsonExpectation N L β (plaqWeightExp w)) ^ q ≤
        wilsonExpectation N L β (plaqWeightExp w') ∧
      (∀ p, 0 ≤ w' p) ∧
      (∀ p, w' p ≤ γ) ∧
      (∀ p, w' p ≠ 0 → ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ 0 → p.1.1 ν = p₀.1.1 ν) := by
  rcases plaqWeightExp_symm_double_axis0 (N := N) heven hM2 hb1 hbM hβ w hw_nn hw_le hw_supp with
    ⟨w₁, W₁, hW₁_def, hW₁_symm, hW₁_sq, hW₁_nn, hW₁_le, hw₁_win, hW₁_anc⟩
  by_cases hM_lt : M < 2 * b
  · refine ⟨2, W₁, by decide, ?_, hW₁_sq, hW₁_nn, hW₁_le, hW₁_anc⟩
    have h4b1_pos : (0 : ℝ) < 4 * (b : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      linarith
    have hL0_le : (L 0 : ℝ) ≤ 4 * (b : ℝ) - 2 := by
      have : L 0 ≤ 4 * b - 2 := by omega
      have hb_ge : 2 ≤ 4 * b := by omega
      have hcast : ((4 * b - 2 : ℕ) : ℝ) = 4 * (b : ℝ) - 2 := by
        rw [Nat.cast_sub hb_ge]; push_cast; ring
      rw [← hcast]
      exact_mod_cast this
    rw [div_mul_eq_mul_div, div_le_iff₀ h4b1_pos]
    push_cast
    linarith
  · exact plaqWeightExp_symm_replicate_axis0 (N := N) heven hM2 hb1 (Nat.not_lt.mp hM_lt) hβ
      w w₁ W₁ hw_nn hw_le hW₁_def hW₁_symm hW₁_sq hW₁_nn hW₁_le hw₁_win hW₁_anc

/-- **General-Axis (`μ : Fin 4`) Periodic Block-Link Chessboard Replication Theorem**
(via `S₄` hypercubic axis swap `Equiv.swap 0 μ`). -/
theorem plaqWeightExp_chessboard_axis {N : ℕ}
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (μ : Fin 4) {M b : ℕ} (heven : L μ = 2 * M) (hM2 : 2 ≤ M)
    (hb1 : 1 ≤ b) (hbM : b ≤ M)
    {β γ : ℝ} (hβ : 0 ≤ β)
    (w : Plaquette4D L → ℝ)
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ γ)
    (hw_supp : ∀ p, w p ≠ 0 → IsAxisBlockPlaquette μ b p) :
    ∃ (q : ℕ) (w' : Plaquette4D L → ℝ),
      1 ≤ q ∧
      ((2 : ℝ) / (4 * (b : ℝ) - 1)) * (L μ : ℝ) ≤ (q : ℝ) ∧
      (wilsonExpectation N L β (plaqWeightExp w)) ^ q ≤
        wilsonExpectation N L β (plaqWeightExp w') ∧
      (∀ p, 0 ≤ w' p) ∧
      (∀ p, w' p ≤ γ) ∧
      (∀ p, w' p ≠ 0 → ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ν, ν ≠ μ → p.1.1 ν = p₀.1.1 ν) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have hσ_symm0 : σ.symm 0 = μ := by dsimp [σ]; simp
  have hL'0 : permuteDim σ L 0 = 2 * M := by
    change L (σ.symm 0) = 2 * M; rw [hσ_symm0]; exact heven
  let wP : Plaquette4D (permuteDim σ L) → ℝ :=
    fun p' => w ((permutePlaquetteEquiv σ L).symm p')
  have hwP_supp : ∀ p', wP p' ≠ 0 → IsAxisBlockPlaquette 0 b p' := by
    intro p' hnz
    let p := (permutePlaquetteEquiv σ L).symm p'
    have hp_eq : p' = permutePlaquetteEquiv σ L p := (Equiv.apply_symm_apply _ p').symm
    rw [hp_eq, isAxisBlockPlaquette_permutePlaquetteEquiv, hσ_symm0]
    exact hw_supp p hnz
  rcases plaqWeightExp_chessboard_axis0 (N := N) hL'0 hM2 hb1 hbM hβ wP
    (fun p' => hw_nn _) (fun p' => hw_le _) hwP_supp with
    ⟨q, wP', hq1, hq_lb, hpow, hwP'_nn, hwP'_le, hwP'_anc⟩
  let w' : Plaquette4D L → ℝ := fun p => wP' (permutePlaquetteEquiv σ L p)
  refine ⟨q, w', hq1, ?_, ?_, fun p => hwP'_nn _, fun p => hwP'_le _, ?_⟩
  · have hdim : permuteDim σ L 0 = L μ := by change L (σ.symm 0) = L μ; rw [hσ_symm0]
    rwa [hdim] at hq_lb
  · have hexp_w : wilsonExpectation N (permuteDim σ L) β (plaqWeightExp wP) =
        wilsonExpectation N L β (plaqWeightExp w) := by
      have hpt : plaqWeightExp (N := N) wP =
          fun U' => plaqWeightExp w (pullPermute N L σ U') := by
        funext U'; exact (plaqWeightExp_pullPermute σ w U').symm
      rw [hpt, wilsonExpectation_pullPermute]
    have hexp_w' : wilsonExpectation N (permuteDim σ L) β (plaqWeightExp wP') =
        wilsonExpectation N L β (plaqWeightExp w') := by
      have hpt : plaqWeightExp (N := N) wP' =
          fun U' => plaqWeightExp w' (pullPermute N L σ U') := by
        funext U'
        rw [plaqWeightExp_pullPermute σ w' U']
        congr 1; funext p'
        dsimp only [w']
        rw [Equiv.apply_symm_apply]
      rw [hpt, wilsonExpectation_pullPermute]
    rwa [hexp_w, hexp_w'] at hpow
  · intro p hnz
    rcases hwP'_anc (permutePlaquetteEquiv σ L p) hnz with ⟨p'₀, hp'₀_nz, hdir', horth'⟩
    let p₀ : Plaquette4D L := (permutePlaquetteEquiv σ L).symm p'₀
    have hp'₀_eq : p'₀ = permutePlaquetteEquiv σ L p₀ := (Equiv.apply_symm_apply _ _).symm
    refine ⟨p₀, hp'₀_nz, ?_, ?_⟩
    · have hpair_eq : permutePlaqPairFun σ ⟨p.1.2, p.2⟩ = permutePlaqPairFun σ ⟨p₀.1.2, p₀.2⟩ := by
        ext1
        simpa [hp'₀_eq, permutePlaquetteEquiv] using hdir'
      have hback := congrArg (fun q => (permutePlaqPairFun σ.symm q).1) hpair_eq
      have hleft_p : (permutePlaqPairFun σ.symm (permutePlaqPairFun σ ⟨p.1.2, p.2⟩)).1 = p.1.2 :=
        congrArg (fun r : Plaquette4D L => r.1.2) ((permutePlaquetteEquiv σ L).left_inv p)
      have hleft_p0 : (permutePlaqPairFun σ.symm (permutePlaqPairFun σ ⟨p₀.1.2, p₀.2⟩)).1 = p₀.1.2 :=
        congrArg (fun r : Plaquette4D L => r.1.2) ((permutePlaquetteEquiv σ L).left_inv p₀)
      rwa [hleft_p, hleft_p0] at hback
    · intro ν hν
      have hσν_ne0 : σ ν ≠ 0 := by
        intro h0
        have := σ.injective (h0.trans (Equiv.swap_apply_right 0 μ).symm)
        exact hν this
      have hcoord := horth' (σ ν) hσν_ne0
      rw [hp'₀_eq] at hcoord
      have hval_eq : ((permutePlaquetteEquiv σ L p).1.1 (σ ν)).val =
          ((permutePlaquetteEquiv σ L p₀).1.1 (σ ν)).val := congrArg ZMod.val hcoord
      change (p.1.1 (σ.symm (σ ν))).val = (p₀.1.1 (σ.symm (σ ν))).val at hval_eq
      rw [σ.symm_apply_apply] at hval_eq
      exact ZMod.val_injective (L ν) hval_eq

/-- **4D Periodic Block-Link Reflection-Positivity Chessboard Replication Theorem**:
On any even 4D periodic torus `L` (`∀ μ, L μ = 2 * M μ`, `∀ μ, 2 ≤ M μ`), any plaquette weight `w`
supported on the 4D origin box `∀ μ, IsAxisBlockPlaquette μ (b μ) p` (`1 ≤ b μ ≤ M μ`) with
`0 ≤ w p ≤ γ` replicates across all 4 spacetime axes into
`Q ≥ (∏ μ : Fin 4, 2 / (4 b_μ - 1)) * |Site4D L|` disjoint copies preserving `0 ≤ w_rep p ≤ γ`
and plaquette orientations `p.1.2`! -/
theorem plaqWeightExp_chessboard_4D {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M b : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ)
    (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    (hb1 : ∀ μ : Fin 4, 1 ≤ b μ)
    (hbM : ∀ μ : Fin 4, b μ ≤ M μ)
    {β γ : ℝ} (hβ : 0 ≤ β)
    (w : Plaquette4D L → ℝ)
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ γ)
    (hw_supp : ∀ (p : Plaquette4D L) (μ : Fin 4), w p ≠ 0 → IsAxisBlockPlaquette μ (b μ) p) :
    ∃ (Q : ℕ) (w_rep : Plaquette4D L → ℝ),
      1 ≤ Q ∧
      (∏ μ : Fin 4, ((2 : ℝ) / (4 * (b μ : ℝ) - 1))) * (Fintype.card (Site4D L) : ℝ) ≤ (Q : ℝ) ∧
      (wilsonExpectation N L β (plaqWeightExp w)) ^ Q ≤
        wilsonExpectation N L β (plaqWeightExp w_rep) ∧
      (∀ p, 0 ≤ w_rep p) ∧
      (∀ p, w_rep p ≤ γ) ∧
      (∀ p, w_rep p ≠ 0 → ∃ p₀, w p₀ ≠ 0 ∧ p.1.2 = p₀.1.2) := by
  have hpres_blk : ∀ {μ ν : Fin 4} (hν : ν ≠ μ) {u v : Plaquette4D L → ℝ},
      (∀ p, u p ≠ 0 → IsAxisBlockPlaquette ν (b ν) p) →
      (∀ p, v p ≠ 0 → ∃ p₀, u p₀ ≠ 0 ∧ p.1.2 = p₀.1.2 ∧ ∀ ρ, ρ ≠ μ → p.1.1 ρ = p₀.1.1 ρ) →
      ∀ p, v p ≠ 0 → IsAxisBlockPlaquette ν (b ν) p := by
    intro μ ν hν u v hu hanc p hvp
    rcases hanc p hvp with ⟨p₀, hu₀, hdir, horth⟩
    have hp₀_blk := hu p₀ hu₀
    unfold IsAxisBlockPlaquette at hp₀_blk ⊢
    rw [hdir, horth ν hν]
    exact hp₀_blk
  rcases plaqWeightExp_chessboard_axis (N := N) 0 (heven 0) (hM2 0) (hb1 0) (hbM 0) hβ w
    hw_nn hw_le (fun p hp => hw_supp p 0 hp) with
    ⟨q0, w0, hq0_1, hq0_lb, hpow0, hw0_nn, hw0_le, hanc0⟩
  have hw0_s1 : ∀ p, w0 p ≠ 0 → IsAxisBlockPlaquette 1 (b 1) p :=
    hpres_blk (by decide : (1 : Fin 4) ≠ 0) (fun p hp => hw_supp p 1 hp) hanc0
  rcases plaqWeightExp_chessboard_axis (N := N) 1 (heven 1) (hM2 1) (hb1 1) (hbM 1) hβ w0
    hw0_nn hw0_le hw0_s1 with
    ⟨q1, w1, hq1_1, hq1_lb, hpow1, hw1_nn, hw1_le, hanc1⟩
  have hw1_s2 : ∀ p, w1 p ≠ 0 → IsAxisBlockPlaquette 2 (b 2) p :=
    hpres_blk (by decide : (2 : Fin 4) ≠ 1)
      (hpres_blk (by decide : (2 : Fin 4) ≠ 0) (fun p hp => hw_supp p 2 hp) hanc0) hanc1
  rcases plaqWeightExp_chessboard_axis (N := N) 2 (heven 2) (hM2 2) (hb1 2) (hbM 2) hβ w1
    hw1_nn hw1_le hw1_s2 with
    ⟨q2, w2, hq2_1, hq2_lb, hpow2, hw2_nn, hw2_le, hanc2⟩
  have hw2_s3 : ∀ p, w2 p ≠ 0 → IsAxisBlockPlaquette 3 (b 3) p :=
    hpres_blk (by decide : (3 : Fin 4) ≠ 2)
      (hpres_blk (by decide : (3 : Fin 4) ≠ 1)
        (hpres_blk (by decide : (3 : Fin 4) ≠ 0) (fun p hp => hw_supp p 3 hp) hanc0) hanc1) hanc2
  rcases plaqWeightExp_chessboard_axis (N := N) 3 (heven 3) (hM2 3) (hb1 3) (hbM 3) hβ w2
    hw2_nn hw2_le hw2_s3 with
    ⟨q3, w3, hq3_1, hq3_lb, hpow3, hw3_nn, hw3_le, hanc3⟩
  refine ⟨q0 * q1 * q2 * q3, w3, ?_, ?_, ?_, hw3_nn, hw3_le, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq0_1 hq1_1) hq2_1) hq3_1
  · have hV : (Fintype.card (Site4D L) : ℝ) = (L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) * (L 3 : ℝ) := by
      have hc : Fintype.card (Site4D L) = ∏ μ : Fin 4, L μ := by
        change Fintype.card ((μ : Fin 4) → ZMod (L μ)) = _
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun μ _ => ZMod.card _
      rw [hc, Fin.prod_univ_four]
      push_cast; ring
    have hf_nn : ∀ μ : Fin 4, 0 ≤ ((2 : ℝ) / (4 * (b μ : ℝ) - 1)) * (L μ : ℝ) := fun μ => by
      have : (1 : ℝ) ≤ (b μ : ℝ) := by exact_mod_cast hb1 μ
      exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)
    have hmul01 :
        (((2 : ℝ) / (4 * (b 0 : ℝ) - 1)) * (L 0 : ℝ)) *
          (((2 : ℝ) / (4 * (b 1 : ℝ) - 1)) * (L 1 : ℝ)) ≤ (q0 : ℝ) * (q1 : ℝ) :=
      mul_le_mul hq0_lb hq1_lb (hf_nn 1) (Nat.cast_nonneg _)
    have hmul012 :
        ((((2 : ℝ) / (4 * (b 0 : ℝ) - 1)) * (L 0 : ℝ)) *
          (((2 : ℝ) / (4 * (b 1 : ℝ) - 1)) * (L 1 : ℝ))) *
          (((2 : ℝ) / (4 * (b 2 : ℝ) - 1)) * (L 2 : ℝ)) ≤ ((q0 : ℝ) * (q1 : ℝ)) * (q2 : ℝ) :=
      mul_le_mul hmul01 hq2_lb (hf_nn 2) (by positivity)
    have hmul0123 :
        (((((2 : ℝ) / (4 * (b 0 : ℝ) - 1)) * (L 0 : ℝ)) *
          (((2 : ℝ) / (4 * (b 1 : ℝ) - 1)) * (L 1 : ℝ))) *
          (((2 : ℝ) / (4 * (b 2 : ℝ) - 1)) * (L 2 : ℝ))) *
          (((2 : ℝ) / (4 * (b 3 : ℝ) - 1)) * (L 3 : ℝ)) ≤
        (((q0 : ℝ) * (q1 : ℝ)) * (q2 : ℝ)) * (q3 : ℝ) :=
      mul_le_mul hmul012 hq3_lb (hf_nn 3) (by positivity)
    rw [Fin.prod_univ_four, hV]
    push_cast
    linarith [show ((((2 : ℝ) / (4 * (b 0 : ℝ) - 1)) *
        ((2 : ℝ) / (4 * (b 1 : ℝ) - 1)) *
        ((2 : ℝ) / (4 * (b 2 : ℝ) - 1)) *
        ((2 : ℝ) / (4 * (b 3 : ℝ) - 1))) *
        ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) * (L 3 : ℝ))) =
      (((((2 : ℝ) / (4 * (b 0 : ℝ) - 1)) * (L 0 : ℝ)) *
        (((2 : ℝ) / (4 * (b 1 : ℝ) - 1)) * (L 1 : ℝ))) *
        (((2 : ℝ) / (4 * (b 2 : ℝ) - 1)) * (L 2 : ℝ))) *
        (((2 : ℝ) / (4 * (b 3 : ℝ) - 1)) * (L 3 : ℝ)) by ring]
  · have he_nn : ∀ u : Plaquette4D L → ℝ, 0 ≤ wilsonExpectation N L β (plaqWeightExp u) :=
      fun u => le_of_lt (wilsonExpectation_plaqWeightExp_pos β u)
    calc (wilsonExpectation N L β (plaqWeightExp w)) ^ (q0 * q1 * q2 * q3)
        = ((((wilsonExpectation N L β (plaqWeightExp w)) ^ q0) ^ q1) ^ q2) ^ q3 := by
          simp only [← pow_mul]
      _ ≤ (((wilsonExpectation N L β (plaqWeightExp w0)) ^ q1) ^ q2) ^ q3 :=
          pow_le_pow_left₀ (pow_nonneg (pow_nonneg (pow_nonneg (he_nn w) q0) q1) q2)
            (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (he_nn w) q0) q1)
              (pow_le_pow_left₀ (pow_nonneg (he_nn w) q0) hpow0 q1) q2) q3
      _ ≤ ((wilsonExpectation N L β (plaqWeightExp w1)) ^ q2) ^ q3 :=
          pow_le_pow_left₀ (pow_nonneg (pow_nonneg (he_nn w0) q1) q2)
            (pow_le_pow_left₀ (pow_nonneg (he_nn w0) q1) hpow1 q2) q3
      _ ≤ (wilsonExpectation N L β (plaqWeightExp w2)) ^ q3 :=
          pow_le_pow_left₀ (pow_nonneg (he_nn w1) q2) hpow2 q3
      _ ≤ wilsonExpectation N L β (plaqWeightExp w3) := hpow3
  · intro p hp3
    rcases hanc3 p hp3 with ⟨p2, hp2, hd2, _⟩
    rcases hanc2 p2 hp2 with ⟨p1, hp1, hd1, _⟩
    rcases hanc1 p1 hp1 with ⟨p0', hp0', hd0', _⟩
    rcases hanc0 p0' hp0' with ⟨p₀, hp₀, hd0, _⟩
    exact ⟨p₀, hp₀, hd2.trans (hd1.trans (hd0'.trans hd0))⟩

/-- Explicit `N`-only exponential rate per 4D lattice site remaining after exact cancellation of
the `-((3 (N² - 1)) / 2) |Site4D L| ln β` leading Gaussian terms between Stage-1 Haar peeling and
the comb-tree free-energy lower bound (`freeEnergyDensity4D_ge_exact_lie_slope`). -/
noncomputable def stage1CancelRate (N : ℕ) : ℝ :=
  6 * freeEnergyLieUpperOffset N + 6 * freeEnergyLieLowerOffset N + 2 * ((N : ℝ) ^ 2 - 1)

theorem stage1CancelRate_pos {N : ℕ} (hN : 2 ≤ N) : 0 < stage1CancelRate N := by
  unfold stage1CancelRate freeEnergyLieUpperOffset freeEnergyLieLowerOffset
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 0 ≤ |Real.log (sunGaussPeelConst N)| := abs_nonneg _
  have h2 : 0 ≤ |Real.log (sunLieLowerConst N *
      ((min (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))
        (1 / Real.sqrt (8 * (N : ℝ)))) ^ (N ^ 2 - 1)))| := abs_nonneg _
  nlinarith

/-- **Stage-1 Peeling vs. Free-Energy Leading-Log Cancellation Lemma**:
Whenever `w_rep : Plaquette4D L → ℝ` satisfies `0 ≤ w_rep p ≤ β` and avoids axis `3`
(`∀ p, w_rep p ≠ 0 → p.1.2.2 ≠ 3`, hence vanishes identically on `stage1PlaqFinset L`), the
leading `-((3 (N² - 1)) / 2) |Site4D L| ln β` partition-function powers cancel identically for all
`β ≥ 1` with `Real.log β ≤ (L 3 : ℝ)` (`N ≥ 2`, `∀ μ, 2 ≤ L μ`), leaving
`⟨plaqWeightExp w_rep⟩_β ≤ exp(stage1CancelRate N * |Site4D L|)`. -/
theorem wilsonExpectation_plaqWeightExp_le_of_avoid_axis3 {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL2 : ∀ μ : Fin 4, 2 ≤ L μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    (w_rep : Plaquette4D L → ℝ)
    (_hw_nn : ∀ p, 0 ≤ w_rep p) (hw_le : ∀ p, w_rep p ≤ β)
    (hw_avoid3 : ∀ p, w_rep p ≠ 0 → p.1.2.2 ≠ 3) :
    wilsonExpectation N L β (plaqWeightExp w_rep) ≤
      Real.exp (stage1CancelRate N * (Fintype.card (Site4D L) : ℝ)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  set V : ℝ := (Fintype.card (Site4D L) : ℝ)
  have hV_eq : V = (L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) * (L 3 : ℝ) := by
    dsimp only [V]
    have hc : Fintype.card (Site4D L) = ∏ μ : Fin 4, L μ := by
      change Fintype.card ((μ : Fin 4) → ZMod (L μ)) = _
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun μ _ => ZMod.card _
    rw [hc, Fin.prod_univ_four]; push_cast; ring
  have hL3_pos : (0 : ℝ) < (L 3 : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hL2 3))
  have hL012_ge1 : (1 : ℝ) ≤ (L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) := by
    have h0 : (1 : ℝ) ≤ (L 0 : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (hL2 0)
    have h1 : (1 : ℝ) ≤ (L 1 : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (hL2 1)
    have h2 : (1 : ℝ) ≤ (L 2 : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (hL2 2)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h0 h1) h2
  have hL3_le_V : (L 3 : ℝ) ≤ V := by rw [hV_eq]; nlinarith
  have hV_pos : 0 < V := lt_of_lt_of_le hL3_pos hL3_le_V
  -- Numerator bound via Stage-1 peeling on `w' p = β - w_rep p`
  let w' : Plaquette4D L → ℝ := fun p => β - w_rep p
  have hw'_nn : ∀ p, 0 ≤ w' p := fun p => sub_nonneg.mpr (hw_le p)
  have hw'_stage1 : ∀ p ∈ stage1PlaqFinset L, β ≤ w' p := by
    intro p hp
    have hp3 : p.1.2.2 = 3 := (Finset.mem_filter.mp hp).2.1
    have hw0 : w_rep p = 0 := by_contra fun hnz => hw_avoid3 p hnz hp3
    dsimp only [w']; rw [hw0, sub_zero]
  have hnum_eq :
      (∫ U : GaugeConfig N L, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L)) =
        ∫ U : GaugeConfig N L,
          Real.exp (-∑ p : Plaquette4D L,
            w' p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ∂(configHaar N L) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    unfold plaqWeightExp boltzmannWeight wilsonAction
    rw [← Real.exp_add]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by dsimp only [w']; ring
  have hpeel := inhomogeneousPartition_le_stage1_peeling hN L hβ_pos w' hw'_nn hw'_stage1
  rw [← hnum_eq] at hpeel
  set Ks : ℕ := 3 * (L 3 - 1) * (L 0 * L 1 * L 2)
  have hKs_real : (Ks : ℝ) = 3 * V - 3 * ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) := by
    dsimp only [Ks]
    have hL3_1 : 1 ≤ L 3 := le_trans (by decide : 1 ≤ 2) (hL2 3)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hL3_1, hV_eq]
    push_cast; ring
  have hKs_le_3V : (Ks : ℝ) ≤ 3 * V := by rw [hKs_real]; nlinarith
  have hE_pos : 0 < wilsonExpectation N L β (plaqWeightExp w_rep) :=
    wilsonExpectation_plaqWeightExp_pos β w_rep
  have hnum_pos :
      0 < ∫ U : GaugeConfig N L, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L) := by
    have hdiv : 0 < (∫ U, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L)) /
        partitionFunction N L β := hE_pos
    exact (div_pos_iff_of_pos_right hZ_pos).mp hdiv
  have hc_peel_pos : 0 < sunGaussPeelConst N := by
    unfold sunGaussPeelConst sunLiePackConst
    have : (0 : ℝ) < ((N ^ 2 - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hbase_pos : 0 < sunGaussPeelConst N * β ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)) :=
    mul_pos hc_peel_pos (Real.rpow_pos_of_pos hβ_pos _)
  have hlog_num :
      Real.log (∫ U, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L)) ≤
        -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * V * Real.log β +
          (6 * freeEnergyLieUpperOffset N + (3 * ((N : ℝ) ^ 2 - 1)) / 2) * V := by
    have h1 := Real.log_le_log hnum_pos hpeel
    rw [Real.log_pow, Real.log_mul (ne_of_gt hc_peel_pos)
      (ne_of_gt (Real.rpow_pos_of_pos hβ_pos _)), Real.log_rpow hβ_pos] at h1
    have hNcast : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
      have : 1 ≤ N ^ 2 := by nlinarith
      rw [Nat.cast_sub this]; push_cast; rfl
    rw [hNcast] at h1
    have hlogC_le : (Ks : ℝ) * Real.log (sunGaussPeelConst N) ≤
        6 * freeEnergyLieUpperOffset N * V := by
      unfold freeEnergyLieUpperOffset
      calc (Ks : ℝ) * Real.log (sunGaussPeelConst N)
          ≤ (Ks : ℝ) * |Real.log (sunGaussPeelConst N)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg Ks)
        _ ≤ (3 * V) * |Real.log (sunGaussPeelConst N)| :=
            mul_le_mul_of_nonneg_right hKs_le_3V (abs_nonneg _)
        _ = 6 * (((1 : ℝ) / 2) * |Real.log (sunGaussPeelConst N)|) * V := by ring
    have hrem_log : ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) * Real.log β ≤ V := by
      calc ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) * Real.log β
          ≤ ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) * (L 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hlogL3 (by linarith)
        _ = V := hV_eq.symm
    have hexpand :
        (Ks : ℝ) * (-(((N : ℝ) ^ 2 - 1) / 2) * Real.log β) =
          -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * V * Real.log β +
            ((3 * ((N : ℝ) ^ 2 - 1)) / 2) * (((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) * Real.log β) := by
      rw [hKs_real]; ring
    have hrem2 :
        ((3 * ((N : ℝ) ^ 2 - 1)) / 2) * (((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) * Real.log β) ≤
          ((3 * ((N : ℝ) ^ 2 - 1)) / 2) * V :=
      mul_le_mul_of_nonneg_left hrem_log (by positivity)
    linarith
  -- Denominator lower bound via `freeEnergyDensity4D_ge_exact_lie_slope`
  have hP_card : (Fintype.card (Plaquette4D L) : ℝ) = 6 * V := by
    have h1 := three_mul_card_link4D_eq_two_mul_card_plaquette4D L
    have h2 : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
      change Fintype.card (Site4D L × Fin 4) = _
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hnat : Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by omega
    dsimp only [V]; exact_mod_cast hnat
  have hlog_den :
      -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * V * Real.log β -
          (6 * freeEnergyLieLowerOffset N + ((N : ℝ) ^ 2 - 1) / 2) * V ≤
        Real.log (partitionFunction N L β) := by
    have hfe := freeEnergyDensity4D_ge_exact_lie_slope hN L hβ
    unfold freeEnergyDensity4D at hfe
    rw [hP_card, le_div_iff₀ (by positivity : (0 : ℝ) < 6 * V)] at hfe
    have hexp_den :
        (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
          (((N : ℝ) ^ 2 - 1) / (12 * V)) * Real.log β -
          freeEnergyLieLowerOffset N) * (6 * V) =
        -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * V * Real.log β -
          (((N : ℝ) ^ 2 - 1) / 2) * Real.log β -
          6 * freeEnergyLieLowerOffset N * V := by
      field_simp [ne_of_gt hV_pos]; ring
    change (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
        (((N : ℝ) ^ 2 - 1) / (12 * V)) * Real.log β -
        freeEnergyLieLowerOffset N) * (6 * V) ≤ Real.log (partitionFunction N L β) at hfe
    rw [hexp_den] at hfe
    have hlog_le_V : Real.log β ≤ V := le_trans hlogL3 hL3_le_V
    have hsub_le : (((N : ℝ) ^ 2 - 1) / 2) * Real.log β ≤ (((N : ℝ) ^ 2 - 1) / 2) * V :=
      mul_le_mul_of_nonneg_left hlog_le_V (by positivity)
    linarith
  -- Combine numerator and denominator logs
  have hlog_ratio :
      Real.log (wilsonExpectation N L β (plaqWeightExp w_rep)) ≤ stage1CancelRate N * V := by
    unfold wilsonExpectation
    rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hZ_pos)]
    unfold stage1CancelRate
    linarith
  rw [← Real.exp_log hE_pos]
  exact Real.exp_le_exp.mpr hlog_ratio

/-- Helper extracting `x ≤ exp(R / c₀)` from `x ^ Q ≤ exp(R * V)` when `c₀ * V ≤ Q`, `R ≥ 0`, `c₀ > 0`. -/
private theorem le_exp_div_of_pow_le_exp_mul {x R c₀ V : ℝ} {Q : ℕ}
    (_hx : 0 < x) (hR : 0 ≤ R) (hc₀ : 0 < c₀) (hQ1 : 1 ≤ Q)
    (hQ_lb : c₀ * V ≤ (Q : ℝ)) (hpow : x ^ Q ≤ Real.exp (R * V)) :
    x ≤ Real.exp (R / c₀) := by
  have hRV_le : R * V ≤ (Q : ℝ) * (R / c₀) := by
    have h1 : R * (c₀ * V) ≤ R * (Q : ℝ) := mul_le_mul_of_nonneg_left hQ_lb hR
    have h2 : (R * (c₀ * V)) / c₀ ≤ (R * (Q : ℝ)) / c₀ :=
      div_le_div_of_nonneg_right h1 (le_of_lt hc₀)
    have hL : (R * (c₀ * V)) / c₀ = R * V := by field_simp [ne_of_gt hc₀]
    have hR' : (R * (Q : ℝ)) / c₀ = (Q : ℝ) * (R / c₀) := by ring
    rwa [hL, hR'] at h2
  have hpow_exp : x ^ Q ≤ (Real.exp (R / c₀)) ^ Q := by
    calc x ^ Q ≤ Real.exp (R * V) := hpow
      _ ≤ Real.exp ((Q : ℝ) * (R / c₀)) := Real.exp_le_exp.mpr hRV_le
      _ = (Real.exp (R / c₀)) ^ Q := Real.exp_nat_mul (R / c₀) Q
  by_contra hlt
  have hgt : Real.exp (R / c₀) < x := lt_of_not_ge hlt
  have hpow_gt : (Real.exp (R / c₀)) ^ Q < x ^ Q :=
    pow_lt_pow_left₀ hgt (le_of_lt (Real.exp_pos _)) (by omega)
  linarith

/-- Explicit `N`-only (`β`- and `L`-independent!) upper constant in Balaban Large-Field Peierls
Exponential Concentration. -/
noncomputable def balabanPeierlsConst (N : ℕ) : ℝ :=
  Real.exp (((441 : ℝ) / 16) * stage1CancelRate N)

theorem balabanPeierlsConst_pos (N : ℕ) : 0 < balabanPeierlsConst N :=
  Real.exp_pos _

private theorem exists_orth_axis_fin4 (μ ν : Fin 4) (hlt : μ < ν) :
    ∃ τ : Fin 4, τ ≠ μ ∧ τ ≠ ν := by
  by_cases h2 : ν = 3
  · by_cases h1 : μ = 0
    · exact ⟨1, by rw [h1]; decide, by rw [h2]; decide⟩
    · exact ⟨0, Ne.symm h1, by rw [h2]; decide⟩
  · refine ⟨3, ?_, Ne.symm h2⟩
    intro h3
    have hlt' : (3 : Fin 4) < ν := h3.symm ▸ hlt
    exact absurd (Fin.lt_def.mp hlt') (by have := ν.isLt; omega)

private theorem prod_single_plaq_box (μ0 ν0 : Fin 4) (hlt0 : μ0 < ν0) :
    (∏ μ : Fin 4,
      ((2 : ℝ) / (4 * ((if μ0 = μ ∨ ν0 = μ then (2 : ℕ) else 1 : ℕ) : ℝ) - 1))) =
    (16 : ℝ) / 441 := by
  have hmem0 : μ0 ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ μ0
  rw [← Finset.mul_prod_erase Finset.univ _ hmem0]
  have hmem1 : ν0 ∈ (Finset.univ : Finset (Fin 4)).erase μ0 :=
    Finset.mem_erase.mpr ⟨ne_of_gt hlt0, Finset.mem_univ ν0⟩
  rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin 4)).erase μ0) _ hmem1]
  have hrest :
      ∏ μ ∈ ((Finset.univ : Finset (Fin 4)).erase μ0).erase ν0,
        ((2 : ℝ) / (4 * ((if μ0 = μ ∨ ν0 = μ then (2 : ℕ) else 1 : ℕ) : ℝ) - 1)) =
      ∏ _μ ∈ ((Finset.univ : Finset (Fin 4)).erase μ0).erase ν0, ((2 : ℝ) / 3) := by
    refine Finset.prod_congr rfl fun μ hμ => ?_
    have hne_ν : μ ≠ ν0 := (Finset.mem_erase.mp hμ).1
    have hne_μ : μ ≠ μ0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
    have hnot : ¬(μ0 = μ ∨ ν0 = μ) := fun h =>
      h.elim (fun h1 => hne_μ h1.symm) (fun h2 => hne_ν h2.symm)
    simp only [hnot, ↓reduceIte]; norm_num
  have hcard : (((Finset.univ : Finset (Fin 4)).erase μ0).erase ν0).card = 2 := by
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem hmem0, Finset.card_fin]
  rw [hrest, Finset.prod_const, hcard]
  simp only [true_or, or_true, ↓reduceIte]
  norm_num

private theorem balaban_largeField_peierls_of_ne3 {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β)
    (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    (p' : Plaquette4D L) (hp'_ne3 : p'.1.2.2 ≠ 3) :
    wilsonExpectation N L β
        (fun U => Real.exp (γ * (1 - (plaquetteHolonomy U p').1.trace.re / (N : ℝ)))) ≤
      balabanPeierlsConst N := by
  classical
  have hβ_nn : 0 ≤ β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  let p0 : Plaquette4D L := (plaquetteTranslateEquiv L p'.1.1).symm p'
  have hp0_site : p0.1.1 = 0 := by
    ext μ
    change siteTranslate (-p'.1.1) p'.1.1 μ = 0
    simp [siteTranslate]
  have hp0_dir : p0.1.2 = p'.1.2 := rfl
  let w₀ : Plaquette4D L → ℝ := fun q => if q = p0 then γ else 0
  have hexp_eq :
      wilsonExpectation N L β
          (fun U => Real.exp (γ * (1 - (plaquetteHolonomy U p').1.trace.re / (N : ℝ)))) =
        wilsonExpectation N L β (plaqWeightExp w₀) := by
    rw [← wilsonExpectation_configTranslate (N := N) (L := L) p'.1.1 β (plaqWeightExp w₀)]
    congr 1; funext U'
    rw [plaqWeightExp_configTranslate]
    unfold plaqWeightExp
    congr 1
    have hsingle :
        (∑ q : Plaquette4D L,
          w₀ ((plaquetteTranslateEquiv L p'.1.1).symm q) *
            (1 - (plaquetteHolonomy U' q).1.trace.re / (N : ℝ))) =
        γ * (1 - (plaquetteHolonomy U' p').1.trace.re / (N : ℝ)) := by
      rw [Finset.sum_eq_single p' (fun q _ hne => ?_) (fun hnot => absurd (Finset.mem_univ p') hnot)]
      · dsimp only [w₀, p0]; simp
      · have hne0 : (plaquetteTranslateEquiv L p'.1.1).symm q ≠ p0 := fun heq =>
          hne ((plaquetteTranslateEquiv L p'.1.1).symm.injective heq)
        dsimp only [w₀]; simp only [hne0, ↓reduceIte, zero_mul]
    exact hsingle.symm
  rw [hexp_eq]
  let b' : Fin 4 → ℕ := fun μ => if p0.1.2.1 = μ ∨ p0.1.2.2 = μ then 2 else 1
  have hb'1 : ∀ μ : Fin 4, 1 ≤ b' μ := fun μ => by dsimp only [b']; split_ifs <;> decide
  have hb'M : ∀ μ : Fin 4, b' μ ≤ M μ := fun μ => by
    have := hM2 μ; dsimp only [b']; split_ifs <;> omega
  have hw₀_supp : ∀ (q : Plaquette4D L) (μ : Fin 4), w₀ q ≠ 0 → IsAxisBlockPlaquette μ (b' μ) q := by
    intro q μ hnz
    have hq : q = p0 := by_contra fun hne => hnz (by dsimp only [w₀]; simp only [hne, ↓reduceIte])
    subst hq
    unfold IsAxisBlockPlaquette
    dsimp only [b']
    rw [hp0_site]
    by_cases h : p0.1.2.1 = μ ∨ p0.1.2.2 = μ
    · simp only [h, ↓reduceIte]; change (0 : ZMod (L μ)).val + 1 < 2; rw [ZMod.val_zero]; decide
    · simp only [h, ↓reduceIte]; change (0 : ZMod (L μ)).val < 1; rw [ZMod.val_zero]; decide
  rcases plaqWeightExp_chessboard_4D (N := N) (γ := γ) heven hM2 hb'1 hb'M hβ_nn w₀
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    hw₀_supp with
    ⟨Q, w_rep, hQ1, hQ_lb, hpow, hw_rep_nn, hw_rep_le, hw_rep_anc⟩
  have hprod_b' : (∏ μ : Fin 4, ((2 : ℝ) / (4 * (b' μ : ℝ) - 1))) = (16 : ℝ) / 441 :=
    prod_single_plaq_box p0.1.2.1 p0.1.2.2 p0.2
  rw [hprod_b'] at hQ_lb
  have hw_rep_avoid3 : ∀ q, w_rep q ≠ 0 → q.1.2.2 ≠ 3 := by
    intro q hnz
    rcases hw_rep_anc q hnz with ⟨q₀, hq₀_nz, hdir⟩
    have hq₀ : q₀ = p0 := by_contra fun hne => hq₀_nz (by dsimp only [w₀]; simp only [hne, ↓reduceIte])
    rw [congrArg Prod.snd hdir, hq₀, congrArg Prod.snd hp0_dir]
    exact hp'_ne3
  have hstage1 := wilsonExpectation_plaqWeightExp_le_of_avoid_axis3 hN hL2 hβ hlogL3
    w_rep hw_rep_nn (fun q => le_trans (hw_rep_le q) hγβ) hw_rep_avoid3
  have hcomb := le_trans hpow hstage1
  have hres := le_exp_div_of_pow_le_exp_mul
    (wilsonExpectation_plaqWeightExp_pos β w₀)
    (le_of_lt (stage1CancelRate_pos hN))
    (by norm_num : (0 : ℝ) < 16 / 441)
    hQ1 hQ_lb hcomb
  unfold balabanPeierlsConst
  have hdiv_eq : stage1CancelRate N / ((16 : ℝ) / 441) = ((441 : ℝ) / 16) * stage1CancelRate N := by
    ring
  rwa [hdiv_eq] at hres

/-- **Balaban Large-Field Peierls Exponential Moment Concentration**:
For every `N ≥ 2`, every even 4D periodic torus `L` (`∀ μ, L μ = 2 * M μ`, `∀ μ, 2 ≤ M μ`), every
`1 ≤ β` with `∀ μ, Real.log β ≤ (L μ : ℝ)`, every weight `0 ≤ γ ≤ β`, and **every** plaquette
`p : Plaquette4D L`,
`⟨exp(γ * (1 - Re Tr(U_p) / N))⟩_β ≤ balabanPeierlsConst N`,
with an explicit `O_N(1)` constant completely independent of both `β` and `L`! -/
theorem balaban_largeField_peierls_exp_le_const {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β)
    (hlogL : ∀ μ : Fin 4, Real.log β ≤ (L μ : ℝ))
    (p : Plaquette4D L) :
    wilsonExpectation N L β
        (fun U => Real.exp (γ * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))) ≤
      balabanPeierlsConst N := by
  rcases exists_orth_axis_fin4 p.1.2.1 p.1.2.2 p.2 with ⟨τ, hτ1, hτ2⟩
  have hσ_ex : ∃ σ : Equiv.Perm (Fin 4), σ.symm 3 = τ :=
    ⟨Equiv.swap τ 3, by simp⟩
  rcases hσ_ex with ⟨σ, hσ_symm3⟩
  have hp'_ne3 : (permutePlaquetteEquiv σ L p).1.2.2 ≠ 3 := by
    intro h3
    have hmax : max (σ p.1.2.1) (σ p.1.2.2) = 3 := h3
    have hor : σ p.1.2.1 = 3 ∨ σ p.1.2.2 = 3 := by
      rcases le_total (σ p.1.2.1) (σ p.1.2.2) with hle | hge
      · right; rwa [max_eq_right hle] at hmax
      · left; rwa [max_eq_left hge] at hmax
    rcases hor with h | h
    · exact hτ1 (by rw [← hσ_symm3, ← h, σ.symm_apply_apply])
    · exact hτ2 (by rw [← hσ_symm3, ← h, σ.symm_apply_apply])
  rw [← wilsonExpectation_pullPermute σ β
    (fun U => Real.exp (γ * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))))]
  have h1 :
      (fun U' : GaugeConfig N (permuteDim σ L) =>
        Real.exp (γ * (1 - (plaquetteHolonomy (pullPermute N L σ U') p).1.trace.re / (N : ℝ)))) =
      fun U' : GaugeConfig N (permuteDim σ L) =>
        Real.exp (γ * (1 - (plaquetteHolonomy U' (permutePlaquetteEquiv σ L p)).1.trace.re / (N : ℝ))) := by
    funext U'
    rw [re_trace_plaquetteHolonomy_pullPermute]
  rw [h1]
  exact balaban_largeField_peierls_of_ne3 hN
    (fun μ => heven (σ.symm μ))
    (fun μ => hM2 (σ.symm μ))
    hβ hγ0 hγβ (hlogL (σ.symm 3))
    (permutePlaquetteEquiv σ L p) hp'_ne3

/-- **Balaban Large-Field Peierls Exponential Markov Tail Bound**:
On every even 4D periodic torus `L` (`∀ μ, L μ = 2 * M μ`, `∀ μ, 2 ≤ M μ`) at coupling `1 ≤ β`
with `∀ μ, Real.log β ≤ (L μ : ℝ)` (`N ≥ 2`), the Wilson Gibbs probability that any plaquette
`p : Plaquette4D L` deviates by `1 - Re Tr(U_p) / N ≥ δ` (`δ : ℝ`) is exponentially small in `β * δ`:
`ℙ_β(1 - Re Tr(U_p) / N ≥ δ) ≤ balabanPeierlsConst N * exp(-β * δ)`. -/
theorem balaban_largeField_markov_tail_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogL : ∀ μ : Fin 4, Real.log β ≤ (L μ : ℝ))
    (p : Plaquette4D L) (δ : ℝ) :
    (∫ U in {U : GaugeConfig N L | δ ≤ 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)},
        boltzmannWeight β U ∂(configHaar N L)) /
      partitionFunction N L β ≤
      balabanPeierlsConst N * Real.exp (-β * δ) := by
  have hβ_nn : 0 ≤ β := by linarith
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  let defFn : GaugeConfig N L → ℝ :=
    fun U => 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
  have hdef_cont : Continuous defFn :=
    continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _)
  let Eδ : Set (GaugeConfig N L) := {U : GaugeConfig N L | δ ≤ defFn U}
  have hEδ_meas : MeasurableSet Eδ := (isClosed_le continuous_const hdef_cont).measurableSet
  rw [← integral_indicator hEδ_meas]
  have hdom_cont : Continuous (fun U : GaugeConfig N L =>
      Real.exp (-β * δ) * (Real.exp (β * defFn U) * boltzmannWeight β U)) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul hdef_cont)).mul
      (continuous_boltzmannWeight β))
  have hint_ind : Integrable (Eδ.indicator (boltzmannWeight β)) (configHaar N L) :=
    ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEδ_meas
  have hint_dom : Integrable (fun U : GaugeConfig N L =>
      Real.exp (-β * δ) * (Real.exp (β * defFn U) * boltzmannWeight β U)) (configHaar N L) :=
    hdom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : GaugeConfig N L,
      Eδ.indicator (boltzmannWeight β) U ≤
        Real.exp (-β * δ) * (Real.exp (β * defFn U) * boltzmannWeight β U) := by
    intro U
    by_cases hU : U ∈ Eδ
    · rw [Set.indicator_of_mem hU]
      have hle : β * δ ≤ β * defFn U := mul_le_mul_of_nonneg_left hU hβ_nn
      have hexp1 : (1 : ℝ) ≤ Real.exp (-β * δ) * Real.exp (β * defFn U) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      calc boltzmannWeight β U
          = 1 * boltzmannWeight β U := (one_mul _).symm
        _ ≤ (Real.exp (-β * δ) * Real.exp (β * defFn U)) * boltzmannWeight β U :=
            mul_le_mul_of_nonneg_right hexp1 (le_of_lt (boltzmannWeight_pos β U))
        _ = Real.exp (-β * δ) * (Real.exp (β * defFn U) * boltzmannWeight β U) := by ring
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
  have hint_le :
      (∫ U, Eδ.indicator (boltzmannWeight β) U ∂(configHaar N L)) / partitionFunction N L β ≤
        Real.exp (-β * δ) * wilsonExpectation N L β (fun U => Real.exp (β * defFn U)) := by
    calc (∫ U, Eδ.indicator (boltzmannWeight β) U ∂(configHaar N L)) / partitionFunction N L β
        ≤ (∫ U, Real.exp (-β * δ) * (Real.exp (β * defFn U) * boltzmannWeight β U)
            ∂(configHaar N L)) / partitionFunction N L β :=
          div_le_div_of_nonneg_right (integral_mono hint_ind hint_dom hpt) (le_of_lt hZ_pos)
      _ = Real.exp (-β * δ) * wilsonExpectation N L β (fun U => Real.exp (β * defFn U)) := by
          unfold wilsonExpectation
          rw [integral_const_mul, mul_div_assoc]
  have hpeierls := balaban_largeField_peierls_exp_le_const hN heven hM2 hβ hβ_nn le_rfl hlogL p
  calc (∫ U, Eδ.indicator (boltzmannWeight β) U ∂(configHaar N L)) / partitionFunction N L β
      ≤ Real.exp (-β * δ) * wilsonExpectation N L β (fun U => Real.exp (β * defFn U)) := hint_le
    _ ≤ Real.exp (-β * δ) * balabanPeierlsConst N :=
        mul_le_mul_of_nonneg_left hpeierls (le_of_lt (Real.exp_pos _))
    _ = balabanPeierlsConst N * Real.exp (-β * δ) := mul_comm _ _

/-- Explicit `N`-only (`β`- and `L`-independent!) upper constant for `restPair S_{P_{12}} β 1 1`
when `Real.log β ≤ (L 3 : ℝ)`. -/
noncomputable def spatialPlaqRestConst (N : ℕ) : ℝ :=
  Real.exp (((1029 : ℝ) / 16) * stage1CancelRate N)

theorem spatialPlaqRestConst_pos (N : ℕ) : 0 < spatialPlaqRestConst N :=
  Real.exp_pos _

/-- **`O_N(1)` `β`-Independent Weak-Coupling Upper Bound on `restPair` for `zeroSliceSpatialPlaquette`**:
Because all 4 crossing plaquettes of `zeroSlicePlaquette12 x` lie in the `(0, 1)` and `(0, 2)`
planes (`p.1.2.2 ≠ 3`) inside a `2 × 2 × 2 × 1` box (`(2/7)³ (2/3) = 16 / 1029`), 4D chessboard
replication + Stage-1 peeling cancellation yields the `β`- and `L`-independent bound
`restPair S_{P_{12}} β 1 1 ≤ spatialPlaqRestConst N` for all `1 ≤ β` with `Real.log β ≤ (L 3 : ℝ)`. -/
theorem restPair_spatialPlaquette_le_const_of_log_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    [DecidableEq (CrossingPlaqSub (M 0) L)] (x : Site4D L) :
    let hp0 : ∀ _ : Unit, (zeroSlicePlaquette12 x).1.1 0 = 0 :=
      fun _ => by simp [zeroSlicePlaquette12]
    let hpμ : ∀ _ : Unit, (zeroSlicePlaquette12 x).1.2.1 ≠ 0 :=
      fun _ => by change (1 : Fin 4) ≠ 0; decide
    let S := plaquetteAvgCrossSet (M 0) (fun _ : Unit => zeroSlicePlaquette12 x) hp0 hpμ
    restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) ≤
      spatialPlaqRestConst N := by
  intro hp0 hpμ S
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ_nn : 0 ≤ β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
  let y : Site4D L := Function.update x 0 0
  let S_img : Finset (Plaquette4D L) := S.image Subtype.val
  let w₀ : Plaquette4D L → ℝ :=
    fun q => if (plaquetteTranslateEquiv L y) q ∈ S_img then β else 0
  have hexp_eq :
      wilsonExpectation N L β
          (fun U => Real.exp (∑ pc ∈ S, β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ)))) =
        wilsonExpectation N L β (plaqWeightExp w₀) := by
    rw [← wilsonExpectation_configTranslate (N := N) (L := L) y β (plaqWeightExp w₀)]
    congr 1; funext U
    rw [plaqWeightExp_configTranslate]
    unfold plaqWeightExp
    congr 1
    have himg :
        (∑ pc ∈ S, β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ))) =
          ∑ p ∈ S_img, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
      dsimp only [S_img]
      exact (Finset.sum_image
        (f := fun p : Plaquette4D L => β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
        (g := (Subtype.val : CrossingPlaqSub (M 0) L → Plaquette4D L))
        (s := S)
        fun _ _ _ _ h => Subtype.ext h).symm
    rw [himg]
    have hpt_w : ∀ p : Plaquette4D L,
        w₀ ((plaquetteTranslateEquiv L y).symm p) *
          (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
        if p ∈ S_img then β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) else 0 := by
      intro p
      dsimp only [w₀]
      rw [Equiv.apply_symm_apply]
      split_ifs <;> ring
    simp_rw [hpt_w]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hexp_eq]
  let b : Fin 4 → ℕ := ![2, 2, 2, 1]
  have hb1 : ∀ μ : Fin 4, 1 ≤ b μ := fun μ => by fin_cases μ <;> decide
  have hbM : ∀ μ : Fin 4, b μ ≤ M μ := fun μ => by
    fin_cases μ
    · exact hM2 0
    · exact hM2 1
    · exact hM2 2
    · exact le_trans (by decide : 1 ≤ 2) (hM2 3)
  have hw₀_info : ∀ q : Plaquette4D L, w₀ q ≠ 0 →
      q.1.2.2 ≠ 3 ∧ ∀ μ : Fin 4, IsAxisBlockPlaquette μ (b μ) q := by
    intro q hnz
    have hmem : plaquetteTranslateEquiv L y q ∈ S_img :=
      by_contra fun hnot => hnz (by dsimp only [w₀]; simp only [hnot, ↓reduceIte])
    rcases Finset.mem_image.mp hmem with ⟨pc, hpcS, hpc_eq⟩
    have hpc_single : pc ∈ singlePlaqCrossSet (M 0) (zeroSlicePlaquette12 x) (hp0 ()) (hpμ ()) := by
      simpa [S, plaquetteAvgCrossSet] using hpcS
    have hq_eq : q = (plaquetteTranslateEquiv L y).symm pc.1 := by
      rw [hpc_eq, Equiv.symm_apply_apply]
    have hval1 : ∀ τ : Fin 4, ((1 : ZMod (L τ))).val = 1 := fun τ => by
      have : 1 < L τ := lt_of_lt_of_le (by decide : 1 < 2) (hL2 τ)
      simpa using ZMod.val_natCast_of_lt this
    unfold singlePlaqCrossSet at hpc_single
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpc_single
    have hcheck : ∀ (z : Site4D L) (hz0 : z 0 = 0) (ρ : Fin 4) (hρ0 : ρ ≠ 0),
        ρ ≠ 3 →
        (∀ μ : Fin 4, (z μ - y μ).val ≤ (if μ = 1 ∨ μ = 2 then (if ρ = μ then 0 else 1) else 0)) →
        let q' := (plaquetteTranslateEquiv L y).symm (pcOfZeroSliceLink (M 0) z hz0 hρ0).1
        q'.1.2.2 ≠ 3 ∧ ∀ μ : Fin 4, IsAxisBlockPlaquette μ (b μ) q' := by
      intro z hz0 ρ hρ0 hρ3 hcoord q'
      refine ⟨hρ3, fun μ => ?_⟩
      unfold IsAxisBlockPlaquette
      have hq'_site : (q'.1.1 μ).val = (z μ - y μ).val := by
        change (siteTranslate (-y) z μ).val = (z μ - y μ).val
        simp [siteTranslate, sub_eq_add_neg]
      have hq'_d1 : q'.1.2.1 = 0 := rfl
      have hq'_d2 : q'.1.2.2 = ρ := rfl
      rw [hq'_site, hq'_d1, hq'_d2]
      have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
      rcases hμ_cases with rfl | rfl | rfl | rfl
      · have hc0 := hcoord 0
        simp [b] at hc0 ⊢; omega
      · have hc1 := hcoord 1
        by_cases hρ1 : ρ = 1 <;> simp [b, hρ1] at hc1 ⊢ <;> omega
      · have hc2 := hcoord 2
        by_cases hρ2 : ρ = 2 <;> simp [b, hρ2] at hc2 ⊢ <;> omega
      · have hc3 := hcoord 3
        simp [b, hρ3] at hc3 ⊢; omega
    rcases hpc_single with h0 | h1 | h2 | h3
    · rw [hq_eq, h0]
      refine hcheck y (hp0 ()) 1 (hpμ ()) (by decide) fun μ => ?_
      simp
    · rw [hq_eq, h1]
      refine hcheck (shiftSite y 1) _ 2 _ (by decide) fun μ => ?_
      by_cases hμ1 : μ = 1
      · subst hμ1; simp [shiftSite, hval1 1]
      · simp [shiftSite, Function.update_of_ne hμ1]
    · rw [hq_eq, h2]
      refine hcheck (shiftSite y 2) _ 1 (hpμ ()) (by decide) fun μ => ?_
      by_cases hμ2 : μ = 2
      · subst hμ2; simp [shiftSite, hval1 2]
      · simp [shiftSite, Function.update_of_ne hμ2]
    · rw [hq_eq, h3]
      refine hcheck y (hp0 ()) 2 _ (by decide) fun μ => ?_
      simp
  rcases plaqWeightExp_chessboard_4D (N := N) (γ := β) heven hM2 hb1 hbM hβ_nn w₀
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    (fun q μ hnz => (hw₀_info q hnz).2 μ) with
    ⟨Q, w_rep, hQ1, hQ_lb, hpow, hw_rep_nn, hw_rep_le, hw_rep_anc⟩
  have hprod_b : (∏ μ : Fin 4, ((2 : ℝ) / (4 * (b μ : ℝ) - 1))) = (16 : ℝ) / 1029 := by
    dsimp only [b]; simp [Fin.prod_univ_four]; norm_num
  rw [hprod_b] at hQ_lb
  have hw_rep_avoid3 : ∀ q, w_rep q ≠ 0 → q.1.2.2 ≠ 3 := by
    intro q hnz
    rcases hw_rep_anc q hnz with ⟨q₀, hq₀_nz, hdir⟩
    rw [congrArg Prod.snd hdir]
    exact (hw₀_info q₀ hq₀_nz).1
  have hstage1 := wilsonExpectation_plaqWeightExp_le_of_avoid_axis3 hN hL2 hβ hlogL3
    w_rep hw_rep_nn hw_rep_le hw_rep_avoid3
  have hres := le_exp_div_of_pow_le_exp_mul
    (wilsonExpectation_plaqWeightExp_pos β w₀)
    (le_of_lt (stage1CancelRate_pos hN))
    (by norm_num : (0 : ℝ) < 16 / 1029)
    hQ1 hQ_lb (le_trans hpow hstage1)
  unfold spatialPlaqRestConst
  have hdiv_eq : stage1CancelRate N / ((16 : ℝ) / 1029) = ((1029 : ℝ) / 16) * stage1CancelRate N := by
    ring
  rwa [hdiv_eq] at hres

/-- **Unconditional 4D-Volume-Uniform Polynomial-in-`β` Bound on `restPair S β 1 1` for Any
Localized Spatial Box `b₁ × b₂ × b₃`** (requiring **no** `Real.log β ≤ L` hypothesis!):
For every `N ≥ 2`, every even 4D periodic torus `L` (`∀ μ, L μ = 2 * M μ`, `∀ μ, 2 ≤ M μ`), every
`1 ≤ β`, and any localized crossing-plaquette set `S ⊆ CrossingPlaqSub (M 0) L` at slice `x_0 = 0`
whose spatial translation by `-z` (`z 0 = 0`) lies in `IsAxisBlockPlaquette i.succ (b_sp i)`
(`1 ≤ b_sp i ≤ M i.succ`),
`restPair S β 1 1 ≤ exp((6 / c_box) * freeEnergyLieLowerOffset N) * β ^ ⌈2 (N² - 1) / c_box⌉₊`
where `c_box = (2 / 7) * ∏ i : Fin 3, (2 / (4 b_sp i - 1)) > 0`. -/
theorem restPair_one_one_le_poly_of_spatialBox {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {b_sp : Fin 3 → ℕ} (hb1 : ∀ i : Fin 3, 1 ≤ b_sp i) (hbM : ∀ i : Fin 3, b_sp i ≤ M i.succ)
    {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (CrossingPlaqSub (M 0) L))
    (z : Site4D L) (hz0 : z 0 = 0)
    (hS_zero : ∀ pc ∈ S, pc.1.1.1 0 = 0)
    (hS_box : ∀ pc ∈ S, ∀ i : Fin 3,
      IsAxisBlockPlaquette i.succ (b_sp i) ((plaquetteTranslateEquiv L z).symm pc.1)) :
    let c_box : ℝ := ((2 : ℝ) / 7) * ∏ i : Fin 3, ((2 : ℝ) / (4 * (b_sp i : ℝ) - 1))
    restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) ≤
      Real.exp ((6 / c_box) * freeEnergyLieLowerOffset N) *
        β ^ Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / c_box) := by
  intro c_box
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
  have hc_box_pos : 0 < c_box := by
    dsimp only [c_box]
    refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => ?_)
    have : (1 : ℝ) ≤ (b_sp i : ℝ) := by exact_mod_cast hb1 i
    exact div_pos (by norm_num) (by linarith)
  rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
  let S_img : Finset (Plaquette4D L) := S.image Subtype.val
  let w₀ : Plaquette4D L → ℝ :=
    fun q => if (plaquetteTranslateEquiv L z) q ∈ S_img then β else 0
  have hexp_eq :
      wilsonExpectation N L β
          (fun U => Real.exp (∑ pc ∈ S, β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ)))) =
        wilsonExpectation N L β (plaqWeightExp w₀) := by
    rw [← wilsonExpectation_configTranslate (N := N) (L := L) z β (plaqWeightExp w₀)]
    congr 1; funext U
    rw [plaqWeightExp_configTranslate]
    unfold plaqWeightExp
    congr 1
    have himg :
        (∑ pc ∈ S, β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ))) =
          ∑ p ∈ S_img, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
      dsimp only [S_img]
      exact (Finset.sum_image
        (f := fun p : Plaquette4D L => β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
        (g := (Subtype.val : CrossingPlaqSub (M 0) L → Plaquette4D L))
        (s := S)
        fun _ _ _ _ h => Subtype.ext h).symm
    rw [himg]
    have hpt_w : ∀ p : Plaquette4D L,
        w₀ ((plaquetteTranslateEquiv L z).symm p) *
          (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
        if p ∈ S_img then β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) else 0 := by
      intro p
      dsimp only [w₀]
      rw [Equiv.apply_symm_apply]
      split_ifs <;> ring
    simp_rw [hpt_w]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hexp_eq]
  let b : Fin 4 → ℕ := Fin.cases 2 b_sp
  have hb_all1 : ∀ μ : Fin 4, 1 ≤ b μ :=
    Fin.cases (by decide : 1 ≤ 2) (fun i => hb1 i)
  have hb_allM : ∀ μ : Fin 4, b μ ≤ M μ :=
    Fin.cases (hM2 0) (fun i => hbM i)
  have hw₀_supp : ∀ (q : Plaquette4D L) (μ : Fin 4), w₀ q ≠ 0 → IsAxisBlockPlaquette μ (b μ) q := by
    intro q μ hnz
    have hmem : plaquetteTranslateEquiv L z q ∈ S_img :=
      by_contra fun hnot => hnz (by dsimp only [w₀]; simp only [hnot, ↓reduceIte])
    rcases Finset.mem_image.mp hmem with ⟨pc, hpcS, hpc_eq⟩
    have hq_eq : q = (plaquetteTranslateEquiv L z).symm pc.1 := by
      rw [hpc_eq, Equiv.symm_apply_apply]
    rw [hq_eq]
    refine Fin.cases ?_ (fun i => hS_box pc hpcS i) μ
    -- `μ = 0`: `pc` is a crossing plaquette (`pc.1.1.2.1 = 0`) at `pc.1.1.1 0 = 0`, `z 0 = 0`
    unfold IsAxisBlockPlaquette
    have hd0 : ((plaquetteTranslateEquiv L z).symm pc.1).1.2.1 = 0 := pc.2.1
    have ht0 : ((plaquetteTranslateEquiv L z).symm pc.1).1.1 0 = 0 := by
      change siteTranslate (-z) pc.1.1.1 0 = 0
      simp [siteTranslate, hS_zero pc hpcS, hz0]
    simp only [hd0, true_or, ↓reduceIte, ht0, ZMod.val_zero]
    change 0 + 1 < 2; decide
  rcases plaqWeightExp_chessboard_4D (N := N) (γ := β) heven hM2 hb_all1 hb_allM hβ_nn w₀
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    hw₀_supp with
    ⟨Q, w_rep, hQ1, hQ_lb, hpow, hw_rep_nn, hw_rep_le, _⟩
  have hprod_b : (∏ μ : Fin 4, ((2 : ℝ) / (4 * (b μ : ℝ) - 1))) = c_box := by
    rw [Fin.prod_univ_succ]
    dsimp only [b, c_box, Fin.cases_zero, Fin.cases_succ]
    norm_num
  rw [hprod_b] at hQ_lb
  -- Bound `wilsonExpectation N L β (plaqWeightExp w_rep) ≤ 1 / partitionFunction N L β`
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hnum_le1 :
      (∫ U : GaugeConfig N L, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L)) ≤ 1 := by
    have hpt1 : ∀ U : GaugeConfig N L, plaqWeightExp w_rep U * boltzmannWeight β U ≤ 1 := by
      intro U
      unfold plaqWeightExp boltzmannWeight wilsonAction
      rw [← Real.exp_add]
      calc Real.exp ((∑ p : Plaquette4D L,
              w_rep p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              -(β * ∑ p : Plaquette4D L,
                (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))))
          ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            have hterm_le0 : ∀ p : Plaquette4D L,
                w_rep p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
                  -(β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ≤ 0 := by
              intro p
              have hdef := plaquetteDefect_nonneg hN1 U p
              have hsub : 0 ≤ (β - w_rep p) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
                mul_nonneg (sub_nonneg.mpr (hw_rep_le p)) hdef
              linarith
            exact Finset.sum_nonpos fun p _ => hterm_le0 p
        _ = 1 := Real.exp_zero
    have hint1 :
        (∫ U : GaugeConfig N L, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L)) ≤
          ∫ _ : GaugeConfig N L, (1 : ℝ) ∂(configHaar N L) :=
      integral_mono
        (((continuous_plaqWeightExp w_rep).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (integrable_const 1)
        hpt1
    have hprob : (∫ _ : GaugeConfig N L, (1 : ℝ) ∂(configHaar N L)) = 1 := by simp
    linarith
  -- Bound `1 / partitionFunction N L β` via `freeEnergyDensity4D_ge_exact_lie_slope`
  set V : ℝ := (Fintype.card (Site4D L) : ℝ)
  have hV_ge1 : (1 : ℝ) ≤ V := by
    dsimp only [V]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
  have hP_card : (Fintype.card (Plaquette4D L) : ℝ) = 6 * V := by
    have h1 := three_mul_card_link4D_eq_two_mul_card_plaquette4D L
    have h2 : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
      change Fintype.card (Site4D L × Fin 4) = _
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hnat : Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by omega
    dsimp only [V]; exact_mod_cast hnat
  set R_rate : ℝ := 6 * freeEnergyLieLowerOffset N + 2 * ((N : ℝ) ^ 2 - 1) * Real.log β
  have hR_nn : 0 ≤ R_rate := by
    dsimp only [R_rate]
    unfold freeEnergyLieLowerOffset
    have : 0 ≤ |Real.log (sunLieLowerConst N *
        ((min (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))
          (1 / Real.sqrt (8 * (N : ℝ)))) ^ (N ^ 2 - 1)))| := abs_nonneg _
    positivity
  have hexp_rep_le : wilsonExpectation N L β (plaqWeightExp w_rep) ≤ Real.exp (R_rate * V) := by
    have hfe := freeEnergyDensity4D_ge_exact_lie_slope hN L hβ
    unfold freeEnergyDensity4D at hfe
    rw [hP_card, le_div_iff₀ (by positivity : (0 : ℝ) < 6 * V)] at hfe
    have hexp_den :
        (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
          (((N : ℝ) ^ 2 - 1) / (12 * V)) * Real.log β -
          freeEnergyLieLowerOffset N) * (6 * V) =
        -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * V * Real.log β -
          (((N : ℝ) ^ 2 - 1) / 2) * Real.log β -
          6 * freeEnergyLieLowerOffset N * V := by
      field_simp [ne_of_gt hV_pos]; ring
    change (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
        (((N : ℝ) ^ 2 - 1) / (12 * V)) * Real.log β -
        freeEnergyLieLowerOffset N) * (6 * V) ≤ Real.log (partitionFunction N L β) at hfe
    rw [hexp_den] at hfe
    have hsub_V : (((N : ℝ) ^ 2 - 1) / 2) * Real.log β ≤
        (((N : ℝ) ^ 2 - 1) / 2) * V * Real.log β := by
      have : (((N : ℝ) ^ 2 - 1) / 2) * Real.log β * 1 ≤
          (((N : ℝ) ^ 2 - 1) / 2) * Real.log β * V :=
        mul_le_mul_of_nonneg_left hV_ge1 (by positivity)
      linarith
    have hlogZ_ge : -(R_rate * V) ≤ Real.log (partitionFunction N L β) := by
      dsimp only [R_rate]; linarith
    have hinvZ : 1 / partitionFunction N L β ≤ Real.exp (R_rate * V) := by
      rw [one_div, ← Real.exp_log hZ_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    unfold wilsonExpectation
    calc (∫ U, plaqWeightExp w_rep U * boltzmannWeight β U ∂(configHaar N L)) /
          partitionFunction N L β
        ≤ 1 / partitionFunction N L β := div_le_div_of_nonneg_right hnum_le1 (le_of_lt hZ_pos)
      _ ≤ Real.exp (R_rate * V) := hinvZ
  have hroot := le_exp_div_of_pow_le_exp_mul
    (wilsonExpectation_plaqWeightExp_pos β w₀) hR_nn hc_box_pos hQ1 hQ_lb
    (le_trans hpow hexp_rep_le)
  have hsplit_rate :
      R_rate / c_box =
        (6 / c_box) * freeEnergyLieLowerOffset N +
          ((2 * ((N : ℝ) ^ 2 - 1)) / c_box) * Real.log β := by
    dsimp only [R_rate]; field_simp [ne_of_gt hc_box_pos]
  rw [hsplit_rate, Real.exp_add] at hroot
  refine le_trans hroot (mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _)))
  set D_ceil : ℕ := Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / c_box)
  have hceil_ge : (2 * ((N : ℝ) ^ 2 - 1)) / c_box ≤ (D_ceil : ℝ) := Nat.le_ceil _
  calc Real.exp (((2 * ((N : ℝ) ^ 2 - 1)) / c_box) * Real.log β)
      ≤ Real.exp ((D_ceil : ℝ) * Real.log β) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hceil_ge hlogβ_nn)
    _ = (Real.exp (Real.log β)) ^ D_ceil := Real.exp_nat_mul (Real.log β) D_ceil
    _ = β ^ D_ceil := by rw [Real.exp_log hβ_pos]

/-! ## Section 4: Polynomial-in-`β⁻¹` Positive-Time Correlator Survival, `O_N(ln β)` Effective-Mass
Ceiling & Logarithmic Continuum UV Contact-Horizon Schedule -/

/-- Explicit `N`-only polynomial prefactor for `(C_{P_{12}}(0))² ≤ K(N) * β^{4 N²} * C_{P_{12}}(1)`
when `Real.log β ≤ (L 3 : ℝ)`. -/
noncomputable def spatialPlaqSharpPolyConst (N : ℕ) : ℝ :=
  Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) * spatialPlaqRestConst N

theorem spatialPlaqSharpPolyConst_pos (N : ℕ) : 0 < spatialPlaqSharpPolyConst N := by
  unfold spatialPlaqSharpPolyConst
  have : (0 : ℝ) < 2 + 8192 * (N : ℝ) ^ 10 := by positivity
  exact mul_pos (mul_pos (Real.exp_pos _) this) (spatialPlaqRestConst_pos N)

/-- Unconditional polynomial degree in `β` for `zeroSliceSpatialPlaquette`. -/
noncomputable def spatialPlaqPolyDeg (N : ℕ) : ℕ :=
  4 * N ^ 2 + Nat.ceil (((2401 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1))

/-- Unconditional `N`-only polynomial prefactor for `zeroSliceSpatialPlaquette`. -/
noncomputable def spatialPlaqPolyConst (N : ℕ) : ℝ :=
  Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) *
    Real.exp (((7203 : ℝ) / 8) * freeEnergyLieLowerOffset N)

theorem spatialPlaqPolyConst_pos (N : ℕ) : 0 < spatialPlaqPolyConst N := by
  unfold spatialPlaqPolyConst
  have : (0 : ℝ) < 2 + 8192 * (N : ℝ) ^ 10 := by positivity
  exact mul_pos (mul_pos (Real.exp_pos _) this) (Real.exp_pos _)

/-- Unconditional polynomial degree in `β` for `zeroSliceCubicScalarPlaquette`. -/
noncomputable def cubicPlaqPolyDeg (N : ℕ) : ℕ :=
  12 * N ^ 2 + Nat.ceil (((2401 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1))

/-- Unconditional `N`-only polynomial prefactor for `zeroSliceCubicScalarPlaquette`. -/
noncomputable def cubicPlaqPolyConst (N : ℕ) : ℝ :=
  Real.exp 24 * (2 + 8192 * (N : ℝ) ^ 10) *
    Real.exp (((7203 : ℝ) / 8) * freeEnergyLieLowerOffset N)

theorem cubicPlaqPolyConst_pos (N : ℕ) : 0 < cubicPlaqPolyConst N := by
  unfold cubicPlaqPolyConst
  have : (0 : ℝ) < 2 + 8192 * (N : ℝ) ^ 10 := by positivity
  exact mul_pos (mul_pos (Real.exp_pos _) this) (Real.exp_pos _)

/-- Unconditional polynomial degree in `β` for the 12-plaquette `O_h`-symmetric scalar glueball
clover `zeroSliceOctahedralScalarPlaquette`. -/
noncomputable def octahedralPlaqPolyDeg (N : ℕ) : ℕ :=
  48 * N ^ 2 + Nat.ceil (((9317 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1))

/-- Unconditional `N`-only polynomial prefactor for `zeroSliceOctahedralScalarPlaquette`. -/
noncomputable def octahedralPlaqPolyConst (N : ℕ) : ℝ :=
  Real.exp 96 * (2 + 8192 * (N : ℝ) ^ 10) *
    Real.exp (((27951 : ℝ) / 8) * freeEnergyLieLowerOffset N)

theorem octahedralPlaqPolyConst_pos (N : ℕ) : 0 < octahedralPlaqPolyConst N := by
  unfold octahedralPlaqPolyConst
  have : (0 : ℝ) < 2 + 8192 * (N : ℝ) ^ 10 := by positivity
  exact mul_pos (mul_pos (Real.exp_pos _) this) (Real.exp_pos _)

/-- Spatial-box localization helper: every crossing plaquette of any zero-slice spatial plaquette
`p₀` anchored at `y` (`y 0 = 0`) lies in the `2 × 2 × 2` spatial origin box after translation by `-y`. -/
private theorem singlePlaqCrossSet_base_in_box2 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL2 : ∀ μ : Fin 4, 2 ≤ L μ) (M0 : ℕ)
    (y : Site4D L)
    (p₀ : Plaquette4D L) (hp_base : p₀.1.1 = y)
    (hp0 : p₀.1.1 0 = 0) (hpμ : p₀.1.2.1 ≠ 0) :
    ∀ pc ∈ singlePlaqCrossSet M0 p₀ hp0 hpμ,
      pc.1.1.1 0 = 0 ∧
        ∀ i : Fin 3, IsAxisBlockPlaquette i.succ 2 ((plaquetteTranslateEquiv L y).symm pc.1) := by
  have hval1 : ∀ τ : Fin 4, ((1 : ZMod (L τ))).val = 1 := fun τ => by
    have : 1 < L τ := lt_of_lt_of_le (by decide : 1 < 2) (hL2 τ)
    simpa using ZMod.val_natCast_of_lt this
  have hμ_ne_ν : p₀.1.2.1 ≠ p₀.1.2.2 := ne_of_lt p₀.2
  have hbox_of :
      ∀ (w : Site4D L) (hw0 : w 0 = 0) (ρ : Fin 4) (hρ0 : ρ ≠ 0),
        (∀ i : Fin 3, w i.succ = y i.succ ∨ (w i.succ = y i.succ + 1 ∧ ρ ≠ i.succ)) →
        (pcOfZeroSliceLink M0 w hw0 hρ0).1.1.1 0 = 0 ∧
          ∀ i : Fin 3,
            IsAxisBlockPlaquette i.succ 2
              ((plaquetteTranslateEquiv L y).symm (pcOfZeroSliceLink M0 w hw0 hρ0).1) := by
    intro w hw0 ρ hρ0 hcoord
    refine ⟨hw0, fun i => ?_⟩
    unfold IsAxisBlockPlaquette
    let q' := (plaquetteTranslateEquiv L y).symm (pcOfZeroSliceLink M0 w hw0 hρ0).1
    have hq'_site : q'.1.1 i.succ = w i.succ - y i.succ := by
      change siteTranslate (-y) w i.succ = w i.succ - y i.succ
      simp [siteTranslate, sub_eq_add_neg]
    have hq'_d1 : q'.1.2.1 = 0 := rfl
    have hq'_d2 : q'.1.2.2 = ρ := rfl
    change (if q'.1.2.1 = i.succ ∨ q'.1.2.2 = i.succ then (q'.1.1 i.succ).val + 1 < 2
      else (q'.1.1 i.succ).val < 2)
    rw [hq'_d1, hq'_d2, hq'_site]
    have h0_ne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    rcases hcoord i with hsame | ⟨hadd, hρ_ne⟩
    · rw [hsame, sub_self, ZMod.val_zero]
      split_ifs <;> decide
    · have hnot : ¬((0 : Fin 4) = i.succ ∨ ρ = i.succ) := fun h =>
        h.elim h0_ne hρ_ne
      simp only [hnot, ↓reduceIte]
      have hdiff : w i.succ - y i.succ = 1 := by rw [hadd]; ring
      rw [hdiff, hval1 i.succ]; decide
  intro pc hpc
  unfold singlePlaqCrossSet at hpc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact hbox_of p₀.1.1 hp0 p₀.1.2.1 hpμ fun i => Or.inl (by rw [hp_base])
  · refine hbox_of (shiftSite p₀.1.1 p₀.1.2.1) _ p₀.1.2.2 _ fun i => ?_
    by_cases hi : i.succ = p₀.1.2.1
    · right
      refine ⟨?_, fun h => hμ_ne_ν (hi.symm.trans h.symm)⟩
      rw [hp_base, shiftSite, hi, Function.update_self]
    · left
      rw [hp_base, shiftSite, Function.update_of_ne hi]
  · refine hbox_of (shiftSite p₀.1.1 p₀.1.2.2) _ p₀.1.2.1 hpμ fun i => ?_
    by_cases hi : i.succ = p₀.1.2.2
    · right
      refine ⟨?_, fun h => hμ_ne_ν (h.trans hi)⟩
      rw [hp_base, shiftSite, hi, Function.update_self]
    · left
      rw [hp_base, shiftSite, Function.update_of_ne hi]
  · exact hbox_of p₀.1.1 hp0 p₀.1.2.2 _ fun i => Or.inl (by rw [hp_base])

private theorem unshiftSiteIf_apply {L : Fin 4 → ℕ}
    (u : Site4D L) (τ : Fin 4) (b : Bool) (α : Fin 4) :
    unshiftSiteIf u τ b α = if b = true ∧ α = τ then u α - 1 else u α := by
  unfold unshiftSiteIf
  by_cases h : α = τ
  · subst h; cases b <;> simp
  · cases b <;> simp [h]

private instance instNonemptySpatialPlanePair :
    Nonempty { q : Fin 3 × Fin 3 // q.1 < q.2 } :=
  ⟨⟨(0, 1), by decide⟩⟩

private instance instNonemptyCloverIdx : Nonempty CloverIdx :=
  ⟨(⟨(0, 1), by decide⟩, false, false)⟩

/-- Spatial-box localization helper for the 12-plaquette `O_h`-symmetric clover: every crossing
plaquette of `zeroSliceCloverPlaquette x c` lies in the `3 × 3 × 3` spatial box anchored at
`z ρ = if ρ = 0 then 0 else x ρ - 1`. -/
private theorem singlePlaqCrossSet_clover_in_box3 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hLs3 : ∀ i : Fin 3, 3 ≤ L i.succ) (M0 : ℕ)
    (x : Site4D L) (c : CloverIdx)
    (hp0 : (zeroSliceCloverPlaquette x c).1.1 0 = 0)
    (hpμ : (zeroSliceCloverPlaquette x c).1.2.1 ≠ 0) :
    let z : Site4D L := fun ρ => if ρ = 0 then 0 else x ρ - 1
    ∀ pc ∈ singlePlaqCrossSet M0 (zeroSliceCloverPlaquette x c) hp0 hpμ,
      pc.1.1.1 0 = 0 ∧
        ∀ i : Fin 3, IsAxisBlockPlaquette i.succ 3 ((plaquetteTranslateEquiv L z).symm pc.1) := by
  intro z
  have hval1 : ∀ i : Fin 3, ((1 : ZMod (L i.succ))).val = 1 := fun i => by
    have : 1 < L i.succ := lt_of_lt_of_le (by decide : 1 < 3) (hLs3 i)
    simpa using ZMod.val_natCast_of_lt this
  have hval2 : ∀ i : Fin 3, (((2 : ℕ) : ZMod (L i.succ))).val = 2 := fun i => by
    have : 2 < L i.succ := lt_of_lt_of_le (by decide : 2 < 3) (hLs3 i)
    exact ZMod.val_natCast_of_lt this
  set p_c := zeroSliceCloverPlaquette x c
  have hμ_ne_ν : p_c.1.2.1 ≠ p_c.1.2.2 := ne_of_lt p_c.2
  have hbase_diff : ∀ i : Fin 3, p_c.1.1 i.succ - z i.succ = 0 ∨ p_c.1.1 i.succ - z i.succ = 1 := by
    intro i
    have hz_i : z i.succ = x i.succ - 1 := by
      dsimp only [z]; simp [Fin.succ_ne_zero]
    rw [hz_i]
    change unshiftSiteIf (unshiftSiteIf (Function.update x 0 0) c.1.1.1.succ c.2.1)
        c.1.1.2.succ c.2.2 i.succ - (x i.succ - 1) = 0 ∨
      unshiftSiteIf (unshiftSiteIf (Function.update x 0 0) c.1.1.1.succ c.2.1)
        c.1.1.2.succ c.2.2 i.succ - (x i.succ - 1) = 1
    have hx0 : Function.update x 0 0 i.succ = x i.succ :=
      Function.update_of_ne (Fin.succ_ne_zero i) _ _
    rw [unshiftSiteIf_apply, unshiftSiteIf_apply, hx0]
    split_ifs with ha hb
    · exact absurd (hb.2.symm.trans ha.2) hμ_ne_ν
    · left; ring
    · left; ring
    · right; ring
  have hbox_of :
      ∀ (w : Site4D L) (hw0 : w 0 = 0) (ρ : Fin 4) (hρ0 : ρ ≠ 0),
        (∀ i : Fin 3,
          (w i.succ - z i.succ = 0 ∨ w i.succ - z i.succ = 1) ∨
            ((w i.succ - z i.succ = 1 ∨ w i.succ - z i.succ = ((2 : ℕ) : ZMod (L i.succ))) ∧
              ρ ≠ i.succ)) →
        (pcOfZeroSliceLink M0 w hw0 hρ0).1.1.1 0 = 0 ∧
          ∀ i : Fin 3,
            IsAxisBlockPlaquette i.succ 3
              ((plaquetteTranslateEquiv L z).symm (pcOfZeroSliceLink M0 w hw0 hρ0).1) := by
    intro w hw0 ρ hρ0 hcoord
    refine ⟨hw0, fun i => ?_⟩
    unfold IsAxisBlockPlaquette
    let q' := (plaquetteTranslateEquiv L z).symm (pcOfZeroSliceLink M0 w hw0 hρ0).1
    have hq'_site : q'.1.1 i.succ = w i.succ - z i.succ := by
      change siteTranslate (-z) w i.succ = w i.succ - z i.succ
      simp [siteTranslate, sub_eq_add_neg]
    have hq'_d1 : q'.1.2.1 = 0 := rfl
    have hq'_d2 : q'.1.2.2 = ρ := rfl
    change (if q'.1.2.1 = i.succ ∨ q'.1.2.2 = i.succ then (q'.1.1 i.succ).val + 1 < 3
      else (q'.1.1 i.succ).val < 3)
    rw [hq'_d1, hq'_d2, hq'_site]
    have h0_ne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    rcases hcoord i with (hd0 | hd1) | ⟨hd12, hρ_ne⟩
    · rw [hd0, ZMod.val_zero]; split_ifs <;> decide
    · rw [hd1, hval1 i]; split_ifs <;> decide
    · have hnot : ¬((0 : Fin 4) = i.succ ∨ ρ = i.succ) := fun h =>
        h.elim h0_ne hρ_ne
      simp only [hnot, ↓reduceIte]
      rcases hd12 with hd1 | hd2
      · rw [hd1, hval1 i]; decide
      · rw [hd2, hval2 i]; decide
  intro pc hpc
  unfold singlePlaqCrossSet at hpc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact hbox_of p_c.1.1 hp0 p_c.1.2.1 hpμ fun i => Or.inl (hbase_diff i)
  · refine hbox_of (shiftSite p_c.1.1 p_c.1.2.1) _ p_c.1.2.2 _ fun i => ?_
    by_cases hi : i.succ = p_c.1.2.1
    · right
      refine ⟨?_, fun h => hμ_ne_ν (hi.symm.trans h.symm)⟩
      have hsh : shiftSite p_c.1.1 p_c.1.2.1 i.succ - z i.succ = (p_c.1.1 i.succ - z i.succ) + 1 := by
        rw [shiftSite, ← hi, Function.update_self]; ring
      rw [hsh]
      rcases hbase_diff i with h0 | h1
      · left; rw [h0]; ring
      · right; rw [h1]; push_cast; ring
    · left
      have hsh : shiftSite p_c.1.1 p_c.1.2.1 i.succ = p_c.1.1 i.succ := by
        simp [shiftSite, Function.update_of_ne hi]
      rw [hsh]; exact hbase_diff i
  · refine hbox_of (shiftSite p_c.1.1 p_c.1.2.2) _ p_c.1.2.1 hpμ fun i => ?_
    by_cases hi : i.succ = p_c.1.2.2
    · right
      refine ⟨?_, fun h => hμ_ne_ν (h.trans hi)⟩
      have hsh : shiftSite p_c.1.1 p_c.1.2.2 i.succ - z i.succ = (p_c.1.1 i.succ - z i.succ) + 1 := by
        rw [shiftSite, ← hi, Function.update_self]; ring
      rw [hsh]
      rcases hbase_diff i with h0 | h1
      · left; rw [h0]; ring
      · right; rw [h1]; push_cast; ring
    · left
      have hsh : shiftSite p_c.1.1 p_c.1.2.2 i.succ = p_c.1.1 i.succ := by
        simp [shiftSite, Function.update_of_ne hi]
      rw [hsh]; exact hbase_diff i
  · exact hbox_of p_c.1.1 hp0 p_c.1.2.2 _ fun i => Or.inl (hbase_diff i)

/-- **Sharp `O_N(β^{4 N²})` Equal-Time-to-Unit-Time Correlator Ratio Bound for `zeroSliceSpatialPlaquette`**
(under `Real.log β ≤ (L 3 : ℝ)`, where `restPair ≤ spatialPlaqRestConst N = O_N(1)`):
Eliminates the `e^{12 β}` exponential UV barrier in `(C_{P_{12}}(0))² / C_{P_{12}}(1)` down to
pure polynomial degree `4 N²`. -/
theorem zeroSliceSpatialPlaquette_correlator_zero_sq_le_sharp_poly_one_of_log_le
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 2 ≤ β) (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0) ^ 2 ≤
      spatialPlaqSharpPolyConst N * β ^ (4 * N ^ 2) *
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  let p : Unit → Plaquette4D L := fun _ => zeroSlicePlaquette12 x
  let hp0 : ∀ r : Unit, (p r).1.1 0 = 0 := fun _ => by simp [p, zeroSlicePlaquette12]
  let hpμ : ∀ r : Unit, (p r).1.2.1 ≠ 0 := fun _ => by change (1 : Fin 4) ≠ 0; decide
  let S := plaquetteAvgCrossSet (M 0) p hp0 hpμ
  have hboch := plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one (N := N) hN1
    (heven 0) (hM2 0) hL2 hβ p hp0 hpμ S (Subset.refl S)
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ r : Unit, (plaquetteHolonomy U (p r)).1.trace.re) /
          ((Fintype.card Unit : ℝ) * (N : ℝ))) =
      zeroSliceSpatialPlaquette x := by
    funext U; unfold zeroSliceSpatialPlaquette; simp [p]
  dsimp only at hboch
  rw [hO_eq] at hboch
  have hcardS : S.card ≤ 4 := by
    simpa [S] using card_plaquetteAvgCrossSet_le (M 0) p hp0 hpμ
  have hcardS_r : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcardS
  have hexp_le : Real.exp (2 * (S.card : ℝ)) ≤ Real.exp 8 :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : β ^ (N ^ 2 * S.card) ≤ β ^ (4 * N ^ 2) :=
    pow_le_pow_right₀ hβ1 (by nlinarith)
  have hrest_le : restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) ≤
      spatialPlaqRestConst N :=
    restPair_spatialPlaquette_le_const_of_log_le hN heven hM2 hβ1 hlogL3 x
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)
      (continuous_zeroSliceSpatialPlaquette x) 1
  have hrest_nn : 0 ≤ restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) := by
    rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  calc (sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0) ^ 2
      ≤ Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) *
          β ^ (N ^ 2 * S.card) *
          restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := hboch
    _ ≤ (Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) *
          β ^ (4 * N ^ 2) * spatialPlaqRestConst N) *
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ hC1_nn
        have h1 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) ≤
            Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
        have h2 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (N ^ 2 * S.card) ≤
            Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (4 * N ^ 2) :=
          mul_le_mul h1 hpow_le (by positivity) (by positivity)
        exact mul_le_mul h2 hrest_le hrest_nn (by positivity)
    _ = spatialPlaqSharpPolyConst N * β ^ (4 * N ^ 2) *
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
        unfold spatialPlaqSharpPolyConst; ring

/-- **Unconditional 4D-Volume-Uniform Polynomial-in-`β` Correlator Ratio Bound for `zeroSliceSpatialPlaquette`**
(valid on **every** even 4D periodic torus `L μ = 2 * M μ`, `2 ≤ M μ`, for **all** `2 ≤ β`, with
**zero** `Real.log β ≤ L` restriction!). -/
theorem zeroSliceSpatialPlaquette_correlator_zero_sq_le_poly_one
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 2 ≤ β) (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0) ^ 2 ≤
      spatialPlaqPolyConst N * β ^ (spatialPlaqPolyDeg N) *
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  let p : Unit → Plaquette4D L := fun _ => zeroSlicePlaquette12 x
  let hp0 : ∀ r : Unit, (p r).1.1 0 = 0 := fun _ => by simp [p, zeroSlicePlaquette12]
  let hpμ : ∀ r : Unit, (p r).1.2.1 ≠ 0 := fun _ => by change (1 : Fin 4) ≠ 0; decide
  let S := plaquetteAvgCrossSet (M 0) p hp0 hpμ
  have hboch := plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one (N := N) hN1
    (heven 0) (hM2 0) hL2 hβ p hp0 hpμ S (Subset.refl S)
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ r : Unit, (plaquetteHolonomy U (p r)).1.trace.re) /
          ((Fintype.card Unit : ℝ) * (N : ℝ))) =
      zeroSliceSpatialPlaquette x := by
    funext U; unfold zeroSliceSpatialPlaquette; simp [p]
  dsimp only at hboch
  rw [hO_eq] at hboch
  let y : Site4D L := Function.update x 0 0
  let b_sp : Fin 3 → ℕ := ![2, 2, 2]
  have hb1 : ∀ i : Fin 3, 1 ≤ b_sp i := fun i => by fin_cases i <;> decide
  have hbM : ∀ i : Fin 3, b_sp i ≤ M i.succ := fun i => by
    fin_cases i
    · exact hM2 1
    · exact hM2 2
    · exact hM2 3
  have hS_loc : ∀ pc ∈ S,
      pc.1.1.1 0 = 0 ∧
        ∀ i : Fin 3, IsAxisBlockPlaquette i.succ (b_sp i) ((plaquetteTranslateEquiv L y).symm pc.1) := by
    intro pc hpc
    have hpc1 : pc ∈ singlePlaqCrossSet (M 0) (zeroSlicePlaquette12 x) (hp0 ()) (hpμ ()) := by
      simpa [S, plaquetteAvgCrossSet, p] using hpc
    have hres := singlePlaqCrossSet_base_in_box2 hL2 (M 0) y (zeroSlicePlaquette12 x)
      rfl (hp0 ()) (hpμ ()) pc hpc1
    refine ⟨hres.1, fun i => ?_⟩
    have hb_eq : b_sp i = 2 := by fin_cases i <;> rfl
    rw [hb_eq]; exact hres.2 i
  have hrest_raw := restPair_one_one_le_poly_of_spatialBox hN heven hM2 hb1 hbM hβ1 S
    y (by simp [y]) (fun pc hpc => (hS_loc pc hpc).1) (fun pc hpc i => (hS_loc pc hpc).2 i)
  dsimp only at hrest_raw
  have hc_box_eq :
      ((2 : ℝ) / 7) * (∏ i : Fin 3, ((2 : ℝ) / (4 * (b_sp i : ℝ) - 1))) = (16 : ℝ) / 2401 := by
    dsimp only [b_sp]; rw [Fin.prod_univ_three]; norm_num
  rw [hc_box_eq] at hrest_raw
  have h6_eq : (6 : ℝ) / ((16 : ℝ) / 2401) = (7203 : ℝ) / 8 := by norm_num
  have h2_eq : (2 * ((N : ℝ) ^ 2 - 1)) / ((16 : ℝ) / 2401) =
      ((2401 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1) := by ring
  rw [h6_eq, h2_eq] at hrest_raw
  have hcardS : S.card ≤ 4 := by
    simpa [S] using card_plaquetteAvgCrossSet_le (M 0) p hp0 hpμ
  have hcardS_r : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcardS
  have hexp_le : Real.exp (2 * (S.card : ℝ)) ≤ Real.exp 8 :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : β ^ (N ^ 2 * S.card) ≤ β ^ (4 * N ^ 2) :=
    pow_le_pow_right₀ hβ1 (by nlinarith)
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)
      (continuous_zeroSliceSpatialPlaquette x) 1
  have hrest_nn : 0 ≤ restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) := by
    rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  calc (sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0) ^ 2
      ≤ Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) *
          β ^ (N ^ 2 * S.card) *
          restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := hboch
    _ ≤ (Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (4 * N ^ 2) *
          (Real.exp (((7203 : ℝ) / 8) * freeEnergyLieLowerOffset N) *
            β ^ Nat.ceil (((2401 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1)))) *
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ hC1_nn
        have h1 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) ≤
            Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
        have h2 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (N ^ 2 * S.card) ≤
            Real.exp 8 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (4 * N ^ 2) :=
          mul_le_mul h1 hpow_le (by positivity) (by positivity)
        exact mul_le_mul h2 hrest_raw hrest_nn (by positivity)
    _ = spatialPlaqPolyConst N * β ^ (spatialPlaqPolyDeg N) *
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
        unfold spatialPlaqPolyConst spatialPlaqPolyDeg
        rw [pow_add]; ring

/-- **Unconditional 4D-Volume-Uniform Polynomial-in-`β` Correlator Ratio Bound for
`zeroSliceCubicScalarPlaquette`** (3-plane cubic-axis-symmetric spatial plaquette scalar). -/
theorem zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_poly_one
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 2 ≤ β) (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0) ^ 2 ≤
      cubicPlaqPolyConst N * β ^ (cubicPlaqPolyDeg N) *
        sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  let ι := { q : Fin 3 × Fin 3 // q.1 < q.2 }
  have hcard_ι : Fintype.card ι = 3 := by decide
  let p : ι → Plaquette4D L := zeroSliceSpatialPlanePlaquette x
  let hp0 : ∀ r : ι, (p r).1.1 0 = 0 := fun _ => by simp [p, zeroSliceSpatialPlanePlaquette]
  let hpμ : ∀ r : ι, (p r).1.2.1 ≠ 0 := fun _ => Fin.succ_ne_zero _
  let S := plaquetteAvgCrossSet (M 0) p hp0 hpμ
  have hboch := plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one (N := N) hN1
    (heven 0) (hM2 0) hL2 hβ p hp0 hpμ S (Subset.refl S)
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) /
          ((Fintype.card ι : ℝ) * (N : ℝ))) =
      zeroSliceCubicScalarPlaquette x := by
    funext U; unfold zeroSliceCubicScalarPlaquette
    rw [hcard_ι]; push_cast; rfl
  dsimp only at hboch
  rw [hO_eq] at hboch
  let y : Site4D L := Function.update x 0 0
  let b_sp : Fin 3 → ℕ := ![2, 2, 2]
  have hb1 : ∀ i : Fin 3, 1 ≤ b_sp i := fun i => by fin_cases i <;> decide
  have hbM : ∀ i : Fin 3, b_sp i ≤ M i.succ := fun i => by
    fin_cases i
    · exact hM2 1
    · exact hM2 2
    · exact hM2 3
  have hS_loc : ∀ pc ∈ S,
      pc.1.1.1 0 = 0 ∧
        ∀ i : Fin 3, IsAxisBlockPlaquette i.succ (b_sp i) ((plaquetteTranslateEquiv L y).symm pc.1) := by
    intro pc hpc
    rcases Finset.mem_biUnion.mp hpc with ⟨r, _, hpc_r⟩
    have hres := singlePlaqCrossSet_base_in_box2 hL2 (M 0) y (p r)
      rfl (hp0 r) (hpμ r) pc hpc_r
    refine ⟨hres.1, fun i => ?_⟩
    have hb_eq : b_sp i = 2 := by fin_cases i <;> rfl
    rw [hb_eq]; exact hres.2 i
  have hrest_raw := restPair_one_one_le_poly_of_spatialBox hN heven hM2 hb1 hbM hβ1 S
    y (by simp [y]) (fun pc hpc => (hS_loc pc hpc).1) (fun pc hpc i => (hS_loc pc hpc).2 i)
  dsimp only at hrest_raw
  have hc_box_eq :
      ((2 : ℝ) / 7) * (∏ i : Fin 3, ((2 : ℝ) / (4 * (b_sp i : ℝ) - 1))) = (16 : ℝ) / 2401 := by
    dsimp only [b_sp]; rw [Fin.prod_univ_three]; norm_num
  rw [hc_box_eq] at hrest_raw
  have h6_eq : (6 : ℝ) / ((16 : ℝ) / 2401) = (7203 : ℝ) / 8 := by norm_num
  have h2_eq : (2 * ((N : ℝ) ^ 2 - 1)) / ((16 : ℝ) / 2401) =
      ((2401 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1) := by ring
  rw [h6_eq, h2_eq] at hrest_raw
  have hcardS : S.card ≤ 12 := by
    have h1 := card_plaquetteAvgCrossSet_le (M 0) p hp0 hpμ
    rw [hcard_ι] at h1; exact h1
  have hcardS_r : (S.card : ℝ) ≤ 12 := by exact_mod_cast hcardS
  have hexp_le : Real.exp (2 * (S.card : ℝ)) ≤ Real.exp 24 :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : β ^ (N ^ 2 * S.card) ≤ β ^ (12 * N ^ 2) :=
    pow_le_pow_right₀ hβ1 (by nlinarith)
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 1 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
      (zeroSliceCubicScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceCubicScalarPlaquette x) 1
  have hrest_nn : 0 ≤ restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) := by
    rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  calc (sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0) ^ 2
      ≤ Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) *
          β ^ (N ^ 2 * S.card) *
          restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 1 := hboch
    _ ≤ (Real.exp 24 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (12 * N ^ 2) *
          (Real.exp (((7203 : ℝ) / 8) * freeEnergyLieLowerOffset N) *
            β ^ Nat.ceil (((2401 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1)))) *
          sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ hC1_nn
        have h1 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) ≤
            Real.exp 24 * (2 + 8192 * (N : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
        have h2 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (N ^ 2 * S.card) ≤
            Real.exp 24 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (12 * N ^ 2) :=
          mul_le_mul h1 hpow_le (by positivity) (by positivity)
        exact mul_le_mul h2 hrest_raw hrest_nn (by positivity)
    _ = cubicPlaqPolyConst N * β ^ (cubicPlaqPolyDeg N) *
          sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 1 := by
        unfold cubicPlaqPolyConst cubicPlaqPolyDeg
        rw [pow_add]; ring

/-- **Unconditional 4D-Volume-Uniform Polynomial-in-`β` Correlator Ratio Bound for the
12-Plaquette `O_h`-Symmetric Scalar Glueball Clover `zeroSliceOctahedralScalarPlaquette`**:
Eliminates the `e^{144 β}` exponential UV blowup in
`zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one` across all even 4D periodic tori
(`L μ = 2 * M μ`, `2 ≤ M 0`, `∀ i : Fin 3, 3 ≤ M i.succ`) and all `2 ≤ β`. -/
theorem zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_poly_one
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM0 : 2 ≤ M 0) (hMs3 : ∀ i : Fin 3, 3 ≤ M i.succ)
    {β : ℝ} (hβ : 2 ≤ β) (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0) ^ 2 ≤
      octahedralPlaqPolyConst N * β ^ (octahedralPlaqPolyDeg N) *
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hM2 : ∀ μ : Fin 4, 2 ≤ M μ :=
    Fin.cases hM0 (fun i => le_trans (by decide : 2 ≤ 3) (hMs3 i))
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  have hLs3 : ∀ i : Fin 3, 3 ≤ L i.succ := fun i => by
    have h1 := heven i.succ; have h2 := hMs3 i; omega
  let p : CloverIdx → Plaquette4D L := zeroSliceCloverPlaquette x
  let hp0 : ∀ c : CloverIdx, (p c).1.1 0 = 0 := fun c => by
    change unshiftSiteIf (unshiftSiteIf (Function.update x 0 0) c.1.1.1.succ c.2.1)
      c.1.1.2.succ c.2.2 0 = 0
    rw [unshiftSiteIf_apply, unshiftSiteIf_apply]
    have h02 : (0 : Fin 4) ≠ c.1.1.2.succ := (Fin.succ_ne_zero _).symm
    have h01 : (0 : Fin 4) ≠ c.1.1.1.succ := (Fin.succ_ne_zero _).symm
    simp [h02, h01]
  let hpμ : ∀ c : CloverIdx, (p c).1.2.1 ≠ 0 := fun _ => Fin.succ_ne_zero _
  let S := plaquetteAvgCrossSet (M 0) p hp0 hpμ
  have hboch := plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one (N := N) hN1
    (heven 0) hM0 hL2 hβ p hp0 hpμ S (Subset.refl S)
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ c : CloverIdx, (plaquetteHolonomy U (p c)).1.trace.re) /
          ((Fintype.card CloverIdx : ℝ) * (N : ℝ))) =
      zeroSliceOctahedralScalarPlaquette x := by
    funext U; unfold zeroSliceOctahedralScalarPlaquette
    rw [card_cloverIdx]; push_cast; rfl
  dsimp only at hboch
  rw [hO_eq] at hboch
  let z : Site4D L := fun ρ => if ρ = 0 then 0 else x ρ - 1
  let b_sp : Fin 3 → ℕ := ![3, 3, 3]
  have hb1 : ∀ i : Fin 3, 1 ≤ b_sp i := fun i => by fin_cases i <;> decide
  have hbM : ∀ i : Fin 3, b_sp i ≤ M i.succ := fun i => by
    have h := hMs3 i; fin_cases i <;> exact h
  have hS_loc : ∀ pc ∈ S,
      pc.1.1.1 0 = 0 ∧
        ∀ i : Fin 3, IsAxisBlockPlaquette i.succ (b_sp i) ((plaquetteTranslateEquiv L z).symm pc.1) := by
    intro pc hpc
    rcases Finset.mem_biUnion.mp hpc with ⟨c, _, hpc_c⟩
    have hres := singlePlaqCrossSet_clover_in_box3 hLs3 (M 0) x c (hp0 c) (hpμ c) pc hpc_c
    refine ⟨hres.1, fun i => ?_⟩
    have hb_eq : b_sp i = 3 := by fin_cases i <;> rfl
    rw [hb_eq]; exact hres.2 i
  have hrest_raw := restPair_one_one_le_poly_of_spatialBox hN heven hM2 hb1 hbM hβ1 S
    z (by simp [z]) (fun pc hpc => (hS_loc pc hpc).1) (fun pc hpc i => (hS_loc pc hpc).2 i)
  dsimp only at hrest_raw
  have hc_box_eq :
      ((2 : ℝ) / 7) * (∏ i : Fin 3, ((2 : ℝ) / (4 * (b_sp i : ℝ) - 1))) = (16 : ℝ) / 9317 := by
    dsimp only [b_sp]; rw [Fin.prod_univ_three]; norm_num
  rw [hc_box_eq] at hrest_raw
  have h6_eq : (6 : ℝ) / ((16 : ℝ) / 9317) = (27951 : ℝ) / 8 := by norm_num
  have h2_eq : (2 * ((N : ℝ) ^ 2 - 1)) / ((16 : ℝ) / 9317) =
      ((9317 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1) := by ring
  rw [h6_eq, h2_eq] at hrest_raw
  have hcardS : S.card ≤ 48 := by
    have h1 := card_plaquetteAvgCrossSet_le (M 0) p hp0 hpμ
    rw [card_cloverIdx] at h1; exact h1
  have hcardS_r : (S.card : ℝ) ≤ 48 := by exact_mod_cast hcardS
  have hexp_le : Real.exp (2 * (S.card : ℝ)) ≤ Real.exp 96 :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : β ^ (N ^ 2 * S.card) ≤ β ^ (48 * N ^ 2) :=
    pow_le_pow_right₀ hβ1 (by nlinarith)
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) hM0 hβ0
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceOctahedralScalarPlaquette x) 1
  have hrest_nn : 0 ≤ restPair (N := N) (heven 0) hM0 S β (fun _ => 1) (fun _ => 1) := by
    rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) hM0 S β]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  calc (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0) ^ 2
      ≤ Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) *
          β ^ (N ^ 2 * S.card) *
          restPair (N := N) (heven 0) hM0 S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 := hboch
    _ ≤ (Real.exp 96 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (48 * N ^ 2) *
          (Real.exp (((27951 : ℝ) / 8) * freeEnergyLieLowerOffset N) *
            β ^ Nat.ceil (((9317 : ℝ) / 8) * ((N : ℝ) ^ 2 - 1)))) *
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ hC1_nn
        have h1 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) ≤
            Real.exp 96 * (2 + 8192 * (N : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
        have h2 : Real.exp (2 * (S.card : ℝ)) * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (N ^ 2 * S.card) ≤
            Real.exp 96 * (2 + 8192 * (N : ℝ) ^ 10) * β ^ (48 * N ^ 2) :=
          mul_le_mul h1 hpow_le (by positivity) (by positivity)
        exact mul_le_mul h2 hrest_raw hrest_nn (by positivity)
    _ = octahedralPlaqPolyConst N * β ^ (octahedralPlaqPolyDeg N) *
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 := by
        unfold octahedralPlaqPolyConst octahedralPlaqPolyDeg
        rw [pow_add]; ring

/-- Algebraic helper deducing `c₀² / (K * β^(D + 4)) ≤ C₁` and
`Real.log (C₀ / C₁) ≤ Real.log (K / c₀) + (D + 2) * Real.log β` from `C₀² ≤ K * β^D * C₁` and
`c₀ / β² ≤ C₀` (`c₀ > 0`, `K > 0`, `β ≥ 1`, `C₁ ≥ 0`). -/
private theorem poly_positiveTime_and_log_ratio_of_sq_le
    {C₀ C₁ K c₀ β : ℝ} {D : ℕ}
    (hc₀ : 0 < c₀) (hK : 0 < K) (hβ1 : 1 ≤ β) (hC₁_nn : 0 ≤ C₁)
    (hsq : C₀ ^ 2 ≤ K * β ^ D * C₁)
    (hvar : c₀ / β ^ 2 ≤ C₀) :
    0 < C₁ ∧
      (c₀ ^ 2 / K) / β ^ (D + 4) ≤ C₁ ∧
      Real.log (C₀ / C₁) ≤ Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hvar_pos : 0 < c₀ / β ^ 2 := div_pos hc₀ (pow_pos hβ_pos 2)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hvar_pos hvar
  have hKD_pos : 0 < K * β ^ D := mul_pos hK (pow_pos hβ_pos D)
  have hC₁_pos : 0 < C₁ := by
    by_contra hle
    have h0 : C₁ = 0 := le_antisymm (not_lt.mp hle) hC₁_nn
    rw [h0, mul_zero] at hsq
    linarith [sq_pos_of_pos hC₀_pos]
  have hvar_sq : (c₀ / β ^ 2) ^ 2 ≤ C₀ ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hvar_pos) hvar 2
  have hlb : (c₀ ^ 2 / K) / β ^ (D + 4) ≤ C₁ := by
    rw [div_le_iff₀ (pow_pos hβ_pos (D + 4)), div_le_iff₀ hK]
    have hcomb : (c₀ / β ^ 2) ^ 2 ≤ K * β ^ D * C₁ := le_trans hvar_sq hsq
    have hrew : (c₀ / β ^ 2) ^ 2 * (β ^ (D + 4) * K) = c₀ ^ 2 * (K * β ^ D) := by
      field_simp [ne_of_gt hβ_pos]; ring
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (le_of_lt (mul_pos (pow_pos hβ_pos (D + 4)) hK))
    rw [hrew] at hmul
    have hrhs : K * β ^ D * C₁ * (β ^ (D + 4) * K) = (C₁ * β ^ (D + 4) * K) * (K * β ^ D) := by
      ring
    rw [hrhs] at hmul
    exact le_of_mul_le_mul_right hmul hKD_pos
  have hrat : C₀ / C₁ ≤ (K / c₀) * β ^ (D + 2) := by
    rw [div_le_iff₀ hC₁_pos]
    have h1 : C₀ * C₀ ≤ K * β ^ D * C₁ := by simpa only [sq] using hsq
    have h2 : (c₀ / β ^ 2) * C₀ ≤ K * β ^ D * C₁ :=
      le_trans (mul_le_mul_of_nonneg_right hvar (le_of_lt hC₀_pos)) h1
    have h3 : c₀ * C₀ ≤ (K * β ^ (D + 2)) * C₁ := by
      have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt (pow_pos hβ_pos 2))
      have hl : β ^ 2 * (c₀ / β ^ 2 * C₀) = c₀ * C₀ := by
        field_simp [ne_of_gt hβ_pos]
      have hr : β ^ 2 * (K * β ^ D * C₁) = (K * β ^ (D + 2)) * C₁ := by
        rw [pow_add]; ring
      rwa [hl, hr] at hm
    have h4 : C₀ ≤ ((K / c₀) * β ^ (D + 2)) * C₁ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₀]
      linarith
    exact h4
  have hlog : Real.log (C₀ / C₁) ≤ Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β := by
    have hl := Real.log_le_log (div_pos hC₀_pos hC₁_pos) hrat
    rwa [Real.log_mul (ne_of_gt (div_pos hK hc₀)) (ne_of_gt (pow_pos hβ_pos _)),
      Real.log_pow] at hl
  exact ⟨hC₁_pos, hlb, hlog⟩

/-- **Weak-Coupling (`β → ∞`) Polynomial Positive-Time Correlator Survival & `O_N(ln β)`
Effective-Mass Ceiling Theorem**:
For every `N ≥ 2`, there exists an `L`-independent threshold `β₀ ≥ 2` such that for all `β ≥ β₀`:
1. **Single Spatial Plaquette (`zeroSliceSpatialPlaquette x`)** on every even 4D periodic torus
   `L μ = 2 * M μ` (`∀ μ, 2 ≤ M μ`):
   - Unconditional polynomial-in-`β⁻¹` unit-time survival (`β^{-(spatialPlaqPolyDeg N + 4)}`),
     completely eliminating exponential `e^{-O(β)}` UV collapse;
   - Unconditional `O_N(ln β)` effective-mass ceiling `ln(C(0) / C(1)) ≤ A_sp(N) + (D_sp + 2) ln β`;
   - Sharp `β^{-(4 N² + 4)}` positive-time survival and `(4 N² + 2) ln β` effective-mass ceiling
     whenever `Real.log β ≤ (L 3 : ℝ)`.
2. **Full `O_h`-Symmetric 12-Plaquette Scalar Glueball Clover (`zeroSliceOctahedralScalarPlaquette x`)**
   on every even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M 0`, `∀ i : Fin 3, 3 ≤ M i.succ`):
   - Unconditional polynomial-in-`β⁻¹` unit-time scalar glueball correlator survival
     `c_oct(N) / β ^ (octahedralPlaqPolyDeg N + 4) ≤ C_oct(1)` (with **zero** `Real.log β ≤ L`
     hypothesis);
   - Unconditional `O_N(ln β)` scalar glueball effective-mass ceiling
     `ln(C_oct(0) / C_oct(1)) ≤ A_oct(N) + (octahedralPlaqPolyDeg N + 2) ln β` (improving the
     prior `O(β)` linear blowup `C + 156 β` by an exponential factor). -/
theorem weakCoupling_positiveTime_correlator_poly_lower_and_log_mass_ceiling
    {N : ℕ} (hN : 2 ≤ N) :
    let c_var_sp : ℝ := ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2)
    let c_var_oct : ℝ := ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2)
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
        ∀ {β : ℝ}, β₀ ≤ β → ∀ (x : Site4D L),
          let C_sp := sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x)
          (c_var_sp ^ 2 / spatialPlaqPolyConst N) / β ^ (spatialPlaqPolyDeg N + 4) ≤ C_sp 1 ∧
          Real.log (C_sp 0 / C_sp 1) ≤
            Real.log (spatialPlaqPolyConst N / c_var_sp) +
              ((spatialPlaqPolyDeg N + 2 : ℕ) : ℝ) * Real.log β ∧
          (Real.log β ≤ (L 3 : ℝ) →
            (c_var_sp ^ 2 / spatialPlaqSharpPolyConst N) / β ^ (4 * N ^ 2 + 4) ≤ C_sp 1 ∧
            Real.log (C_sp 0 / C_sp 1) ≤
              Real.log (spatialPlaqSharpPolyConst N / c_var_sp) +
                ((4 * N ^ 2 + 2 : ℕ) : ℝ) * Real.log β)) ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → 2 ≤ M 0 → (∀ i : Fin 3, 3 ≤ M i.succ) →
        ∀ {β : ℝ}, β₀ ≤ β → ∀ (x : Site4D L),
          let C_oct := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
          (c_var_oct ^ 2 / octahedralPlaqPolyConst N) / β ^ (octahedralPlaqPolyDeg N + 4) ≤
            C_oct 1 ∧
          Real.log (C_oct 0 / C_oct 1) ≤
            Real.log (octahedralPlaqPolyConst N / c_var_oct) +
              ((octahedralPlaqPolyDeg N + 2 : ℕ) : ℝ) * Real.log β) := by
  intro c_var_sp c_var_oct
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hc_sp_pos : 0 < c_var_sp := by dsimp only [c_var_sp]; positivity
  have hc_oct_pos : 0 < c_var_oct := by dsimp only [c_var_oct]; positivity
  rcases weakCoupling_inv_beta_sq_coercivity_singlePlaquette (N := N) hN with
    ⟨β₁, _hβ₁_pos, hcoerc_sp⟩
  rcases (positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq (N := N) hN).2 with
    ⟨β₂, _hβ₂_pos, hdrop_oct⟩
  refine ⟨max 2 (max β₁ β₂), le_max_left _ _, ?_, ?_⟩
  · intro L _ M heven hM2 β hβ x
    dsimp only
    have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := by linarith
    have hβ0 : 0 ≤ β := by linarith
    have hβ_ge₁ : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
      have h1 := heven μ; have h2 := hM2 μ; omega
    let e₀ : Link4D L := plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 0
    have he₀_mem : e₀ ∈ boundaryFinset (zeroSlicePlaquette12 x) :=
      Finset.mem_image_of_mem (plaquetteBoundaryLinks (zeroSlicePlaquette12 x))
        (Finset.mem_univ (0 : Fin 4))
    have hsp_coerc := hcoerc_sp L hL2 hβ_ge₁ (zeroSlicePlaquette12 x) e₀ he₀_mem
    have hC0_eq :
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 =
          wilsonVariance N L β
            (fun U => ((plaquetteHolonomy U (zeroSlicePlaquette12 x)).1.trace.re) / (N : ℝ)) := by
      unfold sliceConnectedCorrelator wilsonVariance zeroSliceSpatialPlaquette
      congr 1; funext U
      rw [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hvar_sp :
        c_var_sp / β ^ 2 ≤ sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 := by
      rw [hC0_eq]
      have hle := le_trans hsp_coerc.1 hsp_coerc.2
      have hdiv_eq :
          c_var_sp / β ^ 2 = ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) := by
        dsimp only [c_var_sp]; ring
      rwa [hdiv_eq]
    have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 :=
      sliceConnectedCorrelator_nonneg_all_times (heven 0) (hM2 0) hβ0
        (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
        (zeroSliceSpatialPlaquette_gaugeTransform x)
        (continuous_zeroSliceSpatialPlaquette x) 1
    have hpoly_sp := zeroSliceSpatialPlaquette_correlator_zero_sq_le_poly_one hN heven hM2 hβ2 x
    rcases poly_positiveTime_and_log_ratio_of_sq_le hc_sp_pos (spatialPlaqPolyConst_pos N)
      hβ1 hC1_nn hpoly_sp hvar_sp with ⟨_, hlb_sp, hlog_sp⟩
    refine ⟨hlb_sp, hlog_sp, fun hlogL3 => ?_⟩
    have hsharp := zeroSliceSpatialPlaquette_correlator_zero_sq_le_sharp_poly_one_of_log_le
      hN heven hM2 hβ2 hlogL3 x
    rcases poly_positiveTime_and_log_ratio_of_sq_le hc_sp_pos (spatialPlaqSharpPolyConst_pos N)
      hβ1 hC1_nn hsharp hvar_sp with ⟨_, hlb_sh, hlog_sh⟩
    exact ⟨hlb_sh, hlog_sh⟩
  · intro L _ M heven hM0 hMs3 β hβ x
    dsimp only
    have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := by linarith
    have hβ0 : 0 ≤ β := by linarith
    have hβ_ge₂ : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
    have hLs3 : ∀ i : Fin 3, 3 ≤ L i.succ := fun i => by
      have h1 := heven i.succ; have h2 := hMs3 i; omega
    have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 :=
      sliceConnectedCorrelator_nonneg_all_times (heven 0) hM0 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
        (continuous_zeroSliceOctahedralScalarPlaquette x) 1
    have hdrop1 := ((hdrop_oct L (heven 0) (by omega : 1 ≤ M 0) hLs3 hβ_ge₂
      (le_refl 1) (by omega : 1 ≤ 2 * M 0 - 1)).1 x).1
    have hvar_oct :
        c_var_oct / β ^ 2 ≤
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 := by
      have hdiv_eq :
          c_var_oct / β ^ 2 = ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2) := by
        dsimp only [c_var_oct]; ring
      rw [hdiv_eq]
      linarith
    have hpoly_oct := zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_poly_one
      hN heven hM0 hMs3 hβ2 x
    rcases poly_positiveTime_and_log_ratio_of_sq_le hc_oct_pos (octahedralPlaqPolyConst_pos N)
      hβ1 hC1_nn hpoly_oct hvar_oct with ⟨_, hlb_oct, hlog_oct⟩
    exact ⟨hlb_oct, hlog_oct⟩

/-- **Logarithmic-Schedule Continuum UV Contact-Term Horizon Vanishing for the 12-Plaquette
`O_h`-Symmetric Scalar Glueball Clover**:
Upgrades `tendsto_octahedralPlaquette_uvContactHorizon_zero` across all even 4D periodic tori
(`L_k(μ) = 2 * M_k(μ)`): replacing the old exponential `e^{156 β_k}` contact bound by the
polynomial ratio theorem `zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_poly_one` and
`Ω(β_k⁻²)` equal-time variance coercivity weakens the temporal-extent schedule hypothesis by an
exponential factor from `(m_k² * β_k) / M_k(0) → 0` to `((m_k)² * Real.log β_k) / M_k(0) → 0`! -/
theorem tendsto_octahedralPlaquette_uvContactHorizon_zero_of_log_schedule
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → Fin 4 → ℕ) (heven : ∀ k μ, Lseq k μ = 2 * Mseq k μ)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_log_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * Real.log (βseq k)) / (Mseq k 0 : ℝ))
      atTop (nhds 0)) :
    Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k 0 : ℝ))
      atTop (nhds 0) := by
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hM_top : ∀ μ : Fin 4, Tendsto (fun k => Mseq k μ) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(hL_top μ).eventually_ge_atTop (2 * B)] with k hk
    have := heven k μ; omega
  have hMs3 : ∀ᶠ k in atTop, ∀ i : Fin 3, 3 ≤ Mseq k i.succ := by
    filter_upwards [(hM_top 1).eventually_ge_atTop 3,
      (hM_top 2).eventually_ge_atTop 3,
      (hM_top 3).eventually_ge_atTop 3] with k hk1 hk2 hk3 i
    fin_cases i <;> assumption
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds hδ)] with k hkm
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    exact lt_irrefl 0 hkm
  have hm_le_M : ∀ᶠ k in atTop, mseq k ≤ Mseq k 0 := by
    have h1 : Tendsto (fun k => (2 : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
        atTop (nhds (2 * δ)) := hmesh.const_mul 2
    filter_upwards [h1.eventually (gt_mem_nhds (by linarith : 2 * δ < 2 * δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * δ + 1),
      hβ_top.eventually_gt_atTop 0] with k hkm hkL hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0_eq : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k 0]; push_cast; ring
    rw [hL0_eq] at hkL
    have hlt_r : (mseq k : ℝ) < (Mseq k 0 : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith) (le_of_lt ha_pos)
    exact le_of_lt (Nat.cast_lt.mp hlt_r)
  rcases weakCoupling_positiveTime_correlator_poly_lower_and_log_mass_ceiling (N := N) hN with
    ⟨β₀, hβ₀_2, _, hoct_ceil⟩
  let c_var_oct : ℝ := ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2)
  let A_oct : ℝ := Real.log (octahedralPlaqPolyConst N / c_var_oct)
  let C_slope : ℝ := max 0 A_oct + ((octahedralPlaqPolyDeg N + 2 : ℕ) : ℝ)
  have hupper_tendsto :
      Tendsto (fun k => C_slope * (((mseq k : ℝ) ^ 2 * Real.log (βseq k)) / (Mseq k 0 : ℝ)))
        atTop (nhds 0) := by
    simpa only [mul_zero] using htemp_log_sched.const_mul C_slope
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [(hM_top 0).eventually_ge_atTop 2, hMs3,
      hβ_top.eventually_ge_atTop 1, hm_le_M]
      with k hkM0 hkMs3 hβ1 hmMk
    have hβk : 0 < βseq k := lt_of_lt_of_le zero_lt_one hβ1
    have hkLs3 : ∀ i : Fin 3, 3 ≤ Lseq k i.succ := fun i => by
      have h1 := heven k i.succ; have h2 := hkMs3 i; omega
    let Ck : ℕ → ℝ :=
      sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceOctahedralScalarPlaquette (xseq k))
    have hCm_pos : 0 < Ck (mseq k) :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        hN (heven k 0) hkM0 hkLs3 hβk (xseq k)).1 (mseq k)
    have hCm_le_C0 : Ck (mseq k) ≤ Ck 0 :=
      sliceConnectedCorrelator_unit_antitone (N := N) (heven k 0) hkM0 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
        (Nat.zero_le _) hmMk
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hCm_pos).mpr hCm_le_C0)))
      (Nat.cast_nonneg _)
  · filter_upwards [(hM_top 0).eventually_ge_atTop 2, hMs3,
      hβ_top.eventually_ge_atTop (max β₀ (Real.exp 1)), hm1, hm_le_M]
      with k hkM0 hkMs3 hβ_hi hm1k hmMk
    have hβ_ge₀ : β₀ ≤ βseq k := le_trans (le_max_left _ _) hβ_hi
    have hβ_exp1 : Real.exp 1 ≤ βseq k := le_trans (le_max_right _ _) hβ_hi
    have hβk : 0 < βseq k := lt_of_lt_of_le (by linarith : (0 : ℝ) < 2) (le_trans hβ₀_2 hβ_ge₀)
    have hlogβ_ge1 : 1 ≤ Real.log (βseq k) := by
      have h := Real.log_le_log (Real.exp_pos 1) hβ_exp1
      rwa [Real.log_exp] at h
    have hkLs3 : ∀ i : Fin 3, 3 ≤ Lseq k i.succ := fun i => by
      have h1 := heven k i.succ; have h2 := hkMs3 i; omega
    let Ck : ℕ → ℝ :=
      sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceOctahedralScalarPlaquette (xseq k))
    have hpos_k := (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      hN (heven k 0) hkM0 hkLs3 hβk (xseq k)).1
    have hC0_pos : 0 < Ck 0 := hpos_k 0
    have hC1_pos : 0 < Ck 1 := hpos_k 1
    have hCm_pos : 0 < Ck (mseq k) := hpos_k (mseq k)
    have hpow_lb : Ck 0 * (Ck 1 / Ck 0) ^ (mseq k) ≤ Ck (mseq k) :=
      sliceConnectedCorrelator_ge_pow_unit_ratio (heven k 0) hkM0 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k)) hmMk
    have hpow_pos : 0 < (Ck 1 / Ck 0) ^ (mseq k) := pow_pos (div_pos hC1_pos hC0_pos) _
    have hdiv_pow : Ck 0 / Ck (mseq k) ≤ (Ck 0 / Ck 1) ^ (mseq k) := by
      have h1 : Ck 0 / Ck (mseq k) ≤ Ck 0 / (Ck 0 * (Ck 1 / Ck 0) ^ (mseq k)) :=
        div_le_div_of_nonneg_left (le_of_lt hC0_pos) (mul_pos hC0_pos hpow_pos) hpow_lb
      have h2 : Ck 0 / (Ck 0 * (Ck 1 / Ck 0) ^ (mseq k)) = (Ck 0 / Ck 1) ^ (mseq k) := by
        rw [div_mul_eq_div_div, div_self (ne_of_gt hC0_pos), one_div, ← inv_pow, inv_div]
      rwa [h2] at h1
    have hlog_m : Real.log (Ck 0 / Ck (mseq k)) ≤ (mseq k : ℝ) * Real.log (Ck 0 / Ck 1) := by
      have h := Real.log_le_log (div_pos hC0_pos hCm_pos) hdiv_pow
      rwa [Real.log_pow] at h
    have hlog1 : Real.log (Ck 0 / Ck 1) ≤ C_slope * Real.log (βseq k) := by
      have hceil := (hoct_ceil (Lseq k) (heven k) hkM0 hkMs3 hβ_ge₀ (xseq k)).2
      have hA_le : A_oct ≤ max 0 A_oct * Real.log (βseq k) := by
        calc A_oct ≤ max 0 A_oct := le_max_right 0 A_oct
          _ = max 0 A_oct * 1 := (mul_one _).symm
          _ ≤ max 0 A_oct * Real.log (βseq k) :=
              mul_le_mul_of_nonneg_left hlogβ_ge1 (le_max_left 0 A_oct)
      dsimp only [C_slope, A_oct, c_var_oct] at hceil hA_le ⊢
      linarith
    have hnum_le :
        (mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k)) ≤
          C_slope * ((mseq k : ℝ) ^ 2 * Real.log (βseq k)) := by
      calc (mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k))
          ≤ (mseq k : ℝ) * ((mseq k : ℝ) * Real.log (Ck 0 / Ck 1)) :=
            mul_le_mul_of_nonneg_left hlog_m (Nat.cast_nonneg _)
        _ ≤ (mseq k : ℝ) * ((mseq k : ℝ) * (C_slope * Real.log (βseq k))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ = C_slope * ((mseq k : ℝ) ^ 2 * Real.log (βseq k)) := by ring
    calc ((mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k))) / (Mseq k 0 : ℝ)
        ≤ (C_slope * ((mseq k : ℝ) ^ 2 * Real.log (βseq k))) / (Mseq k 0 : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
      _ = C_slope * (((mseq k : ℝ) ^ 2 * Real.log (βseq k)) / (Mseq k 0 : ℝ)) :=
          mul_div_assoc _ _ _

end TruthMines.YangMills4DMassGap
