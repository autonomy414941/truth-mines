module

public import TruthMines.NumberFieldBsdRegulatorAndPeriods.NumberFieldHeightsAndPeriods
public import TruthMines.MultiplicativeBsdRegulator.EllipticCoverKummerAndHeisenberg
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Norm

/-!
# Complex-Place Klein–Jacobi Green's Function, Multi-Embedding Telescoping, and Number-Field Third-Kind Periods

Establishes the analytic-motivic bridge for canonical heights on elliptic curves over arbitrary
Galois number fields `L ⊂ ℂ` (including arbitrary complex archimedean places):

1. **Section 1 (`ComplexConjugationAndKleinGreen`)**:
   Complex conjugation equivariance of `(XE, YE, ZE, thetaSym, sigmaE, psiTheta)` for real Tate
   parameter `q_r ∈ (-1, 1) \ {0}`, half-integer lattice skew `2 Re(τ) = b_τ ∈ ℤ` (`conj τ = b_τ - τ`),
   and the exact `Λ`-periodic Klein–Jacobi Green's function
   `kleinSigmaLog ω₁ τ z = log ‖sigmaE ω₁ q z‖ - π (Im(z / ω₁))² / Im(τ)` with global uniform
   height bound on `ℂ \ Λ`.
2. **Section 2 (`NumberFieldShortWeierstrassTelescoping`)**:
   Ultrametric bad-place formal-disk subgroup over arbitrary finite places `v : FinitePlace L`,
   exact doubling invariance at all good and bad places, multi-embedding canonical height
   telescoping across all `σ : L →+* ℂ`, and the number-field theta-ratio + Riemann-form formula
   for `4 * numberFieldNeronTateHeight E_L S`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField
open scoped Topology Matrix BigOperators
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods (realPeriod)

namespace TruthMines.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: Complex Conjugation Equivariance and Klein–Jacobi Periodic Green's Function -/

section ComplexConjugationAndKleinGreen

theorem conj_scaleLam (ω₁ : ℝ) :
    starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
  unfold scaleLam
  simp [map_div₀, map_ofNat]
  ring

theorem conj_uParam (ω₁ : ℝ) (z : ℂ) :
    starRingEnd ℂ (uParam ω₁ z) = (uParam ω₁ (starRingEnd ℂ z))⁻¹ := by
  unfold uParam
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_ofNat]
  ring

theorem conj_uHalf (ω₁ : ℝ) (z : ℂ) :
    starRingEnd ℂ (uHalf ω₁ z) = (uHalf ω₁ (starRingEnd ℂ z))⁻¹ := by
  unfold uHalf
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀]
  ring

theorem conj_XE_ofReal_q {ω₁ q_r : ℝ} (hq_abs : |q_r| < 1) (z : ℂ) :
    starRingEnd ℂ (XE ω₁ (q_r : ℂ) z) = XE ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
  set u := uParam ω₁ z
  set uz := uParam ω₁ (starRingEnd ℂ z)
  have hconj_u : starRingEnd ℂ u = uz⁻¹ := conj_uParam ω₁ z
  have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
  have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
    intro v; unfold tateXKernel; simp
  have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
    Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq_abs 1)
  have hconj_x : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX uz (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX (uz⁻¹) (q_r : ℂ) := by
      unfold tateShortX
      rw [tateX_eq_series u (q_r : ℂ), tateX_eq_series (uz⁻¹) (q_r : ℂ)]
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_one, map_pow, map_inv₀,
        hconj_s1, hconj_XK, hconj_q, hconj_u, Complex.conj_tsum]
    rw [h1, tateShortX_inv]
  unfold XE
  rw [map_mul, map_pow, conj_scaleLam, hconj_x]
  ring

theorem conj_YE_ofReal_q {ω₁ q_r : ℝ} (hq_abs : |q_r| < 1) (z : ℂ) :
    starRingEnd ℂ (YE ω₁ (q_r : ℂ) z) = YE ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
  have hq1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq_abs
  set u := uParam ω₁ z
  set uz := uParam ω₁ (starRingEnd ℂ z)
  have hconj_u : starRingEnd ℂ u = uz⁻¹ := conj_uParam ω₁ z
  have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
  have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
    intro v; unfold tateXKernel; simp
  have hconj_YK : ∀ v : ℂ, starRingEnd ℂ (tateYKernel v) = tateYKernel (starRingEnd ℂ v) := by
    intro v; unfold tateYKernel; simp
  have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
    Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq_abs 1)
  have hconj_y : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = -tateShortY uz (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = tateShortY (uz⁻¹) (q_r : ℂ) := by
      unfold tateShortY tateY tateX bilateralTateSum
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_pow, map_inv₀,
        hconj_s1, hconj_YK, hconj_XK, hconj_q, hconj_u, Complex.conj_tsum, inv_inv]
    rw [h1, complex_tateShortY_inv hq1]
  unfold YE
  rw [map_mul, map_pow, conj_scaleLam, hconj_y]
  ring

theorem conj_thetaProd_ofReal_q {ω₁ q_r : ℝ} (hq_abs : |q_r| < 1) (z : ℂ) :
    starRingEnd ℂ (thetaProd ω₁ (q_r : ℂ) z) = thetaProd ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
  have hq1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq_abs
  have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
  have hpartial : ∀ N : ℕ,
      starRingEnd ℂ (thetaProdPartial N ω₁ (q_r : ℂ) z) =
        thetaProdPartial N ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
    intro N
    unfold thetaProdPartial thetaFactor
    simp only [map_prod, map_mul, map_sub, map_pow, map_inv₀, map_one,
      conj_uParam, hconj_q, inv_inv]
    refine Finset.prod_congr rfl fun n _ ↦ by ring
  have ht1 : Tendsto (fun N : ℕ ↦ starRingEnd ℂ (thetaProdPartial N ω₁ (q_r : ℂ) z))
      atTop (𝓝 (starRingEnd ℂ (thetaProd ω₁ (q_r : ℂ) z))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_thetaProdPartial ω₁ hq1 z)
  have ht2 : Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ (q_r : ℂ) (starRingEnd ℂ z))
      atTop (𝓝 (thetaProd ω₁ (q_r : ℂ) (starRingEnd ℂ z))) :=
    tendsto_thetaProdPartial ω₁ hq1 (starRingEnd ℂ z)
  exact tendsto_nhds_unique (ht1.congr hpartial) ht2

theorem conj_thetaSym_ofReal_q {ω₁ q_r : ℝ} (hq_abs : |q_r| < 1) (z : ℂ) :
    starRingEnd ℂ (thetaSym ω₁ (q_r : ℂ) z) = -thetaSym ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
  unfold thetaSym
  simp only [map_mul, map_sub, map_inv₀, conj_uHalf, inv_inv, conj_thetaProd_ofReal_q hq_abs]
  ring

theorem conj_psiTheta_ofReal_q {ω₁ q_r : ℝ} (hq_abs : |q_r| < 1) (z_S z : ℂ) :
    starRingEnd ℂ (psiTheta ω₁ (q_r : ℂ) z_S z) =
      psiTheta ω₁ (q_r : ℂ) (starRingEnd ℂ z_S) (starRingEnd ℂ z) := by
  unfold psiTheta
  rw [map_div₀, conj_thetaSym_ofReal_q hq_abs, conj_thetaSym_ofReal_q hq_abs,
    map_sub, map_add, neg_div_neg_eq]

/-- When `cexp (2 π i τ) = q_r ∈ ℝ \ {0}`, `2 * τ.re` is an integer `b_τ : ℤ`, even iff `0 < q_r`. -/
theorem exists_two_mul_re_eq_int_of_cexp_eq_ofReal
    {τ : UpperHalfPlane} {q_r : ℝ} (hq0 : q_r ≠ 0)
    (hq_eq : cexp (2 * Real.pi * Complex.I * (τ : ℂ)) = (q_r : ℂ)) :
    ∃ b_τ : ℤ, 2 * τ.re = (b_τ : ℝ) ∧ (Even b_τ ↔ 0 < q_r) := by
  have hexp_split :
      cexp (2 * Real.pi * Complex.I * (τ : ℂ)) =
        (Real.exp (-2 * Real.pi * τ.im) : ℂ) * cexp (2 * Real.pi * Complex.I * (τ.re : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (τ : ℂ)]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (τ.im : ℂ)) * Complex.I_sq
  have hre_pos : 0 < Real.exp (-2 * Real.pi * τ.im) := Real.exp_pos _
  rcases lt_trichotomy q_r 0 with hneg | rfl | hpos
  · have hnorm : Real.exp (-2 * Real.pi * τ.im) = -q_r := by
      have hn := congrArg Norm.norm (hq_eq.symm.trans hexp_split)
      rw [Complex.norm_real, Real.norm_of_nonpos hneg.le, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hre_pos.le,
        show 2 * Real.pi * Complex.I * (τ.re : ℂ) = ((2 * Real.pi * τ.re : ℝ) : ℂ) * Complex.I
          by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      exact hn.symm
    have hphase : cexp (((2 * τ.re - 1 : ℝ) : ℂ) * (Real.pi * Complex.I)) = 1 := by
      have h1 : (Real.exp (-2 * Real.pi * τ.im) : ℂ) *
          cexp (2 * Real.pi * Complex.I * (τ.re : ℂ)) =
          (Real.exp (-2 * Real.pi * τ.im) : ℂ) * (-1 : ℂ) := by
        rw [← hexp_split, hq_eq, hnorm]; push_cast; ring
      have hc := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hre_pos.ne') h1
      have hpi : cexp (-(Real.pi * Complex.I)) = -1 := by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      calc cexp (((2 * τ.re - 1 : ℝ) : ℂ) * (Real.pi * Complex.I))
          = cexp (2 * Real.pi * Complex.I * (τ.re : ℂ)) * cexp (-(Real.pi * Complex.I)) := by
              rw [← Complex.exp_add]; congr 1
              rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
              ring
        _ = (-1) * (-1) := by rw [hc, hpi]
        _ = 1 := by norm_num
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hphase
    have hm_re : 2 * τ.re - 1 = 2 * (m : ℝ) := by
      have hm' : ((2 * τ.re - 1 : ℝ) : ℂ) * (Real.pi * Complex.I) =
          ((2 * (m : ℝ) : ℝ) : ℂ) * (Real.pi * Complex.I) := by
        rw [hm]; push_cast; ring
      have hcancel := mul_right_cancel₀
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero) hm'
      exact_mod_cast hcancel
    refine ⟨2 * m + 1, by push_cast; linarith, ?_⟩
    constructor
    · intro hev
      exact absurd hev (by simp)
    · intro hp; linarith
  · exact (hq0 rfl).elim
  · have hnorm : Real.exp (-2 * Real.pi * τ.im) = q_r := by
      have hn := congrArg Norm.norm (hq_eq.symm.trans hexp_split)
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hre_pos.le,
        show 2 * Real.pi * Complex.I * (τ.re : ℂ) = ((2 * Real.pi * τ.re : ℝ) : ℂ) * Complex.I
          by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      exact hn.symm
    have hphase : cexp (2 * Real.pi * Complex.I * (τ.re : ℂ)) = 1 := by
      have h1 : (Real.exp (-2 * Real.pi * τ.im) : ℂ) *
          cexp (2 * Real.pi * Complex.I * (τ.re : ℂ)) =
          (Real.exp (-2 * Real.pi * τ.im) : ℂ) * 1 := by
        rw [← hexp_split, hq_eq, hnorm, mul_one]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hre_pos.ne') h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hphase
    have hm_re : τ.re = (m : ℝ) := by
      have hm' : (τ.re : ℂ) * (2 * Real.pi * Complex.I) =
          ((m : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; linear_combination hm
      have hcancel := mul_right_cancel₀
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero) hm'
      exact_mod_cast hcancel
    refine ⟨2 * m, by push_cast; linarith, ?_⟩
    exact ⟨fun _ ↦ hpos, fun _ ↦ ⟨m, by ring⟩⟩

theorem conj_tau_eq_sub_of_two_mul_re {τ : UpperHalfPlane} {b_τ : ℤ}
    (hb : 2 * τ.re = (b_τ : ℝ)) :
    starRingEnd ℂ (τ : ℂ) = (b_τ : ℂ) - (τ : ℂ) := by
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.sub_re, Complex.intCast_re]
    linarith [show (τ : ℂ).re = τ.re from rfl]
  · simp only [Complex.conj_im, Complex.sub_im, Complex.intCast_im, zero_sub]

theorem two_mul_omega2_sub_eq_two_I_im {ω₁ : ℝ} {τ : UpperHalfPlane} {b_τ : ℤ}
    (hb : 2 * τ.re = (b_τ : ℝ)) :
    2 * ((ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ) =
      2 * Complex.I * (ω₁ : ℂ) * (τ.im : ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      mul_zero, zero_mul, sub_zero]
    linear_combination ω₁ * hb
  · simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    ring

theorem conj_mem_periodLattice_iff {ω₁ : ℝ} {τ : UpperHalfPlane} {b_τ : ℤ}
    (hb : 2 * τ.re = (b_τ : ℝ)) (z : ℂ) :
    starRingEnd ℂ z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ↔
      z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  have hfwd : ∀ w : ℂ, w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
      starRingEnd ℂ w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    rintro w ⟨m₁, m₂, rfl⟩
    refine ⟨m₁ + m₂ * b_τ, -m₂, ?_⟩
    simp only [map_add, map_mul, Complex.conj_ofReal, map_intCast,
      conj_tau_eq_sub_of_two_mul_re hb]
    push_cast; ring
  exact ⟨fun h ↦ by simpa using hfwd _ h, hfwd z⟩

/-- **Klein–Jacobi Periodic Complex Green's Function**:
`kleinSigmaLog ω₁ τ z = log ‖sigmaE ω₁ q z‖ - π * (Im(z / ω₁))² / Im(τ)`, which is strictly
invariant under all translations by `periodLattice ω₁ (ω₁ * τ)`. -/
def kleinSigmaLog (ω₁ : ℝ) (τ : UpperHalfPlane) (z : ℂ) : ℝ :=
  Real.log ‖sigmaE ω₁ (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) z‖ -
    Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im

theorem kleinSigmaLog_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    kleinSigmaLog ω₁ τ (z + (ω₁ : ℂ)) = kleinSigmaLog ω₁ τ z := by
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  unfold kleinSigmaLog
  rw [sigmaE_add_omega1 hω₁, norm_neg, add_div, div_self hω₁_ne,
    Complex.add_im, Complex.one_im, add_zero]

theorem kleinSigmaLog_add_omega2 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    kleinSigmaLog ω₁ τ (z + (ω₁ : ℂ) * (τ : ℂ)) = kleinSigmaLog ω₁ τ z := by
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have hder_ne : deriv (thetaSym ω₁ q) 0 ≠ 0 := deriv_thetaSym_zero_ne_zero hω₁ hq1
  have hsig_ne : sigmaE ω₁ q z ≠ 0 := fun h0 ↦ hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
  have hsig_shift : sigmaE ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)) =
      -cexp (-Real.pi * Complex.I * (τ : ℂ)) * (uParam ω₁ z)⁻¹ * sigmaE ω₁ q z := by
    unfold sigmaE
    rw [thetaSym_add_omega2 hω₁ τ z]
    ring
  have hfac_norm :
      ‖-cexp (-Real.pi * Complex.I * (τ : ℂ)) * (uParam ω₁ z)⁻¹‖ =
        Real.exp (Real.pi * τ.im + 2 * Real.pi * (z / (ω₁ : ℂ)).im) := by
    rw [norm_mul, norm_neg, norm_inv]
    unfold uParam
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    have h1 : (-Real.pi * Complex.I * (τ : ℂ)).re = Real.pi * τ.im := by
      simp [Complex.mul_re]
    have h2 : (2 * Real.pi * Complex.I * z / (ω₁ : ℂ)).re =
        -2 * Real.pi * (z / (ω₁ : ℂ)).im := by
      rw [mul_div_assoc]
      simp [Complex.mul_re]
    rw [h1, h2]; ring
  have hlog_shift :
      Real.log ‖sigmaE ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ))‖ =
        Real.log ‖sigmaE ω₁ q z‖ + Real.pi * τ.im + 2 * Real.pi * (z / (ω₁ : ℂ)).im := by
    rw [hsig_shift, norm_mul, hfac_norm,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hsig_ne), Real.log_exp]
    ring
  have him_shift : ((z + (ω₁ : ℂ) * (τ : ℂ)) / (ω₁ : ℂ)).im = (z / (ω₁ : ℂ)).im + τ.im := by
    rw [add_div, mul_div_cancel_left₀ _ hω₁_ne, Complex.add_im]
    rfl
  unfold kleinSigmaLog
  change Real.log ‖sigmaE ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ))‖ -
      Real.pi * (((z + (ω₁ : ℂ) * (τ : ℂ)) / (ω₁ : ℂ)).im) ^ 2 / τ.im =
    Real.log ‖sigmaE ω₁ q z‖ - Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im
  rw [hlog_shift, him_shift]
  have hτ_im : τ.im ≠ 0 := τ.im_pos.ne'
  field_simp [hτ_im]; ring

theorem kleinSigmaLog_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z lam : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hlam : lam ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    kleinSigmaLog ω₁ τ (z + lam) = kleinSigmaLog ω₁ τ z := by
  obtain ⟨m₁, m₂, rfl⟩ := hlam
  have h1_step : ∀ (w : ℂ) (k : ℤ),
      kleinSigmaLog ω₁ τ (w + (k : ℂ) * (ω₁ : ℂ)) = kleinSigmaLog ω₁ τ w := by
    intro w k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : w + (((n : ℤ) + 1 : ℤ) : ℂ) * (ω₁ : ℂ) =
          (w + ((n : ℤ) : ℂ) * (ω₁ : ℂ)) + (ω₁ : ℂ) := by
        rw [Int.cast_add, Int.cast_one]; ring
      rw [heq, kleinSigmaLog_add_omega1 hω₁, ih]
    | pred n ih =>
      set k₀ : ℤ := -(n : ℤ)
      change kleinSigmaLog ω₁ τ (w + (k₀ : ℂ) * (ω₁ : ℂ)) = kleinSigmaLog ω₁ τ w at ih
      have heq : w + ((k₀ - 1 : ℤ) : ℂ) * (ω₁ : ℂ) =
          (w + (k₀ : ℂ) * (ω₁ : ℂ)) - (ω₁ : ℂ) := by
        rw [Int.cast_sub, Int.cast_one]; ring
      change kleinSigmaLog ω₁ τ (w + ((k₀ - 1 : ℤ) : ℂ) * (ω₁ : ℂ)) = kleinSigmaLog ω₁ τ w
      rw [heq]
      have hsub := kleinSigmaLog_add_omega1 hω₁ τ ((w + (k₀ : ℂ) * (ω₁ : ℂ)) - (ω₁ : ℂ))
      rw [sub_add_cancel] at hsub
      rw [← hsub, ih]
  have h2_step : ∀ (w : ℂ) (k : ℤ),
      w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
      kleinSigmaLog ω₁ τ (w + (k : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) = kleinSigmaLog ω₁ τ w := by
    intro w k hw
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : w + (((n : ℤ) + 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
          (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) + (ω₁ : ℂ) * (τ : ℂ) := by
        rw [Int.cast_add, Int.cast_one]; ring
      have hwn : w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∉
          periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
        intro hmem
        have hlat : ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈
            periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := ⟨0, (n : ℤ), by simp⟩
        have hsub_mem := sub_mem_periodLattice hmem hlat
        rw [add_sub_cancel_right] at hsub_mem
        exact hw hsub_mem
      rw [heq, kleinSigmaLog_add_omega2 hω₁ τ hwn, ih]
    | pred n ih =>
      set k₀ : ℤ := -(n : ℤ)
      change kleinSigmaLog ω₁ τ (w + (k₀ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) = kleinSigmaLog ω₁ τ w at ih
      have heq : w + ((k₀ - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
          (w + (k₀ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) - (ω₁ : ℂ) * (τ : ℂ) := by
        rw [Int.cast_sub, Int.cast_one]; ring
      have hwn : (w + (k₀ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) - (ω₁ : ℂ) * (τ : ℂ) ∉
          periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
        intro hmem
        have hlat : ((1 - k₀ : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈
            periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := ⟨0, 1 - k₀, by simp⟩
        have hadd_mem := add_mem_periodLattice hmem hlat
        have hcancel : (w + (k₀ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) - (ω₁ : ℂ) * (τ : ℂ) +
            ((1 - k₀ : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) = w := by
          rw [Int.cast_sub, Int.cast_one]; ring
        rw [hcancel] at hadd_mem
        exact hw hadd_mem
      change kleinSigmaLog ω₁ τ (w + ((k₀ - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) = kleinSigmaLog ω₁ τ w
      rw [heq]
      have hsub := kleinSigmaLog_add_omega2 hω₁ τ hwn
      rw [sub_add_cancel] at hsub
      rw [← hsub, ih]
  calc kleinSigmaLog ω₁ τ (z + ((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))))
      = kleinSigmaLog ω₁ τ ((z + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) + (m₁ : ℂ) * (ω₁ : ℂ)) := by
          congr 1; ring
    _ = kleinSigmaLog ω₁ τ (z + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := h1_step _ m₁
    _ = kleinSigmaLog ω₁ τ z := h2_step z m₂ hz

theorem kleinSigmaLog_two_mul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = B)
    {z : ℂ} (h2z : 2 * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
    kleinSigmaLog ω₁ τ (2 * z) =
      4 * kleinSigmaLog ω₁ τ z + Real.log (2 * ‖YE ω₁ q z‖) := by
  dsimp only
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  have hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    rintro ⟨m₁, m₂, rfl⟩
    exact h2z ⟨2 * m₁, 2 * m₂, by push_cast; ring⟩
  have hsig_ne : ‖sigmaE ω₁ q z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
  have hsig2_ne : ‖sigmaE ω₁ q (2 * z)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ h2z ((sigmaE_eq_zero_iff hω₁ τ (2 * z)).mp h0)
  have hdoub := norm_sigmaE_two_mul hω₁ τ hA hB h2z
  dsimp only at hdoub
  have h2Y_ne : 2 * ‖YE ω₁ q z‖ ≠ 0 := by
    intro h0
    apply hsig2_ne
    rw [hdoub, h0, zero_mul]
  unfold kleinSigmaLog
  change Real.log ‖sigmaE ω₁ q (2 * z)‖ - Real.pi * ((2 * z / (ω₁ : ℂ)).im) ^ 2 / τ.im =
    4 * (Real.log ‖sigmaE ω₁ q z‖ - Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im) +
      Real.log (2 * ‖YE ω₁ q z‖)
  rw [hdoub, Real.log_mul h2Y_ne (pow_ne_zero 4 hsig_ne), Real.log_pow]
  have him2 : (2 * z / (ω₁ : ℂ)).im = 2 * (z / (ω₁ : ℂ)).im := by
    rw [mul_div_assoc]
    simp [Complex.mul_im]
  rw [him2]
  push_cast; ring

theorem neg_four_mul_kleinSigmaLog_eq_psiTheta_and_riemann
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = B)
    {z_S : ℂ}
    (hz1 : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hz2 : 2 * z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hz3 : 3 * z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hz4 : 4 * z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
    let ratio := psiTheta ω₁ q z_S (3 * z_S) / psiTheta ω₁ q z_S (2 * z_S)
    ratio ≠ 0 ∧
      ‖XE ω₁ q (2 * z_S) - XE ω₁ q z_S‖ ≠ 0 ∧
      ‖YE ω₁ q z_S‖ ≠ 0 ∧
      ‖YE ω₁ q (2 * z_S)‖ ≠ 0 ∧
      -4 * kleinSigmaLog ω₁ τ z_S =
        Real.log ‖ratio‖ +
          4 * Real.pi * ((z_S / (ω₁ : ℂ)).im) ^ 2 / τ.im +
          Real.log (4 * ‖YE ω₁ q z_S‖ * ‖YE ω₁ q (2 * z_S)‖ /
            ‖XE ω₁ q (2 * z_S) - XE ω₁ q z_S‖) := by
  dsimp only
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hder : deriv (thetaSym ω₁ q) 0 ≠ 0 := deriv_thetaSym_zero_ne_zero hω₁ hq1
  have hs1 : ‖sigmaE ω₁ q z_S‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ hz1 ((sigmaE_eq_zero_iff hω₁ τ z_S).mp h0)
  have hs2 : ‖sigmaE ω₁ q (2 * z_S)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ hz2 ((sigmaE_eq_zero_iff hω₁ τ (2 * z_S)).mp h0)
  have hs3 : ‖sigmaE ω₁ q (3 * z_S)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ hz3 ((sigmaE_eq_zero_iff hω₁ τ (3 * z_S)).mp h0)
  have hs4 : ‖sigmaE ω₁ q (4 * z_S)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ hz4 ((sigmaE_eq_zero_iff hω₁ τ (4 * z_S)).mp h0)
  have hd1 := norm_sigmaE_two_mul hω₁ τ hA hB hz2
  have hd2 := norm_sigmaE_two_mul hω₁ τ hA hB (show 2 * (2 * z_S) ∉ _ by
    rw [show 2 * (2 * z_S) = 4 * z_S by ring]; exact hz4)
  change ‖sigmaE ω₁ q (2 * z_S)‖ = 2 * ‖YE ω₁ q z_S‖ * ‖sigmaE ω₁ q z_S‖ ^ 4 at hd1
  change ‖sigmaE ω₁ q (2 * (2 * z_S))‖ =
    2 * ‖YE ω₁ q (2 * z_S)‖ * ‖sigmaE ω₁ q (2 * z_S)‖ ^ 4 at hd2
  rw [show 2 * (2 * z_S) = 4 * z_S by ring] at hd2
  have hY1_ne : ‖YE ω₁ q z_S‖ ≠ 0 := by
    intro h0; apply hs2; rw [hd1, h0, mul_zero, zero_mul]
  have hY2_ne : ‖YE ω₁ q (2 * z_S)‖ ≠ 0 := by
    intro h0; apply hs4; rw [hd2, h0, mul_zero, zero_mul]
  have h3add : 2 * z_S + z_S = 3 * z_S := by ring
  have h3sub : 2 * z_S - z_S = z_S := by ring
  have hadd_thm := sigmaE_add_mul_sub hω₁ τ hz2 hz1 (by rwa [h3add]) (by rwa [h3sub])
  dsimp only at hadd_thm
  rw [h3add, h3sub] at hadd_thm
  have hnorm_add :
      ‖sigmaE ω₁ q (3 * z_S)‖ * ‖sigmaE ω₁ q z_S‖ =
        ‖XE ω₁ q (2 * z_S) - XE ω₁ q z_S‖ * ‖sigmaE ω₁ q (2 * z_S)‖ ^ 2 *
          ‖sigmaE ω₁ q z_S‖ ^ 2 := by
    have hn := congrArg Norm.norm hadd_thm
    simpa only [norm_mul, norm_neg, norm_pow] using hn
  have hXdiff_ne : ‖XE ω₁ q (2 * z_S) - XE ω₁ q z_S‖ ≠ 0 := by
    intro h0
    apply mul_ne_zero hs3 hs1
    rw [hnorm_add, h0, zero_mul, zero_mul]
  have hpsi3 : psiTheta ω₁ q z_S (3 * z_S) = sigmaE ω₁ q (2 * z_S) / sigmaE ω₁ q (4 * z_S) := by
    rw [psiTheta_eq_sigmaE_div ω₁ hder,
      show 3 * z_S - z_S = 2 * z_S by ring,
      show 3 * z_S + z_S = 4 * z_S by ring]
  have hpsi2 : psiTheta ω₁ q z_S (2 * z_S) = sigmaE ω₁ q z_S / sigmaE ω₁ q (3 * z_S) := by
    rw [psiTheta_eq_sigmaE_div ω₁ hder, h3sub, h3add]
  have hratio_norm :
      ‖psiTheta ω₁ q z_S (3 * z_S) / psiTheta ω₁ q z_S (2 * z_S)‖ =
        ‖XE ω₁ q (2 * z_S) - XE ω₁ q z_S‖ /
          (4 * ‖YE ω₁ q z_S‖ * ‖YE ω₁ q (2 * z_S)‖ * ‖sigmaE ω₁ q z_S‖ ^ 4) := by
    rw [hpsi3, hpsi2, norm_div, norm_div, norm_div]
    have hs3_val : ‖sigmaE ω₁ q (3 * z_S)‖ =
        4 * ‖XE ω₁ q (2 * z_S) - XE ω₁ q z_S‖ * ‖YE ω₁ q z_S‖ ^ 2 * ‖sigmaE ω₁ q z_S‖ ^ 9 := by
      apply mul_right_cancel₀ hs1
      rw [hnorm_add, hd1]
      ring
    rw [hs3_val, hd2, hd1]
    field_simp [hs1, hY1_ne, hY2_ne]
    ring
  have hratio_ne : psiTheta ω₁ q z_S (3 * z_S) / psiTheta ω₁ q z_S (2 * z_S) ≠ 0 := by
    rw [← norm_ne_zero_iff, hratio_norm]
    exact div_ne_zero hXdiff_ne
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hY1_ne) hY2_ne) (pow_ne_zero 4 hs1))
  refine ⟨hratio_ne, hXdiff_ne, hY1_ne, hY2_ne, ?_⟩
  unfold kleinSigmaLog
  change -4 * (Real.log ‖sigmaE ω₁ q z_S‖ - Real.pi * ((z_S / (ω₁ : ℂ)).im) ^ 2 / τ.im) = _
  rw [hratio_norm,
    Real.log_div hXdiff_ne
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hY1_ne) hY2_ne) (pow_ne_zero 4 hs1)),
    Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) hY1_ne) hY2_ne) (pow_ne_zero 4 hs1),
    Real.log_pow,
    Real.log_div (mul_ne_zero (mul_ne_zero (by norm_num) hY1_ne) hY2_ne) hXdiff_ne]
  push_cast; ring

/-- **Global Uniform Boundedness of `kleinSigmaLog + (1/2) log max(‖XE‖, 1)` on `ℂ \ Λ`**:
Because `kleinSigmaLog` is strictly `Λ`-periodic and cancels the double pole of `XE` at `Λ`, the
sum `kleinSigmaLog ω₁ τ z + (1 / 2) * Real.log (max ‖XE ω₁ q z‖ 1)` is uniformly bounded across
all `z ∈ ℂ \ periodLattice ω₁ (ω₁ * τ)`. -/
theorem exists_complex_kleinSigmaLog_height_bound
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) :
    let q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)),
        |kleinSigmaLog ω₁ τ z + (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q z‖ 1)| ≤ B₀ := by
  dsimp only
  classical
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  let G : ℂ → ℝ := fun z ↦
    if z ∈ Λ then 1
    else Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im) *
      ‖sigmaE ω₁ q z‖ ^ 2 * max ‖XE ω₁ q z‖ 1
  have hG_pos : ∀ z : ℂ, 0 < G z := by
    intro z
    dsimp [G]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left hz]; exact zero_lt_one
    · rw [ite_eq_right hz]
      have hsig_pos : 0 < ‖sigmaE ω₁ q z‖ :=
        norm_pos_iff.mpr fun h0 ↦ hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
      exact mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos hsig_pos))
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hG_val_log : ∀ {z : ℂ}, z ∉ Λ →
      (1 / 2 : ℝ) * Real.log (G z) =
        kleinSigmaLog ω₁ τ z + (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q z‖ 1) := by
    intro z hz
    dsimp [G]
    rw [ite_eq_right hz]
    have hsig_ne : ‖sigmaE ω₁ q z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
    have hmax_ne : max ‖XE ω₁ q z‖ 1 ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 hsig_ne)) hmax_ne,
      Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero 2 hsig_ne),
      Real.log_exp, Real.log_pow]
    unfold kleinSigmaLog
    change (1 / 2 : ℝ) * (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im +
        (2 : ℕ) * Real.log ‖sigmaE ω₁ q z‖ + Real.log (max ‖XE ω₁ q z‖ 1)) =
      Real.log ‖sigmaE ω₁ q z‖ - Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im +
        (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q z‖ 1)
    push_cast; ring
  have hG_per : ∀ (z : ℂ), ∀ lam ∈ Λ, G (z + lam) = G z := by
    intro z lam hlam
    have hiff : z + lam ∈ Λ ↔ z ∈ Λ :=
      ⟨fun h ↦ by simpa using sub_mem_periodLattice h hlam,
       fun h ↦ add_mem_periodLattice h hlam⟩
    by_cases hz : z ∈ Λ
    · dsimp [G]; rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
    · have hz' : z + lam ∉ Λ := mt hiff.mp hz
      have hlog_eq : (1 / 2 : ℝ) * Real.log (G (z + lam)) = (1 / 2 : ℝ) * Real.log (G z) := by
        rw [hG_val_log hz', hG_val_log hz,
          kleinSigmaLog_add_period hω₁ τ hz hlam, XE_add_period hω₁ τ z hlam]
      have hlog_eq' : Real.log (G (z + lam)) = Real.log (G z) := by linarith
      exact Real.log_injOn_pos (hG_pos _) (hG_pos _) hlog_eq'
  have hG_cont0 : ContinuousAt G 0 := by
    have hG0 : G 0 = 1 := by dsimp [G]; rw [ite_eq_left (zero_mem_periodLattice _ _)]
    have hexp_lim : Tendsto
        (fun z : ℂ ↦ Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im))
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hc : Continuous fun z : ℂ ↦
          Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im) := by fun_prop
      have h0 : Real.exp (-2 * Real.pi * (((0 : ℂ) / (ω₁ : ℂ)).im) ^ 2 / τ.im) = 1 := by simp
      simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsig_lim : Tendsto (fun z : ℂ ↦ ‖sigmaE ω₁ q z / z‖ ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using ((tendsto_sigmaE_div_id_zero hω₁ hq1).norm).pow 2
    have hX_lim : Tendsto (fun z : ℂ ↦ ‖z ^ 2 * XE ω₁ q z‖) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_sq_mul_XE_zero hω₁ hq1).norm
    have hprod : Tendsto
        (fun z : ℂ ↦ Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im) *
          ‖sigmaE ω₁ q z / z‖ ^ 2 * ‖z ^ 2 * XE ω₁ q z‖)
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (hexp_lim.mul hsig_lim).mul hX_lim
    have hG_ne0 : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      refine hprod.congr' ?_
      have hev_ball : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖z‖ < (1 / 2 : ℝ) ∧ z ≠ 0 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz hne
        exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz, hne⟩
      filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ,
        hev_ball,
        hX_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with z hz_not_lat ⟨hz_lt, hz_ne⟩ hX_gt
      have hX_ge1 : 1 ≤ ‖XE ω₁ q z‖ := by
        rw [norm_mul, norm_pow] at hX_gt
        have hz2 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
        nlinarith [norm_nonneg (XE ω₁ q z)]
      dsimp [G]
      rw [ite_eq_right hz_not_lat, max_eq_left hX_ge1, norm_div, norm_mul, norm_pow]
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
      field_simp [hzn]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev := hG_ne0.eventually (Metric.ball_mem_nhds 1 hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hne
    · simpa [hG0] using hε
    · simpa only [hG0, Metric.mem_ball] using hball hz hne
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ ∈ Λ
    · have hc_shift : ContinuousAt (fun z : ℂ ↦ G (z - z₀)) z₀ := by
        have hsub0 : z₀ - z₀ = 0 := sub_self z₀
        exact ContinuousAt.comp (g := G) (f := fun z : ℂ ↦ z - z₀)
          (by simpa [hsub0] using hG_cont0) (by fun_prop)
      refine hc_shift.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      have hp := hG_per (z - z₀) z₀ hz₀
      rw [sub_add_cancel] at hp
      exact hp.symm
    · have hopen : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
      have hcont_on : ContinuousOn
          (fun z : ℂ ↦ Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im) *
            ‖sigmaE ω₁ q z‖ ^ 2 * max ‖XE ω₁ q z‖ 1) Λᶜ := by
        have hX_c : ContinuousOn (fun z : ℂ ↦ max ‖XE ω₁ q z‖ 1) Λᶜ :=
          ((differentiableOn_XE hω₁ τ).continuousOn.norm).sup continuousOn_const
        have hexp_c : ContinuousOn
            (fun z : ℂ ↦ Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im) *
              ‖sigmaE ω₁ q z‖ ^ 2) Λᶜ :=
          ((by fun_prop : Continuous fun z : ℂ ↦
              Real.exp (-2 * Real.pi * ((z / (ω₁ : ℂ)).im) ^ 2 / τ.im)).mul
            (((differentiable_sigmaE ω₁ hq1).continuous.norm).pow 2)).continuousOn
        exact hexp_c.mul hX_c
      refine (hcont_on.continuousAt (hopen.mem_nhds hz₀)).congr ?_
      filter_upwards [hopen.mem_nhds hz₀] with z hz
      dsimp [G]; rw [ite_eq_right hz]
  let parMap : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (ω₁ : ℂ) + (p.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
  have hpar_cont : Continuous parMap := by fun_prop
  have hlogG_cont : Continuous (fun z : ℂ ↦ |(1 / 2 : ℝ) * Real.log (G z)|) :=
    continuous_abs.comp (continuous_const.mul (hG_cont.log fun z ↦ (hG_pos z).ne'))
  let K_box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact (parMap '' K_box) := (isCompact_Icc.prod isCompact_Icc).image hpar_cont
  have hK_ne : (parMap '' K_box).Nonempty :=
    ⟨parMap (0, 0), ⟨(0, 0), ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
  obtain ⟨w_max, _, hw_max⟩ := hK_comp.exists_isMaxOn hK_ne hlogG_cont.continuousOn
  set B₀ : ℝ := |(1 / 2 : ℝ) * Real.log (G w_max)|
  refine ⟨B₀, abs_nonneg _, fun z hz_not_lat ↦ ?_⟩
  have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
  let t₂ : ℝ := z.im / (ω₁ * τ.im)
  let m₂ : ℤ := ⌊t₂⌋
  let r₂ : ℝ := t₂ - (m₂ : ℝ)
  have hr₂_Icc : r₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t₂), by linarith [Int.lt_floor_add_one t₂]⟩
  let u₁ : ℂ := z - (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) - (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
  have hu₁_im : u₁.im = 0 := by
    change (z - (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) - (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))).im = 0
    simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change z.im - (m₂ : ℝ) * (ω₁ * τ.im) - r₂ * (ω₁ * τ.im) = 0
    dsimp [r₂, t₂]
    have hc : z.im / (ω₁ * τ.im) * (ω₁ * τ.im) = z.im := div_mul_cancel₀ z.im hH_pos.ne'
    linarith
  let t₁ : ℝ := u₁.re / ω₁
  let m₁ : ℤ := ⌊t₁⌋
  let r₁ : ℝ := t₁ - (m₁ : ℝ)
  have hr₁_Icc : r₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t₁), by linarith [Int.lt_floor_add_one t₁]⟩
  have hu₁_eq : u₁ = ((r₁ * ω₁ + (m₁ : ℝ) * ω₁ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      dsimp [r₁, t₁]
      have hc : u₁.re / ω₁ * ω₁ = u₁.re := div_mul_cancel₀ u₁.re hω₁.ne'
      linarith
    · simp [hu₁_im]
  let z_red : ℂ := parMap (r₁, r₂)
  let lam : ℂ := (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
  have hlam_mem : lam ∈ Λ := ⟨m₁, m₂, rfl⟩
  have hz_decomp : z = z_red + lam := by
    have hc : z = u₁ + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) + (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
      dsimp [u₁]; ring
    rw [hc, hu₁_eq]
    dsimp [z_red, parMap, lam]; push_cast; ring
  have hGz : G z = G z_red := by rw [hz_decomp]; exact hG_per z_red lam hlam_mem
  have hle : |(1 / 2 : ℝ) * Real.log (G z)| ≤ B₀ := by
    rw [hGz]
    exact hw_max ⟨(r₁, r₂), ⟨hr₁_Icc, hr₂_Icc⟩, rfl⟩
  rwa [hG_val_log hz_not_lat] at hle

private theorem lattice_real_coords_eq {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {a₁ a₂ b₁ b₂ : ℝ}
    (h : (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
      (b₁ : ℂ) * (ω₁ : ℂ) + (b₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have hH_ne : ω₁ * τ.im ≠ 0 := (mul_pos hω₁ τ.im_pos).ne'
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_im, zero_mul, add_zero] at him
  have ha₂ : a₂ = b₂ := mul_right_cancel₀ hH_ne (by linarith)
  subst ha₂
  have h1 : (a₁ : ℂ) * (ω₁ : ℂ) = (b₁ : ℂ) * (ω₁ : ℂ) := add_right_cancel h
  have ha₁C : (a₁ : ℂ) = (b₁ : ℂ) := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hω₁.ne') h1
  exact ⟨Complex.ofReal_injective ha₁C, rfl⟩

private theorem real_eq_zero_of_mem_periodLattice_of_abs_lt
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {x : ℝ}
    (hlo : -ω₁ < x) (hhi : x < ω₁)
    (hmem : (x : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    x = 0 := by
  obtain ⟨m₁, m₂, hm⟩ := hmem
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have hm' : ((x / ω₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((0 : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
      ((m₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((m₂ : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    calc ((x / ω₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((0 : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
        = (x : ℂ) := by rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div, div_mul_cancel₀ _ hω₁_ne]
      _ = ((m₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((m₂ : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
            push_cast; exact hm
  obtain ⟨h1, _⟩ := lattice_real_coords_eq hω₁ τ hm'
  have hm1_lo : (-1 : ℝ) < (m₁ : ℝ) := by rw [← h1, lt_div_iff₀ hω₁]; linarith
  have hm1_hi : (m₁ : ℝ) < 1 := by rw [← h1, div_lt_iff₀ hω₁]; linarith
  have hm1_loZ : -1 < m₁ := by exact_mod_cast hm1_lo
  have hm1_hiZ : m₁ < 1 := by exact_mod_cast hm1_hi
  have hm₁0 : m₁ = 0 := by omega
  rw [hm₁0, Int.cast_zero, div_eq_zero_iff] at h1
  exact h1.resolve_right hω₁.ne'

/-- **Exact Complex 2D Covolume Period Formula on Short Weierstrass Models**:
`complexPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = 2 * ω₁ ^ 2 * τ.im`. -/
theorem complexPeriod_short_eq {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = (B : ℂ)) :
    complexPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = 2 * ω₁ ^ 2 * τ.im := by
  open MeasureTheory in
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let L_lat : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight (ω₁ : ℂ) + Complex.imCLM.smulRight ((ω₁ : ℂ) * (τ : ℂ))
  have hL_apply : ∀ u : ℂ, L_lat u = (u.re : ℂ) * (ω₁ : ℂ) + (u.im : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) :=
    fun _ ↦ rfl
  have hL_det : L_lat.det = ω₁ ^ 2 * τ.im := by
    change LinearMap.det (L_lat : ℂ →ₗ[ℝ] ℂ) = ω₁ ^ 2 * τ.im
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have h0 : Complex.basisOneI (0 : Fin 2) = 1 := by simp [Complex.basisOneI]
    have h1 : Complex.basisOneI (1 : Fin 2) = Complex.I := by simp [Complex.basisOneI]
    have hrepr : ∀ z : ℂ,
        (Complex.basisOneI.repr z) 0 = z.re ∧ (Complex.basisOneI.repr z) 1 = z.im :=
      fun _ ↦ ⟨rfl, rfl⟩
    simp only [LinearMap.toMatrix_apply, h0, h1, ContinuousLinearMap.coe_coe]
    have hL1 : L_lat 1 = (ω₁ : ℂ) := by simp [hL_apply]
    have hLI : L_lat Complex.I = (ω₁ : ℂ) * (τ : ℂ) := by simp [hL_apply]
    rw [hL1, hLI, (hrepr (ω₁ : ℂ)).1, (hrepr (ω₁ : ℂ)).2,
      (hrepr ((ω₁ : ℂ) * (τ : ℂ))).1, (hrepr ((ω₁ : ℂ) * (τ : ℂ))).2]
    simp [Complex.mul_im, UpperHalfPlane.coe_im]
    ring
  have hL_det_pos : 0 < L_lat.det := by rw [hL_det]; positivity
  let R_box : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) 1
  let R_open : Set ℂ := Complex.measurableEquivRealProd ⁻¹' R_box
  have hR_meas : MeasurableSet R_open :=
    (measurableSet_Ioo.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable
  have hR_vol : volume R_open = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
    change volume (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal (1 / 2 : ℝ)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp
  have hmem_R : ∀ {u : ℂ}, u ∈ R_open ↔ (0 < u.re ∧ u.re < 1 / 2) ∧ (0 < u.im ∧ u.im < 1) :=
    Iff.rfl
  let U_dom : Set ℂ := {u : ℂ | L_lat u ∉ Λ}
  have hU_open : IsOpen U_dom :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl.preimage L_lat.continuous
  have hR_sub_U : R_open ⊆ U_dom := by
    intro u hu ⟨m₁, m₂, hm⟩
    obtain ⟨_, hu_im⟩ := hmem_R.mp hu
    have h2 := (lattice_real_coords_eq hω₁ τ hm).2
    have hlt1 : (m₂ : ℝ) < 1 := h2 ▸ hu_im.2
    have hgt0 : (0 : ℝ) < (m₂ : ℝ) := h2 ▸ hu_im.1
    have hltZ : m₂ < 1 := by exact_mod_cast hlt1
    have hgtZ : 0 < m₂ := by exact_mod_cast hgt0
    omega
  have hR_not_2lat : ∀ u ∈ R_open, 2 * L_lat u ∉ Λ := by
    intro u hu ⟨m₁, m₂, hm⟩
    obtain ⟨hu_re, _⟩ := hmem_R.mp hu
    have hm' : ((2 * u.re : ℝ) : ℂ) * (ω₁ : ℂ) + ((2 * u.im : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
        ((m₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((m₂ : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
      rw [hL_apply] at hm; push_cast; linear_combination hm
    obtain ⟨h1, _⟩ := lattice_real_coords_eq hω₁ τ hm'
    have hlt1 : (m₁ : ℝ) < 1 := by linarith [hu_re.2]
    have hgt0 : (0 : ℝ) < (m₁ : ℝ) := by linarith [hu_re.1]
    have hltZ : m₁ < 1 := by exact_mod_cast hlt1
    have hgtZ : 0 < m₁ := by exact_mod_cast hgt0
    omega
  let Φ : ℂ → ℂ := fun u ↦ XE ω₁ q (L_lat u)
  have hΦ_fder_U : ∀ u ∈ U_dom,
      HasFDerivAt Φ
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ (2 * YE ω₁ q (L_lat u)) 1).comp L_lat) u := by
    intro u hu
    have hdC : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q (L_lat u)) (L_lat u) :=
      (hasDerivAt_ZE_and_XE hω₁ τ hu).2
    have hfdR : HasFDerivAt (XE ω₁ q)
        (ContinuousLinearMap.mulLeftRight ℝ ℂ (2 * YE ω₁ q (L_lat u)) 1) (L_lat u) := by
      refine (hdC.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext w
      simp [mul_comm]
    exact hfdR.comp u L_lat.hasFDerivAt
  have hΦ_fder_R : ∀ u ∈ R_open,
      HasFDerivWithinAt Φ
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ (2 * YE ω₁ q (L_lat u)) 1).comp L_lat) R_open u :=
    fun u hu ↦ (hΦ_fder_U u (hR_sub_U hu)).hasFDerivWithinAt
  have hΦ_inj : Set.InjOn Φ R_open := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rcases sub_or_add_mem_periodLattice_of_XE_eq hω₁ τ (hR_sub_U hu₁) (hR_sub_U hu₂) hEq with
      ⟨m₁, m₂, hsub⟩ | ⟨m₁, m₂, hadd⟩
    · have hsub' : ((u₁.re - u₂.re : ℝ) : ℂ) * (ω₁ : ℂ) +
          ((u₁.im - u₂.im : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
          ((m₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((m₂ : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
        rw [hL_apply, hL_apply] at hsub; push_cast; linear_combination hsub
      obtain ⟨h1, h2⟩ := lattice_real_coords_eq hω₁ τ hsub'
      obtain ⟨h1a, h2a⟩ := hmem_R.mp hu₁
      obtain ⟨h1b, h2b⟩ := hmem_R.mp hu₂
      have hm₁0 : m₁ = 0 := by
        have hlo : (-1 : ℝ) < (m₁ : ℝ) := by linarith
        have hhi : (m₁ : ℝ) < 1 := by linarith
        have hloZ : -1 < m₁ := by exact_mod_cast hlo
        have hhiZ : m₁ < 1 := by exact_mod_cast hhi
        omega
      have hm₂0 : m₂ = 0 := by
        have hlo : (-1 : ℝ) < (m₂ : ℝ) := by linarith
        have hhi : (m₂ : ℝ) < 1 := by linarith
        have hloZ : -1 < m₂ := by exact_mod_cast hlo
        have hhiZ : m₂ < 1 := by exact_mod_cast hhi
        omega
      rw [hm₁0, Int.cast_zero] at h1
      rw [hm₂0, Int.cast_zero] at h2
      exact Complex.ext (by linarith) (by linarith)
    · have hadd' : ((u₁.re + u₂.re : ℝ) : ℂ) * (ω₁ : ℂ) +
          ((u₁.im + u₂.im : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
          ((m₁ : ℝ) : ℂ) * (ω₁ : ℂ) + ((m₂ : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
        rw [hL_apply, hL_apply] at hadd; push_cast; linear_combination hadd
      obtain ⟨h1, _⟩ := lattice_real_coords_eq hω₁ τ hadd'
      obtain ⟨h1a, _⟩ := hmem_R.mp hu₁
      obtain ⟨h1b, _⟩ := hmem_R.mp hu₂
      have hlo : (0 : ℝ) < (m₁ : ℝ) := by linarith
      have hhi : (m₁ : ℝ) < 1 := by linarith
      have hloZ : 0 < m₁ := by exact_mod_cast hlo
      have hhiZ : m₁ < 1 := by exact_mod_cast hhi
      omega
  -- Complement of `Φ '' R_open` is covered by `Φ '' (B₀ ∩ U_dom)` of measure `0`:
  let B₀ : Set ℂ :=
    {u : ℂ | u.re = 0} ∪ {u : ℂ | u.re = 1 / 2} ∪ {u : ℂ | u.im = 0}
  have hvol_re : ∀ c : ℝ, volume {u : ℂ | u.re = c} = 0 := by
    intro c
    have hpre : {u : ℂ | u.re = c} =
        Complex.measurableEquivRealProd ⁻¹' (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
      ext u; simp
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hvol_im : ∀ c : ℝ, volume {u : ℂ | u.im = c} = 0 := by
    intro c
    have hpre : {u : ℂ | u.im = c} =
        Complex.measurableEquivRealProd ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) := by
      ext u; simp
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hB₀_zero : volume (B₀ ∩ U_dom) = 0 := by
    refine measure_mono_null Set.inter_subset_left ?_
    refine measure_union_null (measure_union_null (hvol_re 0) (hvol_re (1 / 2))) (hvol_im 0)
  have hcompl_sub : (Φ '' R_open)ᶜ ⊆ Φ '' (B₀ ∩ U_dom) := by
    intro x₀ hx₀
    obtain ⟨z₀, hz₀_lat, hz₀_X⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
    let t₂ : ℝ := z₀.im / (ω₁ * τ.im)
    let m₂ : ℤ := ⌊t₂⌋
    let r₂ : ℝ := t₂ - (m₂ : ℝ)
    have hr₂ : 0 ≤ r₂ ∧ r₂ < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t₂), by linarith [Int.lt_floor_add_one t₂]⟩
    let v₁ : ℂ := z₀ - (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) - (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hv₁_im : v₁.im = 0 := by
      change (z₀ - (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) - (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))).im = 0
      simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, add_zero]
      dsimp [r₂, t₂]
      have hc : z₀.im / (ω₁ * τ.im) * (ω₁ * τ.im) = z₀.im := div_mul_cancel₀ z₀.im hH_pos.ne'
      linarith
    let t₁ : ℝ := v₁.re / ω₁
    let m₁ : ℤ := ⌊t₁⌋
    let r₁ : ℝ := t₁ - (m₁ : ℝ)
    have hr₁ : 0 ≤ r₁ ∧ r₁ < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t₁), by linarith [Int.lt_floor_add_one t₁]⟩
    have hv₁_eq : v₁ = ((r₁ * ω₁ + (m₁ : ℝ) * ω₁ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re]
        dsimp [r₁, t₁]
        have hc : v₁.re / ω₁ * ω₁ = v₁.re := div_mul_cancel₀ v₁.re hω₁.ne'
        linarith
      · simp [hv₁_im]
    let u₀ : ℂ := ⟨r₁, r₂⟩
    let lam : ℂ := (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hlam_mem : lam ∈ Λ := ⟨m₁, m₂, rfl⟩
    have hz₀_eq : z₀ = L_lat u₀ + lam := by
      have hc : z₀ = v₁ + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) + (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
        dsimp [v₁]; ring
      rw [hc, hv₁_eq]
      dsimp [u₀, lam]; rw [hL_apply]; push_cast; ring
    have hu₀_U : u₀ ∈ U_dom := by
      intro hmem
      exact hz₀_lat (hz₀_eq ▸ add_mem_periodLattice hmem hlam_mem)
    have hΦ_u₀ : Φ u₀ = x₀ := by
      dsimp [Φ]; rw [← XE_add_period hω₁ τ (L_lat u₀) hlam_mem, ← hz₀_eq, hz₀_X]
    by_cases hr₁_le : r₁ ≤ 1 / 2
    · refine ⟨u₀, ⟨?_, hu₀_U⟩, hΦ_u₀⟩
      by_contra hnotB
      apply hx₀
      refine ⟨u₀, hmem_R.mpr ⟨⟨?_, ?_⟩, ⟨?_, hr₂.2⟩⟩, hΦ_u₀⟩
      · exact lt_of_le_of_ne hr₁.1 fun h0 ↦ hnotB (Or.inl (Or.inl h0.symm))
      · exact lt_of_le_of_ne hr₁_le fun hhalf ↦ hnotB (Or.inl (Or.inr hhalf))
      · exact lt_of_le_of_ne hr₂.1 fun h0 ↦ hnotB (Or.inr h0.symm)
    · push Not at hr₁_le
      rcases eq_or_lt_of_le hr₂.1 with hr₂0 | hr₂_pos
      · let u' : ℂ := ⟨1 - r₁, 0⟩
        have hL_u' : L_lat u' = -L_lat u₀ + (ω₁ : ℂ) := by
          dsimp [u', u₀]; rw [hL_apply, hL_apply, ← hr₂0]; push_cast; ring
        have hu'_U : u' ∈ U_dom := by
          intro hmem
          apply hu₀_U
          have h1 : (ω₁ : ℂ) ∈ Λ := ⟨1, 0, by simp⟩
          have h2 := sub_mem_periodLattice h1 hmem
          rw [hL_u'] at h2
          convert h2 using 1; ring
        have hΦ_u' : Φ u' = x₀ := by
          dsimp [Φ]
          rw [hL_u', XE_add_period hω₁ τ (-L_lat u₀) ⟨1, 0, by simp⟩, XE_neg]
          exact hΦ_u₀
        exact ⟨u', ⟨Or.inr rfl, hu'_U⟩, hΦ_u'⟩
      · let u' : ℂ := ⟨1 - r₁, 1 - r₂⟩
        have hL_u' : L_lat u' = -L_lat u₀ + ((ω₁ : ℂ) + (ω₁ : ℂ) * (τ : ℂ)) := by
          dsimp [u', u₀]; rw [hL_apply, hL_apply]; push_cast; ring
        have hΦ_u' : Φ u' = x₀ := by
          dsimp [Φ]
          rw [hL_u', XE_add_period hω₁ τ (-L_lat u₀) ⟨1, 1, by simp⟩, XE_neg]
          exact hΦ_u₀
        have hu'_R : u' ∈ R_open := hmem_R.mpr
          ⟨⟨by dsimp [u']; linarith [hr₁.2], by dsimp [u']; linarith⟩,
           ⟨by dsimp [u']; linarith [hr₂.2], by dsimp [u']; linarith⟩⟩
        exact (hx₀ ⟨u', hu'_R, hΦ_u'⟩).elim
  have hcompl_zero : volume (Φ '' R_open)ᶜ = 0 := by
    refine measure_mono_null hcompl_sub ?_
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun u hu ↦ (hΦ_fder_U u hu.2).differentiableAt.differentiableWithinAt) hB₀_zero
  let E_C := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℂ)
  let g : ℂ → ℝ := fun z ↦ 4 / ‖weierstrassFourCubic E_C z‖
  have hint_eq : ∫ z : ℂ, g z = ∫ z in Φ '' R_open, g z := by
    conv_lhs => rw [← Measure.restrict_univ (μ := volume)]
    exact setIntegral_congr_set (ae_eq_univ.mpr hcompl_zero).symm
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    hR_meas hΦ_fder_R hΦ_inj g
  have hpoint : ∀ u ∈ R_open,
      |(((ContinuousLinearMap.mulLeftRight ℝ ℂ (2 * YE ω₁ q (L_lat u)) 1).comp L_lat).det)| •
          g (Φ u) =
        4 * ω₁ ^ 2 * τ.im := by
    intro u hu
    have hdet_comp :
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ (2 * YE ω₁ q (L_lat u)) 1).comp L_lat).det =
          (ContinuousLinearMap.mulLeftRight ℝ ℂ (2 * YE ω₁ q (L_lat u)) 1).det * L_lat.det :=
      LinearMap.det_comp _ _
    rw [hdet_comp, det_real_mulLeft_complex, hL_det,
      abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < ω₁ ^ 2 * τ.im),
      smul_eq_mul]
    dsimp [g, Φ, E_C]
    have hEc : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℂ) =
        shortWeierstrassCurve (A : ℂ) (B : ℂ) := by
      ext <;> simp [shortWeierstrassCurve]
    rw [hEc, weierstrassFourCubic_short]
    have hcub := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ (hR_sub_U hu)
    change YE ω₁ q (L_lat u) ^ 2 =
      XE ω₁ q (L_lat u) ^ 3 + (A : ℂ) * XE ω₁ q (L_lat u) + (B : ℂ) at hcub
    rw [← hcub]
    have h4Y : ‖4 * YE ω₁ q (L_lat u) ^ 2‖ = ‖2 * YE ω₁ q (L_lat u)‖ ^ 2 := by
      have hsq : 4 * YE ω₁ q (L_lat u) ^ 2 = (2 * YE ω₁ q (L_lat u)) ^ 2 := by ring
      rw [hsq, norm_pow]
    rw [h4Y]
    have h2Y_ne : ‖2 * YE ω₁ q (L_lat u)‖ ≠ 0 := by
      refine norm_ne_zero_iff.mpr (mul_ne_zero two_ne_zero ?_)
      exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ (hR_sub_U hu) (hR_not_2lat u hu)).1
    field_simp [h2Y_ne]
  change complexPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = 2 * ω₁ ^ 2 * τ.im
  unfold complexPeriod complexWeierstrassPeriod
  change ∫ z : ℂ, g z = 2 * ω₁ ^ 2 * τ.im
  rw [hint_eq, hcov, setIntegral_congr_fun hR_meas hpoint, setIntegral_const, smul_eq_mul,
    Measure.real_def, hR_vol, ENNReal.toReal_ofReal (by norm_num)]
  ring

/-- **Exact Real 1D Néron Period Formula on Short Weierstrass Models**:
`realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = (if 0 < q_r then 2 else 1) * ω₁`, reflecting
that `E(ℝ)` has two connected components when `0 < q_r` (`Δ > 0`) and one when `q_r < 0` (`Δ < 0`). -/
theorem realPeriod_short_eq {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ q_r : ℝ} (hq0 : q_r ≠ 0) (hq1 : |q_r| < 1) (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hq_eq : cexp (2 * Real.pi * Complex.I * (τ : ℂ)) = (q_r : ℂ))
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = (B : ℂ)) :
    realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = (if 0 < q_r then 2 else 1) * ω₁ := by
  open MeasureTheory in
  let _ := shortComplex_isElliptic A B
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  obtain ⟨b_τ, hb_τ, h_even_iff⟩ := exists_two_mul_re_eq_int_of_cexp_eq_ofReal hq0 hq_eq
  let I_half : Set ℝ := Set.Ioo 0 (ω₁ / 2)
  let cub : ℝ → ℝ := fun x ↦ 4 * (x ^ 3 + (A : ℝ) * x + (B : ℝ))
  let S_pos : Set ℝ := {x : ℝ | 0 < cub x}
  let h : ℝ → ℝ := fun x ↦ 2 / Real.sqrt (cub x)
  have hS_meas : MeasurableSet S_pos :=
    (isOpen_lt continuous_const (by fun_prop : Continuous cub)).measurableSet
  have hcub_eq : TruthMines.UniversalBsdRegulatorAndPeriods.realCubic
      (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = cub := by
    ext x
    dsimp [TruthMines.UniversalBsdRegulatorAndPeriods.realCubic, cub, shortWeierstrassCurve,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    push_cast; ring
  have hper_eq : realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = ∫ x in S_pos, h x := by
    unfold TruthMines.UniversalBsdRegulatorAndPeriods.realPeriod
      TruthMines.UniversalBsdRegulatorAndPeriods.realPosLocus
    simp_rw [hcub_eq]
    rfl
  -- Unified branch integration lemma for `t ↦ (XE ω₁ q (t + i c_im)).re` on `(0, ω₁ / 2)`:
  have hbranch : ∀ (c_im : ℝ),
      Complex.I * ((2 * c_im : ℝ) : ℂ) ∈ Λ →
      (∀ t ∈ I_half, 2 * ((t : ℂ) + Complex.I * (c_im : ℂ)) ∉ Λ) →
      let f_c : ℝ → ℝ := fun t ↦ (XE ω₁ q ((t : ℂ) + Complex.I * (c_im : ℂ))).re
      f_c '' I_half ⊆ S_pos ∧
        MeasurableSet (f_c '' I_half) ∧
        IntegrableOn h (f_c '' I_half) ∧
        ∫ x in f_c '' I_half, h x = ω₁ := by
    intro c_im h2c_lat hnot2
    dsimp only
    let z_c : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (c_im : ℂ)
    let f_c : ℝ → ℝ := fun t ↦ (XE ω₁ q (z_c t)).re
    have hnot1 : ∀ t ∈ I_half, z_c t ∉ Λ := by
      intro t ht hmem
      exact hnot2 t ht (by convert add_mem_periodLattice hmem hmem using 1; ring)
    have hconj_diff : ∀ t : ℝ, z_c t = starRingEnd ℂ (z_c t) + Complex.I * ((2 * c_im : ℝ) : ℂ) := by
      intro t
      apply Complex.ext
      · simp [z_c]
      · simp [z_c]; ring
    have hXE_real : ∀ t ∈ I_half, XE ω₁ q (z_c t) = (f_c t : ℂ) := by
      intro t ht
      have hconj_X : starRingEnd ℂ (XE ω₁ q (z_c t)) = XE ω₁ q (z_c t) := by
        calc starRingEnd ℂ (XE ω₁ q (z_c t))
            = starRingEnd ℂ (XE ω₁ (q_r : ℂ) (z_c t)) := by rw [hq_eq]
          _ = XE ω₁ (q_r : ℂ) (starRingEnd ℂ (z_c t)) := conj_XE_ofReal_q hq1 (z_c t)
          _ = XE ω₁ q (starRingEnd ℂ (z_c t)) := by rw [hq_eq]
          _ = XE ω₁ q (starRingEnd ℂ (z_c t) + Complex.I * ((2 * c_im : ℝ) : ℂ)) :=
                (XE_add_period hω₁ τ _ h2c_lat).symm
          _ = XE ω₁ q (z_c t) := by rw [← hconj_diff t]
      exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj_X)
    have hYE_real : ∀ t ∈ I_half, YE ω₁ q (z_c t) = ((YE ω₁ q (z_c t)).re : ℂ) := by
      intro t ht
      have hconj_Y : starRingEnd ℂ (YE ω₁ q (z_c t)) = YE ω₁ q (z_c t) := by
        calc starRingEnd ℂ (YE ω₁ q (z_c t))
            = starRingEnd ℂ (YE ω₁ (q_r : ℂ) (z_c t)) := by rw [hq_eq]
          _ = YE ω₁ (q_r : ℂ) (starRingEnd ℂ (z_c t)) := conj_YE_ofReal_q hq1 (z_c t)
          _ = YE ω₁ q (starRingEnd ℂ (z_c t)) := by rw [hq_eq]
          _ = YE ω₁ q (starRingEnd ℂ (z_c t) + Complex.I * ((2 * c_im : ℝ) : ℂ)) :=
                (YE_add_period hω₁ τ _ h2c_lat).symm
          _ = YE ω₁ q (z_c t) := by rw [← hconj_diff t]
      exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj_Y)
    have hY_re_ne : ∀ t ∈ I_half, (YE ω₁ q (z_c t)).re ≠ 0 := by
      intro t ht h0
      have hY0 : YE ω₁ q (z_c t) = 0 := by rw [hYE_real t ht, h0, Complex.ofReal_zero]
      exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ (hnot1 t ht) (hnot2 t ht)).1 hY0
    have hcub_pos : ∀ t ∈ I_half,
        4 * ((YE ω₁ q (z_c t)).re) ^ 2 = cub (f_c t) ∧ 0 < cub (f_c t) := by
      intro t ht
      have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ (hnot1 t ht)
      change YE ω₁ q (z_c t) ^ 2 =
        XE ω₁ q (z_c t) ^ 3 + (A : ℂ) * XE ω₁ q (z_c t) + (B : ℂ) at hc
      rw [hYE_real t ht, hXE_real t ht] at hc
      have hc_r : ((YE ω₁ q (z_c t)).re) ^ 2 =
          f_c t ^ 3 + (A : ℝ) * f_c t + (B : ℝ) := by exact_mod_cast hc
      have heq4 : 4 * ((YE ω₁ q (z_c t)).re) ^ 2 = cub (f_c t) := by
        dsimp [cub]; linarith
      exact ⟨heq4, heq4 ▸ mul_pos (by norm_num) (sq_pos_of_ne_zero (hY_re_ne t ht))⟩
    have hsub_S : f_c '' I_half ⊆ S_pos := by
      rintro _ ⟨t, ht, rfl⟩; exact (hcub_pos t ht).2
    have hder : ∀ t ∈ I_half, HasDerivAt f_c (2 * (YE ω₁ q (z_c t)).re) t := by
      intro t ht
      have hdz : HasDerivAt z_c 1 t := by
        simpa [z_c] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Complex.I * (c_im : ℂ))
      have hdX : HasDerivAt (fun s : ℝ ↦ XE ω₁ q (z_c s)) (2 * YE ω₁ q (z_c t)) t := by
        have hc := HasDerivAt.comp t ((hasDerivAt_ZE_and_XE hω₁ τ (hnot1 t ht)).2) hdz
        rw [mul_one] at hc
        exact hc
      have hdRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdX
      simpa [Function.comp_def, Complex.mul_re] using hdRe
    have hinj : Set.InjOn f_c I_half := by
      intro t₁ ht₁ t₂ ht₂ hfeq
      have hXeq : XE ω₁ q (z_c t₁) = XE ω₁ q (z_c t₂) := by
        rw [hXE_real t₁ ht₁, hXE_real t₂ ht₂, hfeq]
      rcases sub_or_add_mem_periodLattice_of_XE_eq hω₁ τ (hnot1 t₁ ht₁) (hnot1 t₂ ht₂) hXeq with
        hsub | hadd
      · have hdiff_lat : ((t₁ - t₂ : ℝ) : ℂ) ∈ Λ := by
          convert hsub using 1; dsimp [z_c]; push_cast; ring
        have h0 := real_eq_zero_of_mem_periodLattice_of_abs_lt hω₁ τ
          (by linarith [ht₁.1, ht₂.2]) (by linarith [ht₁.2, ht₂.1]) hdiff_lat
        linarith
      · have hsum_lat : ((t₁ + t₂ : ℝ) : ℂ) ∈ Λ := by
          have h1 := sub_mem_periodLattice hadd h2c_lat
          convert h1 using 1; dsimp [z_c]; push_cast; ring
        have h0 := real_eq_zero_of_mem_periodLattice_of_abs_lt hω₁ τ
          (by linarith [ht₁.1, ht₂.1]) (by linarith [ht₁.2, ht₂.2]) hsum_lat
        linarith [ht₁.1, ht₂.1]
    have hpoint : ∀ t ∈ I_half, |2 * (YE ω₁ q (z_c t)).re| • h (f_c t) = 2 := by
      intro t ht
      dsimp [h]
      rw [← (hcub_pos t ht).1,
        show 4 * ((YE ω₁ q (z_c t)).re) ^ 2 = (|2 * (YE ω₁ q (z_c t)).re|) ^ 2 by
          rw [sq_abs]; ring,
        Real.sqrt_sq (abs_nonneg _)]
      have hne : |2 * (YE ω₁ q (z_c t)).re| ≠ 0 :=
        abs_ne_zero.mpr (mul_ne_zero two_ne_zero (hY_re_ne t ht))
      field_simp [hne]
    have hmeas_img : MeasurableSet (f_c '' I_half) :=
      (isPreconnected_Ioo.image f_c fun t ht ↦
        (hder t ht).continuousAt.continuousWithinAt).ordConnected.measurableSet
    have hint_img : IntegrableOn h (f_c '' I_half) := by
      rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t ht ↦ (hder t ht).hasDerivWithinAt) hinj]
      refine (integrableOn_const (hs := by simp [Real.volume_Ioo])).congr_fun
        (fun t ht ↦ (hpoint t ht).symm) measurableSet_Ioo
    have hval : ∫ x in f_c '' I_half, h x = ω₁ := by
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t ht ↦ (hder t ht).hasDerivWithinAt) hinj,
        setIntegral_congr_fun measurableSet_Ioo hpoint,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal (by positivity)]
      ring
    exact ⟨hsub_S, hmeas_img, hint_img, hval⟩
  -- Branch 1 (`c_im = 0`) is always active:
  let f₁ : ℝ → ℝ := fun t ↦ (XE ω₁ q ((t : ℂ) + Complex.I * ((0 : ℝ) : ℂ))).re
  have hb1 := hbranch 0 (by simpa using zero_mem_periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (fun t ht hmem ↦ by
      have hreal : ((2 * t : ℝ) : ℂ) ∈ Λ := by convert hmem using 1; push_cast; ring
      have h0 := real_eq_zero_of_mem_periodLattice_of_abs_lt hω₁ τ
        (by linarith [ht.1]) (by linarith [ht.2]) hreal
      linarith [ht.1])
  -- Reverse inclusion: every `x ∈ S_pos` lies in `f₁ '' I_half`, or in `f₂ '' I_half` with `0 < q_r`:
  let c₂ : ℝ := ω₁ * τ.im / 2
  let f₂ : ℝ → ℝ := fun t ↦ (XE ω₁ q ((t : ℂ) + Complex.I * (c₂ : ℂ))).re
  have hS_cover : ∀ x ∈ S_pos,
      x ∈ f₁ '' I_half ∨ (0 < q_r ∧ x ∈ f₂ '' I_half) := by
    intro x hx
    have hcub_x : 0 < x ^ 3 + (A : ℝ) * x + (B : ℝ) := by dsimp [S_pos, cub] at hx; linarith
    let y_x : ℝ := Real.sqrt (x ^ 3 + (A : ℝ) * x + (B : ℝ))
    have hy_pos : 0 < y_x := Real.sqrt_pos.mpr hcub_x
    have hy_sq : y_x ^ 2 = x ^ 3 + (A : ℝ) * x + (B : ℝ) := Real.sq_sqrt hcub_x.le
    obtain ⟨w₀, hw₀_lat, hw₀_X⟩ := exists_XE_eq_of_not_mem hω₁ τ (x : ℂ)
    have hw₀_Ysq : YE ω₁ q w₀ ^ 2 = (y_x : ℂ) ^ 2 := by
      have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw₀_lat
      change YE ω₁ q w₀ ^ 2 = XE ω₁ q w₀ ^ 3 + (A : ℂ) * XE ω₁ q w₀ + (B : ℂ) at hc
      rw [hc, hw₀_X]
      exact_mod_cast hy_sq.symm
    have hex_w : ∃ w : ℂ, w ∉ Λ ∧ XE ω₁ q w = (x : ℂ) ∧ YE ω₁ q w = (y_x : ℂ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw₀_Ysq with hY | hY
      · exact ⟨w₀, hw₀_lat, hw₀_X, hY⟩
      · refine ⟨-w₀, fun hm ↦ hw₀_lat (by simpa using neg_mem_periodLattice hm),
          by rw [XE_neg, hw₀_X], ?_⟩
        rw [YE_neg ω₁ (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ), hY, neg_neg]
    obtain ⟨w, hw_lat, hw_X, hw_Y⟩ := hex_w
    have hw_2lat : 2 * w ∉ Λ := fun h2 ↦ by
      have h0 := YE_eq_zero_of_two_mul_mem_periodLattice hω₁ τ h2
      rw [hw_Y] at h0
      exact hy_pos.ne' (Complex.ofReal_eq_zero.mp h0)
    have hw_conj_lat : starRingEnd ℂ w ∉ Λ :=
      mt (conj_mem_periodLattice_iff hb_τ w).mp hw_lat
    have hw_conj_X : XE ω₁ q (starRingEnd ℂ w) = (x : ℂ) := by
      rw [hq_eq, ← conj_XE_ofReal_q hq1, ← hq_eq, hw_X, Complex.conj_ofReal]
    have hw_conj_Y : YE ω₁ q (starRingEnd ℂ w) = (y_x : ℂ) := by
      rw [hq_eq, ← conj_YE_ofReal_q hq1, ← hq_eq, hw_Y, Complex.conj_ofReal]
    have hw_diff_lat : w - starRingEnd ℂ w ∈ Λ := by
      rw [← ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ]
      change (ellipticParamAddHom hω₁ τ hA_τ hB_τ) (w - starRingEnd ℂ w) = 0
      rw [map_sub, sub_eq_zero]
      obtain ⟨_, hp1⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hw_lat
      obtain ⟨_, hp2⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hw_conj_lat
      change ellipticParamPoint hω₁ τ hA_τ hB_τ w =
        ellipticParamPoint hω₁ τ hA_τ hB_τ (starRingEnd ℂ w)
      rw [hp1, hp2]
      congr 1
      · exact hw_X.trans hw_conj_X.symm
      · exact hw_Y.trans hw_conj_Y.symm
    have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
    let k₂ : ℤ := ⌊w.im / (ω₁ * τ.im)⌋
    let w₁ : ℂ := w - (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hw₁_im : 0 ≤ w₁.im ∧ w₁.im < ω₁ * τ.im := by
      have him : w₁.im = w.im - (k₂ : ℝ) * (ω₁ * τ.im) := by
        simp [w₁, Complex.mul_im, UpperHalfPlane.coe_im]
      rw [him]
      have h1 : (k₂ : ℝ) * (ω₁ * τ.im) ≤ w.im :=
        (le_div_iff₀ hH_pos).mp (Int.floor_le _)
      have h2 : w.im < ((k₂ : ℝ) + 1) * (ω₁ * τ.im) :=
        (div_lt_iff₀ hH_pos).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hw₁_X : XE ω₁ q w₁ = (x : ℂ) := by
      have heq : w = w₁ + (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by dsimp [w₁]; ring
      rw [heq, XE_add_period hω₁ τ w₁ ⟨0, k₂, by simp⟩] at hw_X
      exact hw_X
    have hw₁_2lat : 2 * w₁ ∉ Λ := by
      intro hmem
      apply hw_2lat
      have hlat2 : ((2 * k₂ : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := ⟨0, 2 * k₂, by simp⟩
      have hadd := add_mem_periodLattice hmem hlat2
      convert hadd using 1; dsimp [w₁]; push_cast; ring
    have hw₁_diff_lat : w₁ - starRingEnd ℂ w₁ ∈ Λ := by
      have hk_lat : (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := ⟨0, k₂, by simp⟩
      have hk_conj_lat : starRingEnd ℂ ((k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) ∈ Λ :=
        (conj_mem_periodLattice_iff hb_τ _).mpr hk_lat
      have h1 := sub_mem_periodLattice hw_diff_lat (sub_mem_periodLattice hk_lat hk_conj_lat)
      convert h1 using 1; dsimp [w₁]; simp only [map_sub]; ring
    obtain ⟨n₁, n₂, hn⟩ := hw₁_diff_lat
    have hn_im : 2 * w₁.im = (n₂ : ℝ) * (ω₁ * τ.im) := by
      have him := congrArg Complex.im hn
      simp only [Complex.sub_im, Complex.conj_im, Complex.add_im, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_im, zero_mul, mul_zero, add_zero, zero_add] at him
      linarith
    have hn_re : 2 * n₁ + n₂ * b_τ = 0 := by
      have hre := congrArg Complex.re hn
      simp only [Complex.sub_re, Complex.conj_re, sub_self, Complex.add_re, Complex.mul_re,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_re, zero_mul, mul_zero, sub_zero] at hre
      have hmul : ((2 * n₁ + n₂ * b_τ : ℤ) : ℝ) * ω₁ = 0 := by
        push_cast
        linear_combination -2 * hre - (n₂ : ℝ) * ω₁ * hb_τ
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hω₁.ne')
    have hn₂_bounds : 0 ≤ n₂ ∧ n₂ < 2 := by
      have hlo : (0 : ℝ) ≤ (n₂ : ℝ) :=
        nonneg_of_mul_nonneg_left (by linarith [hw₁_im.1]) hH_pos
      have hhi : (n₂ : ℝ) < 2 :=
        lt_of_mul_lt_mul_right (by linarith [hw₁_im.2]) hH_pos.le
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    let k₁ : ℤ := ⌊w₁.re / ω₁⌋
    let t₀ : ℝ := w₁.re - (k₁ : ℝ) * ω₁
    have ht₀_bounds : 0 ≤ t₀ ∧ t₀ < ω₁ := by
      have h1 : (k₁ : ℝ) * ω₁ ≤ w₁.re := (le_div_iff₀ hω₁).mp (Int.floor_le _)
      have h2 : w₁.re < ((k₁ : ℝ) + 1) * ω₁ := (div_lt_iff₀ hω₁).mp (Int.lt_floor_add_one _)
      exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hn₂_cases : n₂ = 0 ∨ n₂ = 1 := by omega
    rcases hn₂_cases with hn₂0 | hn₂1
    · left
      have hw₁_im0 : w₁.im = 0 := by rw [hn₂0, Int.cast_zero, zero_mul] at hn_im; linarith
      have hw₁_eq : w₁ = (t₀ : ℂ) + (k₁ : ℂ) * (ω₁ : ℂ) := by
        apply Complex.ext
        · simp [t₀]
        · simp [hw₁_im0]
      have ht₀_X : XE ω₁ q (t₀ : ℂ) = (x : ℂ) := by
        rw [hw₁_eq, XE_add_period hω₁ τ (t₀ : ℂ) ⟨k₁, 0, by simp⟩] at hw₁_X
        exact hw₁_X
      have ht₀_ne0 : t₀ ≠ 0 := by
        intro h0
        apply hw₁_2lat
        rw [hw₁_eq, h0]; exact ⟨2 * k₁, 0, by push_cast; ring⟩
      have ht₀_nehalf : t₀ ≠ ω₁ / 2 := by
        intro hhalf
        apply hw₁_2lat
        rw [hw₁_eq, hhalf]; refine ⟨2 * k₁ + 1, 0, ?_⟩; push_cast; ring
      rcases lt_or_gt_of_ne ht₀_nehalf with hlt | hgt
      · refine ⟨t₀, ⟨lt_of_le_of_ne ht₀_bounds.1 ht₀_ne0.symm, hlt⟩, ?_⟩
        dsimp [f₁]; simp [ht₀_X]
      · refine ⟨ω₁ - t₀, ⟨by linarith [ht₀_bounds.2], by linarith⟩, ?_⟩
        dsimp [f₁]
        have hsym : ((ω₁ - t₀ : ℝ) : ℂ) + Complex.I * 0 =
            -(t₀ : ℂ) + (ω₁ : ℂ) := by push_cast; ring
        rw [hsym, XE_add_period hω₁ τ (-(t₀ : ℂ)) ⟨1, 0, by simp⟩, XE_neg, ht₀_X]
        simp
    · right
      rw [hn₂1, one_mul] at hn_re
      have hqr_pos : 0 < q_r := h_even_iff.mp ⟨-n₁, by omega⟩
      refine ⟨hqr_pos, ?_⟩
      have hw₁_im_c2 : w₁.im = c₂ := by
        rw [hn₂1, Int.cast_one, one_mul] at hn_im; dsimp [c₂]; linarith
      have h2c2_lat : Complex.I * ((2 * c₂ : ℝ) : ℂ) ∈ Λ := by
        have him_eq : w₁ - starRingEnd ℂ w₁ = Complex.I * ((2 * c₂ : ℝ) : ℂ) := by
          apply Complex.ext
          · simp
          · simp [hw₁_im_c2]; ring
        rw [← him_eq]
        exact ⟨n₁, n₂, hn⟩
      have hw₁_eq : w₁ = ((t₀ : ℂ) + Complex.I * (c₂ : ℂ)) + (k₁ : ℂ) * (ω₁ : ℂ) := by
        apply Complex.ext
        · simp [t₀]
        · simp [hw₁_im_c2]
      have ht₀_X : XE ω₁ q ((t₀ : ℂ) + Complex.I * (c₂ : ℂ)) = (x : ℂ) := by
        rw [hw₁_eq, XE_add_period hω₁ τ _ ⟨k₁, 0, by simp⟩] at hw₁_X
        exact hw₁_X
      have ht₀_ne0 : t₀ ≠ 0 := by
        intro h0
        apply hw₁_2lat
        rw [hw₁_eq, h0]
        have hlat_k : ((2 * k₁ : ℤ) : ℂ) * (ω₁ : ℂ) ∈ Λ := ⟨2 * k₁, 0, by simp⟩
        have hadd := add_mem_periodLattice h2c2_lat hlat_k
        convert hadd using 1; push_cast; ring
      have ht₀_nehalf : t₀ ≠ ω₁ / 2 := by
        intro hhalf
        apply hw₁_2lat
        rw [hw₁_eq, hhalf]
        have hlat_k : ((2 * k₁ + 1 : ℤ) : ℂ) * (ω₁ : ℂ) ∈ Λ := ⟨2 * k₁ + 1, 0, by simp⟩
        have hadd := add_mem_periodLattice h2c2_lat hlat_k
        convert hadd using 1; push_cast; ring
      rcases lt_or_gt_of_ne ht₀_nehalf with hlt | hgt
      · refine ⟨t₀, ⟨lt_of_le_of_ne ht₀_bounds.1 ht₀_ne0.symm, hlt⟩, ?_⟩
        dsimp [f₂]; simp [ht₀_X]
      · refine ⟨ω₁ - t₀, ⟨by linarith [ht₀_bounds.2], by linarith⟩, ?_⟩
        dsimp [f₂]
        have hsym : ((ω₁ - t₀ : ℝ) : ℂ) + Complex.I * (c₂ : ℂ) =
            -((t₀ : ℂ) + Complex.I * (c₂ : ℂ)) + ((ω₁ : ℂ) + Complex.I * ((2 * c₂ : ℝ) : ℂ)) := by
          push_cast; ring
        have hper_mem : (ω₁ : ℂ) + Complex.I * ((2 * c₂ : ℝ) : ℂ) ∈ Λ :=
          add_mem_periodLattice ⟨1, 0, by simp⟩ h2c2_lat
        rw [hsym, XE_add_period hω₁ τ _ hper_mem, XE_neg, ht₀_X]
        simp
  -- Finish by splitting on `0 < q_r`:
  by_cases hqr : 0 < q_r
  · obtain ⟨m₀, hm₀⟩ := h_even_iff.mpr hqr
    have hb_eq : b_τ = 2 * m₀ := by omega
    have h2c2_lat : Complex.I * ((2 * c₂ : ℝ) : ℂ) ∈ Λ := by
      refine ⟨-m₀, 1, ?_⟩
      have hc2 : 2 * c₂ = ω₁ * τ.im := by dsimp [c₂]; ring
      have hτ_re : 2 * τ.re = ((2 * m₀ : ℤ) : ℝ) := by rw [← hb_eq]; exact hb_τ
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.intCast_re, Complex.intCast_im,
          UpperHalfPlane.coe_re, zero_mul, mul_zero, sub_zero]
        push_cast at hτ_re ⊢
        linear_combination -(ω₁ / 2) * hτ_re
      · simp [hc2, Complex.mul_im, UpperHalfPlane.coe_im]
    have hb2 := hbranch c₂ h2c2_lat (fun t ht hmem ↦ by
      have hreal : ((2 * t : ℝ) : ℂ) ∈ Λ := by
        have h1 := sub_mem_periodLattice hmem h2c2_lat
        convert h1 using 1; push_cast; ring
      have h0 := real_eq_zero_of_mem_periodLattice_of_abs_lt hω₁ τ
        (by linarith [ht.1]) (by linarith [ht.2]) hreal
      linarith [ht.1])
    have hS_eq_union : S_pos = (f₁ '' I_half) ∪ (f₂ '' I_half) := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.union_subset hb1.1 hb2.1)
      rcases hS_cover x hx with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hdisj : Disjoint (f₁ '' I_half) (f₂ '' I_half) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hfeq⟩
      have hnot1 : (t₁ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ∉ Λ := by
        intro hmem
        have hreal : (t₁ : ℂ) ∈ Λ := by convert hmem using 1; push_cast; ring
        have h0 := real_eq_zero_of_mem_periodLattice_of_abs_lt hω₁ τ
          (by linarith [ht₁.1]) (by linarith [ht₁.2]) hreal
        linarith [ht₁.1]
      have hnot2 : (t₂ : ℂ) + Complex.I * (c₂ : ℂ) ∉ Λ := by
        intro ⟨m₁, m₂, hm⟩
        have him := congrArg Complex.im hm
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.intCast_re, Complex.intCast_im,
          UpperHalfPlane.coe_im, zero_mul, one_mul, add_zero, zero_add] at him
        have hc2_eq : (m₂ : ℝ) = 1 / 2 :=
          mul_right_cancel₀ (mul_pos hω₁ τ.im_pos).ne' (by dsimp [c₂] at him; linarith)
        have h2m : ((2 * m₂ : ℤ) : ℝ) = 1 := by push_cast; linarith
        have h2mZ : 2 * m₂ = 1 := by exact_mod_cast h2m
        omega
      have hX1_im : (XE ω₁ q ((t₁ : ℂ) + Complex.I * ((0 : ℝ) : ℂ))).im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        rw [hq_eq, conj_XE_ofReal_q hq1, ← hq_eq]
        congr 1; simp
      have hX2_im : (XE ω₁ q ((t₂ : ℂ) + Complex.I * (c₂ : ℂ))).im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        calc starRingEnd ℂ (XE ω₁ q ((t₂ : ℂ) + Complex.I * (c₂ : ℂ)))
            = XE ω₁ q (starRingEnd ℂ ((t₂ : ℂ) + Complex.I * (c₂ : ℂ))) := by
                rw [hq_eq, conj_XE_ofReal_q hq1, ← hq_eq]
          _ = XE ω₁ q (starRingEnd ℂ ((t₂ : ℂ) + Complex.I * (c₂ : ℂ)) +
                Complex.I * ((2 * c₂ : ℝ) : ℂ)) := (XE_add_period hω₁ τ _ h2c2_lat).symm
          _ = XE ω₁ q ((t₂ : ℂ) + Complex.I * (c₂ : ℂ)) := by
                congr 1
                apply Complex.ext
                · simp
                · simp; ring
      have hXeq : XE ω₁ q ((t₁ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) =
          XE ω₁ q ((t₂ : ℂ) + Complex.I * (c₂ : ℂ)) :=
        Complex.ext hfeq.symm (by rw [hX1_im, hX2_im])
      rcases sub_or_add_mem_periodLattice_of_XE_eq hω₁ τ hnot1 hnot2 hXeq with
        ⟨m₁, m₂, hsub⟩ | ⟨m₁, m₂, hadd⟩
      · have him := congrArg Complex.im hsub
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.intCast_re, Complex.intCast_im,
          UpperHalfPlane.coe_im, zero_mul, one_mul, add_zero, zero_add] at him
        have hm2 : (m₂ : ℝ) = -(1 / 2 : ℝ) :=
          mul_right_cancel₀ (mul_pos hω₁ τ.im_pos).ne' (by dsimp [c₂] at him; linarith)
        have h2m : ((2 * m₂ : ℤ) : ℝ) = -1 := by push_cast; linarith
        have h2mZ : 2 * m₂ = -1 := by exact_mod_cast h2m
        omega
      · have him := congrArg Complex.im hadd
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.intCast_re, Complex.intCast_im,
          UpperHalfPlane.coe_im, zero_mul, one_mul, add_zero, zero_add] at him
        have hm2 : (m₂ : ℝ) = 1 / 2 :=
          mul_right_cancel₀ (mul_pos hω₁ τ.im_pos).ne' (by dsimp [c₂] at him; linarith)
        have h2m : ((2 * m₂ : ℤ) : ℝ) = 1 := by push_cast; linarith
        have h2mZ : 2 * m₂ = 1 := by exact_mod_cast h2m
        omega
    simp only [hqr, ↓reduceIte]
    rw [hper_eq, hS_eq_union,
      setIntegral_union hdisj hb2.2.1 hb1.2.2.1 hb2.2.2.1, hb1.2.2.2, hb2.2.2.2]
    ring
  · have hS_eq_1 : S_pos = f₁ '' I_half := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) hb1.1
      rcases hS_cover x hx with h1 | ⟨hp, _⟩
      · exact h1
      · exact (hqr hp).elim
    simp only [hqr, ↓reduceIte]
    rw [hper_eq, hS_eq_1, hb1.2.2.2, one_mul]

end ComplexConjugationAndKleinGreen

/-! ## Section 2: `v`-Adic Formal Disk Clearing, Multi-Embedding Telescoping, and Rational Norm Factor -/

section NumberFieldShortWeierstrassTelescoping

open IsDedekindDomain

theorem shortNonsingular_map {F₁ F₂ : Type*} [Field F₁] [Field F₂] {A B : ℤ}
    (f : F₁ →+* F₂) {x y : F₁}
    (hns : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Nonsingular x y) :
    (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine.Nonsingular (f x) (f y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff] at hns ⊢
  dsimp [shortWeierstrassCurve] at hns ⊢
  refine ⟨?_, ?_⟩
  · have hm := congrArg f hns.1
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at hm
    exact hm
  · rcases hns.2 with hx_ne | hy_ne
    · left
      intro h0
      apply hx_ne
      apply f.injective
      simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat, map_zero]
      exact h0
    · right
      intro h0
      apply hy_ne
      apply f.injective
      simp only [map_sub, map_neg, map_mul, map_zero]
      exact h0

/-- Functorial group homomorphism on short Weierstrass points induced by any ring homomorphism
`f : F₁ →+* F₂` between characteristic-zero fields. -/
def mapShortPointRingHom {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) :
    (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Point →+
      (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine.Point :=
  (affineCurveEqPointEquiv (by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
      Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₂ =
        (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine)).toAddMonoidHom.comp
    ((Affine.Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) f.toRatAlgHom).comp
      (affineCurveEqPointEquiv (by
        ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
            (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine)).symm.toAddMonoidHom)

@[simp]
theorem mapShortPointRingHom_zero {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) :
    mapShortPointRingHom A B f 0 = 0 :=
  map_zero _

theorem mapShortPointRingHom_some {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) (x y : F₁)
    (hns : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Nonsingular x y) :
    mapShortPointRingHom A B f (Point.some x y hns) =
      Point.some (f x) (f y) (shortNonsingular_map f hns) := by
  have h1 : (affineCurveEqPointEquiv (by
      ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
        Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
          (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine)).symm (Point.some x y hns) =
      Point.some x y (by
        have h : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
            (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine := by
          ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
        rwa [h]) := rfl
  dsimp only [mapShortPointRingHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [h1, Affine.Point.map_some]
  rfl

theorem mapShortPointRingHom_injective {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) :
    Function.Injective (mapShortPointRingHom A B f) := by
  intro P Q hPQ
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · change mapShortPointRingHom A B f 0 = mapShortPointRingHom A B f (Point.some x₂ y₂ h₂) at hPQ
    rw [mapShortPointRingHom_zero, mapShortPointRingHom_some] at hPQ
    exact nomatch hPQ
  · change mapShortPointRingHom A B f (Point.some x₁ y₁ h₁) = mapShortPointRingHom A B f 0 at hPQ
    rw [mapShortPointRingHom_some, mapShortPointRingHom_zero] at hPQ
    exact nomatch hPQ
  · rw [mapShortPointRingHom_some, mapShortPointRingHom_some] at hPQ
    obtain ⟨hx, hy⟩ := Point.some.inj hPQ
    cases f.injective hx
    cases f.injective hy
    rfl

instance shortCharZero_isElliptic_of_rat (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {F : Type*} [Field F] [CharZero F] :
    (shortWeierstrassCurve (A : F) (B : F)).IsElliptic := by
  have heq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (Rat.castHom F) =
      shortWeierstrassCurve (A : F) (B : F) := by
    ext <;> simp [shortWeierstrassCurve]
  rw [← heq]
  infer_instance

theorem finitePlace_intCast_le_one {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (n : ℤ) :
    v (n : L) ≤ 1 := by
  have hnat : ∀ k : ℕ, v (k : L) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (FinitePlace.add_le v (k : L) 1).trans (max_le ih (by simp))
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact_mod_cast hnat k
  · rw [Int.cast_neg, map_neg_eq_map]
    exact_mod_cast hnat k

private theorem finitePlace_mul_le_one {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  nlinarith [apply_nonneg v a, apply_nonneg v b]

theorem finitePlace_add_eq_left_of_lt {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {a b : L} (h : v b < v a) :
    v (a + b) = v a := by
  apply le_antisymm
  · exact (FinitePlace.add_le v a b).trans_eq (max_eq_left h.le)
  · have ha : a = (a + b) + (-b) := by ring
    have hle : v a ≤ max (v (a + b)) (v b) := by
      conv_lhs => rw [ha]
      simpa [map_neg_eq_map] using FinitePlace.add_le v (a + b) (-b)
    rcases max_choice (v (a + b)) (v b) with hm | hm
    · rwa [hm] at hle
    · rw [hm] at hle; linarith

theorem finitePlace_eq_toNNReal_valuation {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (x : L) :
    v x = ((WithZeroMulInt.toNNReal
      (ne_of_gt (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal
        v.maximalIdeal))))
      (v.maximalIdeal.valuation L x) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_def,
    FinitePlace.embedding_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

/-- Membership in the `v`-adic formal disk `E₁(L_v) ∩ E(L) = {O} ∪ {(x, y) ∈ E(L) : 1 < v x}`. -/
def inFinitePlaceFormalDisk {L : Type*} [Field L] [NumberField L]
    (A B : ℤ) (v : FinitePlace L)
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y hns, P = Point.some x y hns ∧ 1 < v x

theorem inFinitePlaceFormalDisk_add {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (A B : ℤ) (v : FinitePlace L)
    {P₁ P₂ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (h₁ : inFinitePlaceFormalDisk A B v P₁) (h₂ : inFinitePlaceFormalDisk A B v P₂) :
    inFinitePlaceFormalDisk A B v (P₁ + P₂) := by
  classical
  let Lv := v.maximalIdeal.adicCompletion L
  let emb : L →+* Lv := FinitePlace.embedding v.maximalIdeal
  have : CharZero Lv := charZero_of_injective_ringHom emb.injective
  have hnorm_eq : ∀ x : L, ‖emb x‖ = v x := FinitePlace.norm_embedding_eq v
  have hA : ‖(A : Lv)‖ ≤ 1 := by
    rw [← map_intCast emb A, hnorm_eq]; exact finitePlace_intCast_le_one v A
  have hB : ‖(B : Lv)‖ ≤ 1 := by
    rw [← map_intCast emb B, hnorm_eq]; exact finitePlace_intCast_le_one v B
  let r₀ : ℝ := Real.sqrt (1 / 2)
  have hr₀_0 : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_1 : r₀ < 1 := by
    dsimp [r₀]
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  have hto_disk : ∀ {Q : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point},
      inFinitePlaceFormalDisk A B v Q →
      inUltrametricFormalDisk (A : Lv) (B : Lv) r₀ (mapShortPointRingHom A B emb Q) := by
    intro Q hQ
    rcases hQ with rfl | ⟨x, y, hns, rfl, hvx⟩
    · exact Or.inl (mapShortPointRingHom_zero A B emb)
    · rw [mapShortPointRingHom_some]
      have hx_gt : 1 < ‖emb x‖ := by rwa [hnorm_eq]
      have hx_ge2 : 2 ≤ ‖emb x‖ :=
        FinitePlace.two_le_norm_of_one_lt_norm L (emb x) hx_gt
      have hns_v := shortNonsingular_map emb hns
      obtain ⟨_, _, _, hz_sq, _, _, _⟩ :=
        ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB hns_v.1 hx_gt
      have hz_le : ‖-emb x / emb y‖ ≤ r₀ := by
        have hsq_le : ‖-emb x / emb y‖ ^ 2 ≤ r₀ ^ 2 := by
          rw [hz_sq]
          dsimp [r₀]
          rw [Real.sq_sqrt (by norm_num), one_div]
          exact inv_anti₀ (by norm_num) hx_ge2
        nlinarith [norm_nonneg (-emb x / emb y), hr₀_0]
      refine Or.inr ⟨emb x, emb y, hns_v, rfl, hx_gt, ?_⟩
      simpa [shortPointZ] using hz_le
  have hsum := (ultrametricFormalDisk_add hA hB hr₀_0 hr₀_1 (hto_disk h₁) (hto_disk h₂)).1
  rw [← map_add (mapShortPointRingHom A B emb) P₁ P₂] at hsum
  rcases hPP : P₁ + P₂ with _ | ⟨x₃, y₃, hns₃⟩
  · exact Or.inl rfl
  · rw [hPP, mapShortPointRingHom_some] at hsum
    rcases hsum with h0 | ⟨x', y', _, hpt, hx', _⟩
    · exact nomatch h0
    · obtain ⟨rfl, _⟩ := Point.some.inj hpt
      rw [hnorm_eq] at hx'
      exact Or.inr ⟨x₃, y₃, hns₃, rfl, hx'⟩

/-- The `v`-adic formal disk `E₁(L_v) ∩ E(L)` as an `AddSubgroup` of `E(L)`. -/
def finitePlaceFormalDiskSubgroup {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (A B : ℤ) (v : FinitePlace L) :
    AddSubgroup (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point where
  carrier := {P | inFinitePlaceFormalDisk A B v P}
  zero_mem' := Or.inl rfl
  add_mem' := inFinitePlaceFormalDisk_add A B v
  neg_mem' := by
    intro P hP
    rcases hP with rfl | ⟨x, y, hns, rfl, hvx⟩
    · exact Or.inl neg_zero
    · rw [Affine.Point.neg_some]
      exact Or.inr ⟨x, _, _, rfl, hvx⟩

private theorem cubic_disc_bezout_identity {R : Type*} [CommRing R] (A B x : R) :
    (27 * B - 18 * A * x) * (x ^ 3 + A * x + B) +
      (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
      4 * A ^ 3 + 27 * B ^ 2 := by
  ring

private theorem double_num_bezout_identity {R : Type*} [CommRing R] (A B x : R) :
    (3 * x ^ 2 + 4 * A) * ((x ^ 2 - A) ^ 2 - 8 * B * x) +
      (-3 * x ^ 3 + 5 * A * x + 27 * B) * (x ^ 3 + A * x + B) =
      4 * A ^ 3 + 27 * B ^ 2 := by
  ring

private theorem short_equation_iff {F : Type*} [Field F] {A B : ℤ} {x y : F} :
    (shortWeierstrassCurve (A : F) (B : F)).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (A : F) * x + (B : F) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortWeierstrassCurve]
  simp only [zero_mul, add_zero]

private theorem short_disc_int_ne_zero {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  intro h0
  have hΔ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
      -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrassCurve]
    ring
  have hne : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
  rw [h0, Int.cast_zero, mul_zero] at hΔ
  exact hne hΔ

private theorem exists_int_quotient_close {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : Finite (𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K + 1))))
      (π_v : {x : L // v x ≤ 1} → 𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K + 1))),
      ∀ a b : {x : L // v x ≤ 1}, π_v a = π_v b → v (a.1 - b.1) < ε := by
  classical
  have hb_gt1 : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have hb_ne0 : (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans hb_gt1)
  have hb_real_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast hb_gt1
  have hinv_lt1 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) < 1 :=
    inv_lt_one_of_one_lt₀ hb_real_gt1
  have hinv_nn : 0 ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) :=
    inv_nonneg.mpr (zero_le_one.trans hb_real_gt1.le)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hinv_lt1
  have hI_ne : v.maximalIdeal.asIdeal ^ (K + 1) ≠ ⊥ :=
    pow_ne_zero (K + 1) v.maximalIdeal.ne_bot
  have hfinQ : Finite (𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K + 1))) :=
    Ring.HasFiniteQuotients.finiteQuotient hI_ne
  let γ_u : (WithZero (Multiplicative ℤ))ˣ :=
    Units.mk0 (WithZero.exp (-((K + 1 : ℕ) : ℤ))) WithZero.exp_ne_zero
  have hval_le_one : ∀ x : {x : L // v x ≤ 1}, v.maximalIdeal.valuation L x.1 ≤ 1 := by
    intro ⟨x₀, hx₀⟩
    by_contra hnot
    push Not at hnot
    have hmono : (WithZeroMulInt.toNNReal hb_ne0 1 : ℝ) <
        (WithZeroMulInt.toNNReal hb_ne0 (v.maximalIdeal.valuation L x₀) : ℝ) := by
      exact_mod_cast WithZeroMulInt.toNNReal_strictMono hb_gt1 hnot
    have h1 : (WithZeroMulInt.toNNReal hb_ne0 1 : ℝ) = 1 := by simp
    have hvx : v x₀ = (WithZeroMulInt.toNNReal hb_ne0 (v.maximalIdeal.valuation L x₀) : ℝ) :=
      finitePlace_eq_toNNReal_valuation v x₀
    linarith
  have hex_approx : ∀ x : {x : L // v x ≤ 1},
      ∃ a : 𝓞 L, v.maximalIdeal.valuation L (algebraMap (𝓞 L) L a - x.1) <
        (γ_u : WithZero (Multiplicative ℤ)) :=
    fun x ↦ v.maximalIdeal.exists_valuation_sub_lt_of_integer (hval_le_one x) γ_u
  choose approxFn happroxFn using hex_approx
  have hto_real_bound : ∀ {y : L},
      v.maximalIdeal.valuation L y ≤ WithZero.exp (-((K + 1 : ℕ) : ℤ)) →
      v y < ε := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hε
    · have hmono : (WithZeroMulInt.toNNReal hb_ne0 (v.maximalIdeal.valuation L y) : ℝ) ≤
          (WithZeroMulInt.toNNReal hb_ne0 (WithZero.exp (-((K + 1 : ℕ) : ℤ))) : ℝ) := by
        exact_mod_cast (WithZeroMulInt.toNNReal_strictMono hb_gt1).monotone hy
      have hexp_val : (WithZeroMulInt.toNNReal hb_ne0 (WithZero.exp (-((K + 1 : ℕ) : ℤ))) : ℝ) =
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) ^ (K + 1) := by
        rw [WithZeroMulInt.toNNReal_neg_apply hb_ne0 WithZero.exp_ne_zero, WithZero.log_exp,
          NNReal.coe_zpow, _root_.zpow_neg, zpow_natCast, inv_pow]
        rfl
      have hpow_le : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) ^ (K + 1) ≤
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) ^ K := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hinv_nn K) hinv_lt1.le
      rw [finitePlace_eq_toNNReal_valuation v y]
      exact (hmono.trans (hexp_val ▸ hpow_le)).trans_lt hK
  refine ⟨K, hfinQ, fun x ↦ Ideal.Quotient.mk (v.maximalIdeal.asIdeal ^ (K + 1)) (approxFn x),
    fun a b hquot ↦ ?_⟩
  have hmem : approxFn a - approxFn b ∈ v.maximalIdeal.asIdeal ^ (K + 1) :=
    Ideal.Quotient.eq.mp hquot
  have hval_diff : v.maximalIdeal.valuation L
      (algebraMap (𝓞 L) L (approxFn a) - algebraMap (𝓞 L) L (approxFn b)) ≤
      WithZero.exp (-((K + 1 : ℕ) : ℤ)) := by
    rw [← map_sub, HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.maximalIdeal.intValuation_le_pow_iff_mem (approxFn a - approxFn b) (K + 1)).mpr hmem
  have hv_ab : v (algebraMap (𝓞 L) L (approxFn a) - algebraMap (𝓞 L) L (approxFn b)) < ε :=
    hto_real_bound hval_diff
  have hv_a : v (-(algebraMap (𝓞 L) L (approxFn a) - a.1)) < ε := by
    rw [map_neg_eq_map]; exact hto_real_bound (happroxFn a).le
  have hv_b : v (algebraMap (𝓞 L) L (approxFn b) - b.1) < ε :=
    hto_real_bound (happroxFn b).le
  have hdecomp : a.1 - b.1 =
      (-(algebraMap (𝓞 L) L (approxFn a) - a.1)) +
      ((algebraMap (𝓞 L) L (approxFn a) - algebraMap (𝓞 L) L (approxFn b)) +
        (algebraMap (𝓞 L) L (approxFn b) - b.1)) := by
    ring
  rw [hdecomp]
  refine (FinitePlace.add_le v _ _).trans_lt (max_lt hv_a ?_)
  exact (FinitePlace.add_le v _ _).trans_lt (max_lt hv_ab hv_b)

/-- At **every** finite place `v : FinitePlace L` (good or bad, odd or dyadic), every point `P` on
`shortWeierstrassCurve (A : L) (B : L)` has a positive multiple `N • P` (`1 ≤ N`) lying in
`finitePlaceFormalDiskSubgroup A B v`. -/
theorem exists_pos_nsmul_mem_formalDisk_at_place {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (v : FinitePlace L) (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    ∃ N : ℕ, 1 ≤ N ∧ N • P ∈ finitePlaceFormalDiskSubgroup A B v := by
  classical
  by_contra hnone
  push Not at hnone
  let Δ₀ : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  have hΔ₀_ne : (Δ₀ : L) ≠ 0 := Int.cast_ne_zero.mpr short_disc_int_ne_zero
  have h2_ne : (2 : L) ≠ 0 := two_ne_zero
  have hv2_pos : 0 < v (2 : L) :=
    lt_of_le_of_ne (apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr h2_ne))
  have hvΔ_pos : 0 < v (Δ₀ : L) :=
    lt_of_le_of_ne (apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr hΔ₀_ne))
  have hv2_le1 : v (2 : L) ≤ 1 := by simpa using finitePlace_intCast_le_one v 2
  have hvΔ_le1 : v (Δ₀ : L) ≤ 1 := finitePlace_intCast_le_one v Δ₀
  let δ : ℝ := v (2 : L) * v (Δ₀ : L)
  have hδ_pos : 0 < δ := mul_pos hv2_pos hvΔ_pos
  have hδ_le_Δ : δ ≤ v (Δ₀ : L) := mul_le_of_le_one_left hvΔ_pos.le hv2_le1
  have hδ_le1 : δ ≤ 1 := hδ_le_Δ.trans hvΔ_le1
  -- For every `m ≥ 1`, `m • P = Point.some x_m y_m h_m` with `v x_m ≤ 1`, `v y_m ≤ 1`, `δ ≤ v (2 * y_m)`:
  have hpt : ∀ m : ℕ, 1 ≤ m →
      ∃ x y hns, m • P = Point.some x y hns ∧ v x ≤ 1 ∧ v y ≤ 1 ∧ δ ≤ v (2 * y) := by
    intro m hm
    rcases hmP : m • P with _ | ⟨x, y, hns⟩
    · exact (hnone m hm (by rw [hmP]; exact Or.inl rfl)).elim
    have hvx : v x ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hnone m hm (Or.inr ⟨x, y, hns, hmP, hgt⟩)
    have hcubic : y ^ 2 = x ^ 3 + (A : L) * x + (B : L) :=
      short_equation_iff.mp hns.1
    have hvA : v (A : L) ≤ 1 := finitePlace_intCast_le_one v A
    have hvB : v (B : L) ≤ 1 := finitePlace_intCast_le_one v B
    have hv_xpow : ∀ d : ℕ, v (x ^ d) ≤ 1 := fun d ↦ by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v x) hvx
    have hv_Apow : ∀ d : ℕ, v ((A : L) ^ d) ≤ 1 := fun d ↦ by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) hvA
    have hv_ysq : v (y ^ 2) ≤ 1 := by
      rw [hcubic]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ hvB)
      exact (FinitePlace.add_le v _ _).trans (max_le (hv_xpow 3) (finitePlace_mul_le_one v hvA hvx))
    have hvy : v y ≤ 1 := by
      rw [map_pow] at hv_ysq
      nlinarith [apply_nonneg v y]
    have h2m_not : (2 : ℕ) • (Point.some x y hns : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) ∉
        finitePlaceFormalDiskSubgroup A B v := by
      have hmul : (2 : ℕ) • (Point.some x y hns) = (2 * m) • P := by
        rw [← hmP, mul_nsmul']
      rw [hmul]
      exact hnone (2 * m) (by omega)
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      apply h2m_not
      rw [two_nsmul, Affine.Point.add_of_Y_eq (rfl : x = x)
        (by simp [Affine.negY, shortWeierstrassCurve, hy0])]
      exact Or.inl rfl
    have h2y_ne0 : y ≠ (shortWeierstrassCurve (A : L) (B : L)).toAffine.negY x y := by
      dsimp [Affine.negY, shortWeierstrassCurve]
      simp only [zero_mul]
      intro hneg
      exact hy_ne0 (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination hneg))
    have hdouble_eq := Affine.Point.add_of_Y_ne (x₁ := x) (x₂ := x) (y₁ := y) (y₂ := y)
      (h₁ := hns) (h₂ := hns) h2y_ne0
    rw [← two_nsmul] at hdouble_eq
    set lam := (shortWeierstrassCurve (A : L) (B : L)).toAffine.slope x x y y
    have hlam_val : lam = (3 * x ^ 2 + (A : L)) / (2 * y) := by
      dsimp [lam]
      rw [Affine.slope_of_Y_ne (rfl : x = x) h2y_ne0]
      dsimp [shortWeierstrassCurve]
      ring_nf
    have hv_addX_le1 : v ((shortWeierstrassCurve (A : L) (B : L)).toAffine.addX x x lam) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact h2m_not (Or.inr ⟨_, _, _, hdouble_eq, hgt⟩)
    have haddX_val : (shortWeierstrassCurve (A : L) (B : L)).toAffine.addX x x lam =
        lam ^ 2 - 2 * x := by
      dsimp [Affine.addX, shortWeierstrassCurve]; ring
    have hv_lam_le1 : v lam ≤ 1 := by
      by_contra hlam_gt
      push Not at hlam_gt
      have hv_2x : v (-(2 * x)) ≤ 1 := by
        rw [map_neg_eq_map]
        exact finitePlace_mul_le_one v hv2_le1 hvx
      have hv_lamsq : 1 < v (lam ^ 2) := by
        rw [map_pow]; nlinarith [apply_nonneg v lam]
      have hv_sum : v (lam ^ 2 + (-(2 * x))) = v (lam ^ 2) :=
        finitePlace_add_eq_left_of_lt v (hv_2x.trans_lt hv_lamsq)
      rw [haddX_val, sub_eq_add_neg, hv_sum] at hv_addX_le1
      linarith
    have hv_num_le_2y : v (3 * x ^ 2 + (A : L)) ≤ v (2 * y) := by
      have hv2y_pos : 0 < v (2 * y) :=
        lt_of_le_of_ne (apply_nonneg v _)
          (Ne.symm ((map_ne_zero v).mpr (mul_ne_zero two_ne_zero hy_ne0)))
      rw [hlam_val, map_div₀, div_le_one hv2y_pos] at hv_lam_le1
      exact hv_lam_le1
    have hbez : (Δ₀ : L) =
        ((27 : L) * (B : L) - 18 * (A : L) * x) * (y ^ 2) +
          (6 * (A : L) * x ^ 2 - 9 * (B : L) * x + 4 * (A : L) ^ 2) * (3 * x ^ 2 + (A : L)) := by
      rw [hcubic]
      dsimp [Δ₀]
      push_cast
      exact (cubic_disc_bezout_identity (A : L) (B : L) x).symm
    have hnat_le1 : ∀ c : ℕ, v (c : L) ≤ 1 := fun c ↦ by
      simpa using finitePlace_intCast_le_one v (c : ℤ)
    have hc1_le1 : v ((27 : L) * (B : L) - 18 * (A : L) * x) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · exact finitePlace_mul_le_one v (by simpa using hnat_le1 27) hvB
      · rw [map_neg_eq_map, mul_assoc]
        exact finitePlace_mul_le_one v (by simpa using hnat_le1 18)
          (finitePlace_mul_le_one v hvA hvx)
    have hc2_le1 : v (6 * (A : L) * x ^ 2 - 9 * (B : L) * x + 4 * (A : L) ^ 2) ≤ 1 := by
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [sub_eq_add_neg]
        refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
        · rw [mul_assoc]
          exact finitePlace_mul_le_one v (by simpa using hnat_le1 6)
            (finitePlace_mul_le_one v hvA (hv_xpow 2))
        · rw [map_neg_eq_map, mul_assoc]
          exact finitePlace_mul_le_one v (by simpa using hnat_le1 9)
            (finitePlace_mul_le_one v hvB hvx)
      · exact finitePlace_mul_le_one v (by simpa using hnat_le1 4) (hv_Apow 2)
    have hvΔ_le_max : v (Δ₀ : L) ≤ max (v (y ^ 2)) (v (3 * x ^ 2 + (A : L))) := by
      conv_lhs => rw [hbez]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc1_le1).trans (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc2_le1).trans (le_max_right _ _)
    have hδ_le_2y : δ ≤ v (2 * y) := by
      rcases max_choice (v (y ^ 2)) (v (3 * x ^ 2 + (A : L))) with hm1 | hm2
      · rw [hm1, map_pow] at hvΔ_le_max
        have hvy_ge : v (Δ₀ : L) ≤ v y :=
          hvΔ_le_max.trans (by nlinarith [apply_nonneg v y, hvy])
        rw [map_mul]
        exact mul_le_mul_of_nonneg_left hvy_ge hv2_pos.le
      · rw [hm2] at hvΔ_le_max
        exact hδ_le_Δ.trans (hvΔ_le_max.trans hv_num_le_2y)
    exact ⟨x, y, hns, rfl, hvx, hvy, hδ_le_2y⟩
  -- Finite pigeonhole on `(x_{k+1}, y_{k+1})` with proximity threshold `ε = (1/4) * δ^2`:
  let ε : ℝ := (1 / 4 : ℝ) * δ ^ 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K_q, hfinQ, π_v, hπ_v⟩ := exists_int_quotient_close v hε_pos
  let Q_typ := 𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K_q + 1))
  have : Finite Q_typ := hfinQ
  have : Finite (Q_typ × Q_typ) := inferInstance
  choose xSeq ySeq hnsSeq hptSeq hvxSeq hvySeq h2ySeq using fun k : ℕ ↦ hpt (k + 1) (by omega)
  obtain ⟨i, j, hij_ne, hpair_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (π_v ⟨xSeq k, hvxSeq k⟩, π_v ⟨ySeq k, hvySeq k⟩) : ℕ → Q_typ × Q_typ)
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hpair_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  have hclose_x : v (xSeq j - xSeq i) < ε :=
    hπ_v ⟨xSeq j, hvxSeq j⟩ ⟨xSeq i, hvxSeq i⟩ (Prod.mk.inj hpair_eq.symm).1
  have hclose_y : v (ySeq j - ySeq i) < ε :=
    hπ_v ⟨ySeq j, hvySeq j⟩ ⟨ySeq i, hvySeq i⟩ (Prod.mk.inj hpair_eq.symm).2
  have hε_lt_δ : ε < δ := by
    dsimp [ε]
    nlinarith [hδ_pos, hδ_le1]
  have hv_ysum : δ ≤ v (ySeq j + ySeq i) := by
    have hrw : ySeq j + ySeq i = 2 * ySeq i + (ySeq j - ySeq i) := by ring
    rw [hrw, finitePlace_add_eq_left_of_lt v (hclose_y.trans (hε_lt_δ.trans_le (h2ySeq i)))]
    exact h2ySeq i
  have hdiff_nsmul : ((j + 1) - (i + 1)) • P = (j + 1) • P - (i + 1) • P :=
    sub_nsmul P (by omega : i + 1 ≤ j + 1)
  have hji_ge1 : 1 ≤ (j + 1) - (i + 1) := by omega
  by_cases hxeq : xSeq j = xSeq i
  · have hc_j : (ySeq j) ^ 2 = (xSeq j) ^ 3 + (A : L) * (xSeq j) + (B : L) :=
      short_equation_iff.mp (hnsSeq j).1
    have hc_i : (ySeq i) ^ 2 = (xSeq i) ^ 3 + (A : L) * (xSeq i) + (B : L) :=
      short_equation_iff.mp (hnsSeq i).1
    have hysq_eq : (ySeq j - ySeq i) * (ySeq j + ySeq i) = 0 := by
      have h1 : (ySeq j) ^ 2 = (ySeq i) ^ 2 := by rw [hc_j, hxeq, hc_i]
      linear_combination h1
    have hsum_ne0 : ySeq j + ySeq i ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv_ysum; linarith
    have hyeq : ySeq j = ySeq i := sub_eq_zero.mp ((mul_eq_zero.mp hysq_eq).resolve_right hsum_ne0)
    have hpt_eq : (j + 1) • P = (i + 1) • P := by
      rw [hptSeq j, hptSeq i]; congr 1
    exact hnone ((j + 1) - (i + 1)) hji_ge1
      (by rw [hdiff_nsmul, hpt_eq, sub_self]; exact Or.inl rfl)
  · have hneg_eq := Affine.Point.neg_some (hnsSeq i)
    rcases hneg_pt : -(Point.some (xSeq i) (ySeq i) (hnsSeq i)) with _ | ⟨x_n, y_n, hns_n⟩
    · rw [hneg_pt] at hneg_eq; exact nomatch hneg_eq
    obtain ⟨hx_n, hy_n⟩ := Point.some.inj (hneg_pt.symm.trans hneg_eq)
    subst hx_n hy_n
    have hchord_raw := Affine.Point.add_of_X_ne (h₁ := hnsSeq j) (h₂ := hns_n) hxeq
    have hchord_pt :=
      calc (j + 1) • P - (i + 1) • P
          = Point.some (xSeq j) (ySeq j) (hnsSeq j) +
              Point.some (xSeq i)
                ((shortWeierstrassCurve (A : L) (B : L)).toAffine.negY (xSeq i) (ySeq i)) hns_n := by
            rw [sub_eq_add_neg, hptSeq j, hptSeq i, hneg_pt]
        _ = _ := hchord_raw
    have hnegY_eq : (shortWeierstrassCurve (A : L) (B : L)).toAffine.negY (xSeq i) (ySeq i) =
        -ySeq i := by
      dsimp [Affine.negY, shortWeierstrassCurve]; ring
    set lam := (shortWeierstrassCurve (A : L) (B : L)).toAffine.slope (xSeq j) (xSeq i) (ySeq j)
      ((shortWeierstrassCurve (A : L) (B : L)).toAffine.negY (xSeq i) (ySeq i))
    have hlam_eq : lam = (ySeq j + ySeq i) / (xSeq j - xSeq i) := by
      dsimp only [lam]
      rw [hnegY_eq, Affine.slope_of_X_ne hxeq]
      ring
    have hv_dx_pos : 0 < v (xSeq j - xSeq i) :=
      lt_of_le_of_ne (apply_nonneg v _)
        (Ne.symm ((map_ne_zero v).mpr (sub_ne_zero.mpr hxeq)))
    have hv_lam_gt1 : 1 < v lam := by
      rw [hlam_eq, map_div₀, one_lt_div hv_dx_pos]
      exact hclose_x.trans_le (hε_lt_δ.le.trans hv_ysum)
    have hv_lamsq_gt1 : 1 < v (lam ^ 2) := by
      rw [map_pow]; nlinarith [apply_nonneg v lam]
    have hv_xsum_le1 : v (-(xSeq j + xSeq i)) ≤ 1 := by
      rw [map_neg_eq_map]
      exact (FinitePlace.add_le v _ _).trans (max_le (hvxSeq j) (hvxSeq i))
    have haddX_eq : (shortWeierstrassCurve (A : L) (B : L)).toAffine.addX (xSeq j) (xSeq i) lam =
        lam ^ 2 + (-(xSeq j + xSeq i)) := by
      dsimp [Affine.addX, shortWeierstrassCurve]; ring
    have hv_xnew : 1 < v ((shortWeierstrassCurve (A : L) (B : L)).toAffine.addX (xSeq j) (xSeq i) lam) := by
      rw [haddX_eq, finitePlace_add_eq_left_of_lt v (hv_xsum_le1.trans_lt hv_lamsq_gt1)]
      exact hv_lamsq_gt1
    exact hnone ((j + 1) - (i + 1)) hji_ge1
      (Or.inr ⟨_, _, _, hdiff_nsmul.trans hchord_pt, hv_xnew⟩)

/-- Simultaneous bad-place formal-disk clearing across all finite places `v : FinitePlace L` with
`v (2 * (4 A³ + 27 B²)) < 1`. -/
theorem exists_pos_nsmul_mem_bad_formalDisk {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ v : FinitePlace L, v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
        N • P ∈ finitePlaceFormalDiskSubgroup A B v := by
  classical
  let D_bad : ℤ := 2 * (4 * A ^ 3 + 27 * B ^ 2)
  have hD_ne : (D_bad : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero two_ne_zero short_disc_int_ne_zero)
  have hfin_bad : ({v : FinitePlace L | v (D_bad : L) < 1}).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hD_ne).subset fun v hv ↦ ?_
    change v (D_bad : L) ≠ 1
    exact ne_of_lt hv
  let S_bad : Finset (FinitePlace L) := hfin_bad.toFinset
  choose nFn hnFn_ge1 hnFn_mem using fun v : FinitePlace L ↦
    exists_pos_nsmul_mem_formalDisk_at_place (A := A) (B := B) v P
  refine ⟨∏ v ∈ S_bad, nFn v, ?_, fun v hv ↦ ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun v _ ↦ by linarith [hnFn_ge1 v]))
  · have hv_mem : v ∈ S_bad := hfin_bad.mem_toFinset.mpr hv
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem nFn hv_mem
    rw [hk, mul_comm, mul_nsmul']
    exact nsmul_mem (hnFn_mem v) k

/-- **Exact Local Doubling Formula at All Finite Places `v : FinitePlace L`**:
For `T = (x, y)` on `y² = x³ + A x + B` with `2 • T = (x₂, y₂)` and `1 < v x` at every bad place,
`Real.posLog (v x₂) = 4 * Real.posLog (v x) - 2 * Real.log (v (2 * y))` holds unconditionally at
every `v : FinitePlace L`. -/
theorem finitePlace_posLog_double_eq {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} {x y x₂ y₂ : L}
    {hns : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular x y}
    {hns₂ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular x₂ y₂}
    (h2 : (2 : ℕ) • (Point.some x y hns : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) =
      Point.some x₂ y₂ hns₂)
    (v : FinitePlace L)
    (hbad : v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 → 1 < v x) :
    Real.posLog (v x₂) = 4 * Real.posLog (v x) - 2 * Real.log (v (2 * y)) := by
  have hy_ne0 : y ≠ 0 := by
    intro hy0
    rw [two_nsmul, Affine.Point.add_of_Y_eq (rfl : x = x)
      (by simp [Affine.negY, shortWeierstrassCurve, hy0])] at h2
    exact nomatch h2
  have h2y_ne : y ≠ (shortWeierstrassCurve (A : L) (B : L)).toAffine.negY x y := by
    dsimp [Affine.negY, shortWeierstrassCurve]
    simp only [zero_mul]
    intro hneg
    exact hy_ne0 (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination hneg))
  have h2_pt := Affine.Point.add_of_Y_ne (x₁ := x) (x₂ := x) (y₁ := y) (y₂ := y)
    (h₁ := hns) (h₂ := hns) h2y_ne
  rw [← two_nsmul] at h2_pt
  have hcubic : y ^ 2 = x ^ 3 + (A : L) * x + (B : L) :=
    short_equation_iff.mp hns.1
  have h2y_ne0 : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy_ne0
  have hx₂_formula : x₂ = ((x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x) / (2 * y) ^ 2 := by
    have hx_eq : x₂ = (shortWeierstrassCurve (A : L) (B : L)).toAffine.addX x x
        ((shortWeierstrassCurve (A : L) (B : L)).toAffine.slope x x y y) :=
      (Point.some.inj (h2.symm.trans h2_pt)).1
    rw [hx_eq, Affine.slope_of_Y_ne (rfl : x = x) h2y_ne]
    dsimp [Affine.addX, Affine.negY, shortWeierstrassCurve]
    simp only [zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    have hyy : y + y = 2 * y := by ring
    rw [hyy]
    field_simp [h2y_ne0]
    linear_combination -8 * x * hcubic
  have hvA : v (A : L) ≤ 1 := finitePlace_intCast_le_one v A
  have hvB : v (B : L) ≤ 1 := finitePlace_intCast_le_one v B
  have hv2y_pos : 0 < v (2 * y) :=
    lt_of_le_of_ne (apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr h2y_ne0))
  have hposLog_ge1 : ∀ {t : ℝ}, 1 ≤ t → Real.posLog t = Real.log t := fun {t} ht ↦
    Real.posLog_eq_log ((abs_of_nonneg (zero_le_one.trans ht)).symm ▸ ht)
  by_cases hvx : 1 < v x
  · -- Case 1 (`1 < v x`): `v ((x^2 - A)^2 - 8 B x) = (v x)^4` and `1 < v x₂`:
    have hvx_pos : 0 < v x := zero_lt_one.trans hvx
    have hvx2_lt_x4 : (v x) ^ 2 < (v x) ^ 4 := by
      have hx2_gt1 : 1 < (v x) ^ 2 := by nlinarith
      have hx2_pos : 0 < (v x) ^ 2 := sq_pos_of_pos hvx_pos
      calc (v x) ^ 2 = (v x) ^ 2 * 1 := (mul_one _).symm
        _ < (v x) ^ 2 * (v x) ^ 2 := mul_lt_mul_of_pos_left hx2_gt1 hx2_pos
        _ = (v x) ^ 4 := by ring
    have hrem_num : v (-2 * (A : L) * x ^ 2 - 8 * (B : L) * x + (A : L) ^ 2) < v (x ^ 4) := by
      rw [map_pow]
      have hle_x2 : v (-2 * (A : L) * x ^ 2 - 8 * (B : L) * x + (A : L) ^ 2) ≤ (v x) ^ 2 := by
        refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
        · rw [sub_eq_add_neg]
          refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
          · have h2A : v (-2 * (A : L)) ≤ 1 :=
              finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v (-2)) hvA
            rw [map_mul, map_pow]
            exact mul_le_of_le_one_left (pow_nonneg hvx_pos.le 2) h2A
          · rw [map_neg_eq_map]
            have h8B : v (8 * (B : L)) ≤ 1 :=
              finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 8) hvB
            rw [map_mul]
            exact (mul_le_of_le_one_left hvx_pos.le h8B).trans (by nlinarith)
        · rw [map_pow]
          exact (pow_le_one₀ (apply_nonneg v _) hvA).trans (by nlinarith)
      exact hle_x2.trans_lt hvx2_lt_x4
    have hv_num : v ((x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x) = (v x) ^ 4 := by
      have hrw : (x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x =
          x ^ 4 + (-2 * (A : L) * x ^ 2 - 8 * (B : L) * x + (A : L) ^ 2) := by ring
      rw [hrw, finitePlace_add_eq_left_of_lt v hrem_num, map_pow]
    have hv_ysq : v (y ^ 2) = (v x) ^ 3 := by
      have hrem_y : v ((A : L) * x + (B : L)) < v (x ^ 3) := by
        rw [map_pow]
        have hle_x : v ((A : L) * x + (B : L)) ≤ v x := by
          refine (FinitePlace.add_le v _ _).trans (max_le ?_ (hvB.trans hvx.le))
          rw [map_mul]; exact mul_le_of_le_one_left hvx_pos.le hvA
        have hx_lt_x3 : v x < (v x) ^ 3 := by
          have hx2_gt1 : 1 < (v x) ^ 2 := by nlinarith
          calc v x = v x * 1 := (mul_one _).symm
            _ < v x * (v x) ^ 2 := mul_lt_mul_of_pos_left hx2_gt1 hvx_pos
            _ = (v x) ^ 3 := by ring
        exact hle_x.trans_lt hx_lt_x3
      rw [hcubic, add_assoc, finitePlace_add_eq_left_of_lt v hrem_y, map_pow]
    have hv_x₂_val : v x₂ = (v x) ^ 4 / (v (2 * y)) ^ 2 := by
      rw [hx₂_formula, map_div₀, hv_num, map_pow]
    have hv_x₂_gt1 : 1 < v x₂ := by
      have hv2_le1 : v (2 : L) ≤ 1 := by simpa using finitePlace_intCast_le_one v 2
      have hden_le : (v (2 * y)) ^ 2 ≤ (v x) ^ 3 := by
        rw [map_mul, mul_pow, ← map_pow v y 2, hv_ysq]
        exact mul_le_of_le_one_left (pow_nonneg hvx_pos.le 3)
          (pow_le_one₀ (apply_nonneg v _) hv2_le1)
      have hx3_lt_x4 : (v x) ^ 3 < (v x) ^ 4 := by
        calc (v x) ^ 3 = (v x) ^ 3 * 1 := (mul_one _).symm
          _ < (v x) ^ 3 * v x := mul_lt_mul_of_pos_left hvx (pow_pos hvx_pos 3)
          _ = (v x) ^ 4 := by ring
      rw [hv_x₂_val, one_lt_div (sq_pos_of_pos hv2y_pos)]
      exact hden_le.trans_lt hx3_lt_x4
    rw [hposLog_ge1 hv_x₂_gt1.le, hposLog_ge1 hvx.le, hv_x₂_val,
      Real.log_div (pow_ne_zero 4 hvx_pos.ne') (pow_ne_zero 2 hv2y_pos.ne'),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  · -- Case 2 (`v x ≤ 1`): good odd place (`v 2 = 1`, `v (4 A³ + 27 B²) = 1`):
    push Not at hvx
    have hnot_bad : ¬ v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 :=
      fun hb ↦ not_lt.mpr hvx (hbad hb)
    push Not at hnot_bad
    have hgood_eq1 : v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) = 1 :=
      le_antisymm (finitePlace_intCast_le_one v _) hnot_bad
    rw [Int.cast_mul, Int.cast_ofNat, map_mul] at hgood_eq1
    have hv2_le1 : v (2 : L) ≤ 1 := by simpa using finitePlace_intCast_le_one v 2
    have hvΔ_le1 : v ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) ≤ 1 :=
      finitePlace_intCast_le_one v _
    have hv2_eq1 : v (2 : L) = 1 := by
      by_contra hne
      have hlt : v (2 : L) < 1 := lt_of_le_of_ne hv2_le1 hne
      have hprod_lt : v (2 : L) * v ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) < 1 :=
        (mul_le_of_le_one_right (apply_nonneg v _) hvΔ_le1).trans_lt hlt
      linarith
    have hvΔ_eq1 : v ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) = 1 := by
      rw [hv2_eq1, one_mul] at hgood_eq1; exact hgood_eq1
    have hpos_vx0 : Real.posLog (v x) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x)]
      exact hvx
    have hv_xpow : ∀ d : ℕ, v (x ^ d) ≤ 1 := fun d ↦ by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v x) hvx
    set numX : L := (x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x
    have hv_numX_le1 : v numX ≤ 1 := by
      dsimp [numX]
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_pow, sub_eq_add_neg]
        refine pow_le_one₀ (apply_nonneg v _) ((FinitePlace.add_le v _ _).trans
          (max_le (hv_xpow 2) (by simpa [map_neg_eq_map] using hvA)))
      · rw [map_neg_eq_map, mul_assoc]
        exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 8)
          (finitePlace_mul_le_one v hvB hvx)
    have hv_ysq_le1 : v (y ^ 2) ≤ 1 := by
      rw [hcubic]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ hvB)
      exact (FinitePlace.add_le v _ _).trans
        (max_le (hv_xpow 3) (finitePlace_mul_le_one v hvA hvx))
    have hbez_num : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) =
        (3 * x ^ 2 + 4 * (A : L)) * numX +
          (-3 * x ^ 3 + 5 * (A : L) * x + 27 * (B : L)) * (y ^ 2) := by
      rw [hcubic]
      dsimp [numX]
      push_cast
      exact (double_num_bezout_identity (A : L) (B : L) x).symm
    have hc1_le1 : v (3 * x ^ 2 + 4 * (A : L)) ≤ 1 := by
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 3) (hv_xpow 2)
      · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 4) hvA
    have hc2_le1 : v (-3 * x ^ 3 + 5 * (A : L) * x + 27 * (B : L)) ≤ 1 := by
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
        · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v (-3)) (hv_xpow 3)
        · rw [mul_assoc]
          exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 5)
            (finitePlace_mul_le_one v hvA hvx)
      · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 27) hvB
    have hmax_eq1 : max (v numX) (v (y ^ 2)) = 1 := by
      apply le_antisymm (max_le hv_numX_le1 hv_ysq_le1)
      rw [← hvΔ_eq1, hbez_num]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc1_le1).trans (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc2_le1).trans (le_max_right _ _)
    by_cases hv_ysq1 : v (y ^ 2) = 1
    · have hvy1 : v y = 1 := by
        rw [map_pow] at hv_ysq1
        nlinarith [apply_nonneg v y]
      have hv2y1 : v (2 * y) = 1 := by rw [map_mul, hv2_eq1, hvy1, one_mul]
      have hv_x₂_le1 : v x₂ ≤ 1 := by
        rw [hx₂_formula, map_div₀, map_pow, hv2y1, one_pow, div_one]
        exact hv_numX_le1
      have hpos_x₂0 : Real.posLog (v x₂) = 0 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x₂)]
        exact hv_x₂_le1
      rw [hpos_x₂0, hpos_vx0, hv2y1, Real.log_one]
      ring
    · have hv_ysq_lt1 : v (y ^ 2) < 1 := lt_of_le_of_ne hv_ysq_le1 hv_ysq1
      have hv_numX1 : v numX = 1 := by
        rcases max_choice (v numX) (v (y ^ 2)) with hm | hm
        · rwa [hm] at hmax_eq1
        · rw [hm] at hmax_eq1; linarith
      have hv2y_le1 : v (2 * y) ≤ 1 := by
        rw [map_pow] at hv_ysq_le1
        have hvy_le1 : v y ≤ 1 := by nlinarith [apply_nonneg v y]
        rw [map_mul, hv2_eq1, one_mul]
        exact hvy_le1
      have hv_x₂_val : v x₂ = ((v (2 * y)) ^ 2)⁻¹ := by
        rw [hx₂_formula, map_div₀, hv_numX1, map_pow, one_div]
      have hv_x₂_ge1 : 1 ≤ v x₂ := by
        rw [hv_x₂_val, one_le_inv₀ (sq_pos_of_pos hv2y_pos)]
        exact pow_le_one₀ hv2y_pos.le hv2y_le1
      rw [hposLog_ge1 hv_x₂_ge1, hpos_vx0, hv_x₂_val, Real.log_inv, Real.log_pow]
      push_cast; ring

/-- The finite-place Weil height sum `∑ᶠ v : FinitePlace L, Real.posLog (v x)` is the logarithm of a
positive natural number `D_fin ≥ 1` (the ideal norm of the denominator of `x`). -/
theorem exists_nat_finsum_posLog_eq_log {L : Type*} [Field L] [NumberField L] (x : L) :
    ∃ D_fin : ℕ, 1 ≤ D_fin ∧
      (∑ᶠ v : FinitePlace L, Real.posLog (v x)) = Real.log (D_fin : ℝ) := by
  classical
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨1, le_rfl, ?_⟩
    rw [Nat.cast_one, Real.log_one]
    refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
    simp
  · have hloc_nat : ∀ v : FinitePlace L,
        ∃ n_v : ℕ, 1 ≤ n_v ∧ (v x ≤ 1 → n_v = 1) ∧ Real.posLog (v x) = Real.log (n_v : ℝ) := by
      intro v
      by_cases hvx : v x ≤ 1
      · refine ⟨1, le_rfl, fun _ ↦ rfl, ?_⟩
        rw [Nat.cast_one, Real.log_one, Real.posLog_eq_zero_iff,
          abs_of_nonneg (apply_nonneg v x)]
        exact hvx
      · push Not at hvx
        have hb_gt1 : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
          NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
        have hb_ne0 : (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ≠ 0 :=
          ne_of_gt (zero_lt_one.trans hb_gt1)
        have hv_ne0 : v.maximalIdeal.valuation L x ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hx0
        have hvx_eq : v x = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
            (v.maximalIdeal.valuation L x).log) := by
          rw [finitePlace_eq_toNNReal_valuation v x,
            WithZeroMulInt.toNNReal_neg_apply hb_ne0 hv_ne0]
          push_cast; rfl
        set k : ℤ := (v.maximalIdeal.valuation L x).log
        have hb_real_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast hb_gt1
        have hk_pos : 0 < k := by
          by_contra hk_le
          push Not at hk_le
          have hzpow_le : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k) ≤ 1 :=
            zpow_le_one_of_nonpos₀ hb_real_gt1.le hk_le
          rw [← hvx_eq] at hzpow_le
          linarith
        let n_v : ℕ := (Ideal.absNorm v.maximalIdeal.asIdeal) ^ k.toNat
        have hb_nat_ge1 : 1 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
          have : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := hb_real_gt1
          exact_mod_cast this.le
        have hnv_cast : (n_v : ℝ) = v x := by
          dsimp [n_v]
          push_cast
          rw [hvx_eq, ← zpow_natCast, Int.toNat_of_nonneg hk_pos.le]
        refine ⟨n_v, Nat.one_le_pow _ _ hb_nat_ge1, fun hle ↦ (not_le.mpr hvx hle).elim, ?_⟩
        rw [hnv_cast, Real.posLog_eq_log ((abs_of_nonneg (apply_nonneg v x)).symm ▸ hvx.le)]
    choose nFn hn_ge1 hn_le1 hn_log using hloc_nat
    have hsupp : (fun v : FinitePlace L ↦ Real.posLog (v x)).HasFiniteSupport := by
      refine (FinitePlace.hasFiniteMulSupport hx0).subset fun v hv ↦ ?_
      change Real.posLog (v x) ≠ 0 at hv
      intro hv1
      change v x = 1 at hv1
      apply hv
      rw [hv1, Real.posLog_one]
    let S : Finset (FinitePlace L) := hsupp.toFinset
    refine ⟨∏ v ∈ S, nFn v,
      Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun v _ ↦ by linarith [hn_ge1 v])), ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (fun v hv ↦ hsupp.mem_toFinset.mpr hv),
      Nat.cast_prod, Real.log_prod (fun v _ ↦ Nat.cast_ne_zero.mpr (by linarith [hn_ge1 v]))]
    exact Finset.sum_congr rfl fun v _ ↦ hn_log v

private theorem numberField_product_formula_log {L : Type*} [Field L] [NumberField L]
    {a : L} (ha : a ≠ 0) :
    (∑ σ : L →+* ℂ, Real.log ‖σ a‖) + (∑ᶠ v : FinitePlace L, Real.log (v a)) = 0 := by
  have hprod := NumberField.prod_abs_eq_one ha
  have hinf_pos : ∀ w : InfinitePlace L, 0 < w a := fun w ↦
    lt_of_le_of_ne (apply_nonneg w a) (Ne.symm ((map_ne_zero w).mpr ha))
  have hfin_pos : ∀ v : FinitePlace L, 0 < v a := fun v ↦
    lt_of_le_of_ne (apply_nonneg v a) (Ne.symm ((map_ne_zero v).mpr ha))
  have hinf_prod_pos : 0 < ∏ w : InfinitePlace L, w a ^ w.mult :=
    Finset.prod_pos fun w _ ↦ pow_pos (hinf_pos w) _
  have hmul_supp := FinitePlace.hasFiniteMulSupport ha
  let S : Finset (FinitePlace L) := hmul_supp.toFinset
  have hfinprod_eq : (∏ᶠ v : FinitePlace L, v a) = ∏ v ∈ S, v a :=
    finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ hmul_supp.mem_toFinset.mpr hv)
  have hfinsum_eq : (∑ᶠ v : FinitePlace L, Real.log (v a)) = ∑ v ∈ S, Real.log (v a) := by
    refine finsum_eq_sum_of_support_subset _ fun v hv ↦ hmul_supp.mem_toFinset.mpr ?_
    change Real.log (v a) ≠ 0 at hv
    change v a ≠ 1
    intro hv1
    apply hv
    rw [hv1, Real.log_one]
  have hfin_prod_pos : 0 < ∏ v ∈ S, v a := Finset.prod_pos fun v _ ↦ hfin_pos v
  rw [hfinprod_eq] at hprod
  have hlog0 := congrArg Real.log hprod
  rw [Real.log_one, Real.log_mul hinf_prod_pos.ne' hfin_prod_pos.ne',
    Real.log_prod (fun w _ ↦ (pow_pos (hinf_pos w) _).ne'),
    Real.log_prod (fun v _ ↦ (hfin_pos v).ne')] at hlog0
  have hinf_log : ∑ w : InfinitePlace L, Real.log (w a ^ w.mult) =
      ∑ σ : L →+* ℂ, Real.log ‖σ a‖ := by
    have hpow : ∑ w : InfinitePlace L, Real.log (w a ^ w.mult) =
        ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (w a) :=
      Finset.sum_congr rfl fun w _ ↦ Real.log_pow (w a) w.mult
    rw [hpow, sum_infinitePlace_mult_mul_eq_sum_embeddings Real.log a]
  rw [hinf_log, ← hfinsum_eq] at hlog0
  exact hlog0

private theorem sum_embeddings_log_norm_eq_log_abs_algebraNorm
    {L : Type*} [Field L] [NumberField L] {a : L} (ha : a ≠ 0) :
    0 < |(Algebra.norm ℚ a : ℝ)| ∧
      (∑ σ : L →+* ℂ, Real.log ‖σ a‖) = Real.log |(Algebra.norm ℚ a : ℝ)| := by
  have hσ_ne : ∀ σ : L →+* ℂ, ‖σ a‖ ≠ 0 := fun σ ↦
    norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr ha)
  let e : (L →ₐ[ℚ] ℂ) ≃ (L →+* ℂ) :=
    { toFun := AlgHom.toRingHom
      invFun := RingHom.toRatAlgHom
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hnorm_eq : (algebraMap ℚ ℂ (Algebra.norm ℚ a)) = ∏ ψ : L →ₐ[ℚ] ℂ, ψ a :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ a
  have hnorm_C : ‖algebraMap ℚ ℂ (Algebra.norm ℚ a)‖ = |(Algebra.norm ℚ a : ℝ)| := by
    rw [eq_ratCast (algebraMap ℚ ℂ)]
    exact_mod_cast Complex.norm_ratCast (Algebra.norm ℚ a)
  have hprod_norm : |(Algebra.norm ℚ a : ℝ)| = ∏ σ : L →+* ℂ, ‖σ a‖ := by
    rw [← hnorm_C, hnorm_eq, Complex.norm_prod]
    exact Fintype.prod_equiv e (fun ψ ↦ ‖ψ a‖) (fun σ ↦ ‖σ a‖) (fun _ ↦ rfl)
  have hpos : 0 < |(Algebra.norm ℚ a : ℝ)| := by
    rw [hprod_norm]
    exact Finset.prod_pos fun σ _ ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hσ_ne σ))
  refine ⟨hpos, ?_⟩
  rw [hprod_norm, Real.log_prod (fun σ _ ↦ hσ_ne σ)]

/-- **Multi-Embedding Theta-Ratio + Riemann-Form Formula for Number-Field Canonical Heights**:
For any non-torsion point `S` on `E_L = shortWeierstrassCurve (A : L) (B : L)` lying in the formal
disk at all bad places of `L`, and any analytic uniformizer tuple `z : (L →+* ℂ) → ℂ` with
`ellipticParamPoint (z σ) = σ(S)`, `4 * numberFieldNeronTateHeight E_L S` decomposes into the sum of
theta-ratios, Riemann-form quadratic terms `4 π (Im(z σ / ω₁))² / Im(τ)`, and `Real.log r_S` for a
strictly positive rational `r_S ∈ ℚ_{> 0}`. -/
theorem four_mul_numberFieldNeronTateHeight_eq_psiTheta_riemann_and_rat
    {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * Complex.I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder S)
    (hbad : ∀ v : FinitePlace L, v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
      S ∈ finitePlaceFormalDiskSubgroup A B v)
    (z : (L →+* ℂ) → ℂ)
    (hz_param : ∀ σ : L →+* ℂ,
      ellipticParamPoint hω₁ τ hA_τ hB_τ (z σ) = mapShortPointRingHom A B σ S) :
    let q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
    (∀ (σ : L →+* ℂ) (n : ℕ), 1 ≤ n →
      (n : ℂ) * z σ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) ∧
    ∃ r_S : ℚ, 0 < r_S ∧
      (∀ σ : L →+* ℂ, psiTheta ω₁ q (z σ) (3 * z σ) / psiTheta ω₁ q (z σ) (2 * z σ) ≠ 0) ∧
      4 * numberFieldNeronTateHeight (shortWeierstrassCurve (A : L) (B : L)) S =
        (∑ σ : L →+* ℂ,
          Real.log ‖psiTheta ω₁ q (z σ) (3 * z σ) / psiTheta ω₁ q (z σ) (2 * z σ)‖) +
        (∑ σ : L →+* ℂ, 4 * Real.pi * ((z σ / (ω₁ : ℂ)).im) ^ 2 / τ.im) +
        Real.log (r_S : ℝ) := by
  classical
  dsimp only
  let E_L := shortWeierstrassCurve (A : L) (B : L)
  set q := cexp (2 * Real.pi * Complex.I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hnsmul_ne0 : ∀ {n : ℕ}, 1 ≤ n → n • S ≠ 0 := fun {n} hn h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, by omega, h0⟩)
  have hnot_lat : ∀ (σ : L →+* ℂ) (n : ℕ), 1 ≤ n → (n : ℂ) * z σ ∉ Λ := by
    intro σ n hn hmem
    have hpt0 : ellipticParamPoint hω₁ τ hA_τ hB_τ ((n : ℂ) * z σ) = 0 :=
      (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ _).mpr hmem
    rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n (z σ), hz_param σ, ← map_nsmul] at hpt0
    exact hnsmul_ne0 hn (mapShortPointRingHom_injective A B σ
      (hpt0.trans (mapShortPointRingHom_zero A B σ).symm))
  -- Coordinates of `2^k • S` for all `k : ℕ`:
  have hex_pow : ∀ k : ℕ, ∃ x y hns, (2 ^ k) • S = Point.some x y hns := by
    intro k
    rcases hpk : (2 ^ k) • S with _ | ⟨x, y, hns⟩
    · exact (hnsmul_ne0 (Nat.one_le_pow k 2 (by omega)) hpk).elim
    · exact ⟨x, y, hns, rfl⟩
  choose xPow yPow hnsPow hptPow using hex_pow
  have hparam_pow : ∀ (k : ℕ) (σ : L →+* ℂ),
      XE ω₁ q (((2 ^ k : ℕ) : ℂ) * z σ) = σ (xPow k) ∧
        YE ω₁ q (((2 ^ k : ℕ) : ℂ) * z σ) = σ (yPow k) := by
    intro k σ
    have hnot_k : ((2 ^ k : ℕ) : ℂ) * z σ ∉ Λ :=
      hnot_lat σ (2 ^ k) (Nat.one_le_pow k 2 (by omega))
    obtain ⟨hnsC₁, hpt₁⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hnot_k
    have hpt₂ : ellipticParamPoint hω₁ τ hA_τ hB_τ (((2 ^ k : ℕ) : ℂ) * z σ) =
        Point.some (σ (xPow k)) (σ (yPow k)) (shortNonsingular_map σ (hnsPow k)) := by
      rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ (2 ^ k) (z σ), hz_param σ,
        ← map_nsmul, hptPow k, mapShortPointRingHom_some]
    exact Point.some.inj (hpt₁.symm.trans hpt₂)
  -- Exact quadrupling function `Λ_seq k`:
  let Λ_seq : ℕ → ℝ := fun k ↦
    (∑ᶠ v : FinitePlace L, Real.posLog (v (xPow k))) -
      ∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ)
  have hΛ_quad : ∀ k : ℕ, Λ_seq (k + 1) = 4 * Λ_seq k := by
    intro k
    have h2_step : (2 : ℕ) • (Point.some (xPow k) (yPow k) (hnsPow k) : E_L.toAffine.Point) =
        Point.some (xPow (k + 1)) (yPow (k + 1)) (hnsPow (k + 1)) := by
      rw [← hptPow k, ← hptPow (k + 1), ← mul_nsmul', pow_succ']
    have hy_ne0 : yPow k ≠ 0 := by
      intro hy0
      rw [two_nsmul, Affine.Point.add_of_Y_eq (rfl : xPow k = xPow k)
        (by simp [E_L, Affine.negY, shortWeierstrassCurve, hy0])] at h2_step
      exact nomatch h2_step
    have h2y_ne0 : (2 : L) * yPow k ≠ 0 := mul_ne_zero two_ne_zero hy_ne0
    have hbad_k : ∀ v : FinitePlace L,
        v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 → 1 < v (xPow k) := by
      intro v hv
      have hmem : (2 ^ k) • S ∈ finitePlaceFormalDiskSubgroup A B v := nsmul_mem (hbad v hv) (2 ^ k)
      rw [hptPow k] at hmem
      rcases hmem with h0 | ⟨x', y', _, hpt, hvx'⟩
      · exact nomatch h0
      · obtain ⟨rfl, _⟩ := Point.some.inj hpt
        exact hvx'
    have hfin_loc : ∀ v : FinitePlace L,
        Real.posLog (v (xPow (k + 1))) =
          4 * Real.posLog (v (xPow k)) - 2 * Real.log (v (2 * yPow k)) :=
      fun v ↦ finitePlace_posLog_double_eq h2_step v (hbad_k v)
    have hsupp_x : (fun v : FinitePlace L ↦ 4 * Real.posLog (v (xPow k))).HasFiniteSupport := by
      by_cases hx0 : xPow k = 0
      · refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
        exfalso; apply hv; simp [hx0]
      · refine (FinitePlace.hasFiniteMulSupport hx0).subset fun v hv ↦ ?_
        change v (xPow k) ≠ 1; intro hv1; apply hv; simp [hv1]
    have hsupp_2y : (fun v : FinitePlace L ↦ 2 * Real.log (v (2 * yPow k))).HasFiniteSupport := by
      refine (FinitePlace.hasFiniteMulSupport h2y_ne0).subset fun v hv ↦ ?_
      change v (2 * yPow k) ≠ 1; intro hv1; apply hv; simp [hv1]
    have hfin_sum : (∑ᶠ v : FinitePlace L, Real.posLog (v (xPow (k + 1)))) =
        4 * (∑ᶠ v : FinitePlace L, Real.posLog (v (xPow k))) -
          2 * (∑ᶠ v : FinitePlace L, Real.log (v (2 * yPow k))) := by
      simp_rw [hfin_loc]
      rw [finsum_sub_distrib hsupp_x hsupp_2y, ← mul_finsum, ← mul_finsum]
    have harch_sum : (∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ (k + 1) : ℕ) : ℂ) * z σ)) =
        4 * (∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ)) +
          2 * (∑ σ : L →+* ℂ, Real.log ‖σ (2 * yPow k)‖) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have h2z_eq : ((2 ^ (k + 1) : ℕ) : ℂ) * z σ = 2 * (((2 ^ k : ℕ) : ℂ) * z σ) := by
        rw [pow_succ']; push_cast; ring
      have h2z_not : 2 * (((2 ^ k : ℕ) : ℂ) * z σ) ∉ Λ := by
        rw [← h2z_eq]; exact hnot_lat σ (2 ^ (k + 1)) (Nat.one_le_pow _ 2 (by omega))
      rw [h2z_eq, kleinSigmaLog_two_mul hω₁ τ hA_τ hB_τ h2z_not, (hparam_pow k σ).2]
      have hnorm_2y : 2 * ‖σ (yPow k)‖ = ‖σ (2 * yPow k)‖ := by
        rw [map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
      rw [hnorm_2y]; ring
    have hpf := numberField_product_formula_log h2y_ne0
    dsimp only [Λ_seq]
    rw [hfin_sum, harch_sum]
    linarith
  have hΛ_pow : ∀ k : ℕ, Λ_seq k = (4 : ℝ) ^ k * Λ_seq 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hΛ_quad k, ih]; ring
  -- Uniform boundedness of `|Point.naiveHeight ((2^k) • S) - Λ_seq k|`:
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_complex_kleinSigmaLog_height_bound hω₁ τ
  have hposLog_eq_log_max : ∀ t : ℝ, 0 ≤ t → Real.posLog t = Real.log (max t 1) := by
    intro t ht
    simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    by_cases ht1 : 1 ≤ t
    · rw [max_eq_left ht1, max_eq_right (Real.log_nonneg ht1)]
    · push Not at ht1
      rw [max_eq_right ht1.le, Real.log_one, max_eq_left (Real.log_nonpos ht ht1.le)]
  have hnaive_diff_le : ∀ k : ℕ,
      |Point.naiveHeight ((2 ^ k) • S) - Λ_seq k| ≤
        (Fintype.card (L →+* ℂ) : ℝ) * (2 * B₀) := by
    intro k
    rw [hptPow k, Point.naiveHeight_eq_logHeight₁]
    dsimp [Point.xRep]
    rw [NumberField.logHeight₁_eq (xPow k),
      sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog (xPow k)]
    dsimp only [Λ_seq]
    have hcancel : ((∑ σ : L →+* ℂ, Real.posLog ‖σ (xPow k)‖) +
          (∑ᶠ v : FinitePlace L, Real.posLog (v (xPow k)))) -
        ((∑ᶠ v : FinitePlace L, Real.posLog (v (xPow k))) -
          ∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ)) =
        ∑ σ : L →+* ℂ, (2 * (kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ) +
          (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q (((2 ^ k : ℕ) : ℂ) * z σ)‖ 1))) := by
      have hsum_eq : (∑ σ : L →+* ℂ, Real.posLog ‖σ (xPow k)‖) +
          (∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ)) =
          ∑ σ : L →+* ℂ, (2 * (kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ) +
            (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q (((2 ^ k : ℕ) : ℂ) * z σ)‖ 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← (hparam_pow k σ).1, hposLog_eq_log_max _ (norm_nonneg _)]
        ring
      linarith
    rw [hcancel]
    calc |∑ σ : L →+* ℂ, (2 * (kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ) +
            (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q (((2 ^ k : ℕ) : ℂ) * z σ)‖ 1)))|
        ≤ ∑ σ : L →+* ℂ, |2 * (kleinSigmaLog ω₁ τ (((2 ^ k : ℕ) : ℂ) * z σ) +
            (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ q (((2 ^ k : ℕ) : ℂ) * z σ)‖ 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : L →+* ℂ, (2 * B₀) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left
            (hB₀ _ (hnot_lat σ (2 ^ k) (Nat.one_le_pow k 2 (by omega)))) (by norm_num)
      _ = (Fintype.card (L →+* ℂ) : ℝ) * (2 * B₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Deduce `numberFieldNeronTateHeight E_L S = (1 / 2) * Λ_seq 0`:
  have hlim_eq : numberFieldNeronTateHeight E_L S = (1 / 2 : ℝ) * Λ_seq 0 := by
    let K_bnd : ℝ := (Fintype.card (L →+* ℂ) : ℝ) * (2 * B₀)
    have hdiff_zero : Tendsto
        (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight ((2 ^ k) • S) -
          (1 / 2 : ℝ) * Λ_seq 0)
        atTop (𝓝 0) := by
      have hbound : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * K_bnd) atTop (𝓝 0) := by
        have h4 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using (h4.const_mul (1 / 2 : ℝ)).mul_const K_bnd
      refine squeeze_zero_norm (fun k ↦ ?_) hbound
      have hsub_rw : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight ((2 ^ k) • S) -
          (1 / 2 : ℝ) * Λ_seq 0 =
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * (Point.naiveHeight ((2 ^ k) • S) - Λ_seq k) := by
        rw [hΛ_pow k]
        have h4inv : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight ((2 ^ k) • S) -
              (1 / 2 : ℝ) * Λ_seq 0
            = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight ((2 ^ k) • S) -
                (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k) * Λ_seq 0 := by
              rw [h4inv, mul_one]
          _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k *
                (Point.naiveHeight ((2 ^ k) • S) - (4 : ℝ) ^ k * Λ_seq 0) := by ring
      rw [hsub_rw, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k))]
      exact mul_le_mul_of_nonneg_left (hnaive_diff_le k)
        (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k))
    have ht1 := tendsto_numberFieldNeronTateHeight E_L S
    have ht_diff := ht1.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * Λ_seq 0))
    exact sub_eq_zero.mp (tendsto_nhds_unique ht_diff hdiff_zero)
  -- Assemble `4 * numberFieldNeronTateHeight E_L S = 2 * Λ_seq 0` and construct `r_S ∈ ℚ_{> 0}`:
  let x_S := xPow 0
  let y_S := yPow 0
  let x_2S := xPow 1
  let y_2S := yPow 1
  have hcoords_0 : ∀ σ : L →+* ℂ, XE ω₁ q (z σ) = σ x_S ∧ YE ω₁ q (z σ) = σ y_S := by
    intro σ; simpa [x_S, y_S] using hparam_pow 0 σ
  have hcoords_1 : ∀ σ : L →+* ℂ, XE ω₁ q (2 * z σ) = σ x_2S ∧ YE ω₁ q (2 * z σ) = σ y_2S := by
    intro σ; simpa [x_2S, y_2S] using hparam_pow 1 σ
  have hpsi_id : ∀ σ : L →+* ℂ,
      psiTheta ω₁ q (z σ) (3 * z σ) / psiTheta ω₁ q (z σ) (2 * z σ) ≠ 0 ∧
      ‖XE ω₁ q (2 * z σ) - XE ω₁ q (z σ)‖ ≠ 0 ∧
      ‖YE ω₁ q (z σ)‖ ≠ 0 ∧
      ‖YE ω₁ q (2 * z σ)‖ ≠ 0 ∧
      -4 * kleinSigmaLog ω₁ τ (z σ) =
        Real.log ‖psiTheta ω₁ q (z σ) (3 * z σ) / psiTheta ω₁ q (z σ) (2 * z σ)‖ +
          4 * Real.pi * ((z σ / (ω₁ : ℂ)).im) ^ 2 / τ.im +
          Real.log (4 * ‖YE ω₁ q (z σ)‖ * ‖YE ω₁ q (2 * z σ)‖ /
            ‖XE ω₁ q (2 * z σ) - XE ω₁ q (z σ)‖) := fun σ ↦
    neg_four_mul_kleinSigmaLog_eq_psiTheta_and_riemann hω₁ τ hA_τ hB_τ
      (by simpa using hnot_lat σ 1 le_rfl)
      (by simpa using hnot_lat σ 2 (by omega))
      (by simpa using hnot_lat σ 3 (by omega))
      (by simpa using hnot_lat σ 4 (by omega))
  obtain ⟨σ₀⟩ : Nonempty (L →+* ℂ) := Embeddings.instNonemptyRingHom L ℂ
  have hyS_ne : y_S ≠ 0 := fun h0 ↦
    (hpsi_id σ₀).2.2.1 (by rw [(hcoords_0 σ₀).2, h0, map_zero, norm_zero])
  have hy2S_ne : y_2S ≠ 0 := fun h0 ↦
    (hpsi_id σ₀).2.2.2.1 (by rw [(hcoords_1 σ₀).2, h0, map_zero, norm_zero])
  have hxdiff_ne : x_2S - x_S ≠ 0 := fun h0 ↦
    (hpsi_id σ₀).2.1 (by
      rw [(hcoords_1 σ₀).1, (hcoords_0 σ₀).1, ← map_sub, h0, map_zero, norm_zero])
  let α_S : L := 4 * y_S * y_2S / (x_2S - x_S)
  have hα_ne : α_S ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hyS_ne) hy2S_ne) hxdiff_ne
  obtain ⟨hN_pos, hN_log⟩ := sum_embeddings_log_norm_eq_log_abs_algebraNorm hα_ne
  obtain ⟨D_fin, hD_ge1, hD_log⟩ := exists_nat_finsum_posLog_eq_log x_S
  let r_S : ℚ := ((D_fin : ℚ) ^ 2) * |Algebra.norm ℚ α_S|
  have hD_pos_Q : (0 : ℚ) < (D_fin : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN_pos_Q : (0 : ℚ) < |Algebra.norm ℚ α_S| := by
    have : (0 : ℝ) < ((|Algebra.norm ℚ α_S| : ℚ) : ℝ) := by simpa [Rat.cast_abs] using hN_pos
    exact_mod_cast this
  have hr_S_pos : 0 < r_S := mul_pos (sq_pos_of_pos hD_pos_Q) hN_pos_Q
  have hr_S_log : Real.log (r_S : ℝ) =
      2 * (∑ᶠ v : FinitePlace L, Real.posLog (v x_S)) +
        ∑ σ : L →+* ℂ, Real.log (4 * ‖YE ω₁ q (z σ)‖ * ‖YE ω₁ q (2 * z σ)‖ /
          ‖XE ω₁ q (2 * z σ) - XE ω₁ q (z σ)‖) := by
    have hcast_r : (r_S : ℝ) = ((D_fin : ℝ) ^ 2) * |(Algebra.norm ℚ α_S : ℝ)| := by
      dsimp [r_S]; push_cast [Rat.cast_abs]; rfl
    have hD_pos_R : (0 : ℝ) < (D_fin : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hcast_r, Real.log_mul (pow_ne_zero 2 hD_pos_R.ne') hN_pos.ne',
      Real.log_pow, hD_log, ← hN_log]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [(hcoords_0 σ).1, (hcoords_0 σ).2, (hcoords_1 σ).1, (hcoords_1 σ).2]
    dsimp [α_S]
    simp only [map_div₀, map_mul, map_sub, map_ofNat, norm_div, norm_mul, Complex.norm_ofNat]
  refine ⟨hnot_lat, r_S, hr_S_pos, fun σ ↦ (hpsi_id σ).1, ?_⟩
  have hΛ0_rw : 2 * Λ_seq 0 =
      2 * (∑ᶠ v : FinitePlace L, Real.posLog (v x_S)) +
        ∑ σ : L →+* ℂ, (-4 * kleinSigmaLog ω₁ τ (z σ)) := by
    change 2 * ((∑ᶠ v : FinitePlace L, Real.posLog (v x_S)) -
        ∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ 0 : ℕ) : ℂ) * z σ)) = _
    have hsum_neg : ∑ σ : L →+* ℂ, (-4 * kleinSigmaLog ω₁ τ (z σ)) =
        -2 * ∑ σ : L →+* ℂ, 2 * kleinSigmaLog ω₁ τ (((2 ^ 0 : ℕ) : ℂ) * z σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp; ring
    linarith
  have h4h : 4 * numberFieldNeronTateHeight E_L S = 2 * Λ_seq 0 := by linarith
  rw [h4h, hΛ0_rw, hr_S_log]
  simp_rw [fun σ ↦ (hpsi_id σ).2.2.2.2, Finset.sum_add_distrib]
  ring

end NumberFieldShortWeierstrassTelescoping


end TruthMines.NumberFieldBsdRegulatorAndPeriods

end
