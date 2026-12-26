module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ErnstEquations
public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDivergence
public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylConjugateCalibration4

/-! # Reference Ernst potentials and the four-direction maximum principle -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian.Ernst

/-! ### 1. Analytic `c = 0` Extremal Kerr Weyl–Ernst Reference Pair & Flat-Weyl Ernst Equations -/

/-- Open right Weyl half-plane `{(ρ, z) ∈ ℝ × ℝ | 0 < ρ}`. -/
def weylHalfPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1}

lemma isOpen_weylHalfPlane : IsOpen weylHalfPlane :=
  isOpen_Ioi.preimage continuous_fst

/-- Isotropic `c = 0` Weyl radius `r_0(ρ, z) = √(ρ² + z²)`. -/
def ekWeylR0 (ρ z : ℝ) : ℝ :=
  Real.sqrt (ρ ^ 2 + z ^ 2)

/-- Scaled Boyer–Lindquist denominator `Σ_2(M, r, z) = r² (M + r)² + M² z²` (`= r² Σ_EK`). -/
def ekPolarSig2 (M r z : ℝ) : ℝ :=
  r ^ 2 * (M + r) ^ 2 + M ^ 2 * z ^ 2

/-- Extremal Kerr metric numerator `N_EK(M, r, z) = ((M + r)² + M²)² - M² (r² - z²)`. -/
def ekPolarNum (M r z : ℝ) : ℝ :=
  ((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * (r ^ 2 - z ^ 2)

/-- Polar-profile representation `(r, z) ↦ (r² - z²) N_EK / Σ_2` of `ekErnstX`. -/
def ekPolarX (M r z : ℝ) : ℝ :=
  (r ^ 2 - z ^ 2) * ekPolarNum M r z / ekPolarSig2 M r z

/-- Polar-profile representation `(r, z) ↦ u_EK` of `ekErnstU`. -/
def ekPolarU (M a_W r z : ℝ) : ℝ :=
  2 * M * a_W * z * (3 * r ^ 2 - z ^ 2) / r ^ 3 +
    2 * M ^ 3 * a_W * z * (r ^ 2 - z ^ 2) ^ 2 / (r ^ 3 * ekPolarSig2 M r z)

/-- Polar-profile representation `(r, z) ↦ 2 M a_W (M + r) / N_EK` of `ekOmega`. -/
def ekPolarOmega (M a_W r z : ℝ) : ℝ :=
  2 * M * a_W * (M + r) / ekPolarNum M r z

/-- Closed-form `c = 0` Extremal Kerr axial Killing norm `X_EK(M; ρ, z)` on `(0, ∞) × ℝ`:
`X_EK(M; ρ, z) = ρ² (((M + r_0)² + M²)² - M² ρ²) / (r_0² (M + r_0)² + M² z²)`. -/
def ekErnstX (M ρ z : ℝ) : ℝ :=
  ρ ^ 2 * (((M + ekWeylR0 ρ z) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * ρ ^ 2) /
    ekPolarSig2 M (ekWeylR0 ρ z) z

/-- Closed-form `c = 0` Extremal Kerr axial Ernst twist potential `u_EK(M, a_W; ρ, z)`:
`u_EK = 2 M a_W y_0 (3 - y_0²) + 2 M³ a_W y_0 (1 - y_0²)² / Σ_EK`. -/
def ekErnstU (M a_W ρ z : ℝ) : ℝ :=
  let r := ekWeylR0 ρ z
  2 * M * a_W * z * (3 * r ^ 2 - z ^ 2) / r ^ 3 +
    2 * M ^ 3 * a_W * z * ρ ^ 4 / (r ^ 3 * ekPolarSig2 M r z)

/-- Closed-form `c = 0` Extremal Kerr frame-dragging potential `ω_EK(M, a_W; ρ, z)`. -/
def ekOmega (M a_W ρ z : ℝ) : ℝ :=
  let r := ekWeylR0 ρ z
  2 * M * a_W * (M + r) / (((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * ρ ^ 2)

lemma ekWeylR0_pos {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) : 0 < ekWeylR0 ρ z :=
  Real.sqrt_pos.mpr (by positivity)

lemma ekWeylR0_sq {ρ z : ℝ} : (ekWeylR0 ρ z) ^ 2 = ρ ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma ekPolarSig2_pos {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (z : ℝ) :
    0 < ekPolarSig2 M r z := by
  unfold ekPolarSig2
  have h1 : 0 < r ^ 2 * (M + r) ^ 2 := by positivity
  have h2 : 0 ≤ M ^ 2 * z ^ 2 := by positivity
  linarith

lemma ekPolarNum_pos {M r z : ℝ} (hM : 0 < M) (hr_ge : |z| ≤ r) :
    0 < ekPolarNum M r z := by
  unfold ekPolarNum
  have hr_nn : 0 ≤ r := le_trans (abs_nonneg z) hr_ge
  have hz2 : z ^ 2 ≤ r ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg z) hr_ge 2
    rwa [sq_abs] at h1
  have h1 : M ^ 2 * (r ^ 2 - z ^ 2) ≤ M ^ 2 * r ^ 2 := by nlinarith
  have hfac : ((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * r ^ 2 =
      ((M + r) ^ 2 + M ^ 2 - M * r) * ((M + r) ^ 2 + M ^ 2 + M * r) := by ring
  have hpos1 : 0 < (M + r) ^ 2 + M ^ 2 - M * r := by nlinarith [sq_nonneg r, hM, hr_nn]
  have hpos2 : 0 < (M + r) ^ 2 + M ^ 2 + M * r := by nlinarith [sq_nonneg r, hM, hr_nn]
  nlinarith [mul_pos hpos1 hpos2, hfac, h1]

lemma abs_z_le_ekWeylR0 (ρ z : ℝ) : |z| ≤ ekWeylR0 ρ z := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])

lemma ekErnstX_eq_ekPolarX (M ρ z : ℝ) :
    ekErnstX M ρ z = ekPolarX M (ekWeylR0 ρ z) z := by
  unfold ekErnstX ekPolarX ekPolarNum
  have hρ2 : ρ ^ 2 = (ekWeylR0 ρ z) ^ 2 - z ^ 2 := by linarith [ekWeylR0_sq (ρ := ρ) (z := z)]
  rw [hρ2]

lemma ekErnstU_eq_ekPolarU (M a_W ρ z : ℝ) :
    ekErnstU M a_W ρ z = ekPolarU M a_W (ekWeylR0 ρ z) z := by
  unfold ekErnstU ekPolarU
  have hρ2 : ρ ^ 2 = (ekWeylR0 ρ z) ^ 2 - z ^ 2 := by linarith [ekWeylR0_sq (ρ := ρ) (z := z)]
  have hρ4 : ρ ^ 4 = ((ekWeylR0 ρ z) ^ 2 - z ^ 2) ^ 2 := by
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ = ((ekWeylR0 ρ z) ^ 2 - z ^ 2) ^ 2 := by rw [hρ2]
  dsimp only
  rw [hρ4]

lemma ekOmega_eq_ekPolarOmega (M a_W ρ z : ℝ) :
    ekOmega M a_W ρ z = ekPolarOmega M a_W (ekWeylR0 ρ z) z := by
  unfold ekOmega ekPolarOmega ekPolarNum
  have hρ2 : ρ ^ 2 = (ekWeylR0 ρ z) ^ 2 - z ^ 2 := by linarith [ekWeylR0_sq (ρ := ρ) (z := z)]
  dsimp only
  rw [hρ2]

lemma ekErnstX_pos {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (z : ℝ) :
    0 < ekErnstX M ρ z := by
  rw [ekErnstX_eq_ekPolarX]
  unfold ekPolarX
  have hr : 0 < ekWeylR0 ρ z := ekWeylR0_pos hρ z
  have hρ2 : (ekWeylR0 ρ z) ^ 2 - z ^ 2 = ρ ^ 2 := by linarith [ekWeylR0_sq (ρ := ρ) (z := z)]
  rw [hρ2]
  exact div_pos (mul_pos (sq_pos_of_pos hρ) (ekPolarNum_pos hM (abs_z_le_ekWeylR0 ρ z)))
    (ekPolarSig2_pos hM hr z)

lemma contDiffOn_ekWeylR0 :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekWeylR0 p.1 p.2) weylHalfPlane := by
  intro p hp
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    have : 0 < p.1 := hp
    positivity
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
  exact ((Real.contDiffAt_sqrt (ne_of_gt hpos)).comp p hsq).contDiffWithinAt

lemma contDiffOn_ekErnstX {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekErnstX M p.1 p.2) weylHalfPlane := by
  have hr := contDiffOn_ekWeylR0
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 ^ 2 * (((M + ekWeylR0 p.1 p.2) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * p.1 ^ 2))
      weylHalfPlane :=
    (contDiff_fst.pow 2).contDiffOn.mul
      (((((contDiffOn_const.add hr).pow 2).add contDiffOn_const).pow 2).sub
        (contDiffOn_const.mul (contDiff_fst.pow 2).contDiffOn))
  have hden : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ekPolarSig2 M (ekWeylR0 p.1 p.2) p.2) weylHalfPlane := by
    unfold ekPolarSig2
    exact ((hr.pow 2).mul ((contDiffOn_const.add hr).pow 2)).add
      (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn)
  exact hnum.div hden fun p hp => ne_of_gt (ekPolarSig2_pos hM (ekWeylR0_pos hp p.2) p.2)

lemma contDiffOn_ekErnstU {M : ℝ} (hM : 0 < M) (a_W : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekErnstU M a_W p.1 p.2) weylHalfPlane := by
  have hr := contDiffOn_ekWeylR0
  have hden1 : ∀ p ∈ weylHalfPlane, (ekWeylR0 p.1 p.2) ^ 3 ≠ 0 :=
    fun p hp => pow_ne_zero 3 (ne_of_gt (ekWeylR0_pos hp p.2))
  have hsig : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ekPolarSig2 M (ekWeylR0 p.1 p.2) p.2) weylHalfPlane := by
    unfold ekPolarSig2
    exact ((hr.pow 2).mul ((contDiffOn_const.add hr).pow 2)).add
      (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn)
  have hden2 : ∀ p ∈ weylHalfPlane,
      (ekWeylR0 p.1 p.2) ^ 3 * ekPolarSig2 M (ekWeylR0 p.1 p.2) p.2 ≠ 0 :=
    fun p hp => mul_ne_zero (hden1 p hp) (ne_of_gt (ekPolarSig2_pos hM (ekWeylR0_pos hp p.2) p.2))
  have ht1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * M * a_W * p.2 * (3 * (ekWeylR0 p.1 p.2) ^ 2 - p.2 ^ 2) /
        (ekWeylR0 p.1 p.2) ^ 3) weylHalfPlane :=
    ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul
      ((contDiffOn_const.mul (hr.pow 2)).sub (contDiff_snd.pow 2).contDiffOn)).div
      (hr.pow 3) hden1
  have ht2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * M ^ 3 * a_W * p.2 * p.1 ^ 4 /
        ((ekWeylR0 p.1 p.2) ^ 3 * ekPolarSig2 M (ekWeylR0 p.1 p.2) p.2)) weylHalfPlane :=
    ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul (contDiff_fst.pow 4).contDiffOn).div
      ((hr.pow 3).mul hsig) hden2
  exact ht1.add ht2

lemma contDiffOn_ekOmega {M : ℝ} (hM : 0 < M) (a_W : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekOmega M a_W p.1 p.2) weylHalfPlane := by
  have hr := contDiffOn_ekWeylR0
  have hden : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ((M + ekWeylR0 p.1 p.2) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * p.1 ^ 2)
      weylHalfPlane :=
    ((((contDiffOn_const.add hr).pow 2).add contDiffOn_const).pow 2).sub
      (contDiffOn_const.mul (contDiff_fst.pow 2).contDiffOn)
  refine (contDiffOn_const.mul (contDiffOn_const.add hr)).div hden fun p _ => ?_
  have hρ2 : p.1 ^ 2 = (ekWeylR0 p.1 p.2) ^ 2 - p.2 ^ 2 := by
    linarith [ekWeylR0_sq (ρ := p.1) (z := p.2)]
  rw [hρ2]
  exact ne_of_gt (ekPolarNum_pos hM (abs_z_le_ekWeylR0 p.1 p.2))

/-! ### 1b. Planar directional calculus & `(r_0, z)` polar chain rule on `weylHalfPlane` -/

/-- First planar partial derivative `∂_0 f(p) = Df(p)(1, 0)` on `ℝ × ℝ`. -/
def pderiv2_0 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  directional ((1 : ℝ), (0 : ℝ)) f p

/-- Second planar partial derivative `∂_1 f(p) = Df(p)(0, 1)` on `ℝ × ℝ`. -/
def pderiv2_1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  directional ((0 : ℝ), (1 : ℝ)) f p

private lemma diffAt_div2 {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hb0 : b p ≠ 0) :
    DifferentiableAt ℝ (fun y => a y / b y) p := by
  simp only [div_eq_mul_inv]
  exact ha.mul ((differentiableAt_inv (𝕜 := ℝ) hb0).comp p hb)

lemma pderiv2_0_eq_deriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    pderiv2_0 f p = deriv (fun s : ℝ => f (s, p.2)) p.1 := by
  have hin : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hin).deriv.symm

lemma pderiv2_1_eq_deriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    pderiv2_1 f p = deriv (fun t : ℝ => f (p.1, t)) p.2 := by
  have hin : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hin).deriv.symm

lemma fderiv_apply_prod2 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (v : ℝ × ℝ) :
    fderiv ℝ f p v = v.1 * pderiv2_0 f p + v.2 * pderiv2_1 f p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma pderiv2_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    pderiv2_0 (pderiv2_1 f) p = pderiv2_1 (pderiv2_0 f) p := by
  have hsym := hf.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have h0 : pderiv2_0 (pderiv2_1 f) p =
      fderiv ℝ (fderiv ℝ f) p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    unfold pderiv2_0 pderiv2_1 directional
    have hd2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      hd2.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hc ((1 : ℝ), (0 : ℝ))
  have h1 : pderiv2_1 (pderiv2_0 f) p =
      fderiv ℝ (fderiv ℝ f) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    unfold pderiv2_0 pderiv2_1 directional
    have hd2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
      hd2.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hc ((0 : ℝ), (1 : ℝ))
  rw [h0, h1]
  exact hsym.eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

/-- Open polar cone `{(r, z) ∈ ℝ × ℝ | |z| < r}`. -/
def polarCone2 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.2| < q.1}

lemma isOpen_polarCone2 : IsOpen polarCone2 :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst

/-- Polar map `(ρ, z) ↦ (ekWeylR0 ρ z, z)` sending `weylHalfPlane` into `polarCone2`. -/
def polarMap2 (p : ℝ × ℝ) : ℝ × ℝ :=
  (ekWeylR0 p.1 p.2, p.2)

lemma polarMap2_mem_polarCone2 {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    polarMap2 p ∈ polarCone2 := by
  change |p.2| < Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  rw [← Real.sqrt_sq_eq_abs]
  have hpos : 0 < p.1 ^ 2 := sq_pos_of_pos hp
  exact Real.sqrt_lt_sqrt (sq_nonneg p.2) (by linarith)

lemma pderiv2_ekWeylR0 {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    pderiv2_0 (fun q => ekWeylR0 q.1 q.2) p = p.1 / ekWeylR0 p.1 p.2 ∧
    pderiv2_1 (fun q => ekWeylR0 q.1 q.2) p = p.2 / ekWeylR0 p.1 p.2 := by
  have hr_pos : 0 < ekWeylR0 p.1 p.2 := ekWeylR0_pos hp p.2
  have hsq_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by have : 0 < p.1 := hp; positivity
  have hd_r0 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ekWeylR0 q.1 q.2) p :=
    ((contDiffOn_ekWeylR0.contDiffAt (isOpen_weylHalfPlane.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
  constructor
  · rw [pderiv2_0_eq_deriv _ p hd_r0]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)
    have h2 := h1.sqrt (ne_of_gt hsq_pos)
    change HasDerivAt (fun s : ℝ => ekWeylR0 s p.2) (2 * p.1 / (2 * ekWeylR0 p.1 p.2)) p.1 at h2
    rw [h2.deriv]
    field_simp [ne_of_gt hr_pos]
  · rw [pderiv2_1_eq_deriv _ p hd_r0]
    have h1 : HasDerivAt (fun t : ℝ => p.1 ^ 2 + t ^ 2) (2 * p.2) p.2 := by
      simpa using (hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)
    have h2 := h1.sqrt (ne_of_gt hsq_pos)
    change HasDerivAt (fun t : ℝ => ekWeylR0 p.1 t) (2 * p.2 / (2 * ekWeylR0 p.1 p.2)) p.2 at h2
    rw [h2.deriv]
    field_simp [ne_of_gt hr_pos]

lemma hasFDerivAt_polarMap2 {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    let r := ekWeylR0 p.1 p.2
    (fderiv ℝ polarMap2 p ((1 : ℝ), (0 : ℝ)) = (p.1 / r, (0 : ℝ))) ∧
    (fderiv ℝ polarMap2 p ((0 : ℝ), (1 : ℝ)) = (p.2 / r, (1 : ℝ))) := by
  intro r
  have hd_r0 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ekWeylR0 q.1 q.2) p :=
    ((contDiffOn_ekWeylR0.contDiffAt (isOpen_weylHalfPlane.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hpm_hd : HasFDerivAt polarMap2
      ((fderiv ℝ (fun q : ℝ × ℝ => ekWeylR0 q.1 q.2) p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hd_r0.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  obtain ⟨hr0, hr1⟩ := pderiv2_ekWeylR0 hp
  rw [hpm_hd.fderiv]
  exact ⟨Prod.ext hr0 rfl, Prod.ext hr1 rfl⟩

lemma polarMap2_chain_first {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F polarCone2) {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    let q := polarMap2 p
    pderiv2_0 (F ∘ polarMap2) p = (p.1 / q.1) * pderiv2_0 F q ∧
    pderiv2_1 (F ∘ polarMap2) p = (p.2 / q.1) * pderiv2_0 F q + pderiv2_1 F q := by
  intro q
  have hq : q ∈ polarCone2 := polarMap2_mem_polarCone2 hp
  have hdF : DifferentiableAt ℝ F q :=
    ((hF.contDiffAt (isOpen_polarCone2.mem_nhds hq)).of_le one_le_two).differentiableAt one_ne_zero
  have hd_pm : DifferentiableAt ℝ polarMap2 p :=
    ((((contDiffOn_ekWeylR0.prodMk contDiff_snd.contDiffOn).contDiffAt
      (isOpen_weylHalfPlane.mem_nhds hp)).of_le (by simp))).differentiableAt one_ne_zero
  obtain ⟨hpm0, hpm1⟩ := hasFDerivAt_polarMap2 hp
  have hcomp := (hdF.hasFDerivAt.comp p hd_pm.hasFDerivAt).fderiv
  constructor
  · change (fderiv ℝ (F ∘ polarMap2) p) ((1 : ℝ), (0 : ℝ)) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hpm0, fderiv_apply_prod2]
    dsimp [q, polarMap2]; ring
  · change (fderiv ℝ (F ∘ polarMap2) p) ((0 : ℝ), (1 : ℝ)) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hpm1, fderiv_apply_prod2]
    dsimp [q, polarMap2]; ring

lemma polarMap2_chain_grad_sq {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F polarCone2) {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    let q := polarMap2 p
    (pderiv2_0 (F ∘ polarMap2) p) ^ 2 + (pderiv2_1 (F ∘ polarMap2) p) ^ 2 =
      (pderiv2_0 F q) ^ 2 + (2 * q.2 / q.1) * pderiv2_0 F q * pderiv2_1 F q +
        (pderiv2_1 F q) ^ 2 := by
  intro q
  obtain ⟨hd0, hd1⟩ := polarMap2_chain_first hF hp
  change pderiv2_0 (F ∘ polarMap2) p = (p.1 / q.1) * pderiv2_0 F q at hd0
  change pderiv2_1 (F ∘ polarMap2) p = (p.2 / q.1) * pderiv2_0 F q + pderiv2_1 F q at hd1
  have hq1_ne : q.1 ≠ 0 := ne_of_gt (ekWeylR0_pos hp p.2)
  have hsq : p.1 ^ 2 + q.2 ^ 2 = q.1 ^ 2 := (ekWeylR0_sq (ρ := p.1) (z := p.2)).symm
  have hq2 : p.2 = q.2 := rfl
  rw [hd0, hd1, hq2]
  field_simp [hq1_ne]
  linear_combination (pderiv2_0 F q) ^ 2 * hsq

lemma polarMap2_chain_weighted_lap {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F polarCone2) {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    let q := polarMap2 p
    pderiv2_0 (fun y => y.1 * pderiv2_0 (F ∘ polarMap2) y) p +
        p.1 * pderiv2_1 (pderiv2_1 (F ∘ polarMap2)) p =
      p.1 * (pderiv2_0 (pderiv2_0 F) q + (2 / q.1) * pderiv2_0 F q +
             (2 * q.2 / q.1) * pderiv2_0 (pderiv2_1 F) q + pderiv2_1 (pderiv2_1 F) q) := by
  intro q
  have hq : q ∈ polarCone2 := polarMap2_mem_polarCone2 hp
  have hF_ca : ContDiffAt ℝ 2 F q := hF.contDiffAt (isOpen_polarCone2.mem_nhds hq)
  have hF0_d : DifferentiableAt ℝ (pderiv2_0 F) q :=
    (directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ)) hF_ca).differentiableAt one_ne_zero
  have hF1_d : DifferentiableAt ℝ (pderiv2_1 F) q :=
    (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ)) hF_ca).differentiableAt one_ne_zero
  have hpm_cd : ContDiffOn ℝ (⊤ : ℕ∞) polarMap2 weylHalfPlane :=
    contDiffOn_ekWeylR0.prodMk contDiff_snd.contDiffOn
  have hd_pm : DifferentiableAt ℝ polarMap2 p :=
    ((hpm_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds hp)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hd_r0 : DifferentiableAt ℝ (fun y : ℝ × ℝ => ekWeylR0 y.1 y.2) p :=
    ((contDiffOn_ekWeylR0.contDiffAt (isOpen_weylHalfPlane.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
  obtain ⟨hr0, hr1⟩ := pderiv2_ekWeylR0 hp
  obtain ⟨hpm0, hpm1⟩ := hasFDerivAt_polarMap2 hp
  have hF0_comp0 : pderiv2_0 ((pderiv2_0 F) ∘ polarMap2) p =
      (p.1 / q.1) * pderiv2_0 (pderiv2_0 F) q := by
    change (fderiv ℝ ((pderiv2_0 F) ∘ polarMap2) p) ((1 : ℝ), (0 : ℝ)) = _
    rw [(hF0_d.hasFDerivAt.comp p hd_pm.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        hpm0, fderiv_apply_prod2]
    dsimp [q, polarMap2]; ring
  have hF0_comp1 : pderiv2_1 ((pderiv2_0 F) ∘ polarMap2) p =
      (p.2 / q.1) * pderiv2_0 (pderiv2_0 F) q + pderiv2_1 (pderiv2_0 F) q := by
    change (fderiv ℝ ((pderiv2_0 F) ∘ polarMap2) p) ((0 : ℝ), (1 : ℝ)) = _
    rw [(hF0_d.hasFDerivAt.comp p hd_pm.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        hpm1, fderiv_apply_prod2]
    dsimp [q, polarMap2]; ring
  have hF1_comp1 : pderiv2_1 ((pderiv2_1 F) ∘ polarMap2) p =
      (p.2 / q.1) * pderiv2_0 (pderiv2_1 F) q + pderiv2_1 (pderiv2_1 F) q := by
    change (fderiv ℝ ((pderiv2_1 F) ∘ polarMap2) p) ((0 : ℝ), (1 : ℝ)) = _
    rw [(hF1_d.hasFDerivAt.comp p hd_pm.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        hpm1, fderiv_apply_prod2]
    dsimp [q, polarMap2]; ring
  have hq1_ne : q.1 ≠ 0 := ne_of_gt (ekWeylR0_pos hp p.2)
  have hev0 : (fun y : ℝ × ℝ => y.1 * pderiv2_0 (F ∘ polarMap2) y) =ᶠ[𝓝 p]
      fun y : ℝ × ℝ => (y.1 ^ 2 / ekWeylR0 y.1 y.2) * (pderiv2_0 F (polarMap2 y)) := by
    filter_upwards [isOpen_weylHalfPlane.mem_nhds hp] with y hy
    rw [(polarMap2_chain_first hF hy).1]; dsimp [polarMap2]; ring
  have hev1 : pderiv2_1 (F ∘ polarMap2) =ᶠ[𝓝 p]
      fun y : ℝ × ℝ => (y.2 / ekWeylR0 y.1 y.2) * (pderiv2_0 F (polarMap2 y)) +
        pderiv2_1 F (polarMap2 y) := by
    filter_upwards [isOpen_weylHalfPlane.mem_nhds hp] with y hy
    exact (polarMap2_chain_first hF hy).2
  have ht0 : pderiv2_0 (fun y => y.1 * pderiv2_0 (F ∘ polarMap2) y) p =
      ((2 * p.1 * q.1 - p.1 ^ 2 * (p.1 / q.1)) / q.1 ^ 2) * pderiv2_0 F q +
        (p.1 ^ 2 / q.1) * ((p.1 / q.1) * pderiv2_0 (pderiv2_0 F) q) := by
    have hc := directional_congr ((1 : ℝ), (0 : ℝ)) hev0
    change pderiv2_0 (fun y => y.1 * pderiv2_0 (F ∘ polarMap2) y) p = _ at hc
    rw [hc]
    have hq_rat_d : DifferentiableAt ℝ (fun y : ℝ × ℝ => y.1 ^ 2 / ekWeylR0 y.1 y.2) p :=
      diffAt_div2 ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.pow 2) hd_r0 hq1_ne
    have hF0p_d : DifferentiableAt ℝ (fun y => pderiv2_0 F (polarMap2 y)) p := hF0_d.comp p hd_pm
    rw [directional_mul_real _ hq_rat_d hF0p_d]
    change pderiv2_0 (fun y : ℝ × ℝ => y.1 ^ 2 / ekWeylR0 y.1 y.2) p * pderiv2_0 F q +
        (p.1 ^ 2 / q.1) * pderiv2_0 ((pderiv2_0 F) ∘ polarMap2) p = _
    rw [hF0_comp0]
    have hdrat : pderiv2_0 (fun y : ℝ × ℝ => y.1 ^ 2 / ekWeylR0 y.1 y.2) p =
        (2 * p.1 * q.1 - p.1 ^ 2 * (p.1 / q.1)) / q.1 ^ 2 := by
      rw [pderiv2_0_eq_deriv _ p hq_rat_d]
      have hd_num : HasDerivAt (fun s : ℝ => s ^ 2) (2 * p.1) p.1 :=
        (hasDerivAt_pow 2 p.1).congr_deriv (by ring)
      have hsq_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by have : 0 < p.1 := hp; positivity
      have hd_den : HasDerivAt (fun s : ℝ => ekWeylR0 s p.2) (p.1 / q.1) p.1 := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + p.2 ^ 2) (2 * p.1) p.1 :=
          ((hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)).congr_deriv (by ring)
        exact (h1.sqrt (ne_of_gt hsq_pos)).congr_deriv
          (by dsimp [q, polarMap2, ekWeylR0]; field_simp [hq1_ne])
      exact (hd_num.fun_div hd_den hq1_ne).deriv
    rw [hdrat]
  have ht1 : pderiv2_1 (pderiv2_1 (F ∘ polarMap2)) p =
      ((1 * q.1 - p.2 * (p.2 / q.1)) / q.1 ^ 2) * pderiv2_0 F q +
        (p.2 / q.1) * ((p.2 / q.1) * pderiv2_0 (pderiv2_0 F) q + pderiv2_1 (pderiv2_0 F) q) +
        ((p.2 / q.1) * pderiv2_0 (pderiv2_1 F) q + pderiv2_1 (pderiv2_1 F) q) := by
    have hc := directional_congr ((0 : ℝ), (1 : ℝ)) hev1
    change pderiv2_1 (pderiv2_1 (F ∘ polarMap2)) p = _ at hc
    rw [hc]
    have hq_rat_d : DifferentiableAt ℝ (fun y : ℝ × ℝ => y.2 / ekWeylR0 y.1 y.2) p :=
      diffAt_div2 (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt hd_r0 hq1_ne
    have hF0p_d : DifferentiableAt ℝ (fun y => pderiv2_0 F (polarMap2 y)) p := hF0_d.comp p hd_pm
    have hF1p_d : DifferentiableAt ℝ (fun y => pderiv2_1 F (polarMap2 y)) p := hF1_d.comp p hd_pm
    rw [directional_add_real _ (hq_rat_d.fun_mul hF0p_d) hF1p_d,
        directional_mul_real _ hq_rat_d hF0p_d]
    change pderiv2_1 (fun y : ℝ × ℝ => y.2 / ekWeylR0 y.1 y.2) p * pderiv2_0 F q +
        (p.2 / q.1) * pderiv2_1 ((pderiv2_0 F) ∘ polarMap2) p +
        pderiv2_1 ((pderiv2_1 F) ∘ polarMap2) p = _
    rw [hF0_comp1, hF1_comp1]
    have hdrat : pderiv2_1 (fun y : ℝ × ℝ => y.2 / ekWeylR0 y.1 y.2) p =
        (1 * q.1 - p.2 * (p.2 / q.1)) / q.1 ^ 2 := by
      rw [pderiv2_1_eq_deriv _ p hq_rat_d]
      have hd_num : HasDerivAt (fun t : ℝ => t) 1 p.2 := hasDerivAt_id' p.2
      have hsq_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by have : 0 < p.1 := hp; positivity
      have hd_den : HasDerivAt (fun t : ℝ => ekWeylR0 p.1 t) (p.2 / q.1) p.2 := by
        have h1 : HasDerivAt (fun t : ℝ => p.1 ^ 2 + t ^ 2) (2 * p.2) p.2 :=
          ((hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)).congr_deriv (by ring)
        exact (h1.sqrt (ne_of_gt hsq_pos)).congr_deriv
          (by dsimp [q, polarMap2, ekWeylR0]; field_simp [hq1_ne])
      exact (hd_num.fun_div hd_den hq1_ne).deriv
    rw [hdrat]
  rw [ht0, ht1, ← pderiv2_comm hF_ca]
  have hsq : p.1 ^ 2 + q.2 ^ 2 = q.1 ^ 2 := (ekWeylR0_sq (ρ := p.1) (z := p.2)).symm
  have hq2 : p.2 = q.2 := rfl
  rw [hq2]
  field_simp [hq1_ne]
  linear_combination p.1 * (q.1 * pderiv2_0 (pderiv2_0 F) q - pderiv2_0 F q) * hsq

/-! ### 1c. Exact flat-Weyl Cauchy–Riemann twist & scalar norm Ernst PDEs for `(ekErnstX, ekErnstU)` -/

lemma polarCone2_pos {q : ℝ × ℝ} (hq : q ∈ polarCone2) :
    0 < q.1 ∧ |q.2| ≤ q.1 ∧ 0 < q.1 ^ 2 - q.2 ^ 2 := by
  have hlt : |q.2| < q.1 := hq
  have hr_pos : 0 < q.1 := lt_of_le_of_lt (abs_nonneg q.2) hlt
  have hsq : q.2 ^ 2 < q.1 ^ 2 := by
    have h1 := pow_lt_pow_left₀ hlt (abs_nonneg q.2) two_ne_zero
    rwa [sq_abs] at h1
  exact ⟨hr_pos, le_of_lt hlt, sub_pos.mpr hsq⟩

lemma contDiffOn_ekPolarX {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => ekPolarX M q.1 q.2) polarCone2 := by
  unfold ekPolarX ekPolarNum ekPolarSig2
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => (q.1 ^ 2 - q.2 ^ 2) *
        (((M + q.1) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * (q.1 ^ 2 - q.2 ^ 2))) polarCone2 :=
    ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn.mul
      (((((contDiffOn_const.add contDiff_fst.contDiffOn).pow 2).add contDiffOn_const).pow 2).sub
        (contDiffOn_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn))
  have hden : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => q.1 ^ 2 * (M + q.1) ^ 2 + M ^ 2 * q.2 ^ 2) polarCone2 :=
    ((contDiff_fst.pow 2).contDiffOn.mul
      ((contDiffOn_const.add contDiff_fst.contDiffOn).pow 2)).add
      (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn)
  exact hnum.div hden fun q hq => ne_of_gt (ekPolarSig2_pos hM (polarCone2_pos hq).1 q.2)

lemma contDiffOn_ekPolarU {M : ℝ} (hM : 0 < M) (a_W : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => ekPolarU M a_W q.1 q.2) polarCone2 := by
  unfold ekPolarU ekPolarSig2
  have hr3 : ∀ q ∈ polarCone2, q.1 ^ 3 ≠ 0 :=
    fun q hq => pow_ne_zero 3 (ne_of_gt (polarCone2_pos hq).1)
  have hsig : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => q.1 ^ 2 * (M + q.1) ^ 2 + M ^ 2 * q.2 ^ 2) polarCone2 :=
    ((contDiff_fst.pow 2).contDiffOn.mul
      ((contDiffOn_const.add contDiff_fst.contDiffOn).pow 2)).add
      (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn)
  have ht1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => 2 * M * a_W * q.2 * (3 * q.1 ^ 2 - q.2 ^ 2) / q.1 ^ 3) polarCone2 :=
    ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul
      ((contDiffOn_const.mul (contDiff_fst.pow 2).contDiffOn).sub
        (contDiff_snd.pow 2).contDiffOn)).div (contDiff_fst.pow 3).contDiffOn hr3
  have ht2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => 2 * M ^ 3 * a_W * q.2 * (q.1 ^ 2 - q.2 ^ 2) ^ 2 /
        (q.1 ^ 3 * (q.1 ^ 2 * (M + q.1) ^ 2 + M ^ 2 * q.2 ^ 2))) polarCone2 :=
    ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul
      (((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).pow 2).contDiffOn).div
      ((contDiff_fst.pow 3).contDiffOn.mul hsig)
      fun q hq => mul_ne_zero (hr3 q hq) (ne_of_gt (ekPolarSig2_pos hM (polarCone2_pos hq).1 q.2))
  exact ht1.add ht2

lemma contDiffOn_ekPolarOmega {M : ℝ} (hM : 0 < M) (a_W : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => ekPolarOmega M a_W q.1 q.2) polarCone2 := by
  unfold ekPolarOmega ekPolarNum
  have hden : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => ((M + q.1) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * (q.1 ^ 2 - q.2 ^ 2)) polarCone2 :=
    ((((contDiffOn_const.add contDiff_fst.contDiffOn).pow 2).add contDiffOn_const).pow 2).sub
      (contDiffOn_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn)
  exact (contDiffOn_const.mul (contDiffOn_const.add contDiff_fst.contDiffOn)).div hden
    fun q hq => ne_of_gt (ekPolarNum_pos hM (polarCone2_pos hq).2.1)

private lemma pderiv2_ekPolarOmega_eval {M : ℝ} (hM : 0 < M) (a_W : ℝ)
    {q : ℝ × ℝ} (hq : q ∈ polarCone2) :
    let r := q.1
    let z := q.2
    let N := ekPolarNum M r z
    let dNr := 4 * ((M + r) ^ 2 + M ^ 2) * (M + r) - 2 * M ^ 2 * r
    let dNz := 2 * M ^ 2 * z
    pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q =
      (2 * M * a_W * N - 2 * M * a_W * (M + r) * dNr) / N ^ 2 ∧
    pderiv2_1 (fun y => ekPolarOmega M a_W y.1 y.2) q =
      -(2 * M * a_W * (M + r) * dNz) / N ^ 2 := by
  intro r z N dNr dNz
  have hN_ne : N ≠ 0 := ne_of_gt (ekPolarNum_pos hM (polarCone2_pos hq).2.1)
  have hd_om : DifferentiableAt ℝ (fun y : ℝ × ℝ => ekPolarOmega M a_W y.1 y.2) q :=
    (((contDiffOn_ekPolarOmega hM a_W).contDiffAt (isOpen_polarCone2.mem_nhds hq)).of_le
      (by simp)).differentiableAt one_ne_zero
  constructor
  · rw [pderiv2_0_eq_deriv _ q hd_om]
    dsimp only [ekPolarOmega]
    have hnum : HasDerivAt (fun s : ℝ => 2 * M * a_W * (M + s)) (2 * M * a_W) r := by
      simpa using ((hasDerivAt_id' r).const_add M).const_mul (2 * M * a_W)
    have hden : HasDerivAt (fun s : ℝ => ekPolarNum M s z) dNr r := by
      unfold ekPolarNum
      have h1 : HasDerivAt (fun s : ℝ => (M + s) ^ 2 + M ^ 2) (2 * (M + r)) r := by
        simpa using (((hasDerivAt_id' r).const_add M).fun_pow 2).add_const (M ^ 2)
      have h2 : HasDerivAt (fun s : ℝ => ((M + s) ^ 2 + M ^ 2) ^ 2)
          (4 * ((M + r) ^ 2 + M ^ 2) * (M + r)) r :=
        (h1.fun_pow 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ => M ^ 2 * (s ^ 2 - z ^ 2)) (2 * M ^ 2 * r) r :=
        (((hasDerivAt_pow 2 r).sub_const (z ^ 2)).const_mul (M ^ 2)).congr_deriv (by ring)
      exact h2.fun_sub h3
    exact (hnum.fun_div hden hN_ne).deriv
  · rw [pderiv2_1_eq_deriv _ q hd_om]
    dsimp only [ekPolarOmega]
    have hnum : HasDerivAt (fun _ : ℝ => 2 * M * a_W * (M + r)) 0 z :=
      hasDerivAt_const z _
    have hden : HasDerivAt (fun t : ℝ => ekPolarNum M r t) dNz z := by
      unfold ekPolarNum
      have h1 : HasDerivAt (fun t : ℝ => M ^ 2 * (r ^ 2 - t ^ 2)) (-(2 * M ^ 2 * z)) z :=
        (((hasDerivAt_pow 2 z).const_sub (r ^ 2)).const_mul (M ^ 2)).congr_deriv (by ring)
      exact (h1.const_sub (((M + r) ^ 2 + M ^ 2) ^ 2)).congr_deriv (by dsimp [dNz]; ring)
    rw [(hnum.fun_div hden hN_ne).deriv]; dsimp [N]; ring

private lemma pderiv2_ekPolarU_eval {M : ℝ} (hM : 0 < M) (a_W : ℝ)
    {q : ℝ × ℝ} (hq : q ∈ polarCone2) :
    let r := q.1
    let z := q.2
    let S := ekPolarSig2 M r z
    let dSr := 2 * r * (M + r) ^ 2 + 2 * r ^ 2 * (M + r)
    let dSz := 2 * M ^ 2 * z
    pderiv2_0 (fun y => ekPolarU M a_W y.1 y.2) q =
      (2 * M * a_W * z * (6 * r) * r ^ 3 -
        2 * M * a_W * z * (3 * r ^ 2 - z ^ 2) * (3 * r ^ 2)) / (r ^ 3) ^ 2 +
      (2 * M ^ 3 * a_W * z * (4 * r * (r ^ 2 - z ^ 2)) * (r ^ 3 * S) -
        2 * M ^ 3 * a_W * z * (r ^ 2 - z ^ 2) ^ 2 * (3 * r ^ 2 * S + r ^ 3 * dSr)) /
        (r ^ 3 * S) ^ 2 ∧
    pderiv2_1 (fun y => ekPolarU M a_W y.1 y.2) q =
      (2 * M * a_W * (3 * r ^ 2 - 3 * z ^ 2)) / r ^ 3 +
      ((2 * M ^ 3 * a_W * ((r ^ 2 - z ^ 2) ^ 2 - 4 * z ^ 2 * (r ^ 2 - z ^ 2))) * (r ^ 3 * S) -
        2 * M ^ 3 * a_W * z * (r ^ 2 - z ^ 2) ^ 2 * (r ^ 3 * dSz)) /
        (r ^ 3 * S) ^ 2 := by
  intro r z S dSr dSz
  obtain ⟨hr_pos, _, _⟩ := polarCone2_pos hq
  have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hr_pos)
  have hS_ne : S ≠ 0 := ne_of_gt (ekPolarSig2_pos hM hr_pos z)
  have hr3S_ne : r ^ 3 * S ≠ 0 := mul_ne_zero hr3_ne hS_ne
  have hd_u : DifferentiableAt ℝ (fun y : ℝ × ℝ => ekPolarU M a_W y.1 y.2) q :=
    (((contDiffOn_ekPolarU hM a_W).contDiffAt (isOpen_polarCone2.mem_nhds hq)).of_le
      (by simp)).differentiableAt one_ne_zero
  constructor
  · rw [pderiv2_0_eq_deriv _ q hd_u]
    dsimp only [ekPolarU]
    have hn1 : HasDerivAt (fun s : ℝ => 2 * M * a_W * z * (3 * s ^ 2 - z ^ 2))
        (2 * M * a_W * z * (6 * r)) r :=
      ((((hasDerivAt_pow 2 r).const_mul 3).sub_const (z ^ 2)).const_mul
        (2 * M * a_W * z)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r :=
      (hasDerivAt_pow 3 r).congr_deriv (by ring)
    have hn2 : HasDerivAt (fun s : ℝ => 2 * M ^ 3 * a_W * z * (s ^ 2 - z ^ 2) ^ 2)
        (2 * M ^ 3 * a_W * z * (4 * r * (r ^ 2 - z ^ 2))) r :=
      ((((hasDerivAt_pow 2 r).sub_const (z ^ 2)).fun_pow 2).const_mul
        (2 * M ^ 3 * a_W * z)).congr_deriv (by ring)
    have hSr : HasDerivAt (fun s : ℝ => ekPolarSig2 M s z) dSr r := by
      unfold ekPolarSig2
      exact (((hasDerivAt_pow 2 r).fun_mul (((hasDerivAt_id' r).const_add M).fun_pow 2)).add_const
        (M ^ 2 * z ^ 2)).congr_deriv (by dsimp [dSr]; ring)
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 3 * ekPolarSig2 M s z)
        (3 * r ^ 2 * S + r ^ 3 * dSr) r := hd1.fun_mul hSr
    exact ((hn1.fun_div hd1 hr3_ne).fun_add (hn2.fun_div hd2 hr3S_ne)).deriv
  · rw [pderiv2_1_eq_deriv _ q hd_u]
    dsimp only [ekPolarU]
    have ht1 : HasDerivAt (fun t : ℝ => 2 * M * a_W * t * (3 * r ^ 2 - t ^ 2) / r ^ 3)
        ((2 * M * a_W * (3 * r ^ 2 - 3 * z ^ 2)) / r ^ 3) z := by
      have hp : HasDerivAt (fun t : ℝ => 2 * M * a_W * t * (3 * r ^ 2 - t ^ 2))
          (2 * M * a_W * (3 * r ^ 2 - 3 * z ^ 2)) z :=
        (((hasDerivAt_id' z).const_mul (2 * M * a_W)).fun_mul
          ((hasDerivAt_pow 2 z).const_sub (3 * r ^ 2))).congr_deriv (by ring)
      simpa [div_eq_mul_inv] using hp.mul_const (r ^ 3)⁻¹
    have hn2 : HasDerivAt (fun t : ℝ => 2 * M ^ 3 * a_W * t * (r ^ 2 - t ^ 2) ^ 2)
        (2 * M ^ 3 * a_W * ((r ^ 2 - z ^ 2) ^ 2 - 4 * z ^ 2 * (r ^ 2 - z ^ 2))) z :=
      (((hasDerivAt_id' z).const_mul (2 * M ^ 3 * a_W)).fun_mul
        (((hasDerivAt_pow 2 z).const_sub (r ^ 2)).fun_pow 2)).congr_deriv (by ring)
    have hSz : HasDerivAt (fun t : ℝ => r ^ 3 * ekPolarSig2 M r t) (r ^ 3 * dSz) z := by
      unfold ekPolarSig2
      exact ((((hasDerivAt_pow 2 z).const_mul (M ^ 2)).const_add
        (r ^ 2 * (M + r) ^ 2)).const_mul (r ^ 3)).congr_deriv (by dsimp [dSz]; ring)
    exact (ht1.fun_add (hn2.fun_div hSz hr3S_ne)).deriv

/-- **First-Order Flat-Weyl Cauchy–Riemann Twist Identities for `(ekErnstX, ekErnstU, ekOmega)`**:
on `weylHalfPlane = {0 < ρ}` (`M > 0`),
`ρ * ∂_ρ u_EK / X_EK² = ∂_z ω_EK` and `ρ * ∂_z u_EK / X_EK² = -∂_ρ ω_EK`. -/
theorem ekErnst_cauchy_riemann {M : ℝ} (hM : 0 < M) (a_W : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    p.1 * pderiv2_0 (fun y => ekErnstU M a_W y.1 y.2) p / (ekErnstX M p.1 p.2) ^ 2 =
      pderiv2_1 (fun y => ekOmega M a_W y.1 y.2) p ∧
    p.1 * pderiv2_1 (fun y => ekErnstU M a_W y.1 y.2) p / (ekErnstX M p.1 p.2) ^ 2 =
      -pderiv2_0 (fun y => ekOmega M a_W y.1 y.2) p := by
  have hu_eq : (fun y : ℝ × ℝ => ekErnstU M a_W y.1 y.2) =
      (fun q : ℝ × ℝ => ekPolarU M a_W q.1 q.2) ∘ polarMap2 := by
    ext y; exact ekErnstU_eq_ekPolarU M a_W y.1 y.2
  have hom_eq : (fun y : ℝ × ℝ => ekOmega M a_W y.1 y.2) =
      (fun q : ℝ × ℝ => ekPolarOmega M a_W q.1 q.2) ∘ polarMap2 := by
    ext y; exact ekOmega_eq_ekPolarOmega M a_W y.1 y.2
  have hX_pos : 0 < ekErnstX M p.1 p.2 := ekErnstX_pos hM hp p.2
  have hX_ne : ekErnstX M p.1 p.2 ≠ 0 := ne_of_gt hX_pos
  have hu_cd2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => ekPolarU M a_W q.1 q.2) polarCone2 :=
    (contDiffOn_ekPolarU hM a_W).of_le (by simp)
  have hom_cd2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => ekPolarOmega M a_W q.1 q.2) polarCone2 :=
    (contDiffOn_ekPolarOmega hM a_W).of_le (by simp)
  obtain ⟨hu0, hu1⟩ := polarMap2_chain_first hu_cd2 hp
  obtain ⟨hom0, hom1⟩ := polarMap2_chain_first hom_cd2 hp
  let q := polarMap2 p
  have hq : q ∈ polarCone2 := polarMap2_mem_polarCone2 hp
  obtain ⟨hr_pos, hle_r, hrz_pos⟩ := polarCone2_pos hq
  have hr_ne : q.1 ≠ 0 := ne_of_gt hr_pos
  have hN_ne : ekPolarNum M q.1 q.2 ≠ 0 := ne_of_gt (ekPolarNum_pos hM hle_r)
  have hS_ne : ekPolarSig2 M q.1 q.2 ≠ 0 := ne_of_gt (ekPolarSig2_pos hM hr_pos q.2)
  have hρ2 : p.1 ^ 2 = q.1 ^ 2 - q.2 ^ 2 := by
    dsimp [q, polarMap2]; linarith [ekWeylR0_sq (ρ := p.1) (z := p.2)]
  obtain ⟨hpu0, hpu1⟩ := pderiv2_ekPolarU_eval hM a_W hq
  obtain ⟨hpom0, hpom1⟩ := pderiv2_ekPolarOmega_eval hM a_W hq
  rw [hu_eq, hom_eq, hu0, hu1, hom0, hom1, ekErnstX_eq_ekPolarX]
  change p.1 * ((p.1 / q.1) * pderiv2_0 (fun y => ekPolarU M a_W y.1 y.2) q) /
        (ekPolarX M q.1 q.2) ^ 2 =
      (p.2 / q.1) * pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q +
        pderiv2_1 (fun y => ekPolarOmega M a_W y.1 y.2) q ∧
    p.1 * ((p.2 / q.1) * pderiv2_0 (fun y => ekPolarU M a_W y.1 y.2) q +
        pderiv2_1 (fun y => ekPolarU M a_W y.1 y.2) q) /
        (ekPolarX M q.1 q.2) ^ 2 =
      -((p.1 / q.1) * pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q)
  have hp2_eq : p.2 = q.2 := rfl
  rw [hp2_eq]
  have hmul_p1 : ∀ K : ℝ, p.1 * ((p.1 / q.1) * K) = ((q.1 ^ 2 - q.2 ^ 2) / q.1) * K := fun K => by
    have : p.1 * ((p.1 / q.1) * K) = (p.1 ^ 2 / q.1) * K := by ring
    rw [this, hρ2]
  rw [hmul_p1, hpu0, hpu1, hpom0, hpom1]
  unfold ekPolarX
  have hrz_ne : q.1 ^ 2 - q.2 ^ 2 ≠ 0 := ne_of_gt hrz_pos
  constructor
  · field_simp [hr_ne, hN_ne, hS_ne, hrz_ne]
    unfold ekPolarNum ekPolarSig2
    ring
  · field_simp [hr_ne, hN_ne, hS_ne, hrz_ne]
    unfold ekPolarNum ekPolarSig2
    ring

/-- **Flat-Weyl Twist Conservation for `(ekErnstX, ekErnstU)`**:
`∂_ρ (ρ * ∂_ρ u_EK / X_EK²) + ∂_z (ρ * ∂_z u_EK / X_EK²) = 0` on `weylHalfPlane`. -/
theorem ekErnst_twist_div_zero {M : ℝ} (hM : 0 < M) (a_W : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    pderiv2_0 (fun y => y.1 * pderiv2_0 (fun w => ekErnstU M a_W w.1 w.2) y /
        (ekErnstX M y.1 y.2) ^ 2) p +
      pderiv2_1 (fun y => y.1 * pderiv2_1 (fun w => ekErnstU M a_W w.1 w.2) y /
        (ekErnstX M y.1 y.2) ^ 2) p = 0 := by
  have hev0 : (fun y : ℝ × ℝ => y.1 * pderiv2_0 (fun w => ekErnstU M a_W w.1 w.2) y /
      (ekErnstX M y.1 y.2) ^ 2) =ᶠ[𝓝 p]
      fun y => pderiv2_1 (fun w => ekOmega M a_W w.1 w.2) y := by
    filter_upwards [isOpen_weylHalfPlane.mem_nhds hp] with y hy
    exact (ekErnst_cauchy_riemann hM a_W hy).1
  have hev1 : (fun y : ℝ × ℝ => y.1 * pderiv2_1 (fun w => ekErnstU M a_W w.1 w.2) y /
      (ekErnstX M y.1 y.2) ^ 2) =ᶠ[𝓝 p]
      fun y => -pderiv2_0 (fun w => ekOmega M a_W w.1 w.2) y := by
    filter_upwards [isOpen_weylHalfPlane.mem_nhds hp] with y hy
    exact (ekErnst_cauchy_riemann hM a_W hy).2
  have hc0 := directional_congr ((1 : ℝ), (0 : ℝ)) hev0
  have hc1 := directional_congr ((0 : ℝ), (1 : ℝ)) hev1
  change pderiv2_0 _ p = pderiv2_0 (pderiv2_1 (fun w => ekOmega M a_W w.1 w.2)) p at hc0
  change pderiv2_1 _ p = pderiv2_1 (fun y => -pderiv2_0 (fun w => ekOmega M a_W w.1 w.2) y) p at hc1
  rw [hc0, hc1]
  have hom_ca : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => ekOmega M a_W w.1 w.2) p :=
    ((contDiffOn_ekOmega hM a_W).contDiffAt (isOpen_weylHalfPlane.mem_nhds hp)).of_le (by simp)
  have hd_neg : pderiv2_1 (fun y => -pderiv2_0 (fun w => ekOmega M a_W w.1 w.2) y) p =
      -pderiv2_1 (pderiv2_0 (fun w => ekOmega M a_W w.1 w.2)) p := by
    unfold pderiv2_1 directional
    rw [fderiv_fun_neg]; simp
  rw [hd_neg, pderiv2_comm hom_ca, add_neg_cancel]

private def ekPolarXNum (M r z : ℝ) : ℝ :=
  (r ^ 2 - z ^ 2) * ekPolarNum M r z

private def ekPolarXNum_r (M r z : ℝ) : ℝ :=
  2 * r * ekPolarNum M r z +
    (r ^ 2 - z ^ 2) * (4 * ((M + r) ^ 2 + M ^ 2) * (M + r) - 2 * M ^ 2 * r)

private def ekPolarXNum_z (M r z : ℝ) : ℝ :=
  -(2 * z) * ekPolarNum M r z + (r ^ 2 - z ^ 2) * (2 * M ^ 2 * z)

private def ekPolarXNum_rr (M r z : ℝ) : ℝ :=
  2 * ekPolarNum M r z +
    4 * r * (4 * ((M + r) ^ 2 + M ^ 2) * (M + r) - 2 * M ^ 2 * r) +
    (r ^ 2 - z ^ 2) * (8 * (M + r) ^ 2 + 4 * ((M + r) ^ 2 + M ^ 2) - 2 * M ^ 2)

private def ekPolarXNum_rz (M r z : ℝ) : ℝ :=
  -(2 * z) * (4 * ((M + r) ^ 2 + M ^ 2) * (M + r) - 2 * M ^ 2 * r) +
    4 * M ^ 2 * r * z

private def ekPolarXNum_zz (M r z : ℝ) : ℝ :=
  -2 * ekPolarNum M r z - 8 * M ^ 2 * z ^ 2 + 2 * M ^ 2 * (r ^ 2 - z ^ 2)

private def ekPolarSig2_r (M r : ℝ) : ℝ :=
  2 * r * (M + r) ^ 2 + 2 * r ^ 2 * (M + r)

private def ekPolarSig2_z (M z : ℝ) : ℝ :=
  2 * M ^ 2 * z

private def ekPolarSig2_rr (M r : ℝ) : ℝ :=
  2 * (M + r) ^ 2 + 8 * r * (M + r) + 2 * r ^ 2

private lemma hasDerivAt_ekPolarXNum_Sig2 (M r z : ℝ) :
    HasDerivAt (fun s => ekPolarXNum M s z) (ekPolarXNum_r M r z) r ∧
    HasDerivAt (fun t => ekPolarXNum M r t) (ekPolarXNum_z M r z) z ∧
    HasDerivAt (fun s => ekPolarXNum_r M s z) (ekPolarXNum_rr M r z) r ∧
    HasDerivAt (fun s => ekPolarXNum_z M s z) (ekPolarXNum_rz M r z) r ∧
    HasDerivAt (fun t => ekPolarXNum_z M r t) (ekPolarXNum_zz M r z) z ∧
    HasDerivAt (fun s => ekPolarSig2 M s z) (ekPolarSig2_r M r) r ∧
    HasDerivAt (fun t => ekPolarSig2 M r t) (ekPolarSig2_z M z) z ∧
    HasDerivAt (fun s => ekPolarSig2_r M s) (ekPolarSig2_rr M r) r ∧
    HasDerivAt (fun t => ekPolarSig2_z M t) (2 * M ^ 2) z := by
  have hNr : ∀ s, HasDerivAt (fun u => ekPolarNum M u z)
      (4 * ((M + s) ^ 2 + M ^ 2) * (M + s) - 2 * M ^ 2 * s) s := fun s => by
    unfold ekPolarNum
    have h1 : HasDerivAt (fun u : ℝ => (M + u) ^ 2 + M ^ 2) (2 * (M + s)) s := by
      simpa using (((hasDerivAt_id' s).const_add M).fun_pow 2).add_const (M ^ 2)
    have h2 : HasDerivAt (fun u : ℝ => ((M + u) ^ 2 + M ^ 2) ^ 2)
        (4 * ((M + s) ^ 2 + M ^ 2) * (M + s)) s :=
      (h1.fun_pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ => M ^ 2 * (u ^ 2 - z ^ 2)) (2 * M ^ 2 * s) s :=
      (((hasDerivAt_pow 2 s).sub_const (z ^ 2)).const_mul (M ^ 2)).congr_deriv (by ring)
    exact h2.fun_sub h3
  have hNz : ∀ t, HasDerivAt (fun v => ekPolarNum M r v) (2 * M ^ 2 * t) t := fun t => by
    unfold ekPolarNum
    have h1 : HasDerivAt (fun v : ℝ => M ^ 2 * (r ^ 2 - v ^ 2)) (-(2 * M ^ 2 * t)) t :=
      (((hasDerivAt_pow 2 t).const_sub (r ^ 2)).const_mul (M ^ 2)).congr_deriv (by ring)
    exact (h1.const_sub (((M + r) ^ 2 + M ^ 2) ^ 2)).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ekPolarXNum ekPolarXNum_r
    exact (((hasDerivAt_pow 2 r).sub_const (z ^ 2)).fun_mul (hNr r)).congr_deriv (by ring)
  · unfold ekPolarXNum ekPolarXNum_z
    exact (((hasDerivAt_pow 2 z).const_sub (r ^ 2)).fun_mul (hNz z)).congr_deriv (by ring)
  · unfold ekPolarXNum_r ekPolarXNum_rr
    have hd_dNr : HasDerivAt (fun s : ℝ => 4 * ((M + s) ^ 2 + M ^ 2) * (M + s) - 2 * M ^ 2 * s)
        (8 * (M + r) ^ 2 + 4 * ((M + r) ^ 2 + M ^ 2) - 2 * M ^ 2) r := by
      have ha : HasDerivAt (fun s : ℝ => 4 * ((M + s) ^ 2 + M ^ 2)) (8 * (M + r)) r :=
        (((((hasDerivAt_id' r).const_add M).fun_pow 2).add_const (M ^ 2)).const_mul 4).congr_deriv
          (by ring)
      have hb := ha.fun_mul ((hasDerivAt_id' r).const_add M)
      have hc : HasDerivAt (fun s : ℝ => 2 * M ^ 2 * s) (2 * M ^ 2) r := by
        simpa using (hasDerivAt_id' r).const_mul (2 * M ^ 2)
      exact (hb.fun_sub hc).congr_deriv (by ring)
    have h1 := ((hasDerivAt_id' r).const_mul 2).fun_mul (hNr r)
    have h2 := ((hasDerivAt_pow 2 r).sub_const (z ^ 2)).fun_mul hd_dNr
    exact (h1.fun_add h2).congr_deriv (by ring)
  · unfold ekPolarXNum_z ekPolarXNum_rz
    have h1 := (hNr r).const_mul (-(2 * z))
    have h2 := ((hasDerivAt_pow 2 r).sub_const (z ^ 2)).mul_const (2 * M ^ 2 * z)
    exact (h1.fun_add h2).congr_deriv (by ring)
  · unfold ekPolarXNum_z ekPolarXNum_zz
    have h1 := (((hasDerivAt_id' z).const_mul 2).fun_neg).fun_mul (hNz z)
    have h2 := ((hasDerivAt_pow 2 z).const_sub (r ^ 2)).fun_mul
      ((hasDerivAt_id' z).const_mul (2 * M ^ 2))
    exact (h1.fun_add h2).congr_deriv (by ring)
  · unfold ekPolarSig2 ekPolarSig2_r
    exact (((hasDerivAt_pow 2 r).fun_mul (((hasDerivAt_id' r).const_add M).fun_pow 2)).add_const
      (M ^ 2 * z ^ 2)).congr_deriv (by ring)
  · unfold ekPolarSig2 ekPolarSig2_z
    exact (((hasDerivAt_pow 2 z).const_mul (M ^ 2)).const_add
      (r ^ 2 * (M + r) ^ 2)).congr_deriv (by ring)
  · unfold ekPolarSig2_r ekPolarSig2_rr
    have h1 := ((hasDerivAt_id' r).const_mul 2).fun_mul (((hasDerivAt_id' r).const_add M).fun_pow 2)
    have h2 := ((hasDerivAt_pow 2 r).const_mul 2).fun_mul ((hasDerivAt_id' r).const_add M)
    exact (h1.fun_add h2).congr_deriv (by ring)
  · unfold ekPolarSig2_z
    simpa using (hasDerivAt_id' z).const_mul (2 * M ^ 2)

private lemma pderiv2_ekPolarX_jets {M : ℝ} (hM : 0 < M)
    {q : ℝ × ℝ} (hq : q ∈ polarCone2) :
    let r := q.1
    let z := q.2
    let A := ekPolarXNum M r z
    let Ar := ekPolarXNum_r M r z
    let Az := ekPolarXNum_z M r z
    let Arr := ekPolarXNum_rr M r z
    let Arz := ekPolarXNum_rz M r z
    let Azz := ekPolarXNum_zz M r z
    let S := ekPolarSig2 M r z
    let Sr := ekPolarSig2_r M r
    let Sz := ekPolarSig2_z M z
    let Srr := ekPolarSig2_rr M r
    pderiv2_0 (fun y => ekPolarX M y.1 y.2) q = (Ar * S - A * Sr) / S ^ 2 ∧
    pderiv2_1 (fun y => ekPolarX M y.1 y.2) q = (Az * S - A * Sz) / S ^ 2 ∧
    pderiv2_0 (pderiv2_0 (fun y => ekPolarX M y.1 y.2)) q =
      ((Arr * S - A * Srr) * S - 2 * (Ar * S - A * Sr) * Sr) / S ^ 3 ∧
    pderiv2_0 (pderiv2_1 (fun y => ekPolarX M y.1 y.2)) q =
      ((Arz * S + Az * Sr - Ar * Sz) * S - 2 * (Az * S - A * Sz) * Sr) / S ^ 3 ∧
    pderiv2_1 (pderiv2_1 (fun y => ekPolarX M y.1 y.2)) q =
      ((Azz * S - A * (2 * M ^ 2)) * S - 2 * (Az * S - A * Sz) * Sz) / S ^ 3 := by
  intro r z A Ar Az Arr Arz Azz S Sr Sz Srr
  have hcd_X := contDiffOn_ekPolarX hM
  have h1_all : ∀ w ∈ polarCone2,
      pderiv2_0 (fun y => ekPolarX M y.1 y.2) w =
        (ekPolarXNum_r M w.1 w.2 * ekPolarSig2 M w.1 w.2 -
          ekPolarXNum M w.1 w.2 * ekPolarSig2_r M w.1) / (ekPolarSig2 M w.1 w.2) ^ 2 ∧
      pderiv2_1 (fun y => ekPolarX M y.1 y.2) w =
        (ekPolarXNum_z M w.1 w.2 * ekPolarSig2 M w.1 w.2 -
          ekPolarXNum M w.1 w.2 * ekPolarSig2_z M w.2) / (ekPolarSig2 M w.1 w.2) ^ 2 := by
    intro w hw
    have hSw_ne : ekPolarSig2 M w.1 w.2 ≠ 0 :=
      ne_of_gt (ekPolarSig2_pos hM (polarCone2_pos hw).1 w.2)
    have hd_w : DifferentiableAt ℝ (fun y : ℝ × ℝ => ekPolarX M y.1 y.2) w :=
      ((hcd_X.contDiffAt (isOpen_polarCone2.mem_nhds hw)).of_le (by simp)).differentiableAt
        one_ne_zero
    obtain ⟨hAr, hAz, _, _, _, hSr, hSz, _, _⟩ := hasDerivAt_ekPolarXNum_Sig2 M w.1 w.2
    constructor
    · rw [pderiv2_0_eq_deriv _ w hd_w]
      exact (hAr.fun_div hSr hSw_ne).deriv
    · rw [pderiv2_1_eq_deriv _ w hd_w]
      exact (hAz.fun_div hSz hSw_ne).deriv
  obtain ⟨hf0, hf1⟩ := h1_all q hq
  have hS_ne : S ≠ 0 := ne_of_gt (ekPolarSig2_pos hM (polarCone2_pos hq).1 z)
  have hS2_ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
  obtain ⟨hAr, hAz, hArr, hArz, hAzz, hSr, hSz, hSrr, hSzz⟩ := hasDerivAt_ekPolarXNum_Sig2 M r z
  have hX_ca2 : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => ekPolarX M y.1 y.2) q :=
    (hcd_X.contDiffAt (isOpen_polarCone2.mem_nhds hq)).of_le (by simp)
  have hd_p0 : DifferentiableAt ℝ (pderiv2_0 (fun y => ekPolarX M y.1 y.2)) q :=
    (directional_contDiffAt (n := 2) ((1 : ℝ), (0 : ℝ)) hX_ca2).differentiableAt (by decide)
  have hd_p1 : DifferentiableAt ℝ (pderiv2_1 (fun y => ekPolarX M y.1 y.2)) q :=
    (directional_contDiffAt (n := 2) ((0 : ℝ), (1 : ℝ)) hX_ca2).differentiableAt (by decide)
  refine ⟨hf0, hf1, ?_, ?_, ?_⟩
  · rw [pderiv2_0_eq_deriv _ q hd_p0]
    have hev : (fun s : ℝ => pderiv2_0 (fun y => ekPolarX M y.1 y.2) (s, z)) =ᶠ[𝓝 r]
        fun s : ℝ => (ekPolarXNum_r M s z * ekPolarSig2 M s z -
          ekPolarXNum M s z * ekPolarSig2_r M s) / (ekPolarSig2 M s z) ^ 2 := by
      have hmem : {s : ℝ | (s, z) ∈ polarCone2} ∈ 𝓝 r :=
        (isOpen_polarCone2.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
      filter_upwards [hmem] with s hs using (h1_all (s, z) hs).1
    rw [hev.deriv_eq]
    have hnum_hd := (hArr.fun_mul hSr).fun_sub (hAr.fun_mul hSrr)
    have hden_hd : HasDerivAt (fun s : ℝ => (ekPolarSig2 M s z) ^ 2) (2 * S * Sr) r :=
      (hSr.fun_pow 2).congr_deriv (by dsimp [S]; ring)
    rw [(hnum_hd.fun_div hden_hd hS2_ne).deriv]
    dsimp [A, Ar, Arr, S, Sr, Srr]
    field_simp [hS_ne]; ring
  · rw [pderiv2_0_eq_deriv _ q hd_p1]
    have hev : (fun s : ℝ => pderiv2_1 (fun y => ekPolarX M y.1 y.2) (s, z)) =ᶠ[𝓝 r]
        fun s : ℝ => (ekPolarXNum_z M s z * ekPolarSig2 M s z -
          ekPolarXNum M s z * ekPolarSig2_z M z) / (ekPolarSig2 M s z) ^ 2 := by
      have hmem : {s : ℝ | (s, z) ∈ polarCone2} ∈ 𝓝 r :=
        (isOpen_polarCone2.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
      filter_upwards [hmem] with s hs using (h1_all (s, z) hs).2
    rw [hev.deriv_eq]
    have hnum_hd := (hArz.fun_mul hSr).fun_sub (hAr.mul_const Sz)
    have hden_hd : HasDerivAt (fun s : ℝ => (ekPolarSig2 M s z) ^ 2) (2 * S * Sr) r :=
      (hSr.fun_pow 2).congr_deriv (by dsimp [S]; ring)
    rw [(hnum_hd.fun_div hden_hd hS2_ne).deriv]
    dsimp [A, Ar, Az, Arz, S, Sr, Sz]
    field_simp [hS_ne]
  · rw [pderiv2_1_eq_deriv _ q hd_p1]
    have hev : (fun t : ℝ => pderiv2_1 (fun y => ekPolarX M y.1 y.2) (r, t)) =ᶠ[𝓝 z]
        fun t : ℝ => (ekPolarXNum_z M r t * ekPolarSig2 M r t -
          ekPolarXNum M r t * ekPolarSig2_z M t) / (ekPolarSig2 M r t) ^ 2 := by
      have hmem : {t : ℝ | (r, t) ∈ polarCone2} ∈ 𝓝 z :=
        (isOpen_polarCone2.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
      filter_upwards [hmem] with t ht using (h1_all (r, t) ht).2
    rw [hev.deriv_eq]
    have hnum_hd := (hAzz.fun_mul hSz).fun_sub (hAz.fun_mul hSzz)
    have hden_hd : HasDerivAt (fun t : ℝ => (ekPolarSig2 M r t) ^ 2) (2 * S * Sz) z :=
      (hSz.fun_pow 2).congr_deriv (by dsimp [S]; ring)
    rw [(hnum_hd.fun_div hden_hd hS2_ne).deriv]
    dsimp [A, Az, Azz, S, Sz]
    field_simp [hS_ne]; ring

/-- **Flat-Weyl Scalar Norm Ernst Equation for `(ekErnstX, ekErnstU)`** (`a_W² = M²`, `M > 0`):
`X_EK * (∂_ρ (ρ * ∂_ρ X_EK) + ρ * ∂_z² X_EK) - ρ * ((∂_ρ X_EK)² + (∂_z X_EK)²) +
 ρ * ((∂_ρ u_EK)² + (∂_z u_EK)²) = 0` on `weylHalfPlane`. -/
theorem ekErnst_norm_eq_zero {M a_W : ℝ} (hM : 0 < M) (ha_W_sq : a_W ^ 2 = M ^ 2)
    {p : ℝ × ℝ} (hp : p ∈ weylHalfPlane) :
    ekErnstX M p.1 p.2 *
        (pderiv2_0 (fun y => y.1 * pderiv2_0 (fun w => ekErnstX M w.1 w.2) y) p +
         p.1 * pderiv2_1 (pderiv2_1 (fun w => ekErnstX M w.1 w.2)) p) -
      p.1 * ((pderiv2_0 (fun w => ekErnstX M w.1 w.2) p) ^ 2 +
             (pderiv2_1 (fun w => ekErnstX M w.1 w.2) p) ^ 2) +
      p.1 * ((pderiv2_0 (fun w => ekErnstU M a_W w.1 w.2) p) ^ 2 +
             (pderiv2_1 (fun w => ekErnstU M a_W w.1 w.2) p) ^ 2) = 0 := by
  have hX_eq : (fun w : ℝ × ℝ => ekErnstX M w.1 w.2) =
      (fun q : ℝ × ℝ => ekPolarX M q.1 q.2) ∘ polarMap2 := by
    ext w; exact ekErnstX_eq_ekPolarX M w.1 w.2
  have hom_eq : (fun w : ℝ × ℝ => ekOmega M a_W w.1 w.2) =
      (fun q : ℝ × ℝ => ekPolarOmega M a_W q.1 q.2) ∘ polarMap2 := by
    ext w; exact ekOmega_eq_ekPolarOmega M a_W w.1 w.2
  have hρ_pos : 0 < p.1 := hp
  have hρ_ne : p.1 ≠ 0 := ne_of_gt hρ_pos
  obtain ⟨hcr0, hcr1⟩ := ekErnst_cauchy_riemann hM a_W hp
  have hX2_ne : (ekErnstX M p.1 p.2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (ekErnstX_pos hM hρ_pos p.2))
  have hu0_eq : pderiv2_0 (fun w => ekErnstU M a_W w.1 w.2) p =
      (ekErnstX M p.1 p.2) ^ 2 * pderiv2_1 (fun w => ekOmega M a_W w.1 w.2) p / p.1 := by
    rw [eq_div_iff hρ_ne]
    have h1 := (div_eq_iff hX2_ne).mp hcr0
    linarith
  have hu1_eq : pderiv2_1 (fun w => ekErnstU M a_W w.1 w.2) p =
      -((ekErnstX M p.1 p.2) ^ 2 * pderiv2_0 (fun w => ekOmega M a_W w.1 w.2) p / p.1) := by
    have h1 := (div_eq_iff hX2_ne).mp hcr1
    apply mul_left_cancel₀ hρ_ne
    field_simp [hρ_ne]
    linarith
  have hu_grad :
      p.1 * ((pderiv2_0 (fun w => ekErnstU M a_W w.1 w.2) p) ^ 2 +
             (pderiv2_1 (fun w => ekErnstU M a_W w.1 w.2) p) ^ 2) =
      ((ekErnstX M p.1 p.2) ^ 4 / p.1) *
        ((pderiv2_0 (fun w => ekOmega M a_W w.1 w.2) p) ^ 2 +
         (pderiv2_1 (fun w => ekOmega M a_W w.1 w.2) p) ^ 2) := by
    rw [hu0_eq, hu1_eq]; field_simp [hρ_ne]; ring
  rw [hu_grad]
  have hX_cd2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => ekPolarX M q.1 q.2) polarCone2 :=
    (contDiffOn_ekPolarX hM).of_le (by simp)
  have hom_cd2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => ekPolarOmega M a_W q.1 q.2) polarCone2 :=
    (contDiffOn_ekPolarOmega hM a_W).of_le (by simp)
  have hlap := polarMap2_chain_weighted_lap hX_cd2 hp
  have hgX := polarMap2_chain_grad_sq hX_cd2 hp
  have hgom := polarMap2_chain_grad_sq hom_cd2 hp
  rw [← hX_eq] at hlap hgX
  rw [← hom_eq] at hgom
  rw [hlap, hgX, hgom, ekErnstX_eq_ekPolarX]
  let q := polarMap2 p
  have hq : q ∈ polarCone2 := polarMap2_mem_polarCone2 hp
  obtain ⟨hr_pos, hle_r, hrz_pos⟩ := polarCone2_pos hq
  have hr_ne : q.1 ≠ 0 := ne_of_gt hr_pos
  have hN_ne : ekPolarNum M q.1 q.2 ≠ 0 := ne_of_gt (ekPolarNum_pos hM hle_r)
  have hS_ne : ekPolarSig2 M q.1 q.2 ≠ 0 := ne_of_gt (ekPolarSig2_pos hM hr_pos q.2)
  have hrz_ne : q.1 ^ 2 - q.2 ^ 2 ≠ 0 := ne_of_gt hrz_pos
  have hρ2 : p.1 ^ 2 = q.1 ^ 2 - q.2 ^ 2 := by
    dsimp [q, polarMap2]; linarith [ekWeylR0_sq (ρ := p.1) (z := p.2)]
  obtain ⟨hXr, hXz, hXrr, hXrz, hXzz⟩ := pderiv2_ekPolarX_jets hM hq
  obtain ⟨homr, homz⟩ := pderiv2_ekPolarOmega_eval hM a_W hq
  change ekPolarX M q.1 q.2 *
      (p.1 * (pderiv2_0 (pderiv2_0 (fun y => ekPolarX M y.1 y.2)) q +
              (2 / q.1) * pderiv2_0 (fun y => ekPolarX M y.1 y.2) q +
              (2 * q.2 / q.1) * pderiv2_0 (pderiv2_1 (fun y => ekPolarX M y.1 y.2)) q +
              pderiv2_1 (pderiv2_1 (fun y => ekPolarX M y.1 y.2)) q)) -
    p.1 * ((pderiv2_0 (fun y => ekPolarX M y.1 y.2) q) ^ 2 +
           (2 * q.2 / q.1) * pderiv2_0 (fun y => ekPolarX M y.1 y.2) q *
             pderiv2_1 (fun y => ekPolarX M y.1 y.2) q +
           (pderiv2_1 (fun y => ekPolarX M y.1 y.2) q) ^ 2) +
    ((ekPolarX M q.1 q.2) ^ 4 / p.1) *
      ((pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q) ^ 2 +
       (2 * q.2 / q.1) * pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q *
         pderiv2_1 (fun y => ekPolarOmega M a_W y.1 y.2) q +
       (pderiv2_1 (fun y => ekPolarOmega M a_W y.1 y.2) q) ^ 2) = 0
  have hfac_p1 :
      (ekPolarX M q.1 q.2) ^ 4 / p.1 = p.1 * ((ekPolarX M q.1 q.2) ^ 4 / (q.1 ^ 2 - q.2 ^ 2)) := by
    rw [← hρ2]; field_simp [hρ_ne]
  have hom_sq :
      (pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q) ^ 2 +
       (2 * q.2 / q.1) * pderiv2_0 (fun y => ekPolarOmega M a_W y.1 y.2) q *
         pderiv2_1 (fun y => ekPolarOmega M a_W y.1 y.2) q +
       (pderiv2_1 (fun y => ekPolarOmega M a_W y.1 y.2) q) ^ 2 =
      a_W ^ 2 *
        (((2 * M * ekPolarNum M q.1 q.2 -
            2 * M * (M + q.1) * (4 * ((M + q.1) ^ 2 + M ^ 2) * (M + q.1) - 2 * M ^ 2 * q.1)) /
            (ekPolarNum M q.1 q.2) ^ 2) ^ 2 +
         (2 * q.2 / q.1) *
           ((2 * M * ekPolarNum M q.1 q.2 -
              2 * M * (M + q.1) * (4 * ((M + q.1) ^ 2 + M ^ 2) * (M + q.1) - 2 * M ^ 2 * q.1)) /
              (ekPolarNum M q.1 q.2) ^ 2) *
           (-(2 * M * (M + q.1) * (2 * M ^ 2 * q.2)) / (ekPolarNum M q.1 q.2) ^ 2) +
         (-(2 * M * (M + q.1) * (2 * M ^ 2 * q.2)) / (ekPolarNum M q.1 q.2) ^ 2) ^ 2) := by
    rw [homr, homz]; ring
  rw [hfac_p1, hom_sq, ha_W_sq, hXr, hXz, hXrr, hXrz, hXzz]
  unfold ekPolarX
  field_simp [hr_ne, hN_ne, hS_ne, hrz_ne]
  unfold ekPolarXNum ekPolarXNum_r ekPolarXNum_z ekPolarXNum_rr ekPolarXNum_rz ekPolarXNum_zz
    ekPolarNum ekPolarSig2 ekPolarSig2_r ekPolarSig2_z ekPolarSig2_rr
  ring

/-! ### 2. Critical-Point-Free 4-Direction Covariant 2D Mazur Subharmonicity -/

/-! ### 2a. Four-direction positive-weight decomposition of symmetric `2 × 2` elliptic tensors -/

/-- Four fixed planar directions `e_0 = (1, 0)`, `e_1 = (0, 1)`, `e_2 = (1, 1)`, `e_3 = (1, -1)`. -/
def e_four : Fin 4 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, -1)

/-- Four smooth weights decomposing a symmetric `2 × 2` elliptic tensor `(A_11, A_12, A_22)` near a
point where `(A_11, A_12, A_22) = (ρ₀, 0, ρ₀)` (`ρ₀ > 0`) into strictly positive directional
weights along `e_four`. -/
def w_four (ρ₀ : ℝ) (A_11 A_12 A_22 : ℝ × ℝ → ℝ) : Fin 4 → (ℝ × ℝ) → ℝ
  | 0 => fun p => A_11 p - (1 / 2 : ℝ) * ρ₀
  | 1 => fun p => A_22 p - (1 / 2 : ℝ) * ρ₀
  | 2 => fun p => (1 / 4 : ℝ) * ρ₀ + (1 / 2 : ℝ) * A_12 p
  | 3 => fun p => (1 / 4 : ℝ) * ρ₀ - (1 / 2 : ℝ) * A_12 p

lemma directional_e_four_eq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    directional (e_four 0) f p = pderiv2_0 f p ∧
    directional (e_four 1) f p = pderiv2_1 f p ∧
    directional (e_four 2) f p = pderiv2_0 f p + pderiv2_1 f p ∧
    directional (e_four 3) f p = pderiv2_0 f p - pderiv2_1 f p := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold directional e_four
    rw [fderiv_apply_prod2 ((1 : ℝ), (1 : ℝ))]
    ring
  · unfold directional e_four
    rw [fderiv_apply_prod2 ((1 : ℝ), (-1 : ℝ))]
    ring

lemma w_four_quad_grad_eq (ρ₀ : ℝ) (A_11 A_12 A_22 f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (∑ i : Fin 4, w_four ρ₀ A_11 A_12 A_22 i p * (directional (e_four i) f p) ^ 2) =
      A_11 p * (pderiv2_0 f p) ^ 2 +
      2 * A_12 p * pderiv2_0 f p * pderiv2_1 f p +
      A_22 p * (pderiv2_1 f p) ^ 2 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := directional_e_four_eq f p
  simp only [Fin.sum_univ_four, Fin.isValue, hd0, hd1, hd2, hd3, w_four]
  ring

/-- Master divergence identity identifying the 4-direction `weightedDivergence` of a scalar-multiplied
gradient `m * D_{e_i} g` with the coordinate divergence `∂_0(m (A_11 ∂_0 g + A_12 ∂_1 g)) +
∂_1(m (A_12 ∂_0 g + A_22 ∂_1 g))`. -/
lemma weightedDivergence_e_four_mul_grad_eq
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ρ₀ : ℝ)
    {A_11 A_12 A_22 m g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ U)
    (hA11 : DifferentiableAt ℝ A_11 p)
    (hA12 : DifferentiableAt ℝ A_12 p)
    (hA22 : DifferentiableAt ℝ A_22 p)
    (hm : DifferentiableAt ℝ m p)
    (hg : ContDiffOn ℝ 2 g U) :
    weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22)
        (fun i y => m y * directional (e_four i) g y) p =
      pderiv2_0 (fun y => m y * (A_11 y * pderiv2_0 g y + A_12 y * pderiv2_1 g y)) p +
      pderiv2_1 (fun y => m y * (A_12 y * pderiv2_0 g y + A_22 y * pderiv2_1 g y)) p := by
  have hg_ca : ContDiffAt ℝ 2 g p := hg.contDiffAt (hU.mem_nhds hp)
  have hg0_d : DifferentiableAt ℝ (pderiv2_0 g) p :=
    (directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ)) hg_ca).differentiableAt one_ne_zero
  have hg1_d : DifferentiableAt ℝ (pderiv2_1 g) p :=
    (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ)) hg_ca).differentiableAt one_ne_zero
  have hw0_d : DifferentiableAt ℝ (w_four ρ₀ A_11 A_12 A_22 0) p :=
    hA11.fun_sub (differentiableAt_const _)
  have hw1_d : DifferentiableAt ℝ (w_four ρ₀ A_11 A_12 A_22 1) p :=
    hA22.fun_sub (differentiableAt_const _)
  have hw2_d : DifferentiableAt ℝ (w_four ρ₀ A_11 A_12 A_22 2) p :=
    (differentiableAt_const _).fun_add ((differentiableAt_const _).fun_mul hA12)
  have hw3_d : DifferentiableAt ℝ (w_four ρ₀ A_11 A_12 A_22 3) p :=
    (differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_mul hA12)
  have hde : ∀ y,
      directional (e_four 0) g y = pderiv2_0 g y ∧
      directional (e_four 1) g y = pderiv2_1 g y ∧
      directional (e_four 2) g y = pderiv2_0 g y + pderiv2_1 g y ∧
      directional (e_four 3) g y = pderiv2_0 g y - pderiv2_1 g y :=
    fun y => directional_e_four_eq g y
  unfold weightedDivergence
  simp only [Fin.sum_univ_four, Fin.isValue, smul_eq_mul]
  have hfn0 : (fun y => w_four ρ₀ A_11 A_12 A_22 0 y * (m y * directional (e_four 0) g y)) =
      fun y => (w_four ρ₀ A_11 A_12 A_22 0 y * m y) * pderiv2_0 g y := by
    ext y; rw [(hde y).1]; ring
  have hfn1 : (fun y => w_four ρ₀ A_11 A_12 A_22 1 y * (m y * directional (e_four 1) g y)) =
      fun y => (w_four ρ₀ A_11 A_12 A_22 1 y * m y) * pderiv2_1 g y := by
    ext y; rw [(hde y).2.1]; ring
  have hfn2 : (fun y => w_four ρ₀ A_11 A_12 A_22 2 y * (m y * directional (e_four 2) g y)) =
      fun y => (w_four ρ₀ A_11 A_12 A_22 2 y * m y) * (pderiv2_0 g y + pderiv2_1 g y) := by
    ext y; rw [(hde y).2.2.1]; ring
  have hfn3 : (fun y => w_four ρ₀ A_11 A_12 A_22 3 y * (m y * directional (e_four 3) g y)) =
      fun y => (w_four ρ₀ A_11 A_12 A_22 3 y * m y) * (pderiv2_0 g y - pderiv2_1 g y) := by
    ext y; rw [(hde y).2.2.2]; ring
  rw [hfn0, hfn1, hfn2, hfn3]
  rw [directional_mul_real (e_four 0) (hw0_d.fun_mul hm) hg0_d,
      directional_mul_real (e_four 0) hw0_d hm,
      directional_mul_real (e_four 1) (hw1_d.fun_mul hm) hg1_d,
      directional_mul_real (e_four 1) hw1_d hm,
      directional_mul_real (e_four 2) (hw2_d.fun_mul hm) (hg0_d.fun_add hg1_d),
      directional_mul_real (e_four 2) hw2_d hm,
      directional_add_real (e_four 2) hg0_d hg1_d,
      directional_mul_real (e_four 3) (hw3_d.fun_mul hm) (hg0_d.fun_sub hg1_d),
      directional_mul_real (e_four 3) hw3_d hm,
      directional_sub_real (e_four 3) hg0_d hg1_d]
  have hd_w0 : directional (e_four 0) (w_four ρ₀ A_11 A_12 A_22 0) p = pderiv2_0 A_11 p := by
    change directional (e_four 0) (fun y => A_11 y - (1 / 2 : ℝ) * ρ₀) p = _
    rw [directional_sub_real (e_four 0) hA11 (differentiableAt_const _), directional_const,
      sub_zero]; rfl
  have hd_w1 : directional (e_four 1) (w_four ρ₀ A_11 A_12 A_22 1) p = pderiv2_1 A_22 p := by
    change directional (e_four 1) (fun y => A_22 y - (1 / 2 : ℝ) * ρ₀) p = _
    rw [directional_sub_real (e_four 1) hA22 (differentiableAt_const _), directional_const,
      sub_zero]; rfl
  have hd_w2 : directional (e_four 2) (w_four ρ₀ A_11 A_12 A_22 2) p =
      (1 / 2 : ℝ) * (pderiv2_0 A_12 p + pderiv2_1 A_12 p) := by
    change directional (e_four 2) (fun y => (1 / 4 : ℝ) * ρ₀ + (1 / 2 : ℝ) * A_12 y) p = _
    rw [directional_add_real (e_four 2) (differentiableAt_const _)
          ((differentiableAt_const _).fun_mul hA12),
        directional_const, zero_add,
        directional_mul_real (e_four 2) (differentiableAt_const _) hA12,
        directional_const, zero_mul, zero_add, (directional_e_four_eq A_12 p).2.2.1]
  have hd_w3 : directional (e_four 3) (w_four ρ₀ A_11 A_12 A_22 3) p =
      -(1 / 2 : ℝ) * (pderiv2_0 A_12 p - pderiv2_1 A_12 p) := by
    change directional (e_four 3) (fun y => (1 / 4 : ℝ) * ρ₀ - (1 / 2 : ℝ) * A_12 y) p = _
    rw [directional_sub_real (e_four 3) (differentiableAt_const _)
          ((differentiableAt_const _).fun_mul hA12),
        directional_const, zero_sub,
        directional_mul_real (e_four 3) (differentiableAt_const _) hA12,
        directional_const, zero_mul, zero_add, (directional_e_four_eq A_12 p).2.2.2]
    ring
  rw [hd_w0, hd_w1, hd_w2, hd_w3,
      (directional_e_four_eq m p).1, (directional_e_four_eq m p).2.1,
      (directional_e_four_eq m p).2.2.1, (directional_e_four_eq m p).2.2.2,
      (directional_e_four_eq (pderiv2_0 g) p).1,
      (directional_e_four_eq (pderiv2_1 g) p).2.1,
      (directional_e_four_eq (pderiv2_0 g) p).2.2.1,
      (directional_e_four_eq (pderiv2_1 g) p).2.2.1,
      (directional_e_four_eq (pderiv2_0 g) p).2.2.2,
      (directional_e_four_eq (pderiv2_1 g) p).2.2.2]
  have hrhs0 :
      pderiv2_0 (fun y => m y * (A_11 y * pderiv2_0 g y + A_12 y * pderiv2_1 g y)) p =
        pderiv2_0 m p * (A_11 p * pderiv2_0 g p + A_12 p * pderiv2_1 g p) +
        m p * (pderiv2_0 A_11 p * pderiv2_0 g p + A_11 p * pderiv2_0 (pderiv2_0 g) p +
               (pderiv2_0 A_12 p * pderiv2_1 g p + A_12 p * pderiv2_0 (pderiv2_1 g) p)) := by
    change directional ((1 : ℝ), (0 : ℝ))
        (fun y => m y * (A_11 y * pderiv2_0 g y + A_12 y * pderiv2_1 g y)) p = _
    rw [directional_mul_real ((1 : ℝ), (0 : ℝ)) hm
          ((hA11.fun_mul hg0_d).fun_add (hA12.fun_mul hg1_d)),
        directional_add_real ((1 : ℝ), (0 : ℝ)) (hA11.fun_mul hg0_d) (hA12.fun_mul hg1_d),
        directional_mul_real ((1 : ℝ), (0 : ℝ)) hA11 hg0_d,
        directional_mul_real ((1 : ℝ), (0 : ℝ)) hA12 hg1_d]
    rfl
  have hrhs1 :
      pderiv2_1 (fun y => m y * (A_12 y * pderiv2_0 g y + A_22 y * pderiv2_1 g y)) p =
        pderiv2_1 m p * (A_12 p * pderiv2_0 g p + A_22 p * pderiv2_1 g p) +
        m p * (pderiv2_1 A_12 p * pderiv2_0 g p + A_12 p * pderiv2_1 (pderiv2_0 g) p +
               (pderiv2_1 A_22 p * pderiv2_1 g p + A_22 p * pderiv2_1 (pderiv2_1 g) p)) := by
    change directional ((0 : ℝ), (1 : ℝ))
        (fun y => m y * (A_12 y * pderiv2_0 g y + A_22 y * pderiv2_1 g y)) p = _
    rw [directional_mul_real ((0 : ℝ), (1 : ℝ)) hm
          ((hA12.fun_mul hg0_d).fun_add (hA22.fun_mul hg1_d)),
        directional_add_real ((0 : ℝ), (1 : ℝ)) (hA12.fun_mul hg0_d) (hA22.fun_mul hg1_d),
        directional_mul_real ((0 : ℝ), (1 : ℝ)) hA12 hg0_d,
        directional_mul_real ((0 : ℝ), (1 : ℝ)) hA22 hg1_d]
    rfl
  rw [hrhs0, hrhs1, ← pderiv2_comm hg_ca]
  dsimp [w_four]
  ring

lemma weightedLaplacian_e_four_eq
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ρ₀ : ℝ)
    {A_11 A_12 A_22 g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ U)
    (hA11 : DifferentiableAt ℝ A_11 p)
    (hA12 : DifferentiableAt ℝ A_12 p)
    (hA22 : DifferentiableAt ℝ A_22 p)
    (hg : ContDiffOn ℝ 2 g U) :
    weightedLaplacian e_four (w_four ρ₀ A_11 A_12 A_22) g p =
      pderiv2_0 (fun y => A_11 y * pderiv2_0 g y + A_12 y * pderiv2_1 g y) p +
      pderiv2_1 (fun y => A_12 y * pderiv2_0 g y + A_22 y * pderiv2_1 g y) p := by
  have h1 := weightedDivergence_e_four_mul_grad_eq hU ρ₀ hp hA11 hA12 hA22
    (differentiableAt_const (1 : ℝ)) hg
  simpa [weightedLaplacian, one_mul] using h1

lemma twistResidual_e_four_eq
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ρ₀ : ℝ)
    {A_11 A_12 A_22 f u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ U)
    (hA11 : DifferentiableAt ℝ A_11 p)
    (hA12 : DifferentiableAt ℝ A_12 p)
    (hA22 : DifferentiableAt ℝ A_22 p)
    (hf : DifferentiableAt ℝ f p) (hf_ne : f p ≠ 0)
    (hu : ContDiffOn ℝ 2 u U) :
    twistResidual e_four (w_four ρ₀ A_11 A_12 A_22) f u p =
      pderiv2_0 (fun y => (A_11 y * pderiv2_0 u y + A_12 y * pderiv2_1 u y) / (f y) ^ 2) p +
      pderiv2_1 (fun y => (A_12 y * pderiv2_0 u y + A_22 y * pderiv2_1 u y) / (f y) ^ 2) p := by
  have hm : DifferentiableAt ℝ (fun y => 1 / (f y) ^ 2) p :=
    diffAt_div2 (differentiableAt_const 1) (hf.pow 2) (pow_ne_zero 2 hf_ne)
  have h1 := weightedDivergence_e_four_mul_grad_eq hU ρ₀ hp hA11 hA12 hA22 hm hu
  have hfl : twistFlux e_four f u = fun i y => (1 / (f y) ^ 2) * directional (e_four i) u y := by
    ext i y; unfold twistFlux; ring
  unfold twistResidual
  rw [hfl, h1]
  simp_rw [one_div_mul_eq_div]

lemma weightedLaplacian_add_const_mul
    {ι : Type*} [Fintype ι] (e : ι → ℝ × ℝ) (w : ι → (ℝ × ℝ) → ℝ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ U)
    (hw : ∀ i, DifferentiableAt ℝ (w i) p)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    weightedLaplacian e w (fun y => f y + c * g y) p =
      weightedLaplacian e w f p + c * weightedLaplacian e w g p := by
  have hf_ca : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have hg_ca : ContDiffAt ℝ 2 g p := hg.contDiffAt (hU.mem_nhds hp)
  unfold weightedLaplacian weightedDivergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul]
  have hdf : DifferentiableAt ℝ (directional (e i) f) p :=
    (directional_contDiffAt (n := 1) (e i) hf_ca).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (directional (e i) g) p :=
    (directional_contDiffAt (n := 1) (e i) hg_ca).differentiableAt one_ne_zero
  have hev : (fun y => w i y * directional (e i) (fun z => f z + c * g z) y) =ᶠ[𝓝 p]
      fun y => w i y * directional (e i) f y + c * (w i y * directional (e i) g y) := by
    filter_upwards [hU.mem_nhds hp] with y hy
    have hfy : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)
    have hgy : DifferentiableAt ℝ g y :=
      (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)
    rw [directional_add_real (e i) hfy ((differentiableAt_const c).fun_mul hgy),
        directional_mul_real (e i) (differentiableAt_const c) hgy,
        directional_const, zero_mul, zero_add]
    ring
  rw [directional_congr (e i) hev,
      directional_add_real (e i) ((hw i).fun_mul hdf)
        ((differentiableAt_const c).fun_mul ((hw i).fun_mul hdg)),
      directional_mul_real (e i) (differentiableAt_const c) ((hw i).fun_mul hdg),
      directional_const, zero_mul, zero_add]

/-! ### 2b. Critical-point-free pullback Ernst conservation through any conjugate map `(ρ_c, z_c)` -/

/-- Chain rule for `pderiv2_0` and `pderiv2_1` of `F ∘ Ψ_W` where `Ψ_W y = (ρ_c y, z_c y)`. -/
lemma pderiv2_comp_pair2 {F ρ_c z_c : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (ρ_c p, z_c p))
    (hρ : DifferentiableAt ℝ ρ_c p) (hz : DifferentiableAt ℝ z_c p) :
    pderiv2_0 (fun y => F (ρ_c y, z_c y)) p =
      pderiv2_0 F (ρ_c p, z_c p) * pderiv2_0 ρ_c p +
      pderiv2_1 F (ρ_c p, z_c p) * pderiv2_0 z_c p ∧
    pderiv2_1 (fun y => F (ρ_c y, z_c y)) p =
      pderiv2_0 F (ρ_c p, z_c p) * pderiv2_1 ρ_c p +
      pderiv2_1 F (ρ_c p, z_c p) * pderiv2_1 z_c p := by
  have hΨ_hd : HasFDerivAt (fun y => (ρ_c y, z_c y))
      ((fderiv ℝ ρ_c p).prod (fderiv ℝ z_c p)) p :=
    hρ.hasFDerivAt.prodMk hz.hasFDerivAt
  have hc := (hF.hasFDerivAt.comp p hΨ_hd).fderiv
  constructor
  · unfold pderiv2_0 directional
    change fderiv ℝ (F ∘ fun y => (ρ_c y, z_c y)) p ((1 : ℝ), (0 : ℝ)) = _
    rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderiv_apply_prod2]
    change fderiv ℝ ρ_c p (1, 0) * pderiv2_0 F (ρ_c p, z_c p) +
        fderiv ℝ z_c p (1, 0) * pderiv2_1 F (ρ_c p, z_c p) = _
    unfold pderiv2_0 directional; ring
  · unfold pderiv2_1 directional
    change fderiv ℝ (F ∘ fun y => (ρ_c y, z_c y)) p ((0 : ℝ), (1 : ℝ)) = _
    rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderiv_apply_prod2]
    change fderiv ℝ ρ_c p (0, 1) * pderiv2_0 F (ρ_c p, z_c p) +
        fderiv ℝ z_c p (0, 1) * pderiv2_1 F (ρ_c p, z_c p) = _
    unfold pderiv2_1 directional; ring

/-- Universal critical-point-free pullback divergence and barrier-harmonicity theorem for any
smooth conjugate Weyl map `Ψ_W = (ρ_c, z_c) : U → weylHalfPlane` (`dρ_c` may vanish!). -/
lemma pullback_weyl_conjugate_div_and_log_harmonic
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ρ₀ ε_s : ℝ) (hε_sq : ε_s ^ 2 = 1)
    {ρ_c z_c G_11 G_12 G_22 : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffOn ℝ 2 ρ_c U) (hz_cd : ContDiffOn ℝ 2 z_c U)
    (hG11_cd : ContDiffOn ℝ 1 G_11 U)
    (hG12_cd : ContDiffOn ℝ 1 G_12 U)
    (hG22_cd : ContDiffOn ℝ 1 G_22 U)
    (hρ_pos : ∀ y ∈ U, 0 < ρ_c y)
    (hG_det : ∀ y ∈ U, G_11 y * G_22 y - (G_12 y) ^ 2 = 1)
    (hz0 : ∀ y ∈ U, pderiv2_0 z_c y = ε_s * (G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y))
    (hz1 : ∀ y ∈ U, pderiv2_1 z_c y = -ε_s * (G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y)) :
    let A_11 : ℝ × ℝ → ℝ := fun y => ρ_c y * G_11 y
    let A_12 : ℝ × ℝ → ℝ := fun y => ρ_c y * G_12 y
    let A_22 : ℝ × ℝ → ℝ := fun y => ρ_c y * G_22 y
    let gradRhoSq : ℝ × ℝ → ℝ := fun y =>
      G_11 y * (pderiv2_0 ρ_c y) ^ 2 +
      2 * G_12 y * pderiv2_0 ρ_c y * pderiv2_1 ρ_c y +
      G_22 y * (pderiv2_1 ρ_c y) ^ 2
    (∀ p ∈ U, ∀ {B_R : ℝ}, 0 < B_R →
      weightedLaplacian e_four (w_four ρ₀ A_11 A_12 A_22)
        (fun y => Real.log ((ρ_c y) ^ 2 / B_R)) p = 0) ∧
    (∀ p ∈ U, ∀ {F M_fn : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 2 F weylHalfPlane →
      ContDiffOn ℝ 1 M_fn weylHalfPlane →
      weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22)
        (fun i y => M_fn (ρ_c y, z_c y) *
          directional (e_four i) (fun w => F (ρ_c w, z_c w)) y) p =
        gradRhoSq p *
          (pderiv2_0 (fun w => w.1 * M_fn w * pderiv2_0 F w) (ρ_c p, z_c p) +
           pderiv2_1 (fun w => w.1 * M_fn w * pderiv2_1 F w) (ρ_c p, z_c p)) ∧
      (∑ i : Fin 4, w_four ρ₀ A_11 A_12 A_22 i p *
        (directional (e_four i) (fun w => F (ρ_c w, z_c w)) p) ^ 2) =
        gradRhoSq p * (ρ_c p *
          ((pderiv2_0 F (ρ_c p, z_c p)) ^ 2 + (pderiv2_1 F (ρ_c p, z_c p)) ^ 2))) := by
  intro A_11 A_12 A_22 gradRhoSq
  have hε_ne : ε_s ≠ 0 := by intro h0; rw [h0] at hε_sq; norm_num at hε_sq
  -- Harmonicity `∂_0(G_11 ∂_0 ρ_c + G_12 ∂_1 ρ_c) + ∂_1(G_12 ∂_0 ρ_c + G_22 ∂_1 ρ_c) = 0` from `pderiv2_comm` of `z_c`:
  have hρ_harm : ∀ p ∈ U,
      pderiv2_0 (fun y => G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y) p +
      pderiv2_1 (fun y => G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y) p = 0 := by
    intro p hp
    have hz_ca : ContDiffAt ℝ 2 z_c p := hz_cd.contDiffAt (hU.mem_nhds hp)
    have hρ_ca : ContDiffAt ℝ 2 ρ_c p := hρ_cd.contDiffAt (hU.mem_nhds hp)
    have hρ0_d : DifferentiableAt ℝ (pderiv2_0 ρ_c) p :=
      (directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ)) hρ_ca).differentiableAt one_ne_zero
    have hρ1_d : DifferentiableAt ℝ (pderiv2_1 ρ_c) p :=
      (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ)) hρ_ca).differentiableAt one_ne_zero
    have hG11_d : DifferentiableAt ℝ G_11 p :=
      (hG11_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hG12_d : DifferentiableAt ℝ G_12 p :=
      (hG12_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hG22_d : DifferentiableAt ℝ G_22 p :=
      (hG22_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hev0 : pderiv2_0 z_c =ᶠ[𝓝 p]
        fun y => ε_s * (G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y) := by
      filter_upwards [hU.mem_nhds hp] with y hy using hz0 y hy
    have hev1 : pderiv2_1 z_c =ᶠ[𝓝 p]
        fun y => (-ε_s) * (G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y) := by
      filter_upwards [hU.mem_nhds hp] with y hy using hz1 y hy
    have hc10 := directional_congr ((0 : ℝ), (1 : ℝ)) hev0
    have hc01 := directional_congr ((1 : ℝ), (0 : ℝ)) hev1
    rw [directional_mul_real ((0 : ℝ), (1 : ℝ)) (differentiableAt_const ε_s)
          ((hG12_d.fun_mul hρ0_d).fun_add (hG22_d.fun_mul hρ1_d)),
        directional_const, zero_mul, zero_add] at hc10
    rw [directional_mul_real ((1 : ℝ), (0 : ℝ)) (differentiableAt_const (-ε_s))
          ((hG11_d.fun_mul hρ0_d).fun_add (hG12_d.fun_mul hρ1_d)),
        directional_const, zero_mul, zero_add] at hc01
    change pderiv2_1 (pderiv2_0 z_c) p =
        ε_s * pderiv2_1 (fun y => G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y) p at hc10
    change pderiv2_0 (pderiv2_1 z_c) p =
        (-ε_s) * pderiv2_0 (fun y => G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y) p at hc01
    have hcomm := pderiv2_comm hz_ca
    rw [hc01, hc10] at hcomm
    apply mul_left_cancel₀ hε_ne
    rw [mul_zero]
    linarith
  have hA11_d : ∀ p ∈ U, DifferentiableAt ℝ A_11 p := fun p hp =>
    ((hρ_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)).fun_mul
      ((hG11_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hA12_d : ∀ p ∈ U, DifferentiableAt ℝ A_12 p := fun p hp =>
    ((hρ_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)).fun_mul
      ((hG12_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hA22_d : ∀ p ∈ U, DifferentiableAt ℝ A_22 p := fun p hp =>
    ((hρ_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)).fun_mul
      ((hG22_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  refine ⟨?_, ?_⟩
  · -- Part 1: `weightedLaplacian e_four w_four (log(ρ_c² / B_R)) = 0`
    intro p hp B_R hBR_pos
    let L_fn : ℝ × ℝ → ℝ := fun y => Real.log ((ρ_c y) ^ 2 / B_R)
    have hL_cd : ContDiffOn ℝ 2 L_fn U := by
      intro y hy
      have harg_ca : ContDiffAt ℝ 2 (fun w => (ρ_c w) ^ 2 / B_R) y :=
        ((hρ_cd.contDiffAt (hU.mem_nhds hy)).pow 2).div contDiffAt_const (ne_of_gt hBR_pos)
      have harg_ne : (ρ_c y) ^ 2 / B_R ≠ 0 :=
        ne_of_gt (div_pos (sq_pos_of_pos (hρ_pos y hy)) hBR_pos)
      exact (harg_ca.log harg_ne).contDiffWithinAt
    rw [weightedLaplacian_e_four_eq hU ρ₀ hp (hA11_d p hp) (hA12_d p hp) (hA22_d p hp) hL_cd]
    have hL_grad : ∀ y ∈ U,
        pderiv2_0 L_fn y = (2 / ρ_c y) * pderiv2_0 ρ_c y ∧
        pderiv2_1 L_fn y = (2 / ρ_c y) * pderiv2_1 ρ_c y := by
      intro y hy
      have hρy_pos : 0 < ρ_c y := hρ_pos y hy
      have hρy_ne : ρ_c y ≠ 0 := ne_of_gt hρy_pos
      have hBR_ne : B_R ≠ 0 := ne_of_gt hBR_pos
      have harg_ne : (ρ_c y) ^ 2 / B_R ≠ 0 :=
        ne_of_gt (div_pos (sq_pos_of_pos hρy_pos) hBR_pos)
      have hρy_d : DifferentiableAt ℝ ρ_c y :=
        (hρ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)
      have hL_d : DifferentiableAt ℝ L_fn y :=
        (hL_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)
      constructor
      · rw [pderiv2_0_eq_deriv _ y hL_d]
        have hd_ρ : HasDerivAt (fun s => ρ_c (s, y.2)) (pderiv2_0 ρ_c y) y.1 := by
          rw [pderiv2_0_eq_deriv _ y hρy_d]
          exact (hρy_d.comp y.1 ((differentiableAt_id).prodMk (differentiableAt_const y.2))).hasDerivAt
        have hd_arg : HasDerivAt (fun s => (ρ_c (s, y.2)) ^ 2 / B_R)
            (2 * ρ_c y * pderiv2_0 ρ_c y / B_R) y.1 :=
          ((hd_ρ.fun_pow 2).div_const B_R).congr_deriv (by ring)
        rw [(hd_arg.log harg_ne).deriv]
        field_simp [hρy_ne, hBR_ne]
      · rw [pderiv2_1_eq_deriv _ y hL_d]
        have hd_ρ : HasDerivAt (fun t => ρ_c (y.1, t)) (pderiv2_1 ρ_c y) y.2 := by
          rw [pderiv2_1_eq_deriv _ y hρy_d]
          exact (hρy_d.comp y.2 ((differentiableAt_const y.1).prodMk differentiableAt_id)).hasDerivAt
        have hd_arg : HasDerivAt (fun t => (ρ_c (y.1, t)) ^ 2 / B_R)
            (2 * ρ_c y * pderiv2_1 ρ_c y / B_R) y.2 :=
          ((hd_ρ.fun_pow 2).div_const B_R).congr_deriv (by ring)
        rw [(hd_arg.log harg_ne).deriv]
        field_simp [hρy_ne, hBR_ne]
    have hev_fl0 : (fun y => A_11 y * pderiv2_0 L_fn y + A_12 y * pderiv2_1 L_fn y) =ᶠ[𝓝 p]
        fun y => 2 * (G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y) := by
      filter_upwards [hU.mem_nhds hp] with y hy
      rw [(hL_grad y hy).1, (hL_grad y hy).2]
      dsimp [A_11, A_12]
      have hne : ρ_c y ≠ 0 := ne_of_gt (hρ_pos y hy)
      field_simp [hne]
    have hev_fl1 : (fun y => A_12 y * pderiv2_0 L_fn y + A_22 y * pderiv2_1 L_fn y) =ᶠ[𝓝 p]
        fun y => 2 * (G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y) := by
      filter_upwards [hU.mem_nhds hp] with y hy
      rw [(hL_grad y hy).1, (hL_grad y hy).2]
      dsimp [A_12, A_22]
      have hne : ρ_c y ≠ 0 := ne_of_gt (hρ_pos y hy)
      field_simp [hne]
    have hc0 := directional_congr ((1 : ℝ), (0 : ℝ)) hev_fl0
    have hc1 := directional_congr ((0 : ℝ), (1 : ℝ)) hev_fl1
    have hρ_ca : ContDiffAt ℝ 2 ρ_c p := hρ_cd.contDiffAt (hU.mem_nhds hp)
    have hρ0_d : DifferentiableAt ℝ (pderiv2_0 ρ_c) p :=
      (directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ)) hρ_ca).differentiableAt one_ne_zero
    have hρ1_d : DifferentiableAt ℝ (pderiv2_1 ρ_c) p :=
      (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ)) hρ_ca).differentiableAt one_ne_zero
    have hG11_d : DifferentiableAt ℝ G_11 p :=
      (hG11_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hG12_d : DifferentiableAt ℝ G_12 p :=
      (hG12_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hG22_d : DifferentiableAt ℝ G_22 p :=
      (hG22_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    rw [directional_mul_real ((1 : ℝ), (0 : ℝ)) (differentiableAt_const 2)
          ((hG11_d.fun_mul hρ0_d).fun_add (hG12_d.fun_mul hρ1_d)),
        directional_const, zero_mul, zero_add] at hc0
    rw [directional_mul_real ((0 : ℝ), (1 : ℝ)) (differentiableAt_const 2)
          ((hG12_d.fun_mul hρ0_d).fun_add (hG22_d.fun_mul hρ1_d)),
        directional_const, zero_mul, zero_add] at hc1
    change pderiv2_0 (fun y => A_11 y * pderiv2_0 L_fn y + A_12 y * pderiv2_1 L_fn y) p =
        2 * pderiv2_0 (fun y => G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y) p at hc0
    change pderiv2_1 (fun y => A_12 y * pderiv2_0 L_fn y + A_22 y * pderiv2_1 L_fn y) p =
        2 * pderiv2_1 (fun y => G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y) p at hc1
    rw [hc0, hc1]
    linarith [hρ_harm p hp]
  · -- Part 2: Critical-point-free pullback divergence and quadratic gradient identities
    intro p hp F M_fn hF_cd hM_cd
    let Ψ_W : ℝ × ℝ → ℝ × ℝ := fun y => (ρ_c y, z_c y)
    have hΨ_maps : MapsTo Ψ_W U weylHalfPlane := fun y hy => hρ_pos y hy
    have hΨ_cd : ContDiffOn ℝ 2 Ψ_W U := hρ_cd.prodMk hz_cd
    have hFΨ_cd : ContDiffOn ℝ 2 (fun w => F (ρ_c w, z_c w)) U :=
      hF_cd.comp hΨ_cd hΨ_maps
    have hMΨ_d : DifferentiableAt ℝ (fun y => M_fn (ρ_c y, z_c y)) p :=
      ((hM_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds (hΨ_maps hp))).differentiableAt
        one_ne_zero).comp p ((hΨ_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide))
    have hchain_all : ∀ y ∈ U,
        pderiv2_0 (fun w => F (ρ_c w, z_c w)) y =
          pderiv2_0 F (Ψ_W y) * pderiv2_0 ρ_c y + pderiv2_1 F (Ψ_W y) * pderiv2_0 z_c y ∧
        pderiv2_1 (fun w => F (ρ_c w, z_c w)) y =
          pderiv2_0 F (Ψ_W y) * pderiv2_1 ρ_c y + pderiv2_1 F (Ψ_W y) * pderiv2_1 z_c y := by
      intro y hy
      exact pderiv2_comp_pair2
        ((hF_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds (hΨ_maps hy))).differentiableAt (by decide))
        ((hρ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
        ((hz_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
    let P_w : ℝ × ℝ → ℝ := fun w => w.1 * M_fn w * pderiv2_0 F w
    let Q_w : ℝ × ℝ → ℝ := fun w => w.1 * M_fn w * pderiv2_1 F w
    have hPw_d : DifferentiableAt ℝ P_w (Ψ_W p) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt).fun_mul
        ((hM_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds (hΨ_maps hp))).differentiableAt
          one_ne_zero)).fun_mul
        ((directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ))
          (hF_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds (hΨ_maps hp)))).differentiableAt
          one_ne_zero)
    have hQw_d : DifferentiableAt ℝ Q_w (Ψ_W p) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt).fun_mul
        ((hM_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds (hΨ_maps hp))).differentiableAt
          one_ne_zero)).fun_mul
        ((directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ))
          (hF_cd.contDiffAt (isOpen_weylHalfPlane.mem_nhds (hΨ_maps hp)))).differentiableAt
          one_ne_zero)
    have hρp_d : DifferentiableAt ℝ ρ_c p :=
      (hρ_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)
    have hzp_d : DifferentiableAt ℝ z_c p :=
      (hz_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)
    refine ⟨?_, ?_⟩
    · rw [weightedDivergence_e_four_mul_grad_eq hU ρ₀ hp
        (hA11_d p hp) (hA12_d p hp) (hA22_d p hp) hMΨ_d hFΨ_cd]
      have hev0 : (fun y => M_fn (Ψ_W y) *
          (A_11 y * pderiv2_0 (fun w => F (ρ_c w, z_c w)) y +
           A_12 y * pderiv2_1 (fun w => F (ρ_c w, z_c w)) y)) =ᶠ[𝓝 p]
          fun y => P_w (Ψ_W y) * (G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y) +
                   Q_w (Ψ_W y) * (ε_s * pderiv2_1 ρ_c y) := by
        filter_upwards [hU.mem_nhds hp] with y hy
        rw [(hchain_all y hy).1, (hchain_all y hy).2, hz0 y hy, hz1 y hy]
        dsimp [A_11, A_12, P_w, Q_w, Ψ_W]
        linear_combination
          (ρ_c y * M_fn (ρ_c y, z_c y) * pderiv2_1 F (ρ_c y, z_c y) * ε_s * pderiv2_1 ρ_c y) *
            (hG_det y hy)
      have hev1 : (fun y => M_fn (Ψ_W y) *
          (A_12 y * pderiv2_0 (fun w => F (ρ_c w, z_c w)) y +
           A_22 y * pderiv2_1 (fun w => F (ρ_c w, z_c w)) y)) =ᶠ[𝓝 p]
          fun y => P_w (Ψ_W y) * (G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y) +
                   Q_w (Ψ_W y) * (-ε_s * pderiv2_0 ρ_c y) := by
        filter_upwards [hU.mem_nhds hp] with y hy
        rw [(hchain_all y hy).1, (hchain_all y hy).2, hz0 y hy, hz1 y hy]
        dsimp [A_12, A_22, P_w, Q_w, Ψ_W]
        linear_combination
          -(ρ_c y * M_fn (ρ_c y, z_c y) * pderiv2_1 F (ρ_c y, z_c y) * ε_s * pderiv2_0 ρ_c y) *
            (hG_det y hy)
      have hc0 := directional_congr ((1 : ℝ), (0 : ℝ)) hev0
      have hc1 := directional_congr ((0 : ℝ), (1 : ℝ)) hev1
      have hρ_ca : ContDiffAt ℝ 2 ρ_c p := hρ_cd.contDiffAt (hU.mem_nhds hp)
      have hρ0_d : DifferentiableAt ℝ (pderiv2_0 ρ_c) p :=
        (directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ)) hρ_ca).differentiableAt one_ne_zero
      have hρ1_d : DifferentiableAt ℝ (pderiv2_1 ρ_c) p :=
        (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ)) hρ_ca).differentiableAt one_ne_zero
      have hG11_d : DifferentiableAt ℝ G_11 p :=
        (hG11_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
      have hG12_d : DifferentiableAt ℝ G_12 p :=
        (hG12_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
      have hG22_d : DifferentiableAt ℝ G_22 p :=
        (hG22_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
      have hPΨ_d : DifferentiableAt ℝ (fun y => P_w (Ψ_W y)) p :=
        hPw_d.comp p (hρp_d.prodMk hzp_d)
      have hQΨ_d : DifferentiableAt ℝ (fun y => Q_w (Ψ_W y)) p :=
        hQw_d.comp p (hρp_d.prodMk hzp_d)
      let F_ρ0 : ℝ × ℝ → ℝ := fun y => G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y
      let F_ρ1 : ℝ × ℝ → ℝ := fun y => G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y
      have hFρ0_d : DifferentiableAt ℝ F_ρ0 p := (hG11_d.fun_mul hρ0_d).fun_add (hG12_d.fun_mul hρ1_d)
      have hFρ1_d : DifferentiableAt ℝ F_ρ1 p := (hG12_d.fun_mul hρ0_d).fun_add (hG22_d.fun_mul hρ1_d)
      change pderiv2_0 _ p = directional ((1 : ℝ), (0 : ℝ))
          (fun y => P_w (Ψ_W y) * F_ρ0 y + Q_w (Ψ_W y) * (ε_s * pderiv2_1 ρ_c y)) p at hc0
      change pderiv2_1 _ p = directional ((0 : ℝ), (1 : ℝ))
          (fun y => P_w (Ψ_W y) * F_ρ1 y + Q_w (Ψ_W y) * (-ε_s * pderiv2_0 ρ_c y)) p at hc1
      rw [directional_add_real ((1 : ℝ), (0 : ℝ)) (hPΨ_d.fun_mul hFρ0_d)
            (hQΨ_d.fun_mul ((differentiableAt_const ε_s).fun_mul hρ1_d)),
          directional_mul_real ((1 : ℝ), (0 : ℝ)) hPΨ_d hFρ0_d,
          directional_mul_real ((1 : ℝ), (0 : ℝ)) hQΨ_d
            ((differentiableAt_const ε_s).fun_mul hρ1_d),
          directional_mul_real ((1 : ℝ), (0 : ℝ)) (differentiableAt_const ε_s) hρ1_d,
          directional_const, zero_mul, zero_add] at hc0
      rw [directional_add_real ((0 : ℝ), (1 : ℝ)) (hPΨ_d.fun_mul hFρ1_d)
            (hQΨ_d.fun_mul ((differentiableAt_const (-ε_s)).fun_mul hρ0_d)),
          directional_mul_real ((0 : ℝ), (1 : ℝ)) hPΨ_d hFρ1_d,
          directional_mul_real ((0 : ℝ), (1 : ℝ)) hQΨ_d
            ((differentiableAt_const (-ε_s)).fun_mul hρ0_d),
          directional_mul_real ((0 : ℝ), (1 : ℝ)) (differentiableAt_const (-ε_s)) hρ0_d,
          directional_const, zero_mul, zero_add] at hc1
      change pderiv2_0 _ p =
          pderiv2_0 (fun y => P_w (Ψ_W y)) p * F_ρ0 p + P_w (Ψ_W p) * pderiv2_0 F_ρ0 p +
          (pderiv2_0 (fun y => Q_w (Ψ_W y)) p * (ε_s * pderiv2_1 ρ_c p) +
           Q_w (Ψ_W p) * (ε_s * pderiv2_0 (pderiv2_1 ρ_c) p)) at hc0
      change pderiv2_1 _ p =
          pderiv2_1 (fun y => P_w (Ψ_W y)) p * F_ρ1 p + P_w (Ψ_W p) * pderiv2_1 F_ρ1 p +
          (pderiv2_1 (fun y => Q_w (Ψ_W y)) p * (-ε_s * pderiv2_0 ρ_c p) +
           Q_w (Ψ_W p) * (-ε_s * pderiv2_1 (pderiv2_0 ρ_c) p)) at hc1
      rw [hc0, hc1]
      have hP_ch := pderiv2_comp_pair2 hPw_d hρp_d hzp_d
      have hQ_ch := pderiv2_comp_pair2 hQw_d hρp_d hzp_d
      have hharm_p := hρ_harm p hp
      change pderiv2_0 F_ρ0 p + pderiv2_1 F_ρ1 p = 0 at hharm_p
      rw [hP_ch.1, hP_ch.2, hQ_ch.1, hQ_ch.2, ← pderiv2_comm hρ_ca]
      dsimp only [F_ρ0, F_ρ1, gradRhoSq, P_w, Q_w, Ψ_W] at hharm_p ⊢
      rw [hz0 p hp, hz1 p hp]
      linear_combination
        P_w (ρ_c p, z_c p) * hharm_p +
        pderiv2_1 Q_w (ρ_c p, z_c p) *
          (G_11 p * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 p * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
           G_22 p * (pderiv2_1 ρ_c p) ^ 2) * hε_sq
    · rw [w_four_quad_grad_eq, (hchain_all p hp).1, (hchain_all p hp).2, hz0 p hp, hz1 p hp]
      dsimp [A_11, A_12, A_22, gradRhoSq, Ψ_W]
      linear_combination
        ρ_c p * (pderiv2_1 F (ρ_c p, z_c p)) ^ 2 *
          ((G_11 p * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 p * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
            G_22 p * (pderiv2_1 ρ_c p) ^ 2) * hε_sq +
           ε_s ^ 2 *
             (G_11 p * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 p * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
              G_22 p * (pderiv2_1 ρ_c p) ^ 2) *
             (hG_det p hp))

/-- Critical-point-free Ernst matrix-current conservation for the pulled-back Extremal Kerr
reference pair `(ekErnstX M ∘ (ρ_c, z_c), ekErnstU M a_W ∘ (ρ_c, z_c))` (`a_W² = M²`, `M > 0`). -/
lemma ekErnst_pullback_current_div_zero
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ρ₀ ε_s : ℝ) (hε_sq : ε_s ^ 2 = 1)
    {M a_W : ℝ} (hM : 0 < M) (ha_W_sq : a_W ^ 2 = M ^ 2)
    {ρ_c z_c G_11 G_12 G_22 : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffOn ℝ 2 ρ_c U) (hz_cd : ContDiffOn ℝ 2 z_c U)
    (hG11_cd : ContDiffOn ℝ 1 G_11 U)
    (hG12_cd : ContDiffOn ℝ 1 G_12 U)
    (hG22_cd : ContDiffOn ℝ 1 G_22 U)
    (hρ_pos : ∀ y ∈ U, 0 < ρ_c y)
    (hG_det : ∀ y ∈ U, G_11 y * G_22 y - (G_12 y) ^ 2 = 1)
    (hz0 : ∀ y ∈ U, pderiv2_0 z_c y = ε_s * (G_12 y * pderiv2_0 ρ_c y + G_22 y * pderiv2_1 ρ_c y))
    (hz1 : ∀ y ∈ U, pderiv2_1 z_c y = -ε_s * (G_11 y * pderiv2_0 ρ_c y + G_12 y * pderiv2_1 ρ_c y))
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let A_11 : ℝ × ℝ → ℝ := fun y => ρ_c y * G_11 y
    let A_12 : ℝ × ℝ → ℝ := fun y => ρ_c y * G_12 y
    let A_22 : ℝ × ℝ → ℝ := fun y => ρ_c y * G_22 y
    weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22)
      (current e_four (fun y => ekErnstX M (ρ_c y) (z_c y))
        (fun y => ekErnstU M a_W (ρ_c y) (z_c y))) p = 0 := by
  intro A_11 A_12 A_22
  let X_ek : ℝ × ℝ → ℝ := fun y => ekErnstX M (ρ_c y) (z_c y)
  let u_ek : ℝ × ℝ → ℝ := fun y => ekErnstU M a_W (ρ_c y) (z_c y)
  have hΨ_maps : MapsTo (fun y => (ρ_c y, z_c y)) U weylHalfPlane := fun y hy => hρ_pos y hy
  have hX_cd2 : ContDiffOn ℝ 2 (fun w : ℝ × ℝ => ekErnstX M w.1 w.2) weylHalfPlane :=
    (contDiffOn_ekErnstX hM).of_le (by simp)
  have hu_cd2 : ContDiffOn ℝ 2 (fun w : ℝ × ℝ => ekErnstU M a_W w.1 w.2) weylHalfPlane :=
    (contDiffOn_ekErnstU hM a_W).of_le (by simp)
  have hXek_cd : ContDiffOn ℝ 2 X_ek U := hX_cd2.comp (hρ_cd.prodMk hz_cd) hΨ_maps
  have huek_cd : ContDiffOn ℝ 2 u_ek U := hu_cd2.comp (hρ_cd.prodMk hz_cd) hΨ_maps
  have hXek_pos : ∀ y ∈ U, 0 < X_ek y := fun y hy => ekErnstX_pos hM (hρ_pos y hy) (z_c y)
  have hw_diff : ∀ i : Fin 4, DifferentiableOn ℝ (w_four ρ₀ A_11 A_12 A_22 i) U := by
    have hA11_cd : ContDiffOn ℝ 1 A_11 U := (hρ_cd.of_le (by simp)).mul hG11_cd
    have hA12_cd : ContDiffOn ℝ 1 A_12 U := (hρ_cd.of_le (by simp)).mul hG12_cd
    have hA22_cd : ContDiffOn ℝ 1 A_22 U := (hρ_cd.of_le (by simp)).mul hG22_cd
    intro i; fin_cases i
    · exact (hA11_cd.sub contDiffOn_const).differentiableOn one_ne_zero
    · exact (hA22_cd.sub contDiffOn_const).differentiableOn one_ne_zero
    · exact (contDiffOn_const.add (contDiffOn_const.mul hA12_cd)).differentiableOn one_ne_zero
    · exact (contDiffOn_const.sub (contDiffOn_const.mul hA12_cd)).differentiableOn one_ne_zero
  rw [current_conservation_iff e_four (w_four ρ₀ A_11 A_12 A_22) hU X_ek u_ek
      hXek_cd huek_cd hXek_pos hw_diff hp]
  obtain ⟨_, hpb⟩ := pullback_weyl_conjugate_div_and_log_harmonic hU ρ₀ ε_s hε_sq
    hρ_cd hz_cd hG11_cd hG12_cd hG22_cd hρ_pos hG_det hz0 hz1
  have hwp : (ρ_c p, z_c p) ∈ weylHalfPlane := hρ_pos p hp
  constructor
  · -- `normResidual = 0`
    obtain ⟨hlap_X, hgrad_X⟩ := hpb p hp hX_cd2 (M_fn := fun _ => (1 : ℝ)) contDiffOn_const
    obtain ⟨_, hgrad_u⟩ := hpb p hp hu_cd2 (M_fn := fun _ => (1 : ℝ)) contDiffOn_const
    unfold normResidual weightedLaplacian
    have hlap_X' :
        weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22)
          (fun i => directional (e_four i) X_ek) p =
        (G_11 p * (pderiv2_0 ρ_c p) ^ 2 +
         2 * G_12 p * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
         G_22 p * (pderiv2_1 ρ_c p) ^ 2) *
          (pderiv2_0 (fun w => w.1 * pderiv2_0 (fun v => ekErnstX M v.1 v.2) w) (ρ_c p, z_c p) +
           pderiv2_1 (fun w => w.1 * pderiv2_1 (fun v => ekErnstX M v.1 v.2) w) (ρ_c p, z_c p)) := by
      simpa [X_ek, one_mul, mul_one] using hlap_X
    have hp1_pull :
        pderiv2_1 (fun w : ℝ × ℝ => w.1 * pderiv2_1 (fun v => ekErnstX M v.1 v.2) w)
          (ρ_c p, z_c p) =
        ρ_c p * pderiv2_1 (pderiv2_1 (fun v => ekErnstX M v.1 v.2)) (ρ_c p, z_c p) := by
      unfold pderiv2_1
      have hd1 : DifferentiableAt ℝ (directional ((0 : ℝ), (1 : ℝ)) (fun v => ekErnstX M v.1 v.2))
          (ρ_c p, z_c p) :=
        (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ))
          (hX_cd2.contDiffAt (isOpen_weylHalfPlane.mem_nhds hwp))).differentiableAt one_ne_zero
      have hd_fst : DifferentiableAt ℝ (fun w : ℝ × ℝ => w.1) (ρ_c p, z_c p) :=
        differentiableAt_fst
      rw [directional_mul_real ((0 : ℝ), (1 : ℝ)) hd_fst hd1]
      have hfst0 : directional ((0 : ℝ), (1 : ℝ)) (fun w : ℝ × ℝ => w.1) (ρ_c p, z_c p) = 0 := by
        unfold directional
        change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) (ρ_c p, z_c p) ((0 : ℝ), (1 : ℝ)) = 0
        rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]
        rfl
      rw [hfst0, zero_mul, zero_add]
    rw [hlap_X', hp1_pull]
    change X_ek p * _ - (∑ i : Fin 4, w_four ρ₀ A_11 A_12 A_22 i p * (directional (e_four i) X_ek p) ^ 2) +
        (∑ i : Fin 4, w_four ρ₀ A_11 A_12 A_22 i p * (directional (e_four i) u_ek p) ^ 2) = 0
    rw [hgrad_X, hgrad_u]
    have hnorm0 := ekErnst_norm_eq_zero hM ha_W_sq hwp
    dsimp only [X_ek] at hnorm0 ⊢
    linear_combination
      (G_11 p * (pderiv2_0 ρ_c p) ^ 2 +
       2 * G_12 p * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
       G_22 p * (pderiv2_1 ρ_c p) ^ 2) * hnorm0
  · -- `twistResidual = 0`
    let M_inv2 : ℝ × ℝ → ℝ := fun w => 1 / (ekErnstX M w.1 w.2) ^ 2
    have hMinv2_cd : ContDiffOn ℝ 1 M_inv2 weylHalfPlane :=
      contDiffOn_const.div ((hX_cd2.of_le (by simp)).pow 2)
        fun w hw => pow_ne_zero 2 (ne_of_gt (ekErnstX_pos hM hw w.2))
    obtain ⟨htw, _⟩ := hpb p hp hu_cd2 hMinv2_cd
    have hfl_eq : twistFlux e_four X_ek u_ek =
        fun i y => M_inv2 (ρ_c y, z_c y) * directional (e_four i) u_ek y := by
      ext i y; unfold twistFlux M_inv2 X_ek; ring
    unfold twistResidual
    rw [hfl_eq, htw]
    have harg_eq :
        (fun w : ℝ × ℝ => w.1 * M_inv2 w * pderiv2_0 (fun v => ekErnstU M a_W v.1 v.2) w) =
        (fun w : ℝ × ℝ => w.1 * pderiv2_0 (fun v => ekErnstU M a_W v.1 v.2) w /
          (ekErnstX M w.1 w.2) ^ 2) ∧
        (fun w : ℝ × ℝ => w.1 * M_inv2 w * pderiv2_1 (fun v => ekErnstU M a_W v.1 v.2) w) =
        (fun w : ℝ × ℝ => w.1 * pderiv2_1 (fun v => ekErnstU M a_W v.1 v.2) w /
          (ekErnstX M w.1 w.2) ^ 2) := by
      constructor <;> (ext w; dsimp [M_inv2]; ring)
    rw [harg_eq.1, harg_eq.2, ekErnst_twist_div_zero hM a_W hwp, mul_zero]

/-! ### 3. Elementary 2D Hopf Annulus Strong Maximum Principle for `weightedLaplacian e_four` -/

/-- Squared Euclidean distance `(p.1 - c.1)² + (p.2 - c.2)²` on `ℝ × ℝ`. -/
def eucDistSq2 (p c : ℝ × ℝ) : ℝ :=
  (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2

/-- Closed Euclidean disk `{p : ℝ × ℝ | eucDistSq2 p c ≤ R²}` on `ℝ × ℝ`. -/
def closedEucBall2 (c : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | eucDistSq2 p c ≤ R ^ 2}

lemma eucDistSq2_nonneg (p c : ℝ × ℝ) : 0 ≤ eucDistSq2 p c := by
  unfold eucDistSq2; positivity

lemma eucDistSq2_eq_zero_iff (p c : ℝ × ℝ) : eucDistSq2 p c = 0 ↔ p = c := by
  unfold eucDistSq2
  refine ⟨fun h => ?_, fun h => by subst h; ring⟩
  have h1 : p.1 - c.1 = 0 := by nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg (p.2 - c.2)]
  have h2 : p.2 - c.2 = 0 := by nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg (p.2 - c.2)]
  ext <;> linarith

lemma isClosed_closedEucBall2 (c : ℝ × ℝ) (R : ℝ) : IsClosed (closedEucBall2 c R) :=
  isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)) continuous_const

lemma closedEucBall2_sub_closedBall (c : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) :
    closedEucBall2 c R ⊆ Metric.closedBall c R := by
  intro p hp
  change (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2 at hp
  have h1 : (p.1 - c.1) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p.2 - c.2)]
  have h2 : (p.2 - c.2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p.1 - c.1)]
  have ha1 : |p.1 - c.1| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt h1
  have ha2 : |p.2 - c.2| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt h2
  rw [Metric.mem_closedBall, Prod.dist_eq]
  exact max_le ha1 ha2

lemma isCompact_closedEucBall2 (c : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closedEucBall2 c R) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_closedEucBall2 c R)
    (closedEucBall2_sub_closedBall c hR)

/-- Parallelogram-law strict midpoint touching inequality on `ℝ × ℝ`:
if `c' = (1/2) (c + p_star)`, `eucDistSq2 p_star c = (2 R')²`, `eucDistSq2 p c' ≤ R'²`, and
`p ≠ p_star`, then `eucDistSq2 p c < (2 R')²`. -/
lemma eucDistSq2_lt_of_midpoint {c p_star p : ℝ × ℝ} {R' : ℝ}
    (hdist : eucDistSq2 p_star c = (2 * R') ^ 2)
    (hle : eucDistSq2 p ((1 / 2 : ℝ) * (c.1 + p_star.1), (1 / 2 : ℝ) * (c.2 + p_star.2)) ≤ R' ^ 2)
    (hne : p ≠ p_star) :
    eucDistSq2 p c < (2 * R') ^ 2 := by
  have hp_pos : 0 < eucDistSq2 p p_star :=
    lt_of_le_of_ne (eucDistSq2_nonneg p p_star)
      (Ne.symm fun h0 => hne ((eucDistSq2_eq_zero_iff p p_star).mp h0))
  have hpar :
      eucDistSq2 p c + eucDistSq2 p p_star =
        2 * eucDistSq2 p ((1 / 2 : ℝ) * (c.1 + p_star.1), (1 / 2 : ℝ) * (c.2 + p_star.2)) +
        (1 / 2 : ℝ) * eucDistSq2 p_star c := by
    unfold eucDistSq2; ring
  linarith

/-- Second-derivative test for `weightedLaplacian` at an interior local maximum. -/
lemma weightedLaplacian_nonpos_of_isLocalMax
    {ι : Type*} [Fintype ι] (e : ι → ℝ × ℝ) (w : ι → (ℝ × ℝ) → ℝ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 2 H U)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    (hw_d : ∀ i, DifferentiableAt ℝ (w i) p₀)
    (hw_nn : ∀ i, 0 ≤ w i p₀)
    (hmax : IsLocalMax H p₀) :
    weightedLaplacian e w H p₀ ≤ 0 := by
  have hH_ca : ContDiffAt ℝ 2 H p₀ := hH.contDiffAt (hU.mem_nhds hp₀)
  unfold weightedLaplacian weightedDivergence
  refine Finset.sum_nonpos fun i _ => ?_
  simp only [smul_eq_mul]
  have hdH_i : DifferentiableAt ℝ (directional (e i) H) p₀ :=
    (directional_contDiffAt (n := 1) (e i) hH_ca).differentiableAt one_ne_zero
  rw [directional_mul_real (e i) (hw_d i) hdH_i]
  -- 1D restriction `g(t) = H (p₀ + t • e i)`:
  let γ : ℝ → ℝ × ℝ := fun t => p₀ + t • e i
  have hγ_cd : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = p₀ := by simp [γ]
  let g : ℝ → ℝ := fun t => H (γ t)
  have hg_max : IsLocalMax g 0 := by
    have htend : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
    have hmax' : {x : ℝ × ℝ | H x ≤ H p₀} ∈ 𝓝 p₀ := hmax
    filter_upwards [htend.preimage_mem_nhds (by simpa [hγ0] using hmax')] with t ht
    simpa [g, hγ0] using ht
  have hdir1_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g (directional (e i) H (γ t)) t := by
    filter_upwards [hγ_cd.continuous.continuousAt.preimage_mem_nhds
      (by simpa [hγ0] using hU.mem_nhds hp₀)] with t ht
    have hHt : DifferentiableAt ℝ H (γ t) :=
      (hH.contDiffAt (hU.mem_nhds ht)).differentiableAt (by decide)
    have hγ_hd : HasDerivAt γ (e i) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (e i)).const_add p₀
    exact hHt.hasFDerivAt.comp_hasDerivAt t hγ_hd
  have hg'_eq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t => directional (e i) H (γ t) :=
    hdir1_ev.mono fun t ht => ht.deriv
  have hg'0 : directional (e i) H p₀ = 0 := by
    have h1 : deriv g 0 = 0 := hg_max.deriv_eq_zero
    have h2 : deriv g 0 = directional (e i) H (γ 0) := hg'_eq.self_of_nhds
    rw [hγ0] at h2
    exact h2.symm.trans h1
  have hg''0 : HasDerivAt (deriv g) (directional (e i) (directional (e i) H) p₀) 0 := by
    have hγ_hd0 : HasDerivAt γ (e i) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add p₀
    have hdH_at0 : HasFDerivAt (directional (e i) H)
        (fderiv ℝ (directional (e i) H) p₀) (γ 0) := by
      rw [hγ0]; exact hdH_i.hasFDerivAt
    exact (hdH_at0.comp_hasDerivAt 0 hγ_hd0).congr_of_eventuallyEq hg'_eq
  have h2_le : directional (e i) (directional (e i) H) p₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlim : Tendsto (fun s : ℝ => deriv g s / s) (nhdsWithin 0 (Ioi 0))
        (nhds (directional (e i) (directional (e i) H) p₀)) :=
      tendsto_div_nhdsGT_zero hg_max.deriv_eq_zero hg''0
    have hmax_ev : ∀ᶠ s in 𝓝 (0 : ℝ), g s ≤ g 0 := hg_max
    obtain ⟨r_pos, hr_pos, hr_all⟩ := Metric.eventually_nhds_iff.mp
      (Filter.Eventually.and hmax_ev (hdir1_ev.and
        (hγ_cd.continuous.continuousAt.preimage_mem_nhds
          (by simpa [hγ0] using hU.mem_nhds hp₀))))
    have hIoo_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), s ∈ Ioo (0 : ℝ) r_pos :=
      Ioo_mem_nhdsGT hr_pos
    have hpos_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < deriv g s / s ∧ s < r_pos :=
      Filter.Eventually.and (hlim.eventually (lt_mem_nhds hpos))
        (hIoo_ev.mono fun _ hs => hs.2)
    have hex : ∃ t > (0 : ℝ), t < r_pos ∧ ∀ s ∈ Ioo (0 : ℝ) t, 0 < deriv g s := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
      obtain ⟨δ_p, hδ_p, hδ_prop⟩ := hpos_ev
      let t := min (r_pos / 2) (δ_p / 2)
      have ht_pos : 0 < t := lt_min (half_pos hr_pos) (half_pos hδ_p)
      refine ⟨t, ht_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos), ?_⟩
      intro s hs
      have hsd : dist s 0 < δ_p := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (le_of_lt (half_lt_self hδ_p)))
      have hq := (hδ_prop hsd hs.1).1
      exact (div_pos_iff_of_pos_right hs.1).mp hq
    obtain ⟨t, ht_pos, ht_lt, hderiv_pos⟩ := hex
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      intro s hs
      have hsd : dist s 0 < r_pos := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 ht_lt
      exact (hr_all hsd).2.1.continuousAt.continuousWithinAt
    have hg_hd_oo : ∀ s ∈ Ioo 0 t, HasDerivAt g (deriv g s) s := by
      intro s hs
      have hsd : dist s 0 < r_pos := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_trans hs.2 ht_lt
      exact (hr_all hsd).2.1.differentiableAt.hasDerivAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht_pos hg_cont hg_hd_oo
    have hgt_le : g t ≤ g 0 := by
      refine (hr_all ?_).1
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
    have hsl_pos : 0 < (g t - g 0) / (t - 0) := by
      rw [← hξ_eq]; exact hderiv_pos ξ hξ_mem
    have hdiff_pos : 0 < g t - g 0 := (div_pos_iff_of_pos_right (by linarith)).mp hsl_pos
    linarith
  rw [hg'0, mul_zero, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (hw_nn i) h2_le

/-- Hopf radial exponential barrier `Φ(p) = exp(-α eucDistSq2 p c) - exp(-α R_ann²)` has strictly
positive `weightedLaplacian e_four w` on the closed annulus `r_in² ≤ eucDistSq2 p c ≤ R_out²`. -/
lemma exists_hopf_barrier_pos_laplacian2
    {r₂ c_w : ℝ} (hc_w : 0 < c_w)
    {w : Fin 4 → (ℝ × ℝ) → ℝ}
    (hw_cd : ∀ i, ContDiffOn ℝ 1 (w i) (Metric.ball (0 : ℝ × ℝ) r₂))
    (hw_lo : ∀ i, ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r₂, c_w ≤ w i p)
    {c : ℝ × ℝ} {r_in R_ann R_out : ℝ}
    (hr_in : 0 < r_in) (hR_out : 0 ≤ R_out)
    (hsub : closedEucBall2 c R_out ⊆ Metric.ball (0 : ℝ × ℝ) r₂) :
    ∃ α > (0 : ℝ),
      let Φ : ℝ × ℝ → ℝ := fun p =>
        Real.exp (-α * eucDistSq2 p c) - Real.exp (-α * R_ann ^ 2)
      ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      (∀ p, eucDistSq2 p c = R_ann ^ 2 → Φ p = 0) ∧
      (∀ p, R_ann ^ 2 < eucDistSq2 p c → Φ p < 0) ∧
      (∀ p, Φ p ≤ 1) ∧
      (∀ p, r_in ^ 2 ≤ eucDistSq2 p c → eucDistSq2 p c ≤ R_out ^ 2 →
        0 < weightedLaplacian e_four w Φ p) := by
  let B_box := Metric.ball (0 : ℝ × ℝ) r₂
  have hK : IsCompact (closedEucBall2 c R_out) := isCompact_closedEucBall2 c hR_out
  let L_lin : ℝ × ℝ → ℝ := fun p =>
    ∑ i : Fin 4,
      (w i p * ((e_four i).1 ^ 2 + (e_four i).2 ^ 2) +
       directional (e_four i) (w i) p *
         ((p.1 - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2))
  have hL_cont : ContinuousOn L_lin (closedEucBall2 c R_out) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hwi_ca : ∀ p ∈ closedEucBall2 c R_out, ContDiffAt ℝ 1 (w i) p :=
      fun p hp => (hw_cd i).contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hp))
    have hwi_cont : ContinuousOn (w i) (closedEucBall2 c R_out) :=
      fun p hp => (hwi_ca p hp).continuousAt.continuousWithinAt
    have hdwi_cont : ContinuousOn (directional (e_four i) (w i)) (closedEucBall2 c R_out) := by
      intro p hp
      have hc0 : ContDiffAt ℝ 0 (directional (e_four i) (w i)) p :=
        directional_contDiffAt (n := 0) (e_four i) (hwi_ca p hp)
      exact hc0.continuousAt.continuousWithinAt
    exact (hwi_cont.mul continuousOn_const).add
      (hdwi_cont.mul
        ((((continuous_fst.sub continuous_const).mul continuous_const).add
          ((continuous_snd.sub continuous_const).mul continuous_const)).continuousOn))
  obtain ⟨B_lin, hB_lin_pos, hB_lin_ge⟩ :
      ∃ B_lin > (0 : ℝ), ∀ p ∈ closedEucBall2 c R_out, L_lin p ≤ B_lin := by
    rcases (closedEucBall2 c R_out).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
      rw [hemp] at hp; exact False.elim hp
    · obtain ⟨p_m, hp_m, hmax⟩ := hK.exists_isMaxOn hne hL_cont
      refine ⟨max 1 (L_lin p_m), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp => ?_⟩
      exact le_trans (hmax hp) (le_max_right _ _)
  let α : ℝ := B_lin / (c_w * r_in ^ 2) + 1
  have hden_pos : 0 < c_w * r_in ^ 2 := mul_pos hc_w (sq_pos_of_pos hr_in)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let Φ : ℝ × ℝ → ℝ := fun p => Real.exp (-α * eucDistSq2 p c) - Real.exp (-α * R_ann ^ 2)
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have hs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => eucDistSq2 p c) :=
      ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)
    exact (Real.contDiff_exp.comp (contDiff_const.mul hs_cd)).sub contDiff_const
  refine ⟨α, hα_pos, hΦ_cd, ?_, ?_, ?_, ?_⟩
  · intro p hp; dsimp [Φ]; rw [hp, sub_self]
  · intro p hp; dsimp [Φ]
    have hlt : -α * eucDistSq2 p c < -α * R_ann ^ 2 := by nlinarith
    linarith [Real.exp_lt_exp.mpr hlt]
  · intro p; dsimp [Φ]
    have hle0 : -α * eucDistSq2 p c ≤ 0 := by
      have := eucDistSq2_nonneg p c; nlinarith
    have hexp_le1 : Real.exp (-α * eucDistSq2 p c) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr hle0
    have hexp_pos : 0 < Real.exp (-α * R_ann ^ 2) := Real.exp_pos _
    linarith
  · intro p hrin hrout
    have hp_K : p ∈ closedEucBall2 c R_out := hrout
    have hp_B : p ∈ B_box := hsub hp_K
    -- Compute `directional (e_four i) Φ` and second derivative explicitly:
    have hdir1 : ∀ (i : Fin 4) (y : ℝ × ℝ),
        directional (e_four i) Φ y =
          (-2 * α * ((y.1 - c.1) * (e_four i).1 + (y.2 - c.2) * (e_four i).2)) *
            Real.exp (-α * eucDistSq2 y c) := by
      intro i y
      have h0 : pderiv2_0 Φ y = -2 * α * (y.1 - c.1) * Real.exp (-α * eucDistSq2 y c) := by
        rw [pderiv2_0_eq_deriv _ y (hΦ_cd.differentiable (by simp) y)]
        have h1 : HasDerivAt (fun s => -α * ((s - c.1) ^ 2 + (y.2 - c.2) ^ 2))
            (-2 * α * (y.1 - c.1)) y.1 := by
          have hs : HasDerivAt (fun s : ℝ => (s - c.1) ^ 2 + (y.2 - c.2) ^ 2)
              (2 * (y.1 - c.1)) y.1 := by
            simpa using (((hasDerivAt_id' y.1).sub_const c.1).fun_pow 2).add_const ((y.2 - c.2) ^ 2)
          exact (hs.const_mul (-α)).congr_deriv (by ring)
        exact (((h1.exp).sub_const (Real.exp (-α * R_ann ^ 2))).congr_deriv
          (by unfold eucDistSq2; ring)).deriv
      have h1' : pderiv2_1 Φ y = -2 * α * (y.2 - c.2) * Real.exp (-α * eucDistSq2 y c) := by
        rw [pderiv2_1_eq_deriv _ y (hΦ_cd.differentiable (by simp) y)]
        have h1 : HasDerivAt (fun t => -α * ((y.1 - c.1) ^ 2 + (t - c.2) ^ 2))
            (-2 * α * (y.2 - c.2)) y.2 := by
          have ht : HasDerivAt (fun t : ℝ => (y.1 - c.1) ^ 2 + (t - c.2) ^ 2)
              (2 * (y.2 - c.2)) y.2 := by
            simpa using (((hasDerivAt_id' y.2).sub_const c.2).fun_pow 2).const_add ((y.1 - c.1) ^ 2)
          exact (ht.const_mul (-α)).congr_deriv (by ring)
        exact (((h1.exp).sub_const (Real.exp (-α * R_ann ^ 2))).congr_deriv
          (by unfold eucDistSq2; ring)).deriv
      unfold directional
      rw [fderiv_apply_prod2, h0, h1']; ring
    have hdir2 : ∀ i : Fin 4,
        directional (e_four i) (directional (e_four i) Φ) p =
          (4 * α ^ 2 * ((p.1 - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2) ^ 2 -
           2 * α * ((e_four i).1 ^ 2 + (e_four i).2 ^ 2)) *
            Real.exp (-α * eucDistSq2 p c) := by
      intro i
      let lin_i : ℝ × ℝ → ℝ := fun y =>
        -2 * α * ((y.1 - c.1) * (e_four i).1 + (y.2 - c.2) * (e_four i).2)
      let exp_fn : ℝ × ℝ → ℝ := fun y => Real.exp (-α * eucDistSq2 y c)
      have heq_fn : directional (e_four i) Φ = fun y => lin_i y * exp_fn y := by
        ext y; exact hdir1 i y
      rw [heq_fn]
      have hlin_d : DifferentiableAt ℝ lin_i p :=
        (differentiableAt_const (-2 * α)).fun_mul
          (((differentiableAt_fst.fun_sub (differentiableAt_const c.1)).fun_mul
              (differentiableAt_const (e_four i).1)).fun_add
            ((differentiableAt_snd.fun_sub (differentiableAt_const c.2)).fun_mul
              (differentiableAt_const (e_four i).2)))
      have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) exp_fn :=
        Real.contDiff_exp.comp
          (contDiff_const.mul (((contDiff_fst.sub contDiff_const).pow 2).add
            ((contDiff_snd.sub contDiff_const).pow 2)))
      have hexp_d : DifferentiableAt ℝ exp_fn p := hexp_cd.differentiable (by simp) p
      rw [directional_mul_real (e_four i) hlin_d hexp_d]
      have hd_exp : directional (e_four i) exp_fn p = lin_i p * exp_fn p := by
        have hfn : Φ = fun y => exp_fn y - Real.exp (-α * R_ann ^ 2) := rfl
        have hd_sub := directional_sub_real (e_four i) hexp_d
          (differentiableAt_const (Real.exp (-α * R_ann ^ 2)))
        rw [directional_const, sub_zero] at hd_sub
        rw [← hd_sub, ← hfn, hdir1 i p]
      have hd_lin : directional (e_four i) lin_i p =
          -2 * α * ((e_four i).1 ^ 2 + (e_four i).2 ^ 2) := by
        have h0 : pderiv2_0 lin_i p = -2 * α * (e_four i).1 := by
          rw [pderiv2_0_eq_deriv _ p hlin_d]
          have hd : HasDerivAt (fun s : ℝ =>
              -2 * α * ((s - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2))
              (-2 * α * (e_four i).1) p.1 := by
            have h1 := (((hasDerivAt_id' p.1).sub_const c.1).mul_const (e_four i).1).add_const
              ((p.2 - c.2) * (e_four i).2)
            exact (h1.const_mul (-2 * α)).congr_deriv (by ring)
          exact hd.deriv
        have h1 : pderiv2_1 lin_i p = -2 * α * (e_four i).2 := by
          rw [pderiv2_1_eq_deriv _ p hlin_d]
          have hd : HasDerivAt (fun t : ℝ =>
              -2 * α * ((p.1 - c.1) * (e_four i).1 + (t - c.2) * (e_four i).2))
              (-2 * α * (e_four i).2) p.2 := by
            have h1' := (((hasDerivAt_id' p.2).sub_const c.2).mul_const (e_four i).2).const_add
              ((p.1 - c.1) * (e_four i).1)
            exact (h1'.const_mul (-2 * α)).congr_deriv (by ring)
          exact hd.deriv
        unfold directional
        rw [fderiv_apply_prod2, h0, h1]; ring
      rw [hd_lin, hd_exp]
      dsimp [lin_i, exp_fn]; ring
    have hlap_eq :
        weightedLaplacian e_four w Φ p =
          Real.exp (-α * eucDistSq2 p c) *
            (4 * α ^ 2 *
              (∑ i : Fin 4, w i p *
                ((p.1 - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2) ^ 2) -
             2 * α * L_lin p) := by
      unfold weightedLaplacian weightedDivergence
      have hterm : ∀ i : Fin 4,
          directional (e_four i) (fun y => w i y • directional (e_four i) Φ y) p =
            Real.exp (-α * eucDistSq2 p c) *
              (4 * α ^ 2 * w i p *
                ((p.1 - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2) ^ 2 -
               2 * α *
                (w i p * ((e_four i).1 ^ 2 + (e_four i).2 ^ 2) +
                 directional (e_four i) (w i) p *
                   ((p.1 - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2))) := by
        intro i
        simp only [smul_eq_mul]
        have hwi_d : DifferentiableAt ℝ (w i) p :=
          ((hw_cd i).contDiffAt (Metric.isOpen_ball.mem_nhds hp_B)).differentiableAt one_ne_zero
        have hdΦ_d : DifferentiableAt ℝ (directional (e_four i) Φ) p :=
          (directional_contDiffAt (n := 1) (e_four i)
            ((hΦ_cd.contDiffAt).of_le (by simp))).differentiableAt one_ne_zero
        rw [directional_mul_real (e_four i) hwi_d hdΦ_d, hdir1 i p, hdir2 i]
        ring
      simp_rw [hterm]
      dsimp [L_lin]
      simp only [Fin.sum_univ_four]
      ring
    rw [hlap_eq]
    refine mul_pos (Real.exp_pos _) ?_
    have hquad_lo :
        c_w * r_in ^ 2 ≤
          ∑ i : Fin 4, w i p *
            ((p.1 - c.1) * (e_four i).1 + (p.2 - c.2) * (e_four i).2) ^ 2 := by
      have hw0 := hw_lo 0 p hp_B
      have hw1 := hw_lo 1 p hp_B
      have hw2 : 0 ≤ w 2 p := le_trans (le_of_lt hc_w) (hw_lo 2 p hp_B)
      have hw3 : 0 ≤ w 3 p := le_trans (le_of_lt hc_w) (hw_lo 3 p hp_B)
      simp only [Fin.sum_univ_four, Fin.isValue, e_four]
      have h2_nn : 0 ≤ w 2 p * ((p.1 - c.1) * 1 + (p.2 - c.2) * 1) ^ 2 :=
        mul_nonneg hw2 (sq_nonneg _)
      have h3_nn : 0 ≤ w 3 p * ((p.1 - c.1) * 1 + (p.2 - c.2) * (-1)) ^ 2 :=
        mul_nonneg hw3 (sq_nonneg _)
      have h01 : c_w * eucDistSq2 p c ≤
          w 0 p * ((p.1 - c.1) * 1 + (p.2 - c.2) * 0) ^ 2 +
          w 1 p * ((p.1 - c.1) * 0 + (p.2 - c.2) * 1) ^ 2 := by
        unfold eucDistSq2
        nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg (p.2 - c.2)]
      nlinarith [mul_le_mul_of_nonneg_left hrin (le_of_lt hc_w)]
    have hL_up : L_lin p ≤ B_lin := hB_lin_ge p hp_K
    have hα_mul : B_lin < α * (c_w * r_in ^ 2) := by
      dsimp [α]
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hden_pos), one_mul]
      linarith
    nlinarith [hquad_lo, hL_up, hα_pos, hα_mul, hB_lin_pos]

private lemma eucDistSq2_triangle_two (a m b : ℝ × ℝ) :
    eucDistSq2 a b ≤ 2 * (eucDistSq2 a m + eucDistSq2 m b) := by
  unfold eucDistSq2
  nlinarith [sq_nonneg ((a.1 - m.1) - (m.1 - b.1)),
             sq_nonneg ((a.2 - m.2) - (m.2 - b.2))]

private lemma closedEucBall2_sub_annulus2 {p p_star c' : ℝ × ℝ} {R' : ℝ} (hR' : 0 < R')
    (hp_star_c' : eucDistSq2 p_star c' = R' ^ 2)
    (hp : p ∈ closedEucBall2 p_star (R' / 2)) :
    (R' / 2) ^ 2 ≤ eucDistSq2 p c' ∧ eucDistSq2 p c' ≤ (2 * R') ^ 2 := by
  let s : ℝ := Real.sqrt (eucDistSq2 p p_star)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = eucDistSq2 p p_star := Real.sq_sqrt (eucDistSq2_nonneg p p_star)
  have hd_p : s ≤ R' / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R' / 2)]
    exact Real.sqrt_le_sqrt hp
  have hd_c' : Real.sqrt (eucDistSq2 p_star c') = R' := by
    rw [hp_star_c', Real.sqrt_sq (le_of_lt hR')]
  have hcs_sq :
      ((p.1 - p_star.1) * (p_star.1 - c'.1) + (p.2 - p_star.2) * (p_star.2 - c'.2)) ^ 2 ≤
        eucDistSq2 p p_star * eucDistSq2 p_star c' := by
    unfold eucDistSq2
    nlinarith [sq_nonneg ((p.1 - p_star.1) * (p_star.2 - c'.2) -
                          (p.2 - p_star.2) * (p_star.1 - c'.1))]
  have hcs :
      |(p.1 - p_star.1) * (p_star.1 - c'.1) + (p.2 - p_star.2) * (p_star.2 - c'.2)| ≤
        s * R' := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (((p.1 - p_star.1) * (p_star.1 - c'.1) +
            (p.2 - p_star.2) * (p_star.2 - c'.2)) ^ 2)
        ≤ Real.sqrt (eucDistSq2 p p_star * eucDistSq2 p_star c') := Real.sqrt_le_sqrt hcs_sq
      _ = s * Real.sqrt (eucDistSq2 p_star c') :=
          Real.sqrt_mul (eucDistSq2_nonneg p p_star) _
      _ = s * R' := by rw [hd_c']
  have hexp :
      eucDistSq2 p c' =
        s ^ 2 + R' ^ 2 +
        2 * ((p.1 - p_star.1) * (p_star.1 - c'.1) + (p.2 - p_star.2) * (p_star.2 - c'.2)) := by
    rw [hs_sq, ← hp_star_c']
    unfold eucDistSq2; ring
  have habs := abs_le.mp hcs
  rw [hexp]
  constructor
  · have hlo1 : (R' - s) ^ 2 ≤ s ^ 2 + R' ^ 2 +
        2 * ((p.1 - p_star.1) * (p_star.1 - c'.1) + (p.2 - p_star.2) * (p_star.2 - c'.2)) := by
      linarith [habs.1, show (R' - s) ^ 2 = s ^ 2 + R' ^ 2 - 2 * (s * R') by ring]
    have hlo2 : (R' / 2) ^ 2 ≤ (R' - s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact le_trans hlo2 hlo1
  · have hhi1 : s ^ 2 + R' ^ 2 +
        2 * ((p.1 - p_star.1) * (p_star.1 - c'.1) + (p.2 - p_star.2) * (p_star.2 - c'.2)) ≤
        (R' + s) ^ 2 := by
      linarith [habs.2, show (R' + s) ^ 2 = s ^ 2 + R' ^ 2 + 2 * (s * R') by ring]
    have hhi2 : (R' + s) ^ 2 ≤ (2 * R') ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact le_trans hhi1 hhi2

/-- **2D Hopf Strong Maximum Principle on `Metric.ball (0 : ℝ × ℝ) r₂`**:
if `0 ≤ weightedLaplacian e_four w G` on `B_box = Metric.ball 0 r₂` (`w_i ≥ c_w > 0`) and `G`
attains its maximum on `B_box` at `0`, then `G` is constant on `B_box`. -/
theorem strong_max_principle_e_four_ball2
    {r₂ c_w : ℝ} (_hr₂ : 0 < r₂) (hc_w : 0 < c_w)
    {w : Fin 4 → (ℝ × ℝ) → ℝ}
    (hw_cd : ∀ i, ContDiffOn ℝ 1 (w i) (Metric.ball (0 : ℝ × ℝ) r₂))
    (hw_lo : ∀ i, ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r₂, c_w ≤ w i p)
    {G : ℝ × ℝ → ℝ} (hG_cd : ContDiffOn ℝ 2 G (Metric.ball (0 : ℝ × ℝ) r₂))
    (hG_sub : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r₂, 0 ≤ weightedLaplacian e_four w G p)
    (hG_max0 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r₂, G p ≤ G 0) :
    ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r₂, G p = G 0 := by
  let B_box := Metric.ball (0 : ℝ × ℝ) r₂
  let M_max : ℝ := G 0
  have hG_cont : ContinuousOn G B_box := hG_cd.continuousOn
  intro p_out hp_out
  refine le_antisymm (hG_max0 p_out hp_out) ?_
  by_contra hlt_out
  push Not at hlt_out
  have hp_out_ne : p_out ≠ 0 := by
    intro h0; rw [h0] at hlt_out; exact lt_irrefl _ hlt_out
  -- 1. Exit point `y₀ = t₀ • p_out` along the segment `[0, 1]`:
  let γ : ℝ → ℝ × ℝ := fun t => t • p_out
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B_box := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at hp_out ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hp_out
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let T_set : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun t => G (γ t)) ⁻¹' {M_max}
  have h0_T : (0 : ℝ) ∈ T_set := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ, M_max]⟩
  have hT_bdd : BddAbove T_set := ⟨1, fun _ ht => ht.1.2⟩
  have hT_closed : IsClosed T_set := by
    have hcont_Icc : ContinuousOn (fun t => G (γ t)) (Icc (0 : ℝ) 1) :=
      hG_cont.comp hγ_cont.continuousOn hγ_mem
    exact hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t₀ : ℝ := sSup T_set
  have ht₀_T : t₀ ∈ T_set := hT_closed.csSup_mem ⟨0, h0_T⟩ hT_bdd
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_T.1.2 fun h1 => by
    have : G p_out = M_max := by simpa [γ, h1] using ht₀_T.2
    linarith
  let y₀ : ℝ × ℝ := γ t₀
  have hy₀_B : y₀ ∈ B_box := hγ_mem t₀ ht₀_T.1
  have hy₀_G : G y₀ = M_max := ht₀_T.2
  -- 2. Pick `δ_b > 0` with `Metric.ball y₀ (4 * δ_b) ⊆ B_box` and `t₁ ∈ (t₀, 1]` near `t₀`:
  obtain ⟨r_y, hr_y_pos, hr_y_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y₀ hy₀_B
  let δ_b : ℝ := r_y / 4
  have hδ_b_pos : 0 < δ_b := by dsimp [δ_b]; positivity
  have hball_4δ : Metric.ball y₀ (4 * δ_b) ⊆ B_box := by
    have : 4 * δ_b = r_y := by dsimp [δ_b]; ring
    rwa [this]
  have hd_pout_pos : 0 < Real.sqrt (eucDistSq2 p_out 0) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (eucDistSq2_nonneg p_out 0)
      (Ne.symm fun h0 => hp_out_ne ((eucDistSq2_eq_zero_iff p_out 0).mp h0)))
  let step_t : ℝ := min ((1 - t₀) / 2) (δ_b / (4 * Real.sqrt (eucDistSq2 p_out 0)))
  have hstep_pos : 0 < step_t := lt_min (by linarith) (by positivity)
  let t₁ : ℝ := t₀ + step_t
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := by
    have : step_t ≤ (1 - t₀) / 2 := min_le_left _ _
    exact ⟨by linarith [ht₀_T.1.1], by linarith⟩
  have ht₀_lt_t₁ : t₀ < t₁ := by dsimp [t₁]; linarith
  let c : ℝ × ℝ := γ t₁
  have hc_B : c ∈ B_box := hγ_mem t₁ ht₁_Icc
  have hc_lt : G c < M_max := by
    refine lt_of_le_of_ne (hG_max0 c hc_B) fun heq => ?_
    have ht₁_T : t₁ ∈ T_set := ⟨ht₁_Icc, heq⟩
    linarith [le_csSup hT_bdd ht₁_T]
  have hcy₀_sq : eucDistSq2 c y₀ < (δ_b / 2) ^ 2 := by
    have h1 : eucDistSq2 c y₀ = step_t ^ 2 * eucDistSq2 p_out 0 := by
      dsimp [c, y₀, γ, t₁, eucDistSq2]; ring
    have h2 : step_t ≤ δ_b / (4 * Real.sqrt (eucDistSq2 p_out 0)) := min_le_right _ _
    have h3 : step_t * Real.sqrt (eucDistSq2 p_out 0) ≤ δ_b / 4 := by
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt hd_pout_pos)
      rwa [div_mul_eq_div_div, div_mul_cancel₀ _ (ne_of_gt hd_pout_pos)] at this
    have h4 : (step_t * Real.sqrt (eucDistSq2 p_out 0)) ^ 2 =
        step_t ^ 2 * eucDistSq2 p_out 0 := by
      rw [mul_pow, Real.sq_sqrt (eucDistSq2_nonneg p_out 0)]
    rw [h1, ← h4]
    have h5 : (step_t * Real.sqrt (eucDistSq2 p_out 0)) ^ 2 ≤ (δ_b / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h6 : (δ_b / 4) ^ 2 < (δ_b / 2) ^ 2 := by
      have : 0 < δ_b ^ 2 := sq_pos_of_pos hδ_b_pos
      linarith [show (δ_b / 4) ^ 2 = δ_b ^ 2 / 16 by ring,
                show (δ_b / 2) ^ 2 = δ_b ^ 2 / 4 by ring]
    exact lt_of_le_of_lt h5 h6
  -- 3. Closest point `p_star ∈ K_near` to `c`:
  let D_2δ := closedEucBall2 y₀ (2 * δ_b)
  have hD_2δ_sub_B : D_2δ ⊆ B_box := fun p hp => by
    apply hball_4δ
    have hcb := closedEucBall2_sub_closedBall y₀ (by positivity : 0 ≤ 2 * δ_b) hp
    rw [Metric.mem_closedBall] at hcb
    rw [Metric.mem_ball]
    linarith
  let K_near : Set (ℝ × ℝ) := D_2δ ∩ G ⁻¹' {M_max}
  have hy₀_Kn : y₀ ∈ K_near := ⟨by unfold D_2δ closedEucBall2 eucDistSq2; simp; positivity, hy₀_G⟩
  have hKn_closed : IsClosed K_near :=
    (hG_cont.mono hD_2δ_sub_B).preimage_isClosed_of_isClosed
      (isClosed_closedEucBall2 y₀ (2 * δ_b)) isClosed_singleton
  have hKn_comp : IsCompact K_near :=
    (isCompact_closedEucBall2 y₀ (by positivity)).of_isClosed_subset hKn_closed
      Set.inter_subset_left
  obtain ⟨p_star, hp_star, hmin_star⟩ := hKn_comp.exists_isMinOn ⟨y₀, hy₀_Kn⟩
    (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)).continuousOn
  let R_ann : ℝ := Real.sqrt (eucDistSq2 p_star c)
  have hp_star_ne_c : p_star ≠ c := fun heq => by
    have : G p_star = M_max := hp_star.2
    rw [heq] at this; linarith
  have hR_ann_sq : R_ann ^ 2 = eucDistSq2 p_star c := Real.sq_sqrt (eucDistSq2_nonneg p_star c)
  have hR_ann_pos : 0 < R_ann :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (eucDistSq2_nonneg p_star c)
      (Ne.symm fun h0 => hp_star_ne_c ((eucDistSq2_eq_zero_iff p_star c).mp h0)))
  have hR_ann_lt : R_ann < δ_b / 2 := by
    have hle_y₀ : eucDistSq2 p_star c ≤ eucDistSq2 y₀ c := hmin_star hy₀_Kn
    have hsym : eucDistSq2 y₀ c = eucDistSq2 c y₀ := by unfold eucDistSq2; ring
    have hlt_sq : R_ann ^ 2 < (δ_b / 2) ^ 2 := by linarith
    rw [← Real.sqrt_sq (le_of_lt hR_ann_pos), ← Real.sqrt_sq (by positivity : 0 ≤ δ_b / 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  have hR_ann_sq_lt : R_ann ^ 2 < δ_b ^ 2 / 4 := by
    have hle_y₀ : eucDistSq2 p_star c ≤ eucDistSq2 y₀ c := hmin_star hy₀_Kn
    have hsym : eucDistSq2 y₀ c = eucDistSq2 c y₀ := by unfold eucDistSq2; ring
    linarith [hR_ann_sq, hcy₀_sq, show (δ_b / 2) ^ 2 = δ_b ^ 2 / 4 by ring]
  have hopen_ball_clear : ∀ p, eucDistSq2 p c < R_ann ^ 2 → p ∈ B_box ∧ G p < M_max := by
    intro p hp_lt
    have hpy₀ : eucDistSq2 p y₀ ≤ (2 * δ_b) ^ 2 := by
      have htri2 := eucDistSq2_triangle_two p c y₀
      have hδ2_pos : 0 < δ_b ^ 2 := sq_pos_of_pos hδ_b_pos
      linarith [htri2, hp_lt, hR_ann_sq_lt, hcy₀_sq,
                show (δ_b / 2) ^ 2 = δ_b ^ 2 / 4 by ring,
                show (2 * δ_b) ^ 2 = 4 * δ_b ^ 2 by ring]
    have hp_D : p ∈ D_2δ := hpy₀
    have hp_B : p ∈ B_box := hD_2δ_sub_B hp_D
    refine ⟨hp_B, lt_of_le_of_ne (hG_max0 p hp_B) fun hG_eq => ?_⟩
    have hp_Kn : p ∈ K_near := ⟨hp_D, hG_eq⟩
    have hge : eucDistSq2 p_star c ≤ eucDistSq2 p c := hmin_star hp_Kn
    linarith [hR_ann_sq]
  -- 4. Midpoint touching ball `closedEucBall2 c' R'` (`R' = R_ann / 2`) & Hopf annulus:
  let c' : ℝ × ℝ := ((1 / 2 : ℝ) * (c.1 + p_star.1), (1 / 2 : ℝ) * (c.2 + p_star.2))
  let R' : ℝ := R_ann / 2
  have hR'_pos : 0 < R' := half_pos hR_ann_pos
  have hp_star_c' : eucDistSq2 p_star c' = R' ^ 2 := by
    have : eucDistSq2 p_star c' = (1 / 4 : ℝ) * eucDistSq2 p_star c := by
      unfold eucDistSq2; dsimp [c']; ring
    rw [this, ← hR_ann_sq]; dsimp [R']; ring
  let ρ_star : ℝ := R' / 2
  let r_in : ℝ := R' / 2
  let R_out : ℝ := 2 * R'
  have hρ_star_pos : 0 < ρ_star := half_pos hR'_pos
  have hCout_sub : closedEucBall2 c' R_out ⊆ B_box := by
    intro p hp
    apply hball_4δ
    have hc'c : eucDistSq2 c' c = R' ^ 2 := by
      have : eucDistSq2 c' c = (1 / 4 : ℝ) * eucDistSq2 p_star c := by
        unfold eucDistSq2; dsimp [c']; ring
      rw [this, ← hR_ann_sq]; dsimp [R']; ring
    have hpc := eucDistSq2_triangle_two p c' c
    have hpy₀ := eucDistSq2_triangle_two p c y₀
    have hp_lt_sq : eucDistSq2 p y₀ < (4 * δ_b) ^ 2 := by
      have h1 : eucDistSq2 p c' ≤ R_ann ^ 2 := by
        have : R_out = R_ann := by dsimp [R_out, R']; ring
        simpa [closedEucBall2, this] using hp
      have h2 : R' ^ 2 = R_ann ^ 2 / 4 := by dsimp [R']; ring
      have hδ2_pos : 0 < δ_b ^ 2 := sq_pos_of_pos hδ_b_pos
      linarith [hpc, hpy₀, hc'c, h1, h2, hR_ann_sq_lt, hcy₀_sq, hδ2_pos,
                show (δ_b / 2) ^ 2 = δ_b ^ 2 / 4 by ring,
                show (4 * δ_b) ^ 2 = 16 * δ_b ^ 2 by ring]
    have h1 : (p.1 - y₀.1) ^ 2 < (4 * δ_b) ^ 2 := by
      unfold eucDistSq2 at hp_lt_sq
      linarith [sq_nonneg (p.2 - y₀.2)]
    have h2 : (p.2 - y₀.2) ^ 2 < (4 * δ_b) ^ 2 := by
      unfold eucDistSq2 at hp_lt_sq
      linarith [sq_nonneg (p.1 - y₀.1)]
    have ha1 : |p.1 - y₀.1| < 4 * δ_b := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * δ_b)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have ha2 : |p.2 - y₀.2| < 4 * δ_b := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * δ_b)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ha1 ha2
  have hDstar_in_ann : ∀ p ∈ closedEucBall2 p_star ρ_star,
      r_in ^ 2 ≤ eucDistSq2 p c' ∧ eucDistSq2 p c' ≤ R_out ^ 2 :=
    fun p hp => closedEucBall2_sub_annulus2 hR'_pos hp_star_c' hp
  obtain ⟨α, _, hΦ_cd, hΦ_zero, hΦ_neg, hΦ_le1, hΦ_lap⟩ :=
    exists_hopf_barrier_pos_laplacian2 hc_w hw_cd hw_lo hρ_star_pos
      (by dsimp [R_out]; positivity) (R_ann := R') hCout_sub
  let Φ : ℝ × ℝ → ℝ := fun p => Real.exp (-α * eucDistSq2 p c') - Real.exp (-α * R' ^ 2)
  -- 5. Choose `η > 0` so `G p + η * Φ p < M_max` on `S_star = {p | eucDistSq2 p p_star = ρ_star²}`:
  let D_star := closedEucBall2 p_star ρ_star
  have hD_star_sub_B : D_star ⊆ B_box := fun p hp => hCout_sub (hDstar_in_ann p hp).2
  let S_star : Set (ℝ × ℝ) := {p : ℝ × ℝ | eucDistSq2 p p_star = ρ_star ^ 2}
  have hS_star_sub_D : S_star ⊆ D_star := fun p hp => le_of_eq hp
  have hS_star_closed : IsClosed S_star :=
    isClosed_eq (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const
  have hS_star_comp : IsCompact S_star :=
    (isCompact_closedEucBall2 p_star (le_of_lt hρ_star_pos)).of_isClosed_subset
      hS_star_closed hS_star_sub_D
  let K_in : Set (ℝ × ℝ) := S_star ∩ closedEucBall2 c' R'
  have hKin_closed : IsClosed K_in :=
    hS_star_closed.inter (isClosed_closedEucBall2 c' R')
  have hKin_comp : IsCompact K_in := hS_star_comp.of_isClosed_subset hKin_closed Set.inter_subset_left
  have hKin_lt : ∀ p ∈ K_in, G p < M_max := by
    intro p ⟨hp_S, hp_c'⟩
    have hp_ne : p ≠ p_star := by
      intro h0; rw [h0] at hp_S
      have : eucDistSq2 p_star p_star = 0 := (eucDistSq2_eq_zero_iff p_star p_star).mpr rfl
      change eucDistSq2 p_star p_star = ρ_star ^ 2 at hp_S
      rw [this] at hp_S
      linarith [sq_pos_of_pos hρ_star_pos]
    have h2R' : eucDistSq2 p_star c = (2 * R') ^ 2 := by
      rw [← hR_ann_sq]; dsimp [R']; ring
    have hlt_c := eucDistSq2_lt_of_midpoint h2R' hp_c' hp_ne
    rw [← h2R', ← hR_ann_sq] at hlt_c
    exact (hopen_ball_clear p hlt_c).2
  obtain ⟨η, hη_pos, hη_bnd⟩ : ∃ η > (0 : ℝ), ∀ p ∈ S_star, G p + η * Φ p < M_max := by
    rcases K_in.eq_empty_or_nonempty with hKin_emp | hKin_ne
    · refine ⟨1, zero_lt_one, fun p hp_S => ?_⟩
      have hgt : R' ^ 2 < eucDistSq2 p c' := by
        by_contra hnot; push Not at hnot
        have : p ∈ K_in := ⟨hp_S, hnot⟩
        rw [hKin_emp] at this; exact this
      have hneg : Φ p < 0 := hΦ_neg p hgt
      have hle : G p ≤ M_max := hG_max0 p (hD_star_sub_B (hS_star_sub_D hp_S))
      linarith
    · have hKin_sub_B : K_in ⊆ B_box :=
        Set.inter_subset_left.trans (hS_star_sub_D.trans hD_star_sub_B)
      obtain ⟨p₁, hp₁, hmax₁⟩ := hKin_comp.exists_isMaxOn hKin_ne (hG_cont.mono hKin_sub_B)
      let δ_gap : ℝ := (M_max - G p₁) / 2
      have hGp₁_lt : G p₁ < M_max := hKin_lt p₁ hp₁
      have hδ_gap_pos : 0 < δ_gap := by dsimp [δ_gap]; linarith
      refine ⟨δ_gap / 2, half_pos hδ_gap_pos, fun p hp_S => ?_⟩
      rcases le_or_gt (eucDistSq2 p c') (R' ^ 2) with hle_R' | hgt_R'
      · have hp_Kin : p ∈ K_in := ⟨hp_S, hle_R'⟩
        have hGp_le : G p ≤ G p₁ := hmax₁ hp_Kin
        have hΦ_le : Φ p ≤ 1 := hΦ_le1 p
        have hmul_le : (δ_gap / 2) * Φ p ≤ δ_gap / 2 :=
          mul_le_of_le_one_right (le_of_lt (half_pos hδ_gap_pos)) hΦ_le
        dsimp [δ_gap] at hmul_le ⊢
        linarith [hGp₁_lt, hGp_le, hmul_le]
      · have hneg : Φ p < 0 := hΦ_neg p hgt_R'
        have hGp_le : G p ≤ M_max := hG_max0 p (hD_star_sub_B (hS_star_sub_D hp_S))
        have hmul_neg : (δ_gap / 2) * Φ p < 0 :=
          mul_neg_of_pos_of_neg (half_pos hδ_gap_pos) hneg
        linarith
  -- 6. Maximize `H = G + η * Φ` on compact `D_star`:
  let H : ℝ × ℝ → ℝ := fun p => G p + η * Φ p
  have hp_star_D : p_star ∈ D_star := by unfold D_star closedEucBall2 eucDistSq2; simp; positivity
  have hH_cd : ContDiffOn ℝ 2 H B_box :=
    hG_cd.add (contDiffOn_const.mul (hΦ_cd.contDiffOn.of_le (by simp)))
  obtain ⟨p_max, hp_max_D, hp_max_isMax⟩ :=
    (isCompact_closedEucBall2 p_star (le_of_lt hρ_star_pos)).exists_isMaxOn ⟨p_star, hp_star_D⟩
      (hH_cd.continuousOn.mono hD_star_sub_B)
  have hH_pstar : H p_star = M_max := by
    have h0 : Φ p_star = 0 := hΦ_zero p_star hp_star_c'
    dsimp [H]; rw [hp_star.2, h0, mul_zero, add_zero]
  have hH_ge : M_max ≤ H p_max := by rw [← hH_pstar]; exact hp_max_isMax hp_star_D
  have hp_max_not_S : p_max ∉ S_star := fun hp_S =>
    not_lt_of_ge hH_ge (hη_bnd p_max hp_S)
  have hp_max_open : eucDistSq2 p_max p_star < ρ_star ^ 2 :=
    lt_of_le_of_ne hp_max_D hp_max_not_S
  have hp_max_loc : IsLocalMax H p_max := by
    have hopen_disk : IsOpen {p : ℝ × ℝ | eucDistSq2 p p_star < ρ_star ^ 2} :=
      isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const
    filter_upwards [hopen_disk.mem_nhds hp_max_open] with y hy
    exact hp_max_isMax (le_of_lt hy)
  have hp_max_B : p_max ∈ B_box := hD_star_sub_B hp_max_D
  have hw_d_max : ∀ i, DifferentiableAt ℝ (w i) p_max := fun i =>
    ((hw_cd i).contDiffAt (Metric.isOpen_ball.mem_nhds hp_max_B)).differentiableAt one_ne_zero
  have hw_nn_max : ∀ i, 0 ≤ w i p_max := fun i =>
    le_trans (le_of_lt hc_w) (hw_lo i p_max hp_max_B)
  have hlap_le : weightedLaplacian e_four w H p_max ≤ 0 :=
    weightedLaplacian_nonpos_of_isLocalMax e_four w Metric.isOpen_ball hH_cd hp_max_B
      hw_d_max hw_nn_max hp_max_loc
  have hlap_add : weightedLaplacian e_four w H p_max =
      weightedLaplacian e_four w G p_max + η * weightedLaplacian e_four w Φ p_max :=
    weightedLaplacian_add_const_mul e_four w Metric.isOpen_ball η hp_max_B hw_d_max
      hG_cd (hΦ_cd.contDiffOn.of_le (by simp))
  have hlap_Φ_pos : 0 < weightedLaplacian e_four w Φ p_max :=
    hΦ_lap p_max (hDstar_in_ann p_max hp_max_D).1 (hDstar_in_ann p_max hp_max_D).2
  have hlap_G_nn : 0 ≤ weightedLaplacian e_four w G p_max := hG_sub p_max hp_max_B
  linarith [mul_pos hη_pos hlap_Φ_pos]

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
