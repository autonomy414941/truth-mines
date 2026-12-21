module

public import TruthMines.MultiplicativeBsdRegulator.ThetaAndThirdKindPeriods
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Piecewise
public import TruthMines.Core.NumberTheory.Transcendence.Curves.GM.Cover
public import TruthMines.Core.NumberTheory.Transcendence.Deep.Lisse.EtGalois
public import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Holomorphic Elliptic Parametrization, Symmetric Theta Doubling, and Third-Kind Period Formula

Builds on `ThetaAndThirdKindPeriods` to establish:
1. **Section 1 (`HolomorphicEllipticParametrizationAndRealDoubles`)**:
   Nonvanishing `A ≠ 0 ∧ B ≠ 0` under `1 < ‖j‖_p`, scaled holomorphic parametrization `(XE, YE, ZE)`
   with lattice `periodLattice ω₁ ω₂`, derivatives `deriv XE = 2 YE` and `deriv YE = 3 XE² + A`,
   analytic group homomorphism `ellipticParamPoint_add`, reality on `ℝ \ (ω₁ • ℤ)`, and real
   uniformization `z_S ∈ (0, ω₁)` of every non-zero rational double `S = 2 • R`.
2. **Section 2 (`SymmetricThetaDoublingAndArchimedeanHeight`)**:
   Entire symmetric theta function `thetaSym`, `logDeriv (thetaSym ω₁ q) = -ZE ω₁ q`, global theta
   doubling `thetaSym (2 z) = C_doub * (YE z * thetaSym z ^ 4)` via `logDeriv_eqOn_iff` on
   `(2⁻¹ • Λ)ᶜ`, compact-circle archimedean height telescoping, and
   `4 ĥ_E(S) = log ‖Ψ_S(3 z_S) / Ψ_S(2 z_S)‖ + log r_S`.
3. **Section 3 (`ThirdKindLegendrePeriodIdentity`)**:
   Punctured elliptic cover `puncturedEllipticCover : Cover L_S`, `ℤ × ℤ` lattice-quotient covering
   `isAddQuotientCoveringMap_ellCoverMap`, `regularWord` integration of `dX / (2 Y)`,
   `X dX / (2 Y)`, and `2 y_S dX / ((X - x_S)(2 Y))` across all path and loop homotopy classes, and
   the depth-1 rational-coefficient canonical height period identity for `8 ω₁ ĥ_E(S)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

namespace TruthMines.MultiplicativeBsdRegulator

/-! ## Section 1: Holomorphic Elliptic Parametrization and Real Uniformization of Doubles -/

section HolomorphicEllipticParametrizationAndRealDoubles

/-- Any integral short Weierstrass elliptic curve `y² = x³ + A x + B` (`A, B ∈ ℤ`) with
multiplicative reduction `1 < ‖j‖_p` at some prime `p` automatically satisfies
`4 A³ + 27 B² ≠ 0`, `A ≠ 0` (`j ≠ 0`), and `B ≠ 0` (`j ≠ 1728`). -/
theorem shortIntegralA_ne_zero_and_B_ne_zero_of_mult (A B : ℤ)
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hJ : 1 < ‖((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[p])).j‖) :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 := by
  have hΔ_ne0 : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
  have hΔ_eq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := shortWeierstrassCurve_Δ (A : ℚ) (B : ℚ)
  have hdisc_Q : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0 := by
    intro h0; apply hΔ_ne0; rw [hΔ_eq, h0, mul_zero]
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0; apply hdisc_Q; exact_mod_cast h0
  rw [WeierstrassCurve.map_j] at hJ
  have hc4_eq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).c₄ = -48 * (A : ℚ) := by
    simp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hj_eq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).j =
      (-48 * (A : ℚ)) ^ 3 / (-16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2)) := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val]
    change ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ)⁻¹ *
      (shortWeierstrassCurve (A : ℚ) (B : ℚ)).c₄ ^ 3 = _
    rw [hc4_eq, hΔ_eq, inv_mul_eq_div]
  refine ⟨hdisc, ?_, ?_⟩
  · intro hA0
    have hj0 : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).j = 0 := by
      rw [hj_eq, hA0]; simp
    rw [hj0, map_zero, norm_zero] at hJ
    linarith
  · intro hB0
    have hj1728 : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).j = ((1728 : ℤ) : ℚ) := by
      rw [hj_eq, hB0]
      have hA_ne0 : (A : ℚ) ≠ 0 := by
        intro hA0
        apply hdisc_Q
        rw [hA0, hB0]; norm_num
      field_simp [hA_ne0]; ring
    rw [hj1728] at hJ
    have hcast : algebraMap ℚ ℚ_[p] ((1728 : ℤ) : ℚ) = ((1728 : ℤ) : ℚ_[p]) := by simp
    rw [hcast] at hJ
    have hle1 : ‖((1728 : ℤ) : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] 1728
    linarith

/-- Exponential uniformizing coordinate `u(z) = exp(2 π i z / ω₁)`. -/
def uParam (ω₁ : ℝ) (z : ℂ) : ℂ :=
  cexp (2 * Real.pi * I * z / (ω₁ : ℂ))

/-- Scaling factor `λ = 2 π i / ω₁`. -/
def scaleLam (ω₁ : ℝ) : ℂ :=
  2 * Real.pi * I / (ω₁ : ℂ)

theorem scaleLam_ne_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) : scaleLam ω₁ ≠ 0 := by
  unfold scaleLam
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hω₁.ne')

theorem uParam_eq_cexp_scaleLam (ω₁ : ℝ) (z : ℂ) :
    uParam ω₁ z = cexp (scaleLam ω₁ * z) := by
  unfold uParam scaleLam
  congr 1; ring

theorem uParam_ne_zero (ω₁ : ℝ) (z : ℂ) : uParam ω₁ z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Unit wrapper for `uParam ω₁ z`. -/
def uParamUnit (ω₁ : ℝ) (z : ℂ) : ℂˣ :=
  Units.mk0 (uParam ω₁ z) (uParam_ne_zero ω₁ z)

theorem uParam_zero (ω₁ : ℝ) : uParam ω₁ 0 = 1 := by
  simp [uParam]

theorem uParam_add {ω₁ : ℝ} (_hω₁ : 0 < ω₁) (z₁ z₂ : ℂ) :
    uParam ω₁ (z₁ + z₂) = uParam ω₁ z₁ * uParam ω₁ z₂ := by
  simp only [uParam_eq_cexp_scaleLam, mul_add, Complex.exp_add]

theorem uParam_neg (ω₁ : ℝ) (z : ℂ) :
    uParam ω₁ (-z) = (uParam ω₁ z)⁻¹ := by
  simp only [uParam_eq_cexp_scaleLam, mul_neg, Complex.exp_neg]

theorem uParam_sub {ω₁ : ℝ} (hω₁ : 0 < ω₁) (z₁ z₂ : ℂ) :
    uParam ω₁ (z₁ - z₂) = uParam ω₁ z₁ * (uParam ω₁ z₂)⁻¹ := by
  rw [sub_eq_add_neg, uParam_add hω₁, uParam_neg]

theorem uParam_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (z : ℂ) :
    uParam ω₁ (z + (ω₁ : ℂ)) = uParam ω₁ z := by
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  rw [uParam_add hω₁]
  have h1 : uParam ω₁ (ω₁ : ℂ) = 1 := by
    unfold uParam
    rw [mul_div_cancel_right₀ _ hω₁_ne]
    exact Complex.exp_two_pi_mul_I
  rw [h1, mul_one]

/-- Period lattice `Λ = ℤ ω₁ + ℤ ω₂ ⊂ ℂ`. -/
def periodLattice (ω₁ : ℝ) (ω₂ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ m₁ m₂ : ℤ, z = (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂}

theorem zero_mem_periodLattice (ω₁ : ℝ) (ω₂ : ℂ) :
    (0 : ℂ) ∈ periodLattice ω₁ ω₂ :=
  ⟨0, 0, by simp⟩

theorem neg_mem_periodLattice {ω₁ : ℝ} {ω₂ z : ℂ} (hz : z ∈ periodLattice ω₁ ω₂) :
    -z ∈ periodLattice ω₁ ω₂ := by
  obtain ⟨m₁, m₂, rfl⟩ := hz
  exact ⟨-m₁, -m₂, by push_cast; ring⟩

theorem add_mem_periodLattice {ω₁ : ℝ} {ω₂ z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ periodLattice ω₁ ω₂) (h₂ : z₂ ∈ periodLattice ω₁ ω₂) :
    z₁ + z₂ ∈ periodLattice ω₁ ω₂ := by
  obtain ⟨a₁, a₂, rfl⟩ := h₁
  obtain ⟨b₁, b₂, rfl⟩ := h₂
  exact ⟨a₁ + b₁, a₂ + b₂, by push_cast; ring⟩

theorem sub_mem_periodLattice {ω₁ : ℝ} {ω₂ z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ periodLattice ω₁ ω₂) (h₂ : z₂ ∈ periodLattice ω₁ ω₂) :
    z₁ - z₂ ∈ periodLattice ω₁ ω₂ := by
  rw [sub_eq_add_neg]; exact add_mem_periodLattice h₁ (neg_mem_periodLattice h₂)

/-- Fundamental characterization: for `ω₁ > 0`, `ω₂ = ω₁ * τ`, and `q = exp(2 π i τ)`,
`z ∈ periodLattice ω₁ ω₂ ↔ ∃ m : ℤ, q ^ m * uParam ω₁ z = 1`. -/
theorem mem_periodLattice_iff_pow_mul_uParam {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ↔
      ∃ m : ℤ, (cexp (2 * Real.pi * I * (τ : ℂ))) ^ m * uParam ω₁ z = 1 := by
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨m₁, m₂, rfl⟩
    refine ⟨-m₂, ?_⟩
    rw [← Complex.exp_int_mul, uParam, ← Complex.exp_add]
    have hexp : ((-m₂ : ℤ) : ℂ) * (2 * Real.pi * I * (τ : ℂ)) +
        2 * Real.pi * I * ((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (ω₁ : ℂ) =
        (m₁ : ℂ) * (2 * Real.pi * I) := by
      push_cast; field_simp [hω₁_ne]; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  · rintro ⟨m, hm⟩
    rw [← Complex.exp_int_mul, uParam, ← Complex.exp_add, Complex.exp_eq_one_iff] at hm
    obtain ⟨k, hk⟩ := hm
    refine ⟨k, -m, ?_⟩
    have hdiv : (m : ℂ) * (τ : ℂ) + z / (ω₁ : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc 2 * Real.pi * I * ((m : ℂ) * (τ : ℂ) + z / (ω₁ : ℂ))
          = (m : ℂ) * (2 * Real.pi * I * (τ : ℂ)) + 2 * Real.pi * I * z / (ω₁ : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * I) := hk
        _ = 2 * Real.pi * I * (k : ℂ) := by ring
    have hmul := congrArg (· * (ω₁ : ℂ)) hdiv
    rw [add_mul, div_mul_cancel₀ _ hω₁_ne] at hmul
    push_cast
    linear_combination hmul

theorem countable_periodLattice (ω₁ : ℝ) (ω₂ : ℂ) :
    (periodLattice ω₁ ω₂).Countable := by
  let f : ℤ × ℤ → ℂ := fun p ↦ (p.1 : ℂ) * (ω₁ : ℂ) + (p.2 : ℂ) * ω₂
  have hsub : periodLattice ω₁ ω₂ ⊆ Set.range f := by
    rintro z ⟨m₁, m₂, rfl⟩; exact ⟨(m₁, m₂), rfl⟩
  exact (Set.countable_range f).mono hsub

theorem isClosed_periodLattice {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) :
    IsClosed (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) := by
  set ω₂ : ℂ := (ω₁ : ℂ) * (τ : ℂ)
  have hω₂_im : 0 < ω₂.im := by
    dsimp [ω₂]; simp [Complex.mul_im, hω₁, τ.im_pos]
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  -- Show there are only finitely many `(m₁, m₂) ∈ ℤ × ℤ` inside `closedBall z 1`.
  let R_m₂ : ℕ := Nat.ceil ((|z.im| + 1) / ω₂.im) + 1
  let R_m₁ : ℕ := Nat.ceil ((|z.re| + 1 + (R_m₂ : ℝ) * |ω₂.re|) / ω₁) + 1
  let S_fin : Finset ℂ :=
    ((Finset.Icc (-(R_m₁ : ℤ)) (R_m₁ : ℤ)) ×ˢ (Finset.Icc (-(R_m₂ : ℤ)) (R_m₂ : ℤ))).image
      (fun p : ℤ × ℤ ↦ (p.1 : ℂ) * (ω₁ : ℂ) + (p.2 : ℂ) * ω₂)
  have hz_not_S : z ∉ S_fin := by
    intro hmem
    obtain ⟨⟨m₁, m₂⟩, _, heq⟩ := Finset.mem_image.mp hmem
    exact hz ⟨m₁, m₂, heq.symm⟩
  have hS_closed : IsClosed (S_fin : Set ℂ) := S_fin.finite_toSet.isClosed
  obtain ⟨ε, hε_pos, hball_S⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl z hz_not_S
  refine ⟨min ε 1, lt_min hε_pos zero_lt_one, fun w hw hlat ↦ ?_⟩
  have hw_ε : w ∈ Metric.ball z ε :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))
  have hw_1 : dist w z < 1 :=
    (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
  obtain ⟨m₁, m₂, rfl⟩ := hlat
  apply hball_S hw_ε
  rw [Finset.mem_coe]
  refine Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [Finset.mem_Icc]
    have hre_diff : |((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂.re) - z.re| < 1 := by
      have h1 : |(((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂) - z).re| ≤
          ‖((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂) - z‖ := Complex.abs_re_le_norm _
      rw [← dist_eq_norm] at h1
      simpa [Complex.sub_re, Complex.add_re, Complex.mul_re] using h1.trans_lt hw_1
    have hm₂_abs : |(m₂ : ℝ)| ≤ (R_m₂ : ℝ) := by
      have him_diff : |(m₂ : ℝ) * ω₂.im - z.im| < 1 := by
        have h1 : |(((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂) - z).im| ≤
            ‖((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂) - z‖ := Complex.abs_im_le_norm _
        rw [← dist_eq_norm] at h1
        simpa [Complex.sub_im, Complex.add_im, Complex.mul_im] using h1.trans_lt hw_1
      have h2 : |(m₂ : ℝ) * ω₂.im| ≤ |z.im| + 1 := by
        have htri := abs_add_le ((m₂ : ℝ) * ω₂.im - z.im) z.im
        rw [sub_add_cancel] at htri; linarith [abs_lt.mp him_diff]
      rw [abs_mul, abs_of_pos hω₂_im] at h2
      have h3 : |(m₂ : ℝ)| ≤ (|z.im| + 1) / ω₂.im := (le_div_iff₀ hω₂_im).mpr h2
      have hceil : (|z.im| + 1) / ω₂.im ≤ (R_m₂ : ℝ) := by
        dsimp [R_m₂]; push_cast
        linarith [Nat.le_ceil ((|z.im| + 1) / ω₂.im)]
      exact h3.trans hceil
    have hm₁_mul : |(m₁ : ℝ) * ω₁| ≤ |z.re| + 1 + (R_m₂ : ℝ) * |ω₂.re| := by
      have htri1 := abs_add_le (((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂.re) - z.re)
        (z.re - (m₂ : ℝ) * ω₂.re)
      have heq_s : (((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂.re) - z.re) + (z.re - (m₂ : ℝ) * ω₂.re) =
          (m₁ : ℝ) * ω₁ := by ring
      rw [heq_s] at htri1
      have htri2 := abs_sub (z.re) ((m₂ : ℝ) * ω₂.re)
      rw [abs_mul] at htri2
      have hm2w : |(m₂ : ℝ)| * |ω₂.re| ≤ (R_m₂ : ℝ) * |ω₂.re| :=
        mul_le_mul_of_nonneg_right hm₂_abs (abs_nonneg _)
      linarith [abs_lt.mp hre_diff]
    rw [abs_mul, abs_of_pos hω₁] at hm₁_mul
    have hm₁_div : |(m₁ : ℝ)| ≤ (|z.re| + 1 + (R_m₂ : ℝ) * |ω₂.re|) / ω₁ :=
      (le_div_iff₀ hω₁).mpr hm₁_mul
    have hm₁_R : |(m₁ : ℝ)| < (R_m₁ : ℝ) := by
      refine hm₁_div.trans_lt ?_
      dsimp [R_m₁]; push_cast
      linarith [Nat.le_ceil ((|z.re| + 1 + (R_m₂ : ℝ) * |ω₂.re|) / ω₁)]
    rw [abs_lt] at hm₁_R
    have hm₁_lo : -(R_m₁ : ℤ) < m₁ := by exact_mod_cast hm₁_R.1
    have hm₁_hi : m₁ < (R_m₁ : ℤ) := by exact_mod_cast hm₁_R.2
    exact ⟨hm₁_lo.le, hm₁_hi.le⟩
  · rw [Finset.mem_Icc]
    have him_diff : |(m₂ : ℝ) * ω₂.im - z.im| < 1 := by
      have h1 : |(((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂) - z).im| ≤
          ‖((m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂) - z‖ := Complex.abs_im_le_norm _
      rw [← dist_eq_norm] at h1
      simpa [Complex.sub_im, Complex.add_im, Complex.mul_im] using h1.trans_lt hw_1
    have h2 : |(m₂ : ℝ) * ω₂.im| ≤ |z.im| + 1 := by
      have htri := abs_add_le ((m₂ : ℝ) * ω₂.im - z.im) z.im
      rw [sub_add_cancel] at htri; linarith [abs_lt.mp him_diff]
    rw [abs_mul, abs_of_pos hω₂_im] at h2
    have h3 : |(m₂ : ℝ)| ≤ (|z.im| + 1) / ω₂.im := (le_div_iff₀ hω₂_im).mpr h2
    have hm₂_R : |(m₂ : ℝ)| < (R_m₂ : ℝ) := by
      refine h3.trans_lt ?_
      dsimp [R_m₂]; push_cast
      linarith [Nat.le_ceil ((|z.im| + 1) / ω₂.im)]
    rw [abs_lt] at hm₂_R
    have hm₂_lo : -(R_m₂ : ℤ) < m₂ := by exact_mod_cast hm₂_R.1
    have hm₂_hi : m₂ < (R_m₂ : ℤ) := by exact_mod_cast hm₂_R.2
    exact ⟨hm₂_lo.le, hm₂_hi.le⟩

/-- Scaled Weierstrass `X_E(z) = (2 π i / ω₁)² · tateShortX(u(z), q)`. -/
def XE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  scaleLam ω₁ ^ 2 * tateShortX (uParam ω₁ z) q

/-- Scaled Weierstrass `Y_E(z) = (2 π i / ω₁)³ · tateShortY(u(z), q)` (`= ℘'(z)/2`). -/
def YE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  scaleLam ω₁ ^ 3 * tateShortY (uParam ω₁ z) q

/-- Scaled quasi-periodic `Z_E(z) = (2 π i / ω₁) · tateZeta(u(z), q)`. -/
def ZE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  scaleLam ω₁ * tateZeta (uParam ω₁ z) q

theorem XE_neg (ω₁ : ℝ) (q z : ℂ) :
    XE ω₁ q (-z) = XE ω₁ q z := by
  simp [XE, uParam_neg, tateShortX_inv]

theorem YE_neg (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    YE ω₁ q (-z) = -YE ω₁ q z := by
  simp only [YE, uParam_neg, complex_tateShortY_inv hq1, mul_neg]

theorem ZE_neg {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {z : ℂ}
    (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (-z) =
      -ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := by
  have hu1 : uParam ω₁ z ≠ 1 := by
    intro h1
    apply hz
    rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ]
    exact ⟨0, by simp [h1]⟩
  simp only [ZE, uParam_neg, complex_tateZeta_inv (uParam_ne_zero ω₁ z) hu1, mul_neg]

theorem XE_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ)
    {w : ℂ} (hw : w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z + w) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨m, hm⟩ := (mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mp hw
  have huw : uParam ω₁ w = q ^ (-m) := by
    rw [_root_.zpow_neg]
    have hm' : uParam ω₁ w * q ^ m = 1 := by rw [mul_comm]; exact hm
    exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq0)).mp hm'
  unfold XE
  rw [uParam_add hω₁, huw, mul_comm (uParam ω₁ z),
    complex_tateShortX_zpow_mul hq0 hq1 (-m)]

theorem YE_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ)
    {w : ℂ} (hw : w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z + w) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨m, hm⟩ := (mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mp hw
  have huw : uParam ω₁ w = q ^ (-m) := by
    rw [_root_.zpow_neg]
    have hm' : uParam ω₁ w * q ^ m = 1 := by rw [mul_comm]; exact hm
    exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq0)).mp hm'
  unfold YE
  rw [uParam_add hω₁, huw, mul_comm (uParam ω₁ z),
    complex_tateShortY_zpow_mul hq0 hq1 (-m)]

/-- Pointwise short Weierstrass cubic equation `YE(z)² = XE(z)³ + A · XE(z) + B` for
`z ∉ periodLattice ω₁ (ω₁ * τ)`. -/
theorem YE_sq_eq_cubic {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ^ 2 =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ^ 3 +
        A * XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z + B := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hu_not_pow : ∀ m : ℤ, q ^ m * uParam ω₁ z ≠ 1 := fun m hm ↦
    hz ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z).mpr ⟨m, hm⟩)
  have hcub := complex_tateShortY_sq_eq_cubic hq0 hq1 (uParam_ne_zero ω₁ z) hu_not_pow
  unfold XE YE
  rw [← hA, ← hB]
  linear_combination (scaleLam ω₁) ^ 6 * hcub

/-- Analytic additive homomorphism `ℂ →+ (shortWeierstrassCurve A B).toAffine.Point` sending
`z ∈ periodLattice ω₁ (ω₁ * τ)` to `0` and `z ∉ periodLattice ω₁ (ω₁ * τ)` to `(XE z, YE z)`. -/
def ellipticParamPoint {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) (z : ℂ) :
    (shortWeierstrassCurve A B).toAffine.Point := by
  classical
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  let lamU : ℂˣ := Units.mk0 (scaleLam ω₁) (scaleLam_ne_zero hω₁)
  have hA' : tateShortA q = ((lamU⁻¹ : ℂˣ) : ℂ) ^ 4 * A := by
    rw [← hA, Units.val_inv_eq_inv_val]; dsimp [lamU]
    field_simp [scaleLam_ne_zero hω₁]
  have hB' : tateShortB q = ((lamU⁻¹ : ℂˣ) : ℂ) ^ 6 * B := by
    rw [← hB, Units.val_inv_eq_inv_val]; dsimp [lamU]
    field_simp [scaleLam_ne_zero hω₁]
  exact shortHomothetyEquiv (lamU⁻¹) hA' hB'
    (complexTateShortPoint hq0 hq1 (uParamUnit ω₁ z))

theorem ellipticParamPoint_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) (z : ℂ) :
    ellipticParamPoint hω₁ τ hA hB z = 0 ↔ z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  classical
  unfold ellipticParamPoint
  dsimp only
  rw [AddEquiv.map_eq_zero_iff, complexTateShortPoint_eq_zero_iff,
    mem_periodLattice_iff_pow_mul_uParam hω₁ τ]
  rfl

theorem ellipticParamPoint_of_not_mem {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    [hEll : (shortWeierstrassCurve A B).IsElliptic]
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ∃ hns : (shortWeierstrassCurve A B).toAffine.Nonsingular
        (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)
        (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z),
      ellipticParamPoint hω₁ τ hA hB z =
        Point.some (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)
          (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) hns := by
  classical
  have hns : (shortWeierstrassCurve A B).toAffine.Nonsingular
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)
      (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    dsimp [shortWeierstrassCurve]
    linear_combination YE_sq_eq_cubic hω₁ τ hA hB hz
  refine ⟨hns, ?_⟩
  unfold ellipticParamPoint
  dsimp only
  have hu : ∀ m : ℤ, (cexp (2 * Real.pi * I * (τ : ℂ))) ^ m * ((uParamUnit ω₁ z : ℂˣ) : ℂ) ≠ 1 :=
    fun m hm ↦ hz ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z).mpr ⟨m, hm⟩)
  rw [complexTateShortPoint_of_not_pow _ _ hu]
  simp [shortHomothetyEquiv, affineCurveEqPointEquiv, variableChangePointEquiv,
    variableChangePointFun, variableChangeX, variableChangeY, XE, YE, uParamUnit]

theorem ellipticParamPoint_add {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) (z₁ z₂ : ℂ) :
    ellipticParamPoint hω₁ τ hA hB (z₁ + z₂) =
      ellipticParamPoint hω₁ τ hA hB z₁ + ellipticParamPoint hω₁ τ hA hB z₂ := by
  classical
  unfold ellipticParamPoint
  dsimp only
  have hu : uParamUnit ω₁ (z₁ + z₂) = uParamUnit ω₁ z₁ * uParamUnit ω₁ z₂ :=
    Units.ext (uParam_add hω₁ z₁ z₂)
  rw [hu, complexTateShortPoint_mul, map_add]

/-- Bundled additive homomorphism `ℂ →+ (shortWeierstrassCurve A B).toAffine.Point`. -/
def ellipticParamAddHom {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) :
    ℂ →+ (shortWeierstrassCurve A B).toAffine.Point where
  toFun := ellipticParamPoint hω₁ τ hA hB
  map_zero' := (ellipticParamPoint_eq_zero_iff hω₁ τ hA hB 0).mpr (zero_mem_periodLattice _ _)
  map_add' := ellipticParamPoint_add hω₁ τ hA hB

theorem ellipticParamPoint_nsmul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    (n : ℕ) (z : ℂ) :
    ellipticParamPoint hω₁ τ hA hB ((n : ℂ) * z) =
      n • ellipticParamPoint hω₁ τ hA hB z := by
  have h := map_nsmul (ellipticParamAddHom hω₁ τ hA hB) n z
  simpa [ellipticParamAddHom] using h

/-- Holomorphic derivative of `ZE` and `XE` at every `z ∉ periodLattice ω₁ (ω₁ * τ)`:
- `HasDerivAt (ZE ω₁ q) (scaleLam ω₁ ^ 2 * (tateShortX (uParam ω₁ z) q + 2 * tateS 1 q - 1/12)) z`,
- `HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z`. -/
theorem hasDerivAt_ZE_and_XE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    HasDerivAt (ZE ω₁ q)
        (scaleLam ω₁ ^ 2 * (tateShortX (uParam ω₁ z) q + 2 * tateS 1 q - 1 / 12)) z ∧
      HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set u := uParam ω₁ z
  have hu0 : u ≠ 0 := uParam_ne_zero ω₁ z
  have hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1 := fun m hm ↦
    hz ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z).mpr ⟨m, hm⟩)
  obtain ⟨δ, M, hδ_pos, _, hM_pos, happrox⟩ :=
    complex_tateZeta_and_tateShortX_mul_one_add_approx hq1 hu0 hu_not_pow
  -- Auxiliary: `f_Z(t) = tateZeta (u * (1 + t)) q` has derivative `tateC 1 u q` at `t = 0`,
  -- and `f_X(t) = tateShortX (u * (1 + t)) q` has derivative `tateD 1 u q` at `t = 0`.
  have hd_fZ : HasDerivAt (fun t : ℂ ↦ tateZeta (u * (1 + t)) q) (tateC 1 u q) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add]
    let KZ : ℝ := M + ‖tateC 2 u q‖ + ‖tateC 3 u q‖ + ‖tateC 4 u q‖ + ‖tateC 5 u q‖
    have hO : (fun t : ℂ ↦ tateZeta (u * (1 + t)) q - tateZeta u q -
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateC 1 u q) t) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound KZ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ_pos zero_lt_one)] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have ht_δ : ‖t‖ ≤ δ := (ht.trans_le (min_le_left _ _)).le
      have ht_1 : ‖t‖ ≤ 1 := (ht.trans_le (min_le_right _ _)).le
      have hap := (happrox ht_δ).1
      have hsmul : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateC 1 u q) t =
          tateC 1 u q * t := by simp [mul_comm]
      rw [hsmul]
      have hid : tateZeta (u * (1 + t)) q - tateZeta u q - tateC 1 u q * t =
          (tateZeta (u * (1 + t)) q -
            (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 +
              tateC 3 u q * t ^ 3 + tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5)) +
          t ^ 2 * (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2 +
            tateC 5 u q * t ^ 3) := by ring
      rw [hid, norm_pow]
      have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht_1
      have h62 : M * ‖t‖ ^ 6 ≤ M * ‖t‖ ^ 2 := by
        calc M * ‖t‖ ^ 6 = M * ‖t‖ ^ 2 * ‖t‖ ^ 4 := by ring
          _ ≤ M * ‖t‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (ht_p 4) (mul_nonneg hM_pos.le (sq_nonneg _))
          _ = M * ‖t‖ ^ 2 := mul_one _
      have htail : ‖t ^ 2 * (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2 +
          tateC 5 u q * t ^ 3)‖ ≤
          (‖tateC 2 u q‖ + ‖tateC 3 u q‖ + ‖tateC 4 u q‖ + ‖tateC 5 u q‖) * ‖t‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have ha1 := norm_add_le (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2)
          (tateC 5 u q * t ^ 3)
        have ha2 := norm_add_le (tateC 2 u q + tateC 3 u q * t) (tateC 4 u q * t ^ 2)
        have ha3 := norm_add_le (tateC 2 u q) (tateC 3 u q * t)
        have hm3 : ‖tateC 3 u q * t‖ ≤ ‖tateC 3 u q‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_1
        have hm4 : ‖tateC 4 u q * t ^ 2‖ ≤ ‖tateC 4 u q‖ := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
        have hm5 : ‖tateC 5 u q * t ^ 3‖ ≤ ‖tateC 5 u q‖ := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 3)
        linarith
      have hadd := norm_add_le
        (tateZeta (u * (1 + t)) q -
          (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 +
            tateC 3 u q * t ^ 3 + tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5))
        (t ^ 2 * (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2 + tateC 5 u q * t ^ 3))
      dsimp only [KZ]; linarith
    have ho2 : (fun t : ℂ ↦ t ^ 2) =o[𝓝 0] (fun t : ℂ ↦ t) := by
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_pow, sq]
      exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg t)
    exact (hO.trans_isLittleO ho2).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [mul_comm]) Filter.EventuallyEq.rfl
  have hd_fX : HasDerivAt (fun t : ℂ ↦ tateShortX (u * (1 + t)) q) (tateD 1 u q) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add]
    let KX : ℝ := M + ‖tateD 2 u q‖ + ‖tateD 3 u q‖ + ‖tateD 4 u q‖
    have hO : (fun t : ℂ ↦ tateShortX (u * (1 + t)) q - tateShortX u q -
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateD 1 u q) t) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound KX ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ_pos zero_lt_one)] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have ht_δ : ‖t‖ ≤ δ := (ht.trans_le (min_le_left _ _)).le
      have ht_1 : ‖t‖ ≤ 1 := (ht.trans_le (min_le_right _ _)).le
      have hap := (happrox ht_δ).2
      have hsmul : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateD 1 u q) t =
          tateD 1 u q * t := by simp [mul_comm]
      rw [hsmul]
      have hid : tateShortX (u * (1 + t)) q - tateShortX u q - tateD 1 u q * t =
          (tateShortX (u * (1 + t)) q -
            (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 +
              tateD 3 u q * t ^ 3 + tateD 4 u q * t ^ 4)) +
          t ^ 2 * (tateD 2 u q + tateD 3 u q * t + tateD 4 u q * t ^ 2) := by ring
      rw [hid, norm_pow]
      have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht_1
      have h52 : M * ‖t‖ ^ 5 ≤ M * ‖t‖ ^ 2 := by
        calc M * ‖t‖ ^ 5 = M * ‖t‖ ^ 2 * ‖t‖ ^ 3 := by ring
          _ ≤ M * ‖t‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (ht_p 3) (mul_nonneg hM_pos.le (sq_nonneg _))
          _ = M * ‖t‖ ^ 2 := mul_one _
      have htail : ‖t ^ 2 * (tateD 2 u q + tateD 3 u q * t + tateD 4 u q * t ^ 2)‖ ≤
          (‖tateD 2 u q‖ + ‖tateD 3 u q‖ + ‖tateD 4 u q‖) * ‖t‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have ha1 := norm_add_le (tateD 2 u q + tateD 3 u q * t) (tateD 4 u q * t ^ 2)
        have ha2 := norm_add_le (tateD 2 u q) (tateD 3 u q * t)
        have hm3 : ‖tateD 3 u q * t‖ ≤ ‖tateD 3 u q‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_1
        have hm4 : ‖tateD 4 u q * t ^ 2‖ ≤ ‖tateD 4 u q‖ := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
        linarith
      have hadd := norm_add_le
        (tateShortX (u * (1 + t)) q -
          (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 +
            tateD 3 u q * t ^ 3 + tateD 4 u q * t ^ 4))
        (t ^ 2 * (tateD 2 u q + tateD 3 u q * t + tateD 4 u q * t ^ 2))
      dsimp only [KX]; linarith
    have ho2 : (fun t : ℂ ↦ t ^ 2) =o[𝓝 0] (fun t : ℂ ↦ t) := by
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_pow, sq]
      exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg t)
    exact (hO.trans_isLittleO ho2).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [mul_comm]) Filter.EventuallyEq.rfl
  -- Compose with `T(w) = cexp (scaleLam ω₁ * (w - z)) - 1`, which satisfies `T z = 0` and
  -- `HasDerivAt T (scaleLam ω₁) z`, and `u * (1 + T w) = uParam ω₁ w`:
  let T : ℂ → ℂ := fun w ↦ cexp (scaleLam ω₁ * (w - z)) - 1
  have hTz : T z = 0 := by simp [T]
  have hdT : HasDerivAt T (scaleLam ω₁) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ scaleLam ω₁ * (w - z)) (scaleLam ω₁ * 1) z :=
      ((hasDerivAt_id z).sub_const z).const_mul (scaleLam ω₁)
    have hexp := hlin.cexp
    simp only [sub_self, mul_zero, Complex.exp_zero, one_mul, mul_one] at hexp
    simpa only [T] using hexp.sub_const (1 : ℂ)
  have hu_T : ∀ w : ℂ, u * (1 + T w) = uParam ω₁ w := by
    intro w
    dsimp only [u, T]
    rw [add_sub_cancel, uParam_eq_cexp_scaleLam, uParam_eq_cexp_scaleLam, ← Complex.exp_add]
    congr 1; ring
  have hC1 : tateC 1 u q = tateShortX u q + 2 * tateS 1 q - 1 / 12 :=
    tateC_one_eq hu0 hu_not_pow
  have hD1 : tateD 1 u q = 2 * tateShortY u q := by
    unfold tateD
    rw [tateC_one_eq hu0 hu_not_pow, tateC_two_eq hu0 hu_not_pow]
    ring
  constructor
  · have hcomp := (hTz ▸ hd_fZ).comp z hdT
    have hmul := hcomp.const_mul (scaleLam ω₁)
    have hZE : HasDerivAt (ZE ω₁ q) (scaleLam ω₁ * (tateC 1 u q * scaleLam ω₁)) z :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [ZE, Function.comp_def]; rw [hu_T w])
    convert hZE using 1
    rw [hC1]; ring
  · have hcomp := (hTz ▸ hd_fX).comp z hdT
    have hmul := hcomp.const_mul (scaleLam ω₁ ^ 2)
    have hXE : HasDerivAt (XE ω₁ q) (scaleLam ω₁ ^ 2 * (tateD 1 u q * scaleLam ω₁)) z :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [XE, Function.comp_def]; rw [hu_T w])
    convert hXE using 1
    rw [hD1]; unfold YE; ring

theorem differentiableOn_XE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) :
    DifferentiableOn ℂ (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))))
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
  fun _ hz ↦ (hasDerivAt_ZE_and_XE hω₁ τ hz).2.differentiableAt.differentiableWithinAt

theorem differentiableOn_YE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) :
    DifferentiableOn ℂ (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))))
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ := by
  set U := (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ
  have hU_open : IsOpen U := (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hder : DifferentiableOn ℂ (deriv (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))))) U :=
    (differentiableOn_XE hω₁ τ).deriv hU_open
  refine (hder.const_smul ((1 / 2 : ℂ))).congr fun z hz ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, (hasDerivAt_ZE_and_XE hω₁ τ hz).2.deriv]
  ring

theorem hasDerivAt_YE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (h2z : 2 * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    YE ω₁ q z ≠ 0 ∧ HasDerivAt (YE ω₁ q) (3 * XE ω₁ q z ^ 2 + A) z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hu : ∀ m : ℤ, q ^ m * uParam ω₁ z ≠ 1 := fun m hm ↦
    hz ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z).mpr ⟨m, hm⟩)
  have hu2 : ∀ m : ℤ, q ^ m * (uParam ω₁ z * uParam ω₁ z) ≠ 1 := by
    intro m hm
    apply h2z
    rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (2 * z),
      show (2 : ℂ) * z = z + z from two_mul z, uParam_add hω₁]
    exact ⟨m, hm⟩
  have hy_s_ne0 := (complex_tateZeta_tangent_slope hq0 hq1 (uParam_ne_zero ω₁ z) hu hu2).2
  have hYE_ne0 : YE ω₁ q z ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (scaleLam_ne_zero hω₁)) hy_s_ne0
  have hU_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hdY : DifferentiableAt ℂ (YE ω₁ q) z :=
    (differentiableOn_YE hω₁ τ).differentiableAt (hU_open.mem_nhds hz)
  have hdY_has : HasDerivAt (YE ω₁ q) (deriv (YE ω₁ q) z) z := hdY.hasDerivAt
  have hdX : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z := (hasDerivAt_ZE_and_XE hω₁ τ hz).2
  have hY2_lhs : HasDerivAt (fun w ↦ YE ω₁ q w ^ 2) (2 * YE ω₁ q z * deriv (YE ω₁ q) z) z := by
    have hcomp : HasDerivAt (fun w ↦ YE ω₁ q w ^ 2)
        (((2 : ℕ) : ℂ) * YE ω₁ q z ^ (2 - 1) * deriv (YE ω₁ q) z) z :=
      (hasDerivAt_pow 2 (YE ω₁ q z)).comp z hdY_has
    simpa using hcomp
  have hY2_rhs : HasDerivAt (fun w ↦ XE ω₁ q w ^ 3 + A * XE ω₁ q w + B)
      ((3 * XE ω₁ q z ^ 2 + A) * (2 * YE ω₁ q z)) z := by
    have h1 : HasDerivAt (fun w ↦ XE ω₁ q w ^ 3) (3 * XE ω₁ q z ^ 2 * (2 * YE ω₁ q z)) z := by
      have hcomp : HasDerivAt (fun w ↦ XE ω₁ q w ^ 3)
          (((3 : ℕ) : ℂ) * XE ω₁ q z ^ (3 - 1) * (2 * YE ω₁ q z)) z :=
        (hasDerivAt_pow 3 (XE ω₁ q z)).comp z hdX
      simpa using hcomp
    have h2 : HasDerivAt (fun w ↦ A * XE ω₁ q w) (A * (2 * YE ω₁ q z)) z :=
      hdX.const_mul A
    have h12 := (h1.add h2).add_const B
    convert h12 using 1; ring
  have hev_eq : (fun w ↦ YE ω₁ q w ^ 2) =ᶠ[𝓝 z]
      (fun w ↦ XE ω₁ q w ^ 3 + A * XE ω₁ q w + B) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact YE_sq_eq_cubic hω₁ τ hA hB hw
  have hder_eq : 2 * YE ω₁ q z * deriv (YE ω₁ q) z =
      (3 * XE ω₁ q z ^ 2 + A) * (2 * YE ω₁ q z) :=
    (hY2_lhs.congr_of_eventuallyEq hev_eq.symm).unique hY2_rhs
  have h2YE_ne : 2 * YE ω₁ q z ≠ 0 := mul_ne_zero (by norm_num) hYE_ne0
  have hd_val : deriv (YE ω₁ q) z = 3 * XE ω₁ q z ^ 2 + A := by
    apply mul_left_cancel₀ h2YE_ne
    linear_combination hder_eq
  exact ⟨hYE_ne0, hd_val ▸ hdY_has⟩

/-- When `q = (q_r : ℂ)` (`|q_r| < 1`) is real and `x : ℝ`, both `XE ω₁ q x` and `YE ω₁ q x`
are real (`im = 0`). -/
theorem im_XE_and_YE_ofReal {ω₁ q_r : ℝ} (_hω₁ : 0 < ω₁) (hq_abs : |q_r| < 1) (x : ℝ) :
    (XE ω₁ (q_r : ℂ) (x : ℂ)).im = 0 ∧ (YE ω₁ (q_r : ℂ) (x : ℂ)).im = 0 := by
  have hq1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq_abs
  set u := uParam ω₁ (x : ℂ)
  have hconj_u : starRingEnd ℂ u = u⁻¹ := by
    dsimp [u, uParam]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, map_ofNat]
    ring
  have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
  have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
    intro v; unfold tateXKernel; simp
  have hconj_YK : ∀ v : ℂ, starRingEnd ℂ (tateYKernel v) = tateYKernel (starRingEnd ℂ v) := by
    intro v; unfold tateYKernel; simp
  have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
    Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq_abs 1)
  have hconj_x : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX u (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX (u⁻¹) (q_r : ℂ) := by
      unfold tateShortX
      rw [tateX_eq_series u (q_r : ℂ), tateX_eq_series (u⁻¹) (q_r : ℂ)]
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_one, map_pow, map_inv₀,
        hconj_s1, hconj_XK, hconj_q, hconj_u, Complex.conj_tsum]
    rw [h1, tateShortX_inv]
  have hconj_y : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = -tateShortY u (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = tateShortY (u⁻¹) (q_r : ℂ) := by
      unfold tateShortY tateY tateX bilateralTateSum
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_pow, map_inv₀,
        hconj_s1, hconj_YK, hconj_XK, hconj_q, hconj_u, Complex.conj_tsum, inv_inv]
    rw [h1, complex_tateShortY_inv hq1]
  have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
    unfold scaleLam; simp [map_div₀, map_ofNat]; ring
  constructor
  · apply Complex.conj_eq_iff_im.mp
    unfold XE
    rw [map_mul, map_pow, hconj_lam, hconj_x]
    ring
  · apply Complex.conj_eq_iff_im.mp
    unfold YE
    rw [map_mul, map_pow, hconj_lam, hconj_y]
    ring

/-- **Real Uniformization of Every Non-Zero Rational Double `S = 2 • R`**:
For `A, B : ℤ` (`(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic`) with real-`q` Tate
parameters `(τ, q_r, ω₁)` (`0 < |q_r| < 1`, `cexp(2 π i τ) = q_r`, `0 < ω₁`), every rational point
`R` on `shortWeierstrassCurve (A : ℚ) (B : ℚ)` with `(2 : ℕ) • R ≠ 0` admits a real period
coordinate `z_S ∈ Set.Ioo 0 ω₁` whose `ℂ`-point `(XE z_S, YE z_S)` equals the base-change of
`S = (2 : ℕ) • R` to `ℂ`. -/
theorem exists_real_uniformization_of_two_nsmul {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq0 : 0 < |q_r|) (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hω₁ : 0 < ω₁)
    (hA : scaleLam ω₁ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ))
    (hB : scaleLam ω₁ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ))
    {R : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (h2R : (2 : ℕ) • R ≠ 0) :
    ∃ z_S ∈ Set.Ioo (0 : ℝ) ω₁,
      (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      XE ω₁ (q_r : ℂ) (z_S : ℂ) = ((shortPointX ((2 : ℕ) • R) : ℚ) : ℂ) ∧
      ∃ (x_S y_S : ℚ) (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_S y_S),
        (2 : ℕ) • R = Point.some x_S y_S hns ∧
        XE ω₁ (q_r : ℂ) (z_S : ℂ) = (x_S : ℂ) ∧
        YE ω₁ (q_r : ℂ) (z_S : ℂ) = (y_S : ℂ) := by
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
    rwa [hq_eq]
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
    rwa [hq_eq]
  have hqC1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq1
  -- Extract coordinates `(x_R, y_R)` of `R` (`y_R ≠ 0`) and `(x_S, y_S)` of `S = 2 • R`:
  rcases R with _ | ⟨x_R, y_R, hns_R⟩
  · exact (h2R (nsmul_zero 2)).elim
  have hy_R_ne0 : y_R ≠ 0 := by
    intro hy0
    apply h2R
    rw [two_nsmul]
    have hneg : y_R = (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.negY x_R y_R := by
      simp [Affine.negY, shortWeierstrassCurve, hy0]
    exact Affine.Point.add_of_Y_eq rfl hneg
  obtain ⟨x_S, y_S, hns_S, h2R_eq, hx_S_def⟩ :
      ∃ (x_S y_S : ℚ) (hns_S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_S y_S),
        (2 : ℕ) • (Point.some x_R y_R hns_R :
            (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point) =
          Point.some x_S y_S hns_S ∧
        x_S = ((x_R ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x_R) / (4 * y_R ^ 2) := by
    obtain ⟨hns_raw, h2R_raw⟩ := short_two_nsmul_coords A B hns_R hy_R_ne0
    exact ⟨_, _, hns_raw, h2R_raw, rfl⟩
  have hcurve_R : y_R ^ 2 = x_R ^ 3 + (A : ℚ) * x_R + (B : ℚ) := by
    have heq := hns_R.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    dsimp [shortWeierstrassCurve] at heq
    linarith
  have hcurve_S : y_S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
    have heq := hns_S.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    dsimp [shortWeierstrassCurve] at heq
    linarith
  -- Every `x ∈ (0, ω₁)` avoids `periodLattice ω₁ (ω₁ * τ)`:
  have hreal_not_lat : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) ω₁ →
      (x : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro x hx ⟨m₁, m₂, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_im,
      Complex.intCast_re, Complex.ofReal_re, mul_zero, add_zero, zero_mul, zero_add] at him
    have hm₂0 : (m₂ : ℝ) = 0 := by
      have hω₂_im : (ω₁ * (τ : ℂ).im) ≠ 0 := (mul_pos hω₁ τ.im_pos).ne'
      exact (mul_eq_zero.mp him.symm).resolve_right hω₂_im
    have hm₂_z : m₂ = 0 := Int.cast_eq_zero.mp hm₂0
    rw [hm₂_z] at hm
    have hre := congrArg Complex.re hm
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hlt1 : (m₁ : ℝ) < 1 := by nlinarith [hx.2]
    have hgt0 : (0 : ℝ) < (m₁ : ℝ) := by nlinarith [hx.1]
    have hltZ : m₁ < 1 := by exact_mod_cast hlt1
    have hgtZ : 0 < m₁ := by exact_mod_cast hgt0
    omega
  -- Half-period `ω₁ / 2 ∈ (0, ω₁)` gives real root `e₁` of `e₁³ + A e₁ + B = 0`:
  have hhalf_mem : ω₁ / 2 ∈ Set.Ioo (0 : ℝ) ω₁ := ⟨by linarith, by linarith⟩
  have hhalf_not_lat := hreal_not_lat hhalf_mem
  have hYE_half : YE ω₁ (q_r : ℂ) ((ω₁ / 2 : ℝ) : ℂ) = 0 := by
    have hneg := YE_neg ω₁ hqC1 ((ω₁ / 2 : ℝ) : ℂ)
    have hper : YE ω₁ (q_r : ℂ) (-((ω₁ / 2 : ℝ) : ℂ)) =
        YE ω₁ (q_r : ℂ) ((ω₁ / 2 : ℝ) : ℂ) := by
      have hω₁_lat : (ω₁ : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := ⟨1, 0, by simp⟩
      have hp := YE_add_period hω₁ τ (-((ω₁ / 2 : ℝ) : ℂ)) hω₁_lat
      have hsum : -((ω₁ / 2 : ℝ) : ℂ) + (ω₁ : ℂ) = ((ω₁ / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hq_eq, hsum] at hp
      exact hp.symm
    rw [hper] at hneg
    linear_combination (1 / 2 : ℂ) * hneg
  set e₁ : ℝ := (XE ω₁ (q_r : ℂ) ((ω₁ / 2 : ℝ) : ℂ)).re
  have hXE_half : XE ω₁ (q_r : ℂ) ((ω₁ / 2 : ℝ) : ℂ) = (e₁ : ℂ) :=
    Complex.ext rfl (by simpa using (im_XE_and_YE_ofReal hω₁ hq1 (ω₁ / 2)).1)
  have he₁_cubic : e₁ ^ 3 + (A : ℝ) * e₁ + (B : ℝ) = 0 := by
    have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hhalf_not_lat
    rw [hq_eq, hYE_half, hXE_half, zero_pow (by norm_num)] at hc
    have hcast : (((e₁ ^ 3 + (A : ℝ) * e₁ + (B : ℝ) : ℝ)) : ℂ) = 0 := by
      push_cast; exact hc.symm
    exact Complex.ofReal_eq_zero.mp hcast
  -- Algebraic identity `(x_S : ℝ) - e₁ = (((x_R : ℝ)^2 - 2 e₁ x_R - 2 e₁^2 - A) / (2 y_R))^2 ≥ 0`:
  have hxS_ge_e1 : e₁ ≤ (x_S : ℝ) := by
    have hyR_r : (y_R : ℝ) ≠ 0 := by exact_mod_cast hy_R_ne0
    have hcR_r : (y_R : ℝ) ^ 2 = (x_R : ℝ) ^ 3 + (A : ℝ) * (x_R : ℝ) + (B : ℝ) := by
      exact_mod_cast hcurve_R
    have hxS_r : (x_S : ℝ) =
        (((x_R : ℝ) ^ 2 - (A : ℝ)) ^ 2 - 8 * (B : ℝ) * (x_R : ℝ)) / (4 * (y_R : ℝ) ^ 2) := by
      rw [hx_S_def]; push_cast; rfl
    have hsq_id : (x_S : ℝ) - e₁ =
        (((x_R : ℝ) ^ 2 - 2 * e₁ * (x_R : ℝ) - 2 * e₁ ^ 2 - (A : ℝ)) / (2 * (y_R : ℝ))) ^ 2 := by
      rw [hxS_r]
      have hB_elim : (B : ℝ) = -(e₁ ^ 3 + (A : ℝ) * e₁) := by linarith
      have hy2_elim : (y_R : ℝ) ^ 2 = (x_R : ℝ) ^ 3 + (A : ℝ) * (x_R : ℝ) - (e₁ ^ 3 + (A : ℝ) * e₁) := by
        linarith
      field_simp [hyR_r]
      rw [hy2_elim, hB_elim]
      ring
    nlinarith [sq_nonneg (((x_R : ℝ) ^ 2 - 2 * e₁ * (x_R : ℝ) - 2 * e₁ ^ 2 - (A : ℝ)) / (2 * (y_R : ℝ)))]
  -- Obtain `z₀ ∈ (0, ω₁ / 2]` with `(XE ω₁ (q_r : ℂ) z₀).re = (x_S : ℝ)`:
  have hex_z0 : ∃ z₀ ∈ Set.Ioc (0 : ℝ) (ω₁ / 2),
      XE ω₁ (q_r : ℂ) (z₀ : ℂ) = (x_S : ℂ) := by
    rcases eq_or_lt_of_le hxS_ge_e1 with heq_e1 | hgt_e1
    · refine ⟨ω₁ / 2, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [hXE_half, heq_e1]; push_cast; rfl
    · -- Show `x ^ 2 * XE ω₁ (q_r : ℂ) (x : ℂ) → 1` as `x → 0` (`x ≠ 0`):
      obtain ⟨δ₀, M₀, hδ₀_pos, _, _, happrox_1⟩ :=
        complex_tateZeta_and_tateShortX_one_add_approx hqC1
      let tFn : ℂ → ℂ := fun z ↦ uParam ω₁ z - 1
      have ht_deriv : HasDerivAt tFn (scaleLam ω₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ ↦ scaleLam ω₁ * z) (scaleLam ω₁ * 1) 0 :=
          (hasDerivAt_id (0 : ℂ)).const_mul (scaleLam ω₁)
        have h2 := h1.cexp
        simp only [mul_zero, Complex.exp_zero, one_mul, mul_one] at h2
        have h3 := h2.sub_const (1 : ℂ)
        exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
          dsimp [tFn]; rw [uParam_eq_cexp_scaleLam])
      have ht_slope : Tendsto (fun z : ℂ ↦ tFn z / z) (𝓝[≠] (0 : ℂ)) (𝓝 (scaleLam ω₁)) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp ht_deriv
        refine hs.congr fun z ↦ ?_
        simp [_root_.slope, tFn, uParam_zero, div_eq_inv_mul]
      have hratio_sq : Tendsto (fun z : ℂ ↦ (scaleLam ω₁ * z / tFn z) ^ 2)
          (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hinv : Tendsto (fun z : ℂ ↦ scaleLam ω₁ / (tFn z / z))
            (𝓝[≠] (0 : ℂ)) (𝓝 (scaleLam ω₁ / scaleLam ω₁)) :=
          tendsto_const_nhds.div ht_slope (scaleLam_ne_zero hω₁)
        rw [div_self (scaleLam_ne_zero hω₁)] at hinv
        have hp := hinv.pow 2
        rw [one_pow] at hp
        refine hp.congr fun z ↦ ?_
        congr 1; field_simp
      have ht_cont : ContinuousAt tFn 0 := ht_deriv.continuousAt
      have ht_zero : Tendsto tFn (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have h0 : tFn 0 = 0 := by simp [tFn, uParam_zero]
        have ht0 : Tendsto tFn (𝓝 (0 : ℂ)) (𝓝 0) := by simpa [h0] using ht_cont.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      have ht2X_lim : Tendsto (fun z : ℂ ↦ (tFn z) ^ 2 * tateShortX (uParam ω₁ z) (q_r : ℂ))
          (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hdiff0 : Tendsto
            (fun z : ℂ ↦ (tFn z) ^ 2 * tateShortX (uParam ω₁ z) (q_r : ℂ) -
              (1 + tFn z + (tFn z) ^ 2 / 12 + tateS 3 (q_r : ℂ) * (tFn z) ^ 4 -
                tateS 3 (q_r : ℂ) * (tFn z) ^ 5 +
                (tateS 5 (q_r : ℂ) / 12 + 11 * tateS 3 (q_r : ℂ) / 12) * (tFn z) ^ 6))
            (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
          have hev_δ : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖tFn z‖ ≤ δ₀ := by
            filter_upwards [ht_zero.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)] with z hz
            simpa [Metric.mem_ball, dist_zero_right] using hz.le
          have hev_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), tFn z ≠ 0 := by
            have hball : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (ω₁ / 2) ∧ z ≠ 0 := by
              rw [eventually_nhdsWithin_iff]
              filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hω₁)] with z hz hne
              exact ⟨hz, hne⟩
            filter_upwards [hball] with z ⟨hz_b, hz_ne⟩ ht0
            rw [Metric.mem_ball, dist_zero_right] at hz_b
            have hexp1 : cexp (2 * Real.pi * I * z / (ω₁ : ℂ)) = 1 := sub_eq_zero.mp ht0
            obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
            have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 :=
              mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
                Complex.I_ne_zero
            have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
            have hzk : z = (k : ℂ) * (ω₁ : ℂ) := by
              apply mul_left_cancel₀ h2pi_ne
              have h1 : 2 * Real.pi * I * z = (k : ℂ) * (2 * Real.pi * I) * (ω₁ : ℂ) :=
                (div_eq_iff hω₁_ne).mp hk
              linear_combination h1
            have hnorm_z : ‖z‖ = |(k : ℝ)| * ω₁ := by
              rw [hzk, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hω₁]
            rcases eq_or_ne k 0 with rfl | hk_ne
            · simp at hzk; exact hz_ne hzk
            · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
                have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
                have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by simp
                rw [← hcast]; exact_mod_cast hk_abs
              nlinarith
          have hM7 : Tendsto (fun z : ℂ ↦ M₀ * ‖tFn z‖ ^ 7) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            have hn0 : Tendsto (fun z : ℂ ↦ ‖tFn z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
              simpa using ht_zero.norm
            simpa using (hn0.pow 7).const_mul M₀
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM7)
          filter_upwards [hev_ne0, hev_δ] with z hne hle
          have h1p : 1 + tFn z = uParam ω₁ z := by dsimp [tFn]; ring
          simpa only [h1p] using (happrox_1 hne hle).2
        have hpoly_lim : Tendsto
            (fun z : ℂ ↦ (1 : ℂ) + tFn z + (tFn z) ^ 2 / 12 + tateS 3 (q_r : ℂ) * (tFn z) ^ 4 -
              tateS 3 (q_r : ℂ) * (tFn z) ^ 5 +
              (tateS 5 (q_r : ℂ) / 12 + 11 * tateS 3 (q_r : ℂ) / 12) * (tFn z) ^ 6)
            (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
          have hc : Continuous (fun t : ℂ ↦ (1 : ℂ) + t + t ^ 2 / 12 +
              tateS 3 (q_r : ℂ) * t ^ 4 - tateS 3 (q_r : ℂ) * t ^ 5 +
              (tateS 5 (q_r : ℂ) / 12 + 11 * tateS 3 (q_r : ℂ) / 12) * t ^ 6) := by fun_prop
          have hcomp := (hc.tendsto 0).comp ht_zero
          simpa [Function.comp_def] using hcomp
        simpa using hdiff0.add hpoly_lim
      have hz2_XE : Tendsto (fun z : ℂ ↦ z ^ 2 * XE ω₁ (q_r : ℂ) z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hprod := hratio_sq.mul ht2X_lim
        rw [mul_one] at hprod
        refine hprod.congr' ?_
        have hev_ne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), tFn z ≠ 0 := by
          filter_upwards [hratio_sq.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
            with z hz ht0
          have hz' : dist ((scaleLam ω₁ * z / tFn z) ^ 2) 1 < 1 / 2 := hz
          rw [ht0, div_zero, zero_pow (by norm_num), Complex.dist_eq] at hz'
          norm_num at hz'
        filter_upwards [hev_ne] with z hne
        unfold XE
        field_simp [hne]
      -- Restrict `z = (x : ℂ)` along `x → 0⁺` to pick `x₁ ∈ (0, ω₁ / 2)` with `(XE x₁).re > x_S`:
      have hre_lim : Tendsto (fun x : ℝ ↦ x ^ 2 * (XE ω₁ (q_r : ℂ) (x : ℂ)).re)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc0 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
              simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ))
            exact hc0.mono_left nhdsWithin_le_nhds
          · rw [eventually_nhdsWithin_iff]
            exact Filter.Eventually.of_forall fun x hx ↦
              Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
        have hc := (Complex.continuous_re.tendsto 1).comp (hz2_XE.comp hmap)
        refine hc.congr fun x ↦ ?_
        dsimp only [Function.comp_def]
        have him0 := (im_XE_and_YE_ofReal hω₁ hq1 x).1
        have hcast : ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul]
      let M_hi : ℝ := max ((x_S : ℝ) + 1) 1
      have hM_hi_pos : 0 < M_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let δ_x : ℝ := min (ω₁ / 4) (1 / (2 * Real.sqrt M_hi))
      have hδ_x_pos : 0 < δ_x := by dsimp [δ_x]; positivity
      have hev_half : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
          (1 / 2 : ℝ) < x ^ 2 * (XE ω₁ (q_r : ℂ) (x : ℂ)).re :=
        hre_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_half
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev_half
      set x₁ : ℝ := min δ_x (r₀ / 2)
      have hx₁_pos : 0 < x₁ := lt_min hδ_x_pos (half_pos hr₀_pos)
      have hx₁_lt_half : x₁ < ω₁ / 2 :=
        calc x₁ ≤ δ_x := min_le_left _ _
          _ ≤ ω₁ / 4 := min_le_left _ _
          _ < ω₁ / 2 := by linarith
      have hx₁_gt : (x_S : ℝ) < (XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re := by
        have hdist : dist x₁ 0 < r₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
          calc x₁ ≤ r₀ / 2 := min_le_right _ _
            _ < r₀ := half_lt_self hr₀_pos
        have h12 : (1 / 2 : ℝ) < x₁ ^ 2 * (XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re :=
          hr₀ hdist hx₁_pos
        have hx₁_sq : x₁ ^ 2 ≤ 1 / (4 * M_hi) := by
          have hle : x₁ ≤ 1 / (2 * Real.sqrt M_hi) :=
            (min_le_left _ _).trans (min_le_right _ _)
          calc x₁ ^ 2 ≤ (1 / (2 * Real.sqrt M_hi)) ^ 2 :=
                pow_le_pow_left₀ hx₁_pos.le hle 2
            _ = 1 / (4 * (Real.sqrt M_hi ^ 2)) := by ring
            _ = 1 / (4 * M_hi) := by rw [Real.sq_sqrt hM_hi_pos.le]
        have hXE_pos : 0 < (XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re := by
          have hx2_pos : 0 < x₁ ^ 2 := sq_pos_of_pos hx₁_pos
          nlinarith
        have hM_lt : M_hi < (XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re := by
          have hmul : (1 / 2 : ℝ) < (1 / (4 * M_hi)) * (XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re :=
            lt_of_lt_of_le h12 (mul_le_mul_of_nonneg_right hx₁_sq hXE_pos.le)
          have h4M : 0 < 4 * M_hi := by positivity
          have hclear : 2 * M_hi < (XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re := by
            rw [one_div_mul_eq_div, lt_div_iff₀ h4M] at hmul; linarith
          linarith
        exact lt_of_le_of_lt ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)) hM_lt
      -- Continuity of `x ↦ (XE ω₁ (q_r : ℂ) (x : ℂ)).re` on `[x₁, ω₁ / 2]`:
      have hcont_re : ContinuousOn (fun x : ℝ ↦ (XE ω₁ (q_r : ℂ) (x : ℂ)).re)
          (Set.Icc x₁ (ω₁ / 2)) := by
        have hdiff_on := differentiableOn_XE hω₁ τ
        rw [hq_eq] at hdiff_on
        refine Complex.continuous_re.comp_continuousOn
          (hdiff_on.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ ?_)
        exact hreal_not_lat ⟨lt_of_lt_of_le hx₁_pos hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
      have htarget : (x_S : ℝ) ∈ Set.Icc
          ((XE ω₁ (q_r : ℂ) ((ω₁ / 2 : ℝ) : ℂ)).re)
          ((XE ω₁ (q_r : ℂ) (x₁ : ℂ)).re) := ⟨hgt_e1.le, hx₁_gt.le⟩
      obtain ⟨z₀, hz₀_Icc, hz₀_eq⟩ :=
        intermediate_value_Icc' hx₁_lt_half.le hcont_re htarget
      refine ⟨z₀, ⟨lt_of_lt_of_le hx₁_pos hz₀_Icc.1, hz₀_Icc.2⟩, ?_⟩
      exact Complex.ext (by simpa using hz₀_eq)
        (by simp [(im_XE_and_YE_ofReal hω₁ hq1 z₀).1])
  obtain ⟨z₀, hz₀_Ioc, hXE_z₀⟩ := hex_z0
  have hz₀_Ioo : z₀ ∈ Set.Ioo (0 : ℝ) ω₁ := ⟨hz₀_Ioc.1, lt_of_le_of_lt hz₀_Ioc.2 (by linarith)⟩
  have hz₀_not_lat := hreal_not_lat hz₀_Ioo
  have hYE_sq : YE ω₁ (q_r : ℂ) (z₀ : ℂ) ^ 2 = ((y_S : ℂ) ^ 2) := by
    have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz₀_not_lat
    rw [hq_eq, hXE_z₀] at hc
    rw [hc]
    exact_mod_cast hcurve_S.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYE_sq with hYE_pos | hYE_neg
  · refine ⟨z₀, hz₀_Ioo, hz₀_not_lat, ?_, x_S, y_S, hns_S, h2R_eq, hXE_z₀, hYE_pos⟩
    rw [h2R_eq]; simpa [shortPointX] using hXE_z₀
  · set z_S : ℝ := ω₁ - z₀
    have hzS_Ioo : z_S ∈ Set.Ioo (0 : ℝ) ω₁ := by
      dsimp [z_S]; exact ⟨by linarith [hz₀_Ioo.2], by linarith [hz₀_Ioo.1]⟩
    have hzS_not_lat := hreal_not_lat hzS_Ioo
    have hzS_eq : (z_S : ℂ) = -(z₀ : ℂ) + (ω₁ : ℂ) := by dsimp [z_S]; push_cast; ring
    have hXE_zS : XE ω₁ (q_r : ℂ) (z_S : ℂ) = (x_S : ℂ) := by
      rw [hzS_eq, ← hq_eq, XE_add_period hω₁ τ (-(z₀ : ℂ)) ⟨1, 0, by simp⟩,
        hq_eq, XE_neg, hXE_z₀]
    have hYE_zS : YE ω₁ (q_r : ℂ) (z_S : ℂ) = (y_S : ℂ) := by
      rw [hzS_eq, ← hq_eq, YE_add_period hω₁ τ (-(z₀ : ℂ)) ⟨1, 0, by simp⟩,
        hq_eq, YE_neg ω₁ hqC1, hYE_neg, neg_neg]
    refine ⟨z_S, hzS_Ioo, hzS_not_lat, ?_, x_S, y_S, hns_S, h2R_eq, hXE_zS, hYE_zS⟩
    rw [h2R_eq]; simpa [shortPointX] using hXE_zS

end HolomorphicEllipticParametrizationAndRealDoubles

/-! ## Section 2: Symmetric Theta Doubling, Three-Term Addition, and Archimedean Height -/

section SymmetricThetaDoublingAndArchimedeanHeight

theorem isPreconnected_compl_of_countable {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected sᶜ := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  exact (hs.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected

/-- Leading double-pole limit `z² · XE(z) → 1` as `z → 0` (`z ≠ 0`) for any `0 < ω₁` and
`‖q‖ < 1`. -/
theorem tendsto_sq_mul_XE_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun z : ℂ ↦ z ^ 2 * XE ω₁ q z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  obtain ⟨δ₀, M₀, hδ₀_pos, _, _, happrox_1⟩ :=
    complex_tateZeta_and_tateShortX_one_add_approx hq1
  let tFn : ℂ → ℂ := fun z ↦ uParam ω₁ z - 1
  have ht_deriv : HasDerivAt tFn (scaleLam ω₁) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ scaleLam ω₁ * z) (scaleLam ω₁ * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (scaleLam ω₁)
    have h2 := h1.cexp
    simp only [mul_zero, Complex.exp_zero, one_mul, mul_one] at h2
    have h3 := h2.sub_const (1 : ℂ)
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      dsimp [tFn]; rw [uParam_eq_cexp_scaleLam])
  have ht_slope : Tendsto (fun z : ℂ ↦ tFn z / z) (𝓝[≠] (0 : ℂ)) (𝓝 (scaleLam ω₁)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp ht_deriv
    refine hs.congr fun z ↦ ?_
    simp [_root_.slope, tFn, uParam_zero, div_eq_inv_mul]
  have hratio_sq : Tendsto (fun z : ℂ ↦ (scaleLam ω₁ * z / tFn z) ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hinv : Tendsto (fun z : ℂ ↦ scaleLam ω₁ / (tFn z / z))
        (𝓝[≠] (0 : ℂ)) (𝓝 (scaleLam ω₁ / scaleLam ω₁)) :=
      tendsto_const_nhds.div ht_slope (scaleLam_ne_zero hω₁)
    rw [div_self (scaleLam_ne_zero hω₁)] at hinv
    have hp := hinv.pow 2
    rw [one_pow] at hp
    refine hp.congr fun z ↦ ?_
    congr 1; field_simp
  have ht_cont : ContinuousAt tFn 0 := ht_deriv.continuousAt
  have ht_zero : Tendsto tFn (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h0 : tFn 0 = 0 := by simp [tFn, uParam_zero]
    have ht0 : Tendsto tFn (𝓝 (0 : ℂ)) (𝓝 0) := by simpa [h0] using ht_cont.tendsto
    exact ht0.mono_left nhdsWithin_le_nhds
  have ht2X_lim : Tendsto (fun z : ℂ ↦ (tFn z) ^ 2 * tateShortX (uParam ω₁ z) q)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hdiff0 : Tendsto
        (fun z : ℂ ↦ (tFn z) ^ 2 * tateShortX (uParam ω₁ z) q -
          (1 + tFn z + (tFn z) ^ 2 / 12 + tateS 3 q * (tFn z) ^ 4 -
            tateS 3 q * (tFn z) ^ 5 +
            (tateS 5 q / 12 + 11 * tateS 3 q / 12) * (tFn z) ^ 6))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hev_δ : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖tFn z‖ ≤ δ₀ := by
        filter_upwards [ht_zero.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)] with z hz
        simpa [Metric.mem_ball, dist_zero_right] using hz.le
      have hev_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), tFn z ≠ 0 := by
        have hball : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (ω₁ / 2) ∧ z ≠ 0 := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hω₁)] with z hz hne
          exact ⟨hz, hne⟩
        filter_upwards [hball] with z ⟨hz_b, hz_ne⟩ ht0
        rw [Metric.mem_ball, dist_zero_right] at hz_b
        have hexp1 : cexp (2 * Real.pi * I * z / (ω₁ : ℂ)) = 1 := sub_eq_zero.mp ht0
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
        have hzk : z = (k : ℂ) * (ω₁ : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          have h1 : 2 * Real.pi * I * z = (k : ℂ) * (2 * Real.pi * I) * (ω₁ : ℂ) :=
            (div_eq_iff hω₁_ne).mp hk
          linear_combination h1
        have hnorm_z : ‖z‖ = |(k : ℝ)| * ω₁ := by
          rw [hzk, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hω₁]
        rcases eq_or_ne k 0 with rfl | hk_ne
        · simp at hzk; exact hz_ne hzk
        · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
            have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by simp
            rw [← hcast]; exact_mod_cast hk_abs
          nlinarith
      have hM7 : Tendsto (fun z : ℂ ↦ M₀ * ‖tFn z‖ ^ 7) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hn0 : Tendsto (fun z : ℂ ↦ ‖tFn z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
          simpa using ht_zero.norm
        simpa using (hn0.pow 7).const_mul M₀
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM7)
      filter_upwards [hev_ne0, hev_δ] with z hne hle
      have h1p : 1 + tFn z = uParam ω₁ z := by dsimp [tFn]; ring
      simpa only [h1p] using (happrox_1 hne hle).2
    have hpoly_lim : Tendsto
        (fun z : ℂ ↦ (1 : ℂ) + tFn z + (tFn z) ^ 2 / 12 + tateS 3 q * (tFn z) ^ 4 -
          tateS 3 q * (tFn z) ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * (tFn z) ^ 6)
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hc : Continuous (fun t : ℂ ↦ (1 : ℂ) + t + t ^ 2 / 12 +
          tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6) := by fun_prop
      have hcomp := (hc.tendsto 0).comp ht_zero
      simpa [Function.comp_def] using hcomp
    simpa using hdiff0.add hpoly_lim
  have hprod := hratio_sq.mul ht2X_lim
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  have hev_ne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), tFn z ≠ 0 := by
    filter_upwards [hratio_sq.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz ht0
    have hz' : dist ((scaleLam ω₁ * z / tFn z) ^ 2) 1 < 1 / 2 := hz
    rw [ht0, div_zero, zero_pow (by norm_num), Complex.dist_eq] at hz'
    norm_num at hz'
  filter_upwards [hev_ne] with z hne
  unfold XE
  field_simp [hne]

/-- Punctured neighborhood of `0` disjoint from `periodLattice ω₁ (ω₁ * τ)`. -/
theorem eventually_not_mem_periodLattice_nhdsNE_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    (τ : UpperHalfPlane) :
    ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  let r₀ : ℝ := min (ω₁ / 2) (ω₁ * τ.im / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hω₁) (half_pos (mul_pos hω₁ τ.im_pos))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_pos] with z hz hne ⟨m₁, m₂, hm⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  rcases eq_or_ne m₂ 0 with rfl | hm₂_ne
  · simp only [Int.cast_zero, zero_mul, add_zero] at hm
    rcases eq_or_ne m₁ 0 with rfl | hm₁_ne
    · simp at hm; exact hne hm
    · have hk1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
        have hk_abs : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
        have hcast : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
        rw [← hcast]; exact_mod_cast hk_abs
      have hnorm : ‖z‖ = |(m₁ : ℝ)| * ω₁ := by
        rw [hm, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hω₁]
      have hlt : ‖z‖ < ω₁ / 2 := hz.trans_le (min_le_left _ _)
      nlinarith
  · have hk1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
      have hk_abs : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
      have hcast : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
      rw [← hcast]; exact_mod_cast hk_abs
    have him_eq : |z.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
      have him := congrArg Complex.im hm
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
        Complex.ofReal_im, Complex.ofReal_re, mul_zero, add_zero, zero_mul, zero_add] at him
      have hcast_im : (τ : ℂ).im = τ.im := rfl
      rw [him, hcast_im, abs_mul, abs_of_pos (mul_pos hω₁ τ.im_pos)]
    have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hlt : ‖z‖ < ω₁ * τ.im / 2 := hz.trans_le (min_le_right _ _)
    nlinarith [mul_pos hω₁ τ.im_pos]

/-- Leading triple-pole square limit `(z³ · YE(z))² → 1` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_cube_mul_YE_sq_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) :
    Tendsto (fun z : ℂ ↦ (z ^ 3 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hX := tendsto_sq_mul_XE_zero hω₁ hq1
  have hz0 : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z : ℂ ↦ (z ^ 2 * XE ω₁ q z) ^ 3) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa using hX.pow 3
  have h2 : Tendsto (fun z : ℂ ↦ A * z ^ 4 * (z ^ 2 * XE ω₁ q z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hz4 : Tendsto (fun z : ℂ ↦ A * z ^ 4) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using (hz0.pow 4).const_mul A
    simpa using hz4.mul hX
  have h3 : Tendsto (fun z : ℂ ↦ B * z ^ 6) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (hz0.pow 6).const_mul B
  have hrhs : Tendsto
      (fun z : ℂ ↦ (z ^ 2 * XE ω₁ q z) ^ 3 + A * z ^ 4 * (z ^ 2 * XE ω₁ q z) + B * z ^ 6)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa using (h1.add h2).add h3
  refine hrhs.congr' ?_
  filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ] with z hz
  have hcub := YE_sq_eq_cubic hω₁ τ hA hB hz
  calc (z ^ 2 * XE ω₁ q z) ^ 3 + A * z ^ 4 * (z ^ 2 * XE ω₁ q z) + B * z ^ 6
      = z ^ 6 * (XE ω₁ q z ^ 3 + A * XE ω₁ q z + B) := by ring
    _ = z ^ 6 * YE ω₁ q z ^ 2 := by rw [← hcub]
    _ = (z ^ 3 * YE ω₁ q z) ^ 2 := by ring

/-- Half-exponential coordinate `uHalf(z) = exp(π i z / ω₁)` (`uHalf(z)² = uParam(z)`). -/
def uHalf (ω₁ : ℝ) (z : ℂ) : ℂ :=
  cexp (Real.pi * I * z / (ω₁ : ℂ))

theorem uHalf_eq_cexp (ω₁ : ℝ) (z : ℂ) :
    uHalf ω₁ z = cexp ((scaleLam ω₁ / 2) * z) := by
  unfold uHalf scaleLam
  congr 1; ring

theorem uHalf_ne_zero (ω₁ : ℝ) (z : ℂ) : uHalf ω₁ z ≠ 0 :=
  Complex.exp_ne_zero _

theorem uHalf_zero (ω₁ : ℝ) : uHalf ω₁ 0 = 1 := by
  simp [uHalf]

theorem uHalf_sq (ω₁ : ℝ) (z : ℂ) : uHalf ω₁ z ^ 2 = uParam ω₁ z := by
  rw [sq, uHalf_eq_cexp, uParam_eq_cexp_scaleLam, ← Complex.exp_add]
  congr 1; ring

theorem uHalf_add (ω₁ : ℝ) (z₁ z₂ : ℂ) :
    uHalf ω₁ (z₁ + z₂) = uHalf ω₁ z₁ * uHalf ω₁ z₂ := by
  simp only [uHalf_eq_cexp, mul_add, Complex.exp_add]

theorem uHalf_neg (ω₁ : ℝ) (z : ℂ) :
    uHalf ω₁ (-z) = (uHalf ω₁ z)⁻¹ := by
  simp only [uHalf_eq_cexp, mul_neg, Complex.exp_neg]

theorem uHalf_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (z : ℂ) :
    uHalf ω₁ (z + (ω₁ : ℂ)) = -uHalf ω₁ z := by
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  rw [uHalf_add]
  have h1 : uHalf ω₁ (ω₁ : ℂ) = -1 := by
    unfold uHalf
    rw [mul_div_cancel_right₀ _ hω₁_ne, Complex.exp_pi_mul_I]
  rw [h1, mul_neg_one]

theorem uHalf_sub_inv_eq_zero_iff (ω₁ : ℝ) (z : ℂ) :
    uHalf ω₁ z - (uHalf ω₁ z)⁻¹ = 0 ↔ uParam ω₁ z = 1 := by
  have hne := uHalf_ne_zero ω₁ z
  rw [← uHalf_sq]
  constructor
  · intro h
    have h1 : uHalf ω₁ z = (uHalf ω₁ z)⁻¹ := sub_eq_zero.mp h
    calc uHalf ω₁ z ^ 2 = uHalf ω₁ z * uHalf ω₁ z := sq _
      _ = uHalf ω₁ z * (uHalf ω₁ z)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hne
  · intro h
    apply mul_left_cancel₀ hne
    rw [mul_sub, ← sq, h, mul_inv_cancel₀ hne, sub_self, mul_zero]

theorem hasDerivAt_uHalf (ω₁ : ℝ) (z : ℂ) :
    HasDerivAt (uHalf ω₁) ((scaleLam ω₁ / 2) * uHalf ω₁ z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (scaleLam ω₁ / 2) * w) ((scaleLam ω₁ / 2) * 1) z :=
    (hasDerivAt_id z).const_mul (scaleLam ω₁ / 2)
  have hexp := hlin.cexp
  simp only [mul_one] at hexp
  have hmul : cexp ((scaleLam ω₁ / 2) * z) * (scaleLam ω₁ / 2) =
      (scaleLam ω₁ / 2) * uHalf ω₁ z := by
    rw [uHalf_eq_cexp, mul_comm]
  rw [hmul] at hexp
  exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ uHalf_eq_cexp ω₁ w)

theorem hasDerivAt_uParam (ω₁ : ℝ) (z : ℂ) :
    HasDerivAt (uParam ω₁) (scaleLam ω₁ * uParam ω₁ z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ scaleLam ω₁ * w) (scaleLam ω₁ * 1) z :=
    (hasDerivAt_id z).const_mul (scaleLam ω₁)
  have hexp := hlin.cexp
  simp only [mul_one] at hexp
  have hmul : cexp (scaleLam ω₁ * z) * scaleLam ω₁ = scaleLam ω₁ * uParam ω₁ z := by
    rw [uParam_eq_cexp_scaleLam, mul_comm]
  rw [hmul] at hexp
  exact hexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ uParam_eq_cexp_scaleLam ω₁ w)

/-- `n`-th bilateral theta factor `(1 - q^(n+1) u(z)) (1 - q^(n+1) u(z)⁻¹)`. -/
def thetaFactor (ω₁ : ℝ) (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 - q ^ (n + 1) * uParam ω₁ z) * (1 - q ^ (n + 1) * (uParam ω₁ z)⁻¹)

/-- Remainder `a_n(z) = q^(2n+2) - q^(n+1)(u(z) + u(z)⁻¹)` satisfying `thetaFactor = 1 + thetaRem`. -/
def thetaRem (ω₁ : ℝ) (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  q ^ (2 * n + 2) - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹)

theorem thetaFactor_eq_one_add_thetaRem (ω₁ : ℝ) (q : ℂ) (n : ℕ) (z : ℂ) :
    thetaFactor ω₁ q n z = 1 + thetaRem ω₁ q n z := by
  unfold thetaFactor thetaRem
  have hu := uParam_ne_zero ω₁ z
  calc (1 - q ^ (n + 1) * uParam ω₁ z) * (1 - q ^ (n + 1) * (uParam ω₁ z)⁻¹)
      = 1 - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹) +
          q ^ (n + 1) * q ^ (n + 1) * (uParam ω₁ z * (uParam ω₁ z)⁻¹) := by ring
    _ = 1 - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹) +
          q ^ (2 * n + 2) := by
          rw [mul_inv_cancel₀ hu, mul_one, ← pow_add]
          congr 2; omega
    _ = 1 + (q ^ (2 * n + 2) - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹)) := by ring

/-- Infinite bilateral theta product `∏_{n ≥ 0} (1 - q^(n+1) u(z)) (1 - q^(n+1) u(z)⁻¹)`. -/
def thetaProd (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  ∏' n : ℕ, thetaFactor ω₁ q n z

/-- Entire symmetric odd theta function `θ_sym(z) = (e^{π i z / ω₁} - e^{-π i z / ω₁}) · thetaProd(z)`. -/
def thetaSym (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  (uHalf ω₁ z - (uHalf ω₁ z)⁻¹) * thetaProd ω₁ q z

/-- Finite partial product `∏_{n < N} thetaFactor ω₁ q n z`. -/
def thetaProdPartial (N : ℕ) (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, thetaFactor ω₁ q n z

/-- Finite partial symmetric theta function. -/
def thetaSymPartial (N : ℕ) (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  (uHalf ω₁ z - (uHalf ω₁ z)⁻¹) * thetaProdPartial N ω₁ q z

theorem norm_thetaRem_le_on_ball (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z₀ : ℂ) :
    let R : ℝ := Real.exp (‖scaleLam ω₁‖ * (‖z₀‖ + 1))
    ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaRem ω₁ q n z‖ ≤ (1 + 2 * R) * ‖q‖ ^ (n + 1) := by
  intro R n z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have htri := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at htri; linarith
  have hu_le : ‖uParam ω₁ z‖ ≤ R := by
    rw [uParam_eq_cexp_scaleLam, Complex.norm_exp]
    dsimp [R]
    refine Real.exp_le_exp.mpr ?_
    calc (scaleLam ω₁ * z).re ≤ ‖scaleLam ω₁ * z‖ := Complex.re_le_norm _
      _ = ‖scaleLam ω₁‖ * ‖z‖ := norm_mul _ _
      _ ≤ ‖scaleLam ω₁‖ * (‖z₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
  have huinv_le : ‖(uParam ω₁ z)⁻¹‖ ≤ R := by
    rw [← uParam_neg, uParam_eq_cexp_scaleLam, Complex.norm_exp]
    dsimp [R]
    refine Real.exp_le_exp.mpr ?_
    calc (scaleLam ω₁ * (-z)).re ≤ ‖scaleLam ω₁ * (-z)‖ := Complex.re_le_norm _
      _ = ‖scaleLam ω₁‖ * ‖z‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖scaleLam ω₁‖ * (‖z₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
  unfold thetaRem
  have hsub := norm_sub_le (q ^ (2 * n + 2)) (q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹))
  have hq2 : ‖q ^ (2 * n + 2)‖ ≤ ‖q‖ ^ (n + 1) := by
    rw [norm_pow, show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _)
      (pow_le_one₀ (norm_nonneg q) hq1.le)
  have hqu : ‖q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹)‖ ≤ (2 * R) * ‖q‖ ^ (n + 1) := by
    rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
    have hadd := norm_add_le (uParam ω₁ z) ((uParam ω₁ z)⁻¹)
    linarith
  linarith

theorem summable_norm_thetaRem (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖thetaRem ω₁ q n z‖) := by
  let R : ℝ := Real.exp (‖scaleLam ω₁‖ * (‖z‖ + 1))
  have hgeom : Summable (fun n : ℕ ↦ (1 + 2 * R) * ‖q‖ ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  exact norm_thetaRem_le_on_ball ω₁ hq1 z n (Metric.mem_ball_self zero_lt_one)

theorem multipliable_thetaFactor (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    Multipliable (fun n : ℕ ↦ thetaFactor ω₁ q n z) := by
  simpa only [thetaFactor_eq_one_add_thetaRem] using
    multipliable_one_add_of_summable (summable_norm_thetaRem ω₁ hq1 z)

theorem tendsto_thetaProdPartial (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ q z) atTop (𝓝 (thetaProd ω₁ q z)) :=
  (multipliable_thetaFactor ω₁ hq1 z).hasProd.tendsto_prod_nat

theorem tendstoUniformlyOn_thetaProdPartial (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z₀ : ℂ) :
    TendstoUniformlyOn (fun N z ↦ thetaProdPartial N ω₁ q z) (thetaProd ω₁ q)
      atTop (Metric.ball z₀ 1) := by
  let R : ℝ := Real.exp (‖scaleLam ω₁‖ * (‖z₀‖ + 1))
  let C : ℝ := 1 + 2 * R
  have hR_pos : 0 < R := Real.exp_pos _
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let c : ℕ → ℝ := fun n ↦ C * ‖q‖ ^ (n + 1)
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by dsimp [c]; positivity
  have hc_sum : Summable c :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left C
  have hrem_le : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 → ‖thetaRem ω₁ q n z‖ ≤ c n :=
    fun n _ hz ↦ norm_thetaRem_le_on_ball ω₁ hq1 z₀ n hz
  -- Uniform upper bound `M_B = Real.exp (∑' n, c n)` on all finite partial products:
  let M_B : ℝ := Real.exp (∑' n : ℕ, c n)
  have hM_B_pos : 0 < M_B := Real.exp_pos _
  have hpartial_bound : ∀ (N : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaProdPartial N ω₁ q z‖ ≤ M_B := by
    intro N z hz
    unfold thetaProdPartial
    calc ‖∏ n ∈ Finset.range N, thetaFactor ω₁ q n z‖
        ≤ ∏ n ∈ Finset.range N, ‖thetaFactor ω₁ q n z‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ n ∈ Finset.range N, Real.exp (c n) := by
          have hterm : ∀ n ∈ Finset.range N, ‖thetaFactor ω₁ q n z‖ ≤ Real.exp (c n) := by
            intro n _
            rw [thetaFactor_eq_one_add_thetaRem]
            calc ‖(1 : ℂ) + thetaRem ω₁ q n z‖
                ≤ 1 + ‖thetaRem ω₁ q n z‖ := by simpa using norm_add_le (1 : ℂ) (thetaRem ω₁ q n z)
              _ ≤ 1 + c n := by linarith [hrem_le n hz]
              _ ≤ Real.exp (c n) := by linarith [Real.add_one_le_exp (c n)]
          have hprod_le : ∀ K : Finset ℕ,
              (∀ n ∈ K, ‖thetaFactor ω₁ q n z‖ ≤ Real.exp (c n)) →
                ∏ n ∈ K, ‖thetaFactor ω₁ q n z‖ ≤ ∏ n ∈ K, Real.exp (c n) := by
            intro K
            induction K using Finset.cons_induction with
            | empty => intro _; simp
            | cons a K ha ih =>
              intro hK
              simp only [Finset.prod_cons]
              exact mul_le_mul (hK a (Finset.mem_cons_self a K))
                (ih fun n hn ↦ hK n (Finset.mem_cons_of_mem hn))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
          exact hprod_le (Finset.range N) hterm
      _ = Real.exp (∑ n ∈ Finset.range N, c n) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' n : ℕ, c n) :=
          Real.exp_le_exp.mpr (hc_sum.sum_le_tsum (Finset.range N) (fun n _ ↦ hc_nn n))
  -- Cauchy tail bound for `M ≥ N`:
  have htail_diff : ∀ {N M : ℕ}, N ≤ M → ∀ {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaProdPartial M ω₁ q z - thetaProdPartial N ω₁ q z‖ ≤
        M_B * (Real.exp (∑' k : ℕ, c (N + k)) - 1) := by
    intro N M hNM z hz
    have hsplit : thetaProdPartial M ω₁ q z - thetaProdPartial N ω₁ q z =
        thetaProdPartial N ω₁ q z *
          ((∏ n ∈ Finset.Ico N M, (1 + thetaRem ω₁ q n z)) - 1) := by
      unfold thetaProdPartial
      have hunion : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N) (Finset.Ico N M) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [hunion, Finset.prod_union hdisj]
      simp_rw [← thetaFactor_eq_one_add_thetaRem]
      ring
    rw [hsplit, norm_mul]
    have hIco : ‖(∏ n ∈ Finset.Ico N M, (1 + thetaRem ω₁ q n z)) - 1‖ ≤
        Real.exp (∑' k : ℕ, c (N + k)) - 1 := by
      refine (Finset.norm_prod_one_add_sub_one_le (Finset.Ico N M)
        (fun n ↦ thetaRem ω₁ q n z)).trans ?_
      have hsum_le : ∑ n ∈ Finset.Ico N M, ‖thetaRem ω₁ q n z‖ ≤ ∑' k : ℕ, c (N + k) := by
        calc ∑ n ∈ Finset.Ico N M, ‖thetaRem ω₁ q n z‖
            ≤ ∑ n ∈ Finset.Ico N M, c n := Finset.sum_le_sum fun n _ ↦ hrem_le n hz
          _ = ∑ k ∈ Finset.range (M - N), c (k + N) := by
              rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
          _ ≤ ∑' k : ℕ, c (k + N) :=
              ((summable_nat_add_iff N).mpr hc_sum).sum_le_tsum _ (fun k _ ↦ hc_nn (k + N))
          _ = ∑' k : ℕ, c (N + k) := tsum_congr fun k ↦ by rw [Nat.add_comm]
      linarith [Real.exp_le_exp.mpr hsum_le]
    have h1 : 0 ≤ Real.exp (∑' k : ℕ, c (N + k)) - 1 := by
      have hnn : 0 ≤ ∑' k : ℕ, c (N + k) := tsum_nonneg fun k ↦ hc_nn (N + k)
      linarith [Real.one_le_exp hnn]
    exact mul_le_mul (hpartial_bound N hz) hIco (norm_nonneg _) hM_B_pos.le
  -- Pass `M → ∞` to bound `‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖`:
  have hlim_bound : ∀ (N : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖ ≤
        M_B * (Real.exp (∑' k : ℕ, c (N + k)) - 1) := by
    intro N z hz
    have htend : Tendsto (fun M : ℕ ↦ ‖thetaProdPartial M ω₁ q z - thetaProdPartial N ω₁ q z‖)
        atTop (𝓝 ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖) :=
      ((tendsto_thetaProdPartial ω₁ hq1 z).sub_const _).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with M hNM
    exact htail_diff hNM hz
  -- Notice `∑' k, c (N + k) = ‖q‖ ^ N * ∑' k, c k → 0` as `N → ∞`:
  have htail_zero : Tendsto (fun N : ℕ ↦ M_B * (Real.exp (∑' k : ℕ, c (N + k)) - 1))
      atTop (𝓝 0) := by
    have hshift : ∀ N : ℕ, (∑' k : ℕ, c (N + k)) = (∑' k : ℕ, c k) * ‖q‖ ^ N := by
      intro N
      have hcongr : (fun k : ℕ ↦ c (N + k)) = fun k : ℕ ↦ c k * ‖q‖ ^ N := by
        ext k; dsimp [c]; rw [show N + k + 1 = (k + 1) + N by omega, pow_add]; ring
      rw [hcongr, tsum_mul_right]
    have hpow0 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, c k) * ‖q‖ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul
        (∑' k : ℕ, c k)
    have htsum0 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, c (N + k)) atTop (𝓝 0) :=
      hpow0.congr fun N ↦ (hshift N).symm
    have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (∑' k : ℕ, c (N + k)) - 1) atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp htsum0).sub_const 1
    simpa using hexp0.const_mul M_B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htail_zero.eventually (Iio_mem_nhds hε)] with N hN z hz
  rw [dist_eq_norm]
  exact (hlim_bound N hz).trans_lt hN

theorem tendstoUniformlyOn_thetaSymPartial (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z₀ : ℂ) :
    TendstoUniformlyOn (fun N z ↦ thetaSymPartial N ω₁ q z) (thetaSym ω₁ q)
      atTop (Metric.ball z₀ 1) := by
  let L : ℂ → ℂ := fun z ↦ uHalf ω₁ z - (uHalf ω₁ z)⁻¹
  let B_L : ℝ := 2 * Real.exp (‖scaleLam ω₁ / 2‖ * (‖z₀‖ + 1))
  have hBL_pos : 0 < B_L := by dsimp [B_L]; positivity
  have hL_le : ∀ {z : ℂ}, z ∈ Metric.ball z₀ 1 → ‖L z‖ ≤ B_L := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have htri := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at htri; linarith
    have h1 : ‖uHalf ω₁ z‖ ≤ Real.exp (‖scaleLam ω₁ / 2‖ * (‖z₀‖ + 1)) := by
      rw [uHalf_eq_cexp, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)))
    have h2 : ‖(uHalf ω₁ z)⁻¹‖ ≤ Real.exp (‖scaleLam ω₁ / 2‖ * (‖z₀‖ + 1)) := by
      rw [← uHalf_neg, uHalf_eq_cexp, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)))
    have hsub := norm_sub_le (uHalf ω₁ z) ((uHalf ω₁ z)⁻¹)
    dsimp [L, B_L]; linarith
  have hP := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_thetaProdPartial ω₁ hq1 z₀)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hP (ε / B_L) (div_pos hε hBL_pos)] with N hN z hz
  rw [dist_eq_norm]
  have heq : thetaSym ω₁ q z - thetaSymPartial N ω₁ q z =
      L z * (thetaProd ω₁ q z - thetaProdPartial N ω₁ q z) := by
    dsimp [thetaSym, thetaSymPartial, L]; ring
  rw [heq, norm_mul]
  have hd : ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖ < ε / B_L := by
    simpa [dist_eq_norm] using hN z hz
  calc ‖L z‖ * ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖
      ≤ B_L * ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖ :=
        mul_le_mul_of_nonneg_right (hL_le hz) (norm_nonneg _)
    _ < B_L * (ε / B_L) := mul_lt_mul_of_pos_left hd hBL_pos
    _ = ε := mul_div_cancel₀ ε hBL_pos.ne'

theorem differentiable_thetaProd (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Differentiable ℂ (thetaProd ω₁ q) := by
  intro z₀
  have hdiff_factor : ∀ n : ℕ, Differentiable ℂ (thetaFactor ω₁ q n) := by
    intro n
    have hdu : Differentiable ℂ (uParam ω₁) := fun z ↦ (hasDerivAt_uParam ω₁ z).differentiableAt
    have hdu_inv : Differentiable ℂ (fun z ↦ (uParam ω₁ z)⁻¹) :=
      fun z ↦ (hdu z).inv (uParam_ne_zero ω₁ z)
    exact ((differentiable_const (1 : ℂ)).sub (hdu.const_mul (q ^ (n + 1)))).mul
      ((differentiable_const (1 : ℂ)).sub (hdu_inv.const_mul (q ^ (n + 1))))
  have hdiff_partial : ∀ N : ℕ, DifferentiableOn ℂ (thetaProdPartial N ω₁ q) (Metric.ball z₀ 1) := by
    intro N
    unfold thetaProdPartial
    refine Differentiable.differentiableOn ?_
    have hprod_d : ∀ s : Finset ℕ, Differentiable ℂ (fun z ↦ ∏ n ∈ s, thetaFactor ω₁ q n z) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        exact (hdiff_factor a).mul ih
    exact hprod_d (Finset.range N)
  have hloc := (tendstoUniformlyOn_thetaProdPartial ω₁ hq1 z₀).tendstoLocallyUniformlyOn
  exact (hloc.differentiableOn (Filter.Eventually.of_forall hdiff_partial)
    Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one)

theorem differentiable_thetaSym (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Differentiable ℂ (thetaSym ω₁ q) := by
  have hd_half : Differentiable ℂ (uHalf ω₁) := fun z ↦ (hasDerivAt_uHalf ω₁ z).differentiableAt
  have hd_inv : Differentiable ℂ (fun z ↦ (uHalf ω₁ z)⁻¹) :=
    fun z ↦ (hd_half z).inv (uHalf_ne_zero ω₁ z)
  exact (hd_half.sub hd_inv).mul (differentiable_thetaProd ω₁ hq1)

theorem thetaProd_neg (ω₁ : ℝ) (q z : ℂ) :
    thetaProd ω₁ q (-z) = thetaProd ω₁ q z := by
  unfold thetaProd
  refine tprod_congr fun n ↦ ?_
  unfold thetaFactor
  rw [uParam_neg, inv_inv, mul_comm]

theorem thetaSym_neg (ω₁ : ℝ) (q z : ℂ) :
    thetaSym ω₁ q (-z) = -thetaSym ω₁ q z := by
  unfold thetaSym
  rw [uHalf_neg, inv_inv, thetaProd_neg]
  ring

theorem thetaProd_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z : ℂ) :
    thetaProd ω₁ q (z + (ω₁ : ℂ)) = thetaProd ω₁ q z := by
  unfold thetaProd
  refine tprod_congr fun n ↦ ?_
  unfold thetaFactor
  rw [uParam_add_omega1 hω₁]

theorem thetaSym_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z : ℂ) :
    thetaSym ω₁ q (z + (ω₁ : ℂ)) = -thetaSym ω₁ q z := by
  unfold thetaSym
  rw [uHalf_add_omega1 hω₁, inv_neg, thetaProd_add_omega1 hω₁]
  ring

/-- Quasi-periodicity along `ω₂ = ω₁ * τ`:
`θ_sym(z + ω₁ τ) = -exp(-π i τ) · u(z)⁻¹ · θ_sym(z)`. -/
theorem thetaSym_add_omega2 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    thetaSym ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)) =
      -cexp (-Real.pi * I * (τ : ℂ)) * (uParam ω₁ z)⁻¹ * thetaSym ω₁ q z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set qh := cexp (Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have hqh_ne : qh ≠ 0 := Complex.exp_ne_zero _
  have hqh_inv : cexp (-Real.pi * I * (τ : ℂ)) = qh⁻¹ := by
    dsimp [qh]; rw [← Complex.exp_neg]; congr 1; ring
  have hqh_sq : qh ^ 2 = q := by
    dsimp [qh, q]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have huH_shift : uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) = qh * uHalf ω₁ z := by
    rw [uHalf_add, mul_comm]
    congr 1
    unfold uHalf
    dsimp [qh]
    congr 1
    field_simp [hω₁_ne]
  have hu_shift : uParam ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) = q * uParam ω₁ z := by
    rw [← uHalf_sq, huH_shift, mul_pow, hqh_sq, uHalf_sq]
  set uh := uHalf ω₁ z
  set u := uParam ω₁ z
  have huh_ne : uh ≠ 0 := uHalf_ne_zero ω₁ z
  have huh_sq : uh ^ 2 = u := uHalf_sq ω₁ z
  have hu_ne : u ≠ 0 := uParam_ne_zero ω₁ z
  -- Algebraic identity at finite truncation `N + 1`:
  have hpartial : ∀ N : ℕ,
      thetaSymPartial (N + 1) ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)) =
        -qh⁻¹ * u⁻¹ * thetaSymPartial N ω₁ q z *
          (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u) := by
    intro N
    unfold thetaSymPartial thetaProdPartial
    have hprod_split :
        (∏ n ∈ Finset.range (N + 1), thetaFactor ω₁ q n (z + (ω₁ : ℂ) * (τ : ℂ))) =
          (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) *
            (∏ n ∈ Finset.range (N + 1), (1 - q ^ n * u⁻¹)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      unfold thetaFactor
      rw [hu_shift, mul_inv]
      have h1 : q ^ (n + 1) * (q * u) = q ^ (n + 2) * u := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
      have h2 : q ^ (n + 1) * (q⁻¹ * u⁻¹) = q ^ n * u⁻¹ := by
        have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
        calc q ^ (n + 1) * (q⁻¹ * u⁻¹) = q ^ n * (q * q⁻¹) * u⁻¹ := by rw [pow_succ]; ring
          _ = q ^ n * u⁻¹ := by rw [mul_inv_cancel₀ hq_ne]; ring
      rw [h1, h2]
    have hleft_prod :
        (1 - q * u) * (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) =
          (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u)) *
            (1 - q ^ (N + 1) * u) * (1 - q ^ (N + 1) * (q * u)) := by
      have h1 := Finset.prod_range_succ' (fun k ↦ 1 - q ^ (k + 1) * u) (N + 1)
      simp only [zero_add, pow_one] at h1
      have hcomm : (1 - q * u) * (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) =
          (∏ k ∈ Finset.range (N + 1), (1 - q ^ (k + 1 + 1) * u)) * (1 - q * u) := mul_comm _ _
      rw [hcomm, ← h1, Finset.prod_range_succ, Finset.prod_range_succ]
      have hrw : q ^ (N + 1 + 1) * u = q ^ (N + 1) * (q * u) := by rw [pow_succ]; ring
      rw [hrw]
    have hright_prod :
        (∏ n ∈ Finset.range (N + 1), (1 - q ^ n * u⁻¹)) =
          (1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹)) := by
      rw [Finset.prod_range_succ' (fun k ↦ 1 - q ^ k * u⁻¹) N]
      simp only [pow_zero, one_mul]
      ring
    have hlead :
        (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) - (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)))⁻¹) *
          (1 - u⁻¹) =
          -qh⁻¹ * u⁻¹ * (uh - uh⁻¹) * (1 - q * u) := by
      rw [huH_shift]
      dsimp only [uh]
      rw [← hqh_sq, ← huh_sq]
      field_simp [hqh_ne, huh_ne]
      ring
    rw [hprod_split, hright_prod]
    calc (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) - (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)))⁻¹) *
          ((∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) *
            ((1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹))))
        = ((uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) - (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)))⁻¹) *
            (1 - u⁻¹)) *
          (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) *
          (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹)) := by ring
      _ = (-qh⁻¹ * u⁻¹ * (uh - uh⁻¹)) *
          ((1 - q * u) * (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u))) *
          (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹)) := by rw [hlead]; ring
      _ = -qh⁻¹ * u⁻¹ * (uh - uh⁻¹) *
          ((∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u)) *
            (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹))) *
          (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u) := by rw [hleft_prod]; ring
      _ = -qh⁻¹ * u⁻¹ * ((uh - uh⁻¹) * (∏ n ∈ Finset.range N, thetaFactor ω₁ q n z)) *
          (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u) := by
          rw [← Finset.prod_mul_distrib]; dsimp only [thetaFactor]; ring
  -- Pass `N → ∞`:
  have ht_lhs : Tendsto (fun N : ℕ ↦ thetaSymPartial (N + 1) ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))
      atTop (𝓝 (thetaSym ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))) := by
    have h0 : Tendsto (fun N : ℕ ↦ thetaSymPartial N ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))
        atTop (𝓝 (thetaSym ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))) :=
      tendsto_const_nhds.mul (tendsto_thetaProdPartial ω₁ hq1 _)
    exact h0.comp (tendsto_add_atTop_nat 1)
  have hqpow0 : ∀ w : ℂ, Tendsto (fun N : ℕ ↦ (1 : ℂ) - q ^ (N + 1) * w) atTop (𝓝 1) := by
    intro w
    have hq0_lim : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [norm_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1)
    have hp : Tendsto (fun N : ℕ ↦ q ^ (N + 1)) atTop (𝓝 0) :=
      hq0_lim.comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub (hp.mul_const w)
  have ht_rhs : Tendsto
      (fun N : ℕ ↦ -qh⁻¹ * u⁻¹ * thetaSymPartial N ω₁ q z *
        (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u))
      atTop (𝓝 (-qh⁻¹ * u⁻¹ * thetaSym ω₁ q z)) := by
    have h0 : Tendsto (fun N : ℕ ↦ thetaSymPartial N ω₁ q z) atTop (𝓝 (thetaSym ω₁ q z)) :=
      tendsto_const_nhds.mul (tendsto_thetaProdPartial ω₁ hq1 z)
    simpa using (((h0.const_mul (-qh⁻¹ * u⁻¹)).mul (hqpow0 (q * u))).mul (hqpow0 u))
  rw [hqh_inv]
  exact tendsto_nhds_unique (ht_lhs.congr hpartial) ht_rhs

theorem thetaProd_zero_ne_zero (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    thetaProd ω₁ q 0 ≠ 0 := by
  unfold thetaProd
  simp_rw [thetaFactor_eq_one_add_thetaRem]
  refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_) (summable_norm_thetaRem ω₁ hq1 0)
  rw [← thetaFactor_eq_one_add_thetaRem]
  unfold thetaFactor
  rw [uParam_zero, inv_one, mul_one]
  have h1 : 1 - q ^ (n + 1) ≠ 0 := by
    intro h0
    have heq : q ^ (n + 1) = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero n)
    rw [heq, norm_one] at hn; exact lt_irrefl 1 hn
  exact mul_ne_zero h1 h1

theorem hasDerivAt_thetaSym_zero (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    HasDerivAt (thetaSym ω₁ q) (scaleLam ω₁ * thetaProd ω₁ q 0) 0 := by
  have hd_half := hasDerivAt_uHalf ω₁ 0
  have hd_inv : HasDerivAt (fun z ↦ (uHalf ω₁ z)⁻¹)
      (-(scaleLam ω₁ / 2 * uHalf ω₁ 0) / uHalf ω₁ 0 ^ 2) 0 :=
    hd_half.inv (uHalf_ne_zero ω₁ 0)
  have hd_diff : HasDerivAt (fun z ↦ uHalf ω₁ z - (uHalf ω₁ z)⁻¹)
      (scaleLam ω₁ / 2 * uHalf ω₁ 0 - -(scaleLam ω₁ / 2 * uHalf ω₁ 0) / uHalf ω₁ 0 ^ 2) 0 :=
    hd_half.sub hd_inv
  rw [uHalf_zero] at hd_diff
  have hd_P := (differentiable_thetaProd ω₁ hq1 0).hasDerivAt
  have hd_mul : HasDerivAt (thetaSym ω₁ q)
      ((scaleLam ω₁ / 2 * 1 - -(scaleLam ω₁ / 2 * 1) / 1 ^ 2) * thetaProd ω₁ q 0 +
        (uHalf ω₁ 0 - (uHalf ω₁ 0)⁻¹) * deriv (thetaProd ω₁ q) 0) 0 :=
    hd_diff.mul hd_P
  have hzero : uHalf ω₁ 0 - (uHalf ω₁ 0)⁻¹ = 0 := by simp [uHalf_zero]
  rw [hzero, zero_mul, add_zero] at hd_mul
  convert hd_mul using 1
  ring

theorem deriv_thetaSym_zero_ne_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    deriv (thetaSym ω₁ q) 0 ≠ 0 := by
  rw [(hasDerivAt_thetaSym_zero ω₁ hq1).deriv]
  exact mul_ne_zero (scaleLam_ne_zero hω₁) (thetaProd_zero_ne_zero ω₁ hq1)

/-- Exact zero-locus theorem: `thetaSym ω₁ q z = 0 ↔ z ∈ periodLattice ω₁ (ω₁ * τ)`. -/
theorem thetaSym_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    thetaSym ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z = 0 ↔
      z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ z]
  constructor
  · intro h0
    unfold thetaSym at h0
    rcases mul_eq_zero.mp h0 with hlead | hprod
    · exact ⟨0, by simp [(uHalf_sub_inv_eq_zero_iff ω₁ z).mp hlead]⟩
    · by_contra hnot
      have hfac_ne : ∀ n : ℕ, 1 + thetaRem ω₁ q n z ≠ 0 := by
        intro n hn0
        rw [← thetaFactor_eq_one_add_thetaRem] at hn0
        unfold thetaFactor at hn0
        rcases mul_eq_zero.mp hn0 with h1 | h2
        · apply hnot
          refine ⟨((n + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast]
          exact (sub_eq_zero.mp h1).symm
        · apply hnot
          refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
          have heq : q ^ (n + 1) * (uParam ω₁ z)⁻¹ = 1 := (sub_eq_zero.mp h2).symm
          have hu_eq : q ^ (n + 1) = uParam ω₁ z := (mul_inv_eq_one₀ (uParam_ne_zero ω₁ z)).mp heq
          rw [_root_.zpow_neg, zpow_natCast, ← hu_eq,
            inv_mul_cancel₀ (pow_ne_zero (n + 1) hq0)]
      have hne0 : thetaProd ω₁ q z ≠ 0 := by
        unfold thetaProd
        simp_rw [thetaFactor_eq_one_add_thetaRem]
        exact tprod_one_add_ne_zero_of_summable hfac_ne (summable_norm_thetaRem ω₁ hq1 z)
      exact hne0 hprod
  · rintro ⟨m, hm⟩
    unfold thetaSym
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -((n + 1 : ℕ) : ℤ) :=
        ⟨(-m - 1).toNat, by omega⟩
      rw [hn, _root_.zpow_neg, zpow_natCast] at hm
      have hinv : q ^ (n + 1) * (uParam ω₁ z)⁻¹ = 1 := by
        have h1 : uParam ω₁ z = q ^ (n + 1) := by
          have hm' : uParam ω₁ z * (q ^ (n + 1))⁻¹ = 1 := by rw [mul_comm]; exact hm
          exact (mul_inv_eq_one₀ (pow_ne_zero (n + 1) hq0)).mp hm'
        rw [h1, mul_inv_cancel₀ (pow_ne_zero (n + 1) hq0)]
      have hfac0 : thetaFactor ω₁ q n z = 0 := by
        unfold thetaFactor; rw [hinv, sub_self, mul_zero]
      have hprod0 : thetaProd ω₁ q z = 0 := by
        have ht := tendsto_thetaProdPartial ω₁ hq1 z
        have hev0 : Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ q z) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
          exact (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hfac0).symm
        exact tendsto_nhds_unique ht hev0
      rw [hprod0, mul_zero]
    · simp only [zpow_zero, one_mul] at hm
      rw [(uHalf_sub_inv_eq_zero_iff ω₁ z).mpr hm, zero_mul]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = ((n + 1 : ℕ) : ℤ) :=
        ⟨(m - 1).toNat, by omega⟩
      rw [hn, zpow_natCast] at hm
      have hfac0 : thetaFactor ω₁ q n z = 0 := by
        unfold thetaFactor; rw [hm, sub_self, zero_mul]
      have hprod0 : thetaProd ω₁ q z = 0 := by
        have ht := tendsto_thetaProdPartial ω₁ hq1 z
        have hev0 : Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ q z) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
          exact (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hfac0).symm
        exact tendsto_nhds_unique ht hev0
      rw [hprod0, mul_zero]

/-- Logarithmic derivative of `thetaSym`:
for every `z ∉ periodLattice ω₁ (ω₁ * τ)`, `logDeriv (thetaSym ω₁ q) z = -ZE ω₁ q z`. -/
theorem logDeriv_thetaSym_eq_neg_ZE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    logDeriv (thetaSym ω₁ q) z = -ZE ω₁ q z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set u := uParam ω₁ z
  have hu_ne : u ≠ 0 := uParam_ne_zero ω₁ z
  have hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1 := fun m hm ↦
    hz ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z).mpr ⟨m, hm⟩)
  have hu_ne1 : u ≠ 1 := by simpa using hu_not_pow 0
  have hlead_ne : uHalf ω₁ z - (uHalf ω₁ z)⁻¹ ≠ 0 :=
    fun h0 ↦ hu_ne1 ((uHalf_sub_inv_eq_zero_iff ω₁ z).mp h0)
  have hfac_ne : ∀ n : ℕ, 1 - q ^ (n + 1) * u ≠ 0 ∧ 1 - q ^ (n + 1) * u⁻¹ ≠ 0 := by
    intro n
    refine ⟨fun h1 ↦ hu_not_pow ((n + 1 : ℕ) : ℤ) (by rw [zpow_natCast]; exact (sub_eq_zero.mp h1).symm),
      fun h2 ↦ ?_⟩
    have heq : q ^ (n + 1) = u :=
      (mul_inv_eq_one₀ hu_ne).mp (sub_eq_zero.mp h2).symm
    apply hu_not_pow (-((n + 1 : ℕ) : ℤ))
    rw [_root_.zpow_neg, zpow_natCast, ← heq, inv_mul_cancel₀ (pow_ne_zero (n + 1) hq0)]
  -- Compute `logDeriv (thetaSymPartial N ω₁ q) z = -scaleLam ω₁ * tateZetaPartial N u q`:
  have hpartial_ld : ∀ N : ℕ,
      logDeriv (thetaSymPartial N ω₁ q) z = -scaleLam ω₁ * tateZetaPartial N u q := by
    intro N
    have hd_half := hasDerivAt_uHalf ω₁ z
    have hd_hinv : HasDerivAt (fun w ↦ (uHalf ω₁ w)⁻¹)
        (-(scaleLam ω₁ / 2 * uHalf ω₁ z) / uHalf ω₁ z ^ 2) z :=
      hd_half.inv (uHalf_ne_zero ω₁ z)
    have hd_lead : HasDerivAt (fun w ↦ uHalf ω₁ w - (uHalf ω₁ w)⁻¹)
        (scaleLam ω₁ / 2 * uHalf ω₁ z - -(scaleLam ω₁ / 2 * uHalf ω₁ z) / uHalf ω₁ z ^ 2) z :=
      hd_half.sub hd_hinv
    have hld_lead : logDeriv (fun w ↦ uHalf ω₁ w - (uHalf ω₁ w)⁻¹) z =
        -scaleLam ω₁ * (tateZetaKernel u + 1 / 2) := by
      rw [logDeriv_apply, hd_lead.deriv]
      unfold tateZetaKernel
      have huh_ne := uHalf_ne_zero ω₁ z
      have huh_sq : uHalf ω₁ z ^ 2 = u := uHalf_sq ω₁ z
      have hum1 : uHalf ω₁ z ^ 2 - 1 ≠ 0 := by
        rw [huh_sq]; exact sub_ne_zero.mpr hu_ne1
      have h1mu : 1 - uHalf ω₁ z ^ 2 ≠ 0 := by
        rw [huh_sq]; exact sub_ne_zero.mpr hu_ne1.symm
      have hm1u : -1 + uHalf ω₁ z ^ 2 ≠ 0 := by
        intro h0; exact hum1 (by linear_combination h0)
      rw [← huh_sq]
      field_simp [huh_ne, hlead_ne, hum1, h1mu, hm1u]
      ring
    have hd_fac : ∀ n : ℕ,
        DifferentiableAt ℂ (thetaFactor ω₁ q n) z ∧
          thetaFactor ω₁ q n z ≠ 0 ∧
          logDeriv (thetaFactor ω₁ q n) z =
            -scaleLam ω₁ * (tateZetaKernel (q ^ (n + 1) * u) -
              tateZetaKernel (q ^ (n + 1) * u⁻¹)) := by
      intro n
      have hdu := hasDerivAt_uParam ω₁ z
      have hdu_inv := hdu.inv hu_ne
      have hd1 : HasDerivAt (fun w ↦ 1 - q ^ (n + 1) * uParam ω₁ w)
          (-(q ^ (n + 1) * (scaleLam ω₁ * u))) z := by
        simpa using (hdu.const_mul (q ^ (n + 1))).const_sub (1 : ℂ)
      have hd2 : HasDerivAt (fun w ↦ 1 - q ^ (n + 1) * (uParam ω₁ w)⁻¹)
          (-(q ^ (n + 1) * (-(scaleLam ω₁ * u) / u ^ 2))) z := by
        simpa using (hdu_inv.const_mul (q ^ (n + 1))).const_sub (1 : ℂ)
      have hne1 := (hfac_ne n).1
      have hne2 := (hfac_ne n).2
      refine ⟨(hd1.mul hd2).differentiableAt, mul_ne_zero hne1 hne2, ?_⟩
      have hfun_eq : thetaFactor ω₁ q n =
          fun w ↦ (1 - q ^ (n + 1) * uParam ω₁ w) *
            (1 - q ^ (n + 1) * (uParam ω₁ w)⁻¹) := rfl
      rw [hfun_eq, logDeriv_fun_mul z hne1 hne2 hd1.differentiableAt hd2.differentiableAt,
        logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
      unfold tateZetaKernel
      dsimp only [u] at hne1 hne2 ⊢
      field_simp [hu_ne, hne1, hne2]
      ring
    have hprod_all : ∀ s : Finset ℕ,
        (∏ n ∈ s, thetaFactor ω₁ q n z) ≠ 0 ∧
          DifferentiableAt ℂ (fun w ↦ ∏ n ∈ s, thetaFactor ω₁ q n w) z ∧
          logDeriv (fun w ↦ ∏ n ∈ s, thetaFactor ω₁ q n w) z =
            ∑ n ∈ s, logDeriv (thetaFactor ω₁ q n) z := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact ⟨one_ne_zero, differentiableAt_const (1 : ℂ), by simp⟩
      | cons a s ha ih =>
        obtain ⟨ih_ne, ih_diff, ih_ld⟩ := ih
        simp_rw [Finset.prod_cons, Finset.sum_cons]
        refine ⟨mul_ne_zero (hd_fac a).2.1 ih_ne, (hd_fac a).1.mul ih_diff, ?_⟩
        rw [logDeriv_fun_mul z (hd_fac a).2.1 ih_ne (hd_fac a).1 ih_diff, ih_ld]
    obtain ⟨hprod_ne, hprod_diff, hprod_ld⟩ := hprod_all (Finset.range N)
    have hfun_sym : thetaSymPartial N ω₁ q =
        fun w ↦ (uHalf ω₁ w - (uHalf ω₁ w)⁻¹) *
          (∏ n ∈ Finset.range N, thetaFactor ω₁ q n w) := rfl
    rw [hfun_sym, logDeriv_fun_mul z hlead_ne hprod_ne hd_lead.differentiableAt hprod_diff,
      hld_lead, hprod_ld]
    simp_rw [(hd_fac _).2.2]
    unfold tateZetaPartial
    rw [← Finset.mul_sum]
    ring
  -- Pass `N → ∞` via `Complex.logDeriv_tendsto`:
  have hdiff_sym_N : ∀ N : ℕ, DifferentiableOn ℂ (thetaSymPartial N ω₁ q) (Metric.ball z 1) := by
    intro N
    have hd_half : Differentiable ℂ (uHalf ω₁) := fun w ↦ (hasDerivAt_uHalf ω₁ w).differentiableAt
    have hd_inv : Differentiable ℂ (fun w ↦ (uHalf ω₁ w)⁻¹) :=
      fun w ↦ (hd_half w).inv (uHalf_ne_zero ω₁ w)
    have hd_fac : ∀ n : ℕ, Differentiable ℂ (thetaFactor ω₁ q n) := by
      intro n
      have hdu : Differentiable ℂ (uParam ω₁) := fun w ↦ (hasDerivAt_uParam ω₁ w).differentiableAt
      have hdui : Differentiable ℂ (fun w ↦ (uParam ω₁ w)⁻¹) :=
        fun w ↦ (hdu w).inv (uParam_ne_zero ω₁ w)
      exact ((differentiable_const 1).sub (hdu.const_mul _)).mul
        ((differentiable_const 1).sub (hdui.const_mul _))
    have hprod_d : ∀ s : Finset ℕ, Differentiable ℂ (fun w ↦ ∏ n ∈ s, thetaFactor ω₁ q n w) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        exact (hd_fac a).mul ih
    exact ((hd_half.sub hd_inv).mul (hprod_d (Finset.range N))).differentiableOn
  have htheta_ne : thetaSym ω₁ q z ≠ 0 :=
    fun h0 ↦ hz ((thetaSym_eq_zero_iff hω₁ τ z).mp h0)
  have ht_ld := Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
    (tendstoUniformlyOn_thetaSymPartial ω₁ hq1 z).tendstoLocallyUniformlyOn
    (Filter.Eventually.of_forall hdiff_sym_N) htheta_ne
  have ht_zeta : Tendsto (fun N : ℕ ↦ -scaleLam ω₁ * tateZetaPartial N u q)
      atTop (𝓝 (-ZE ω₁ q z)) := by
    unfold ZE
    simpa [neg_mul] using (complex_tendsto_tateZetaPartial (u := u) hq1).const_mul (-scaleLam ω₁)
  exact tendsto_nhds_unique (ht_ld.congr hpartial_ld) ht_zeta

/-- Normalized entire Weierstrass sigma function `σ_E(z) = θ_sym(z) / θ_sym'(0)` (`σ_E'(0) = 1`). -/
def sigmaE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  thetaSym ω₁ q z / deriv (thetaSym ω₁ q) 0

theorem differentiable_sigmaE (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Differentiable ℂ (sigmaE ω₁ q) :=
  (differentiable_thetaSym ω₁ hq1).div_const _

theorem sigmaE_zero (ω₁ : ℝ) (q : ℂ) : sigmaE ω₁ q 0 = 0 := by
  simp [sigmaE, thetaSym, uHalf_zero]

theorem hasDerivAt_sigmaE_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    HasDerivAt (sigmaE ω₁ q) 1 0 := by
  have hd := (hasDerivAt_thetaSym_zero ω₁ hq1).div_const (deriv (thetaSym ω₁ q) 0)
  have hval : (scaleLam ω₁ * thetaProd ω₁ q 0) / deriv (thetaSym ω₁ q) 0 = 1 := by
    rw [← (hasDerivAt_thetaSym_zero ω₁ hq1).deriv]
    exact div_self (deriv_thetaSym_zero_ne_zero hω₁ hq1)
  rwa [hval] at hd

theorem tendsto_sigmaE_div_id_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun z : ℂ ↦ sigmaE ω₁ q z / z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sigmaE_zero hω₁ hq1)
  refine hs.congr fun z ↦ ?_
  simp [_root_.slope, sigmaE_zero, div_eq_inv_mul]

theorem sigmaE_neg (ω₁ : ℝ) (q z : ℂ) :
    sigmaE ω₁ q (-z) = -sigmaE ω₁ q z := by
  unfold sigmaE; rw [thetaSym_neg, neg_div]

theorem sigmaE_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z : ℂ) :
    sigmaE ω₁ q (z + (ω₁ : ℂ)) = -sigmaE ω₁ q z := by
  unfold sigmaE; rw [thetaSym_add_omega1 hω₁, neg_div]

theorem sigmaE_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    sigmaE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z = 0 ↔
      z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  unfold sigmaE
  rw [div_eq_zero_iff, thetaSym_eq_zero_iff hω₁ τ z]
  exact ⟨fun h ↦ h.resolve_right (deriv_thetaSym_zero_ne_zero hω₁ hq1), Or.inl⟩

theorem logDeriv_sigmaE_eq_neg_ZE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    logDeriv (sigmaE ω₁ q) z = -ZE ω₁ q z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hfun : sigmaE ω₁ q = fun w ↦ (deriv (thetaSym ω₁ q) 0)⁻¹ * thetaSym ω₁ q w := by
    ext w; unfold sigmaE; rw [div_eq_inv_mul]
  rw [hfun, logDeriv_const_mul z _ (inv_ne_zero (deriv_thetaSym_zero_ne_zero hω₁ hq1))]
  exact logDeriv_thetaSym_eq_neg_ZE hω₁ τ hz

/-- For real `q_r` (`|q_r| < 1`) and `x : ℝ`, `sigmaE ω₁ q_r x` is real (`im = 0`). -/
theorem im_sigmaE_ofReal {ω₁ q_r : ℝ} (_hω₁ : 0 < ω₁) (hq_abs : |q_r| < 1) (x : ℝ) :
    (sigmaE ω₁ (q_r : ℂ) (x : ℂ)).im = 0 := by
  have hq1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq_abs
  have hconj_prod : ∀ y : ℝ,
      starRingEnd ℂ (thetaProd ω₁ (q_r : ℂ) (y : ℂ)) = thetaProd ω₁ (q_r : ℂ) (y : ℂ) := by
    intro y
    have hconj_u : starRingEnd ℂ (uParam ω₁ (y : ℂ)) = (uParam ω₁ (y : ℂ))⁻¹ := by
      unfold uParam
      rw [← Complex.exp_conj, ← Complex.exp_neg]
      congr 1; simp [map_div₀, map_ofNat]; ring
    have hconj_fac : ∀ n : ℕ,
        starRingEnd ℂ (thetaFactor ω₁ (q_r : ℂ) n (y : ℂ)) =
          thetaFactor ω₁ (q_r : ℂ) n (y : ℂ) := by
      intro n
      unfold thetaFactor
      simp only [map_mul, map_sub, map_one, map_pow, map_inv₀, Complex.conj_ofReal,
        hconj_u, inv_inv]
      ring
    have hpartial : ∀ N : ℕ,
        starRingEnd ℂ (thetaProdPartial N ω₁ (q_r : ℂ) (y : ℂ)) =
          thetaProdPartial N ω₁ (q_r : ℂ) (y : ℂ) := by
      intro N
      unfold thetaProdPartial
      rw [map_prod]
      exact Finset.prod_congr rfl fun n _ ↦ hconj_fac n
    have ht1 : Tendsto (fun N : ℕ ↦ starRingEnd ℂ (thetaProdPartial N ω₁ (q_r : ℂ) (y : ℂ)))
        atTop (𝓝 (starRingEnd ℂ (thetaProd ω₁ (q_r : ℂ) (y : ℂ)))) :=
      (Complex.continuous_conj.tendsto _).comp (tendsto_thetaProdPartial ω₁ hq1 (y : ℂ))
    have ht2 := tendsto_thetaProdPartial ω₁ hq1 (y : ℂ)
    exact tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hpartial N).symm)
  have hconj_uh : starRingEnd ℂ (uHalf ω₁ (x : ℂ)) = (uHalf ω₁ (x : ℂ))⁻¹ := by
    unfold uHalf
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp [map_div₀]; ring
  have hconj_sym : starRingEnd ℂ (thetaSym ω₁ (q_r : ℂ) (x : ℂ)) =
      -thetaSym ω₁ (q_r : ℂ) (x : ℂ) := by
    unfold thetaSym
    rw [map_mul, map_sub, map_inv₀, hconj_uh, inv_inv, hconj_prod x]
    ring
  have hconj_der0 : starRingEnd ℂ (deriv (thetaSym ω₁ (q_r : ℂ)) 0) =
      -deriv (thetaSym ω₁ (q_r : ℂ)) 0 := by
    rw [(hasDerivAt_thetaSym_zero ω₁ hq1).deriv, map_mul]
    have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
      unfold scaleLam; simp [map_div₀, map_ofNat]; ring
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
    rw [hconj_lam, h0, hconj_prod 0, ← h0]
    ring
  apply Complex.conj_eq_iff_im.mp
  unfold sigmaE
  rw [map_div₀, hconj_sym, hconj_der0, neg_div_neg_eq]

/-- **Weierstrass Sigma Doubling Theorem (`C_doub² = 4`)**:
There exists `C_doub ∈ ℂ` with `C_doub ^ 2 = 4` (hence `‖C_doub‖ = 2` and `C_doub ^ 4 = 16`)
such that `sigmaE ω₁ q (2 * z) = C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4)` for every
`z ∈ ℂ` with `2 * z ∉ periodLattice ω₁ (ω₁ * τ)`. -/
theorem exists_sigmaE_two_mul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ∃ C_doub : ℂ, C_doub ^ 2 = 4 ∧
      ∀ {z : ℂ}, 2 * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
        sigmaE ω₁ q (2 * z) = C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4) := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set s_half : Set ℂ := (fun z : ℂ ↦ 2 * z) ⁻¹' Λ
  have hs_closed : IsClosed s_half :=
    (isClosed_periodLattice hω₁ τ).preimage (by fun_prop)
  have hs_count : s_half.Countable := by
    let g : ℤ × ℤ → ℂ := fun p ↦ ((p.1 : ℂ) * (ω₁ : ℂ) + (p.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / 2
    have hsub : s_half ⊆ Set.range g := by
      rintro z ⟨m₁, m₂, hm⟩
      refine ⟨(m₁, m₂), ?_⟩
      dsimp [g]; rw [← hm]; ring
    exact (Set.countable_range g).mono hsub
  set U₂ : Set ℂ := s_halfᶜ
  have hU₂_open : IsOpen U₂ := hs_closed.isOpen_compl
  have hU₂_pre : IsPreconnected U₂ := isPreconnected_compl_of_countable hs_count
  have hnot_Λ_of_U₂ : ∀ {z : ℂ}, z ∈ U₂ → z ∉ Λ := by
    intro z hz hmem
    apply hz
    change 2 * z ∈ Λ
    rw [two_mul]
    exact add_mem_periodLattice hmem hmem
  let f : ℂ → ℂ := fun z ↦ sigmaE ω₁ q (2 * z)
  let g : ℂ → ℂ := fun z ↦ YE ω₁ q z * sigmaE ω₁ q z ^ 4
  have hf_diff : DifferentiableOn ℂ f U₂ :=
    ((differentiable_sigmaE ω₁ hq1).comp (by fun_prop : Differentiable ℂ fun z : ℂ ↦ 2 * z)).differentiableOn
  have hg_diff : DifferentiableOn ℂ g U₂ :=
    ((differentiableOn_YE hω₁ τ).mono fun _ hz ↦ hnot_Λ_of_U₂ hz).mul
      (((differentiable_sigmaE ω₁ hq1).pow 4).differentiableOn)
  have hf_ne : ∀ z ∈ U₂, f z ≠ 0 := fun z hz h0 ↦
    hz ((sigmaE_eq_zero_iff hω₁ τ (2 * z)).mp h0)
  have hg_ne : ∀ z ∈ U₂, g z ≠ 0 := fun z hz ↦
    mul_ne_zero (hasDerivAt_YE hω₁ τ hA hB (hnot_Λ_of_U₂ hz) hz).1
      (pow_ne_zero 4 fun h0 ↦ hnot_Λ_of_U₂ hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0))
  have hld_eq : Set.EqOn (logDeriv f) (logDeriv g) U₂ := by
    intro z hz
    have hz1 : z ∉ Λ := hnot_Λ_of_U₂ hz
    have hz2 : 2 * z ∉ Λ := hz
    have hld_f : logDeriv f z = -2 * ZE ω₁ q (2 * z) := by
      have hd_mul2 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) ((2 : ℂ) * 1) z :=
        (hasDerivAt_id' z).const_mul (2 : ℂ)
      have hcomp := logDeriv_comp (x := z) (g := fun w : ℂ ↦ (2 : ℂ) * w)
        (differentiable_sigmaE ω₁ hq1 (2 * z)) hd_mul2.differentiableAt
      have hd2 : deriv (fun w : ℂ ↦ (2 : ℂ) * w) z = 2 := by
        simpa only [mul_one] using hd_mul2.deriv
      change logDeriv ((sigmaE ω₁ q) ∘ (fun w : ℂ ↦ 2 * w)) z = _
      rw [hcomp, logDeriv_sigmaE_eq_neg_ZE hω₁ τ hz2, hd2]
      ring
    obtain ⟨hYE_ne, hdYE⟩ := hasDerivAt_YE hω₁ τ hA hB hz1 hz2
    have hsig_ne : sigmaE ω₁ q z ≠ 0 :=
      fun h0 ↦ hz1 ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
    have hds : DifferentiableAt ℂ (sigmaE ω₁ q) z := differentiable_sigmaE ω₁ hq1 z
    have hld_g : logDeriv g z = (3 * XE ω₁ q z ^ 2 + A) / YE ω₁ q z - 4 * ZE ω₁ q z := by
      have hsig4_ne : (fun w ↦ sigmaE ω₁ q w ^ 4) z ≠ 0 := pow_ne_zero 4 hsig_ne
      have hds4 : DifferentiableAt ℂ (fun w ↦ sigmaE ω₁ q w ^ 4) z := hds.pow 4
      dsimp only [g]
      rw [logDeriv_fun_mul z hYE_ne hsig4_ne hdYE.differentiableAt hds4,
        logDeriv_apply (YE ω₁ q) z, hdYE.deriv, logDeriv_fun_pow hds 4,
        logDeriv_sigmaE_eq_neg_ZE hω₁ τ hz1]
      ring
    -- Use `complex_tateZeta_tangent_slope` scaled by `scaleLam ω₁ ^ 4`:
    have hu : ∀ m : ℤ, q ^ m * uParam ω₁ z ≠ 1 := fun m hm ↦
      hz1 ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z).mpr ⟨m, hm⟩)
    have hu2 : ∀ m : ℤ, q ^ m * (uParam ω₁ z * uParam ω₁ z) ≠ 1 := by
      intro m hm; apply hz2
      rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (2 * z),
        show (2 : ℂ) * z = z + z from two_mul z, uParam_add hω₁]
      exact ⟨m, hm⟩
    have htan := (complex_tateZeta_tangent_slope hq0 hq1 (uParam_ne_zero ω₁ z) hu hu2).1
    have htan_scaled : 2 * (2 * ZE ω₁ q z - ZE ω₁ q (2 * z)) * YE ω₁ q z =
        3 * XE ω₁ q z ^ 2 + A := by
      unfold ZE XE YE
      rw [show (2 : ℂ) * z = z + z from two_mul z, uParam_add hω₁, ← hA]
      linear_combination (scaleLam ω₁) ^ 4 * htan
    have hdiv : (3 * XE ω₁ q z ^ 2 + A) / YE ω₁ q z =
        2 * (2 * ZE ω₁ q z - ZE ω₁ q (2 * z)) :=
      (div_eq_iff hYE_ne).mpr htan_scaled.symm
    rw [hld_f, hld_g, hdiv]
    ring
  obtain ⟨C_doub, _, hEqOn⟩ :=
    (logDeriv_eqOn_iff hf_diff hg_diff hU₂_open hU₂_pre hg_ne hf_ne).mp hld_eq
  refine ⟨C_doub, ?_, fun {z} hz ↦ hEqOn hz⟩
  -- Pin down `C_doub ^ 2 = 4` by letting `z → 0` in `𝓝[≠] 0`:
  have hmap2 : Tendsto (fun z : ℂ ↦ (2 : ℂ) * z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : Tendsto (fun z : ℂ ↦ (2 : ℂ) * z) (𝓝 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun z : ℂ ↦ (2 : ℂ) * z)).tendsto 0
      exact hc0.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      exact Filter.Eventually.of_forall fun z hz ↦ mul_ne_zero (by norm_num) hz
  have hev_U₂ : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ U₂ :=
    hmap2.eventually (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ)
  have hev_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hlhs : Tendsto (fun z : ℂ ↦ (f z / z) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 4) := by
    have hcomp := (tendsto_sigmaE_div_id_zero hω₁ hq1).comp hmap2
    have hmul2 : Tendsto (fun z : ℂ ↦ 2 * (sigmaE ω₁ q (2 * z) / (2 * z)))
        (𝓝[≠] (0 : ℂ)) (𝓝 2) := by
      simpa [Function.comp_def] using hcomp.const_mul (2 : ℂ)
    have hp := hmul2.pow 2
    norm_num at hp
    refine hp.congr' ?_
    filter_upwards [hev_ne0] with z hz
    dsimp [f]; field_simp [hz]
  have hrhs : Tendsto (fun z : ℂ ↦ (C_doub * g z / z) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (C_doub ^ 2)) := by
    have hY2 := tendsto_cube_mul_YE_sq_zero hω₁ τ hA hB
    have hs8 : Tendsto (fun z : ℂ ↦ (sigmaE ω₁ q z / z) ^ 8) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_sigmaE_div_id_zero hω₁ hq1).pow 8
    have hprod := (hY2.mul hs8).const_mul (C_doub ^ 2)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_ne0] with z hz
    dsimp [g, q]; field_simp [hz]
  have hcongr : (fun z : ℂ ↦ (C_doub * g z / z) ^ 2) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z : ℂ ↦ (f z / z) ^ 2) := by
    filter_upwards [hev_U₂] with z hz
    have he := hEqOn hz
    simp only [Pi.smul_apply, smul_eq_mul] at he
    rw [he]
  exact tendsto_nhds_unique (hrhs.congr' hcongr) hlhs

theorem norm_sigmaE_two_mul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (h2z : 2 * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ‖sigmaE ω₁ q (2 * z)‖ = 2 * ‖YE ω₁ q z‖ * ‖sigmaE ω₁ q z‖ ^ 4 := by
  dsimp only
  obtain ⟨C_doub, hC2, hEq⟩ := exists_sigmaE_two_mul hω₁ τ hA hB
  have hnorm_C : ‖C_doub‖ = 2 := by
    have hsq : ‖C_doub‖ ^ 2 = 4 := by
      rw [← norm_pow, hC2]; norm_num
    nlinarith [norm_nonneg C_doub]
  rw [hEq h2z, norm_mul, norm_mul, norm_pow, hnorm_C, ← mul_assoc]

/-- **Weierstrass Sigma Three-Term Addition Theorem**:
For `z, w ∉ periodLattice ω₁ (ω₁ * τ)` with `z + w ∉ periodLattice ω₁ (ω₁ * τ)` and
`z - w ∉ periodLattice ω₁ (ω₁ * τ)`,
`sigmaE ω₁ q (z + w) * sigmaE ω₁ q (z - w) = -(XE ω₁ q z - XE ω₁ q w) * sigmaE ω₁ q z ^ 2 * sigmaE ω₁ q w ^ 2`. -/
theorem sigmaE_add_mul_sub {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z w : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hw : w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hzw_add : z + w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hzw_sub : z - w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    sigmaE ω₁ q (z + w) * sigmaE ω₁ q (z - w) =
      -(XE ω₁ q z - XE ω₁ q w) * sigmaE ω₁ q z ^ 2 * sigmaE ω₁ q w ^ 2 := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hΛ_closed : IsClosed Λ := isClosed_periodLattice hω₁ τ
  have hΛ_count : Λ.Countable := countable_periodLattice _ _
  set bad : Set ℂ := Λ ∪ ((fun u ↦ u + w) ⁻¹' Λ) ∪ ((fun u ↦ u - w) ⁻¹' Λ)
  have hbad_closed : IsClosed bad :=
    ((hΛ_closed.union (hΛ_closed.preimage (by fun_prop))).union
      (hΛ_closed.preimage (by fun_prop)))
  have hbad_count : bad.Countable := by
    have hc1 : ((fun u ↦ u + w) ⁻¹' Λ).Countable := by
      have hsub : (fun u ↦ u + w) ⁻¹' Λ ⊆ (fun v ↦ v - w) '' Λ := fun u hu ↦
        ⟨u + w, hu, by ring⟩
      exact (hΛ_count.image _).mono hsub
    have hc2 : ((fun u ↦ u - w) ⁻¹' Λ).Countable := by
      have hsub : (fun u ↦ u - w) ⁻¹' Λ ⊆ (fun v ↦ v + w) '' Λ := fun u hu ↦
        ⟨u - w, hu, by ring⟩
      exact (hΛ_count.image _).mono hsub
    exact (hΛ_count.union hc1).union hc2
  set U_w : Set ℂ := badᶜ
  have hUw_open : IsOpen U_w := hbad_closed.isOpen_compl
  have hUw_pre : IsPreconnected U_w := isPreconnected_compl_of_countable hbad_count
  have hmem_Uw : ∀ {u : ℂ}, u ∈ U_w ↔ u ∉ Λ ∧ u + w ∉ Λ ∧ u - w ∉ Λ := by
    intro u
    simp only [U_w, bad, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage]
    tauto
  let f : ℂ → ℂ := fun u ↦ sigmaE ω₁ q (u + w) * sigmaE ω₁ q (u - w)
  let g : ℂ → ℂ := fun u ↦ (XE ω₁ q u - XE ω₁ q w) * sigmaE ω₁ q u ^ 2 * sigmaE ω₁ q w ^ 2
  have hf_diff : DifferentiableOn ℂ f U_w :=
    (((differentiable_sigmaE ω₁ hq1).comp (by fun_prop)).mul
      ((differentiable_sigmaE ω₁ hq1).comp (by fun_prop))).differentiableOn
  have hg_diff : DifferentiableOn ℂ g U_w := by
    have hX_diff : DifferentiableOn ℂ (fun u ↦ XE ω₁ q u - XE ω₁ q w) U_w :=
      ((differentiableOn_XE hω₁ τ).mono fun u hu ↦ (hmem_Uw.mp hu).1).sub
        (differentiableOn_const _)
    exact (hX_diff.mul (((differentiable_sigmaE ω₁ hq1).pow 2).differentiableOn)).mul
      (differentiableOn_const _)
  have hsig_w_ne : sigmaE ω₁ q w ≠ 0 :=
    fun h0 ↦ hw ((sigmaE_eq_zero_iff hω₁ τ w).mp h0)
  have hXE_ne_on : ∀ u ∈ U_w, XE ω₁ q u - XE ω₁ q w ≠ 0 := by
    intro u hu h0
    obtain ⟨hu_Λ, hu_add, hu_sub⟩ := hmem_Uw.mp hu
    have hxeq : tateShortX (uParam ω₁ u) q = tateShortX (uParam ω₁ w) q := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁))
      exact sub_eq_zero.mp h0
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u ≠ 1 := fun m hm ↦
      hu_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u).mpr ⟨m, hm⟩)
    have hw_p : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u) (uParam_ne_zero ω₁ w)
        hu_p hw_p hxeq with ⟨m, hm⟩ | ⟨m, hm⟩
    · apply hu_sub
      rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u - w), uParam_sub hω₁]
      exact ⟨m, hm⟩
    · apply hu_add
      rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u + w), uParam_add hω₁]
      exact ⟨m, hm⟩
  have hf_ne : ∀ u ∈ U_w, f u ≠ 0 := fun u hu ↦
    mul_ne_zero
      (fun h0 ↦ (hmem_Uw.mp hu).2.1 ((sigmaE_eq_zero_iff hω₁ τ (u + w)).mp h0))
      (fun h0 ↦ (hmem_Uw.mp hu).2.2 ((sigmaE_eq_zero_iff hω₁ τ (u - w)).mp h0))
  have hg_ne : ∀ u ∈ U_w, g u ≠ 0 := fun u hu ↦
    mul_ne_zero
      (mul_ne_zero (hXE_ne_on u hu)
        (pow_ne_zero 2 fun h0 ↦ (hmem_Uw.mp hu).1 ((sigmaE_eq_zero_iff hω₁ τ u).mp h0)))
      (pow_ne_zero 2 hsig_w_ne)
  have hld_eq : Set.EqOn (logDeriv f) (logDeriv g) U_w := by
    intro u hu
    obtain ⟨hu_Λ, hu_add, hu_sub⟩ := hmem_Uw.mp hu
    have hdf1 : DifferentiableAt ℂ (fun v ↦ sigmaE ω₁ q (v + w)) u :=
      (differentiable_sigmaE ω₁ hq1 (u + w)).comp u (differentiableAt_id.add_const w)
    have hdf2 : DifferentiableAt ℂ (fun v ↦ sigmaE ω₁ q (v - w)) u :=
      (differentiable_sigmaE ω₁ hq1 (u - w)).comp u (differentiableAt_id.sub_const w)
    have hld_f : logDeriv f u = -ZE ω₁ q (u + w) - ZE ω₁ q (u - w) := by
      have hf1_ne : (fun v ↦ sigmaE ω₁ q (v + w)) u ≠ 0 :=
        fun h0 ↦ hu_add ((sigmaE_eq_zero_iff hω₁ τ (u + w)).mp h0)
      have hf2_ne : (fun v ↦ sigmaE ω₁ q (v - w)) u ≠ 0 :=
        fun h0 ↦ hu_sub ((sigmaE_eq_zero_iff hω₁ τ (u - w)).mp h0)
      dsimp only [f]
      rw [logDeriv_fun_mul u hf1_ne hf2_ne hdf1 hdf2]
      have hd_add_u : HasDerivAt (fun v : ℂ ↦ v + w) 1 u := (hasDerivAt_id' u).add_const w
      have hd_sub_u : HasDerivAt (fun v : ℂ ↦ v - w) 1 u := (hasDerivAt_id' u).sub_const w
      have hc1 := logDeriv_comp (x := u) (g := fun v : ℂ ↦ v + w)
        (differentiable_sigmaE ω₁ hq1 (u + w)) hd_add_u.differentiableAt
      have hc2 := logDeriv_comp (x := u) (g := fun v : ℂ ↦ v - w)
        (differentiable_sigmaE ω₁ hq1 (u - w)) hd_sub_u.differentiableAt
      change logDeriv ((sigmaE ω₁ q) ∘ (fun v ↦ v + w)) u +
        logDeriv ((sigmaE ω₁ q) ∘ (fun v ↦ v - w)) u = _
      rw [hc1, hc2, hd_add_u.deriv, hd_sub_u.deriv, mul_one, mul_one,
        logDeriv_sigmaE_eq_neg_ZE hω₁ τ hu_add, logDeriv_sigmaE_eq_neg_ZE hω₁ τ hu_sub]
      ring
    have hdX := ((hasDerivAt_ZE_and_XE hω₁ τ hu_Λ).2).sub_const (XE ω₁ q w)
    have hds := differentiable_sigmaE ω₁ hq1 u
    have hsig_u_ne : sigmaE ω₁ q u ≠ 0 :=
      fun h0 ↦ hu_Λ ((sigmaE_eq_zero_iff hω₁ τ u).mp h0)
    have hld_g : logDeriv g u =
        (2 * YE ω₁ q u) / (XE ω₁ q u - XE ω₁ q w) - 2 * ZE ω₁ q u := by
      have hfun_g : g = fun v ↦
          ((XE ω₁ q v - XE ω₁ q w) * sigmaE ω₁ q v ^ 2) * (sigmaE ω₁ q w ^ 2) := rfl
      have hsig_u2_ne : (fun v ↦ sigmaE ω₁ q v ^ 2) u ≠ 0 := pow_ne_zero 2 hsig_u_ne
      have hds2 : DifferentiableAt ℂ (fun v ↦ sigmaE ω₁ q v ^ 2) u := hds.pow 2
      have hdX' : DifferentiableAt ℂ (fun v ↦ XE ω₁ q v - XE ω₁ q w) u := by
        simpa only [q] using hdX.differentiableAt
      rw [hfun_g, logDeriv_mul_const u _ (pow_ne_zero 2 hsig_w_ne),
        logDeriv_fun_mul u (hXE_ne_on u hu) hsig_u2_ne hdX' hds2,
        logDeriv_apply (fun v ↦ XE ω₁ q v - XE ω₁ q w) u]
      have hdX_der : deriv (fun v ↦ XE ω₁ q v - XE ω₁ q w) u = 2 * YE ω₁ q u := by
        simpa only [q] using hdX.deriv
      rw [hdX_der, logDeriv_fun_pow hds 2, logDeriv_sigmaE_eq_neg_ZE hω₁ τ hu_Λ]
      ring
    -- Sum `complex_tateZeta_chord_slope` at `(u, w)` and `(u, -w)`:
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u ≠ 1 := fun m hm ↦
      hu_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u).mpr ⟨m, hm⟩)
    have hw_p : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mpr ⟨m, hm⟩)
    have hnw_Λ : -w ∉ Λ := fun hmem ↦ hw (by simpa using neg_mem_periodLattice hmem)
    have hnw_p : ∀ m : ℤ, q ^ m * uParam ω₁ (-w) ≠ 1 := fun m hm ↦
      hnw_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (-w)).mpr ⟨m, hm⟩)
    have huw_add_p : ∀ m : ℤ, q ^ m * (uParam ω₁ u * uParam ω₁ w) ≠ 1 := by
      intro m hm; apply hu_add
      rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u + w), uParam_add hω₁]
      exact ⟨m, hm⟩
    have huw_sub_p : ∀ m : ℤ, q ^ m * (uParam ω₁ u * uParam ω₁ (-w)) ≠ 1 := by
      intro m hm; apply hu_sub
      rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u - w), sub_eq_add_neg, uParam_add hω₁]
      exact ⟨m, hm⟩
    have hch1 := complex_tateZeta_chord_slope hq0 hq1 (uParam_ne_zero ω₁ u)
      (uParam_ne_zero ω₁ w) hu_p hw_p huw_add_p
    have hch2 := complex_tateZeta_chord_slope hq0 hq1 (uParam_ne_zero ω₁ u)
      (uParam_ne_zero ω₁ (-w)) hu_p hnw_p huw_sub_p
    have hsum_Z : (2 * ZE ω₁ q u - ZE ω₁ q (u + w) - ZE ω₁ q (u - w)) *
        (XE ω₁ q u - XE ω₁ q w) = 2 * YE ω₁ q u := by
      have hz_neg := ZE_neg hω₁ τ hw
      have hx_neg := XE_neg ω₁ q w
      have hy_neg := YE_neg ω₁ hq1 w
      have hch1_s : (ZE ω₁ q u + ZE ω₁ q w - ZE ω₁ q (u + w)) * (XE ω₁ q u - XE ω₁ q w) =
          YE ω₁ q u - YE ω₁ q w := by
        unfold ZE XE YE
        rw [uParam_add hω₁]
        linear_combination (scaleLam ω₁) ^ 3 * hch1
      have hch2_s : (ZE ω₁ q u + ZE ω₁ q (-w) - ZE ω₁ q (u - w)) * (XE ω₁ q u - XE ω₁ q (-w)) =
          YE ω₁ q u - YE ω₁ q (-w) := by
        have hu_sub_eq : uParam ω₁ (u - w) = uParam ω₁ u * uParam ω₁ (-w) := by
          rw [sub_eq_add_neg, uParam_add hω₁]
        unfold ZE XE YE
        rw [hu_sub_eq]
        linear_combination (scaleLam ω₁) ^ 3 * hch2
      rw [hz_neg, hx_neg, hy_neg] at hch2_s
      linear_combination hch1_s + hch2_s
    have hdiv : (2 * YE ω₁ q u) / (XE ω₁ q u - XE ω₁ q w) =
        2 * ZE ω₁ q u - ZE ω₁ q (u + w) - ZE ω₁ q (u - w) :=
      (div_eq_iff (hXE_ne_on u hu)).mpr hsum_Z.symm
    rw [hld_f, hld_g, hdiv]
    ring
  obtain ⟨C_w, _, hEqOn⟩ :=
    (logDeriv_eqOn_iff hf_diff hg_diff hUw_open hUw_pre hg_ne hf_ne).mp hld_eq
  -- Pin down `C_w = -1` by letting `u → 0` in `𝓝[≠] 0`:
  have hnw_Λ : -w ∉ Λ := fun hmem ↦ hw (by simpa using neg_mem_periodLattice hmem)
  obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hΛ_closed.isOpen_compl w hw
  obtain ⟨ε₂, hε₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hΛ_closed.isOpen_compl (-w) hnw_Λ
  have hev_Uw : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), u ∈ U_w := by
    have hb : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), u ∈ Metric.ball (0 : ℂ) (min ε₁ ε₂) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hε₁_pos hε₂_pos))
    filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ, hb] with u hu_Λ hu_b
    rw [Metric.mem_ball, dist_zero_right] at hu_b
    refine hmem_Uw.mpr ⟨hu_Λ, ?_, ?_⟩
    · apply hball₁; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hu_b.trans_le (min_le_left _ _)
    · apply hball₂
      rw [Metric.mem_ball, dist_eq_norm, show (u - w) - (-w) = u by ring]
      exact hu_b.trans_le (min_le_right _ _)
  have hlhs : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (-sigmaE ω₁ q w ^ 2)) := by
    have hc : Continuous f :=
      ((differentiable_sigmaE ω₁ hq1).continuous.comp (by fun_prop)).mul
        ((differentiable_sigmaE ω₁ hq1).continuous.comp (by fun_prop))
    have hf0 : f 0 = -sigmaE ω₁ q w ^ 2 := by
      dsimp [f]; rw [zero_add, zero_sub, sigmaE_neg]; ring
    have ht0 : Tendsto f (𝓝 0) (𝓝 (-sigmaE ω₁ q w ^ 2)) := by
      simpa [hf0] using hc.tendsto 0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun u ↦ C_w * g u) (𝓝[≠] (0 : ℂ)) (𝓝 (C_w * sigmaE ω₁ q w ^ 2)) := by
    have hX := tendsto_sq_mul_XE_zero hω₁ hq1
    have hu0 : Tendsto (fun u : ℂ ↦ u ^ 2 * XE ω₁ q w) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hid0 : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hid0.pow 2).mul_const (XE ω₁ q w)
    have hdiff_X : Tendsto (fun u : ℂ ↦ u ^ 2 * XE ω₁ q u - u ^ 2 * XE ω₁ q w)
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using hX.sub hu0
    have hs2 : Tendsto (fun u : ℂ ↦ (sigmaE ω₁ q u / u) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_sigmaE_div_id_zero hω₁ hq1).pow 2
    have hprod := ((hdiff_X.mul hs2).mul_const (sigmaE ω₁ q w ^ 2)).const_mul C_w
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu_ne
    have hu_ne' : u ≠ 0 := hu_ne
    dsimp [g]; field_simp [hu_ne']
  have hcongr : (fun u ↦ C_w * g u) =ᶠ[𝓝[≠] (0 : ℂ)] f := by
    filter_upwards [hev_Uw] with u hu
    simpa only [Pi.smul_apply, smul_eq_mul] using (hEqOn hu).symm
  have hC_eq : C_w * sigmaE ω₁ q w ^ 2 = -sigmaE ω₁ q w ^ 2 :=
    tendsto_nhds_unique hrhs (hlhs.congr' hcongr.symm)
  have hCw_val : C_w = -1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hsig_w_ne)
    linear_combination hC_eq
  have hz_Uw : z ∈ U_w := hmem_Uw.mpr ⟨hz, hzw_add, hzw_sub⟩
  have hfinal := hEqOn hz_Uw
  simp only [Pi.smul_apply, smul_eq_mul, hCw_val] at hfinal
  dsimp [f, g] at hfinal
  linear_combination hfinal

/-- Uniform compact-circle bound on `log ‖sigmaE x‖ + (1/2) log max(‖XE x‖, 1)` along `ℝ \ Λ`. -/
theorem exists_real_sigmaE_height_bound {ω₁ q_r : ℝ} (hω₁ : 0 < ω₁)
    (hq1 : |q_r| < 1) (τ : UpperHalfPlane)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ)) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x : ℝ,
      (x : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
        |Real.log ‖sigmaE ω₁ (q_r : ℂ) (x : ℂ)‖ +
          (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ (q_r : ℂ) (x : ℂ)‖ 1)| ≤ B₀ := by
  classical
  have hqC1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq1
  -- Characterize real lattice points: `(x : ℂ) ∈ periodLattice ω₁ (ω₁ * τ) ↔ ∃ k : ℤ, x = k * ω₁`:
  have hreal_lat_iff : ∀ x : ℝ,
      (x : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ↔ ∃ k : ℤ, x = (k : ℝ) * ω₁ := by
    intro x
    constructor
    · rintro ⟨m₁, m₂, hm⟩
      have him := congrArg Complex.im hm
      simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_im,
        Complex.intCast_re, Complex.ofReal_re, mul_zero, add_zero, zero_mul, zero_add] at him
      have hm₂0 : (m₂ : ℝ) = 0 :=
        (mul_eq_zero.mp him.symm).resolve_right (mul_pos hω₁ τ.im_pos).ne'
      have hm₂_z : m₂ = 0 := Int.cast_eq_zero.mp hm₂0
      rw [hm₂_z] at hm
      have hre := congrArg Complex.re hm
      simp only [Int.cast_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.mul_re,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact ⟨m₁, hre⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, 0, by push_cast; ring⟩
  let F : ℝ → ℝ := fun x ↦
    if (x : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) then 1
    else ‖sigmaE ω₁ (q_r : ℂ) (x : ℂ)‖ ^ 2 * max ‖XE ω₁ (q_r : ℂ) (x : ℂ)‖ 1
  have hF_per : ∀ x : ℝ, F (x + ω₁) = F x := by
    intro x
    have hlat_shift : ((x + ω₁ : ℝ) : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ↔
        (x : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
      rw [hreal_lat_iff, hreal_lat_iff]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k - 1, by push_cast; linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by push_cast; linarith⟩
    dsimp only [F]
    by_cases hmem : (x : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
    · rw [ite_eq_left (hlat_shift.mpr hmem), ite_eq_left hmem]
    · rw [ite_eq_right (mt hlat_shift.mp hmem), ite_eq_right hmem]
      have hcast : ((x + ω₁ : ℝ) : ℂ) = (x : ℂ) + (ω₁ : ℂ) := by push_cast; rfl
      rw [hcast, sigmaE_add_omega1 hω₁, norm_neg, ← hq_eq,
        XE_add_period hω₁ τ (x : ℂ) ⟨1, 0, by simp⟩, hq_eq]
  have hF_pos : ∀ x : ℝ, 0 < F x := by
    intro x
    dsimp only [F]
    split_ifs with hmem
    · exact zero_lt_one
    · have hsig_ne : sigmaE ω₁ (q_r : ℂ) (x : ℂ) ≠ 0 := by
        rw [← hq_eq]
        exact fun h0 ↦ hmem ((sigmaE_eq_zero_iff hω₁ τ (x : ℂ)).mp h0)
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hsig_ne))
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  -- Continuity of `F` at `0` (and hence at all `k * ω₁` by `ω₁`-periodicity) and outside `Λ`:
  have hF_cont_zero : ContinuousAt F 0 := by
    have hF0 : F 0 = 1 := by
      dsimp [F]; rw [ite_eq_left (by simpa using zero_mem_periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))]
    have hF_ne0 : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc0 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
            simpa using Complex.continuous_ofReal.tendsto 0
          exact hc0.mono_left nhdsWithin_le_nhds
        · rw [eventually_nhdsWithin_iff]
          exact Filter.Eventually.of_forall fun x hx ↦ Complex.ofReal_ne_zero.mpr hx
      have hs_lim : Tendsto (fun x : ℝ ↦ ‖sigmaE ω₁ (q_r : ℂ) (x : ℂ) / (x : ℂ)‖ ^ 2)
          (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        simpa using (((tendsto_sigmaE_div_id_zero hω₁ hqC1).comp hmap).norm).pow 2
      have hX_lim : Tendsto (fun x : ℝ ↦ ‖(x : ℂ) ^ 2 * XE ω₁ (q_r : ℂ) (x : ℂ)‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        simpa using ((tendsto_sq_mul_XE_zero hω₁ hqC1).comp hmap).norm
      have hprod_lim : Tendsto
          (fun x : ℝ ↦ ‖sigmaE ω₁ (q_r : ℂ) (x : ℂ) / (x : ℂ)‖ ^ 2 *
            ‖(x : ℂ) ^ 2 * XE ω₁ (q_r : ℂ) (x : ℂ)‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        simpa using hs_lim.mul hX_lim
      refine hprod_lim.congr' ?_
      have hev_small : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ∈ Metric.ball (0 : ℝ) (min (ω₁ / 2) (1 / 2)) ∧ x ≠ 0 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos hω₁) (by norm_num : (0 : ℝ) < 1 / 2))]
          with x hx hne
        exact ⟨hx, hne⟩
      have hev_gt : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
          (1 / 2 : ℝ) < ‖(x : ℂ) ^ 2 * XE ω₁ (q_r : ℂ) (x : ℂ)‖ :=
        hX_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hev_small, hev_gt] with x ⟨hx_b, hx_ne⟩ hx_gt
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_b
      have hx_not_lat : (x : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
        intro hmem
        obtain ⟨k, hk⟩ := (hreal_lat_iff x).mp hmem
        rcases eq_or_ne k 0 with rfl | hk_ne
        · simp at hk; exact hx_ne hk
        · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
            have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by simp
            rw [← hcast]; exact_mod_cast hk_abs
          have habs_x : |x| = |(k : ℝ)| * ω₁ := by
            rw [hk, abs_mul, abs_of_pos hω₁]
          have hlt : |x| < ω₁ / 2 := hx_b.trans_le (min_le_left _ _)
          nlinarith
      have hx_ge1 : 1 ≤ ‖XE ω₁ (q_r : ℂ) (x : ℂ)‖ := by
        have habs_le : |x| < 1 / 2 := hx_b.trans_le (min_le_right _ _)
        have hx2_lt : |x| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hx_gt
        nlinarith [norm_nonneg (XE ω₁ (q_r : ℂ) (x : ℂ))]
      dsimp only [F]
      rw [ite_eq_right hx_not_lat, max_eq_left hx_ge1, norm_div, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have habs_ne : |x| ≠ 0 := abs_ne_zero.mpr hx_ne
      field_simp [habs_ne]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev := hF_ne0.eventually (Metric.ball_mem_nhds 1 hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx_ne
    · simpa using hε
    · simpa only [hF0, Metric.mem_ball] using hball hx hx_ne
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hmem : (x : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
    · obtain ⟨k, rfl⟩ := (hreal_lat_iff x).mp hmem
      have hper_k : ∀ y : ℝ, F (y + (k : ℝ) * ω₁) = F y := by
        intro y
        have hfun : Function.Periodic F ω₁ := hF_per
        simpa [add_comm] using hfun.int_mul k y
      have hc_shift : ContinuousAt (fun y : ℝ ↦ F (y - (k : ℝ) * ω₁)) ((k : ℝ) * ω₁) := by
        have hsub0 : (k : ℝ) * ω₁ - (k : ℝ) * ω₁ = 0 := sub_self _
        exact ContinuousAt.comp (g := F) (f := fun y : ℝ ↦ y - (k : ℝ) * ω₁)
          (by simpa [hsub0] using hF_cont_zero) (by fun_prop)
      refine hc_shift.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      have hp := hper_k (y - (k : ℝ) * ω₁)
      rw [sub_add_cancel] at hp
      exact hp.symm
    · have hopen : IsOpen ((fun y : ℝ ↦ (y : ℂ)) ⁻¹' (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ) :=
        (isClosed_periodLattice hω₁ τ).isOpen_compl.preimage Complex.continuous_ofReal
      have hcont_on : ContinuousOn
          (fun y : ℝ ↦ ‖sigmaE ω₁ (q_r : ℂ) (y : ℂ)‖ ^ 2 * max ‖XE ω₁ (q_r : ℂ) (y : ℂ)‖ 1)
          ((fun y : ℝ ↦ (y : ℂ)) ⁻¹' (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ) := by
        have hX_d := differentiableOn_XE hω₁ τ
        rw [hq_eq] at hX_d
        have hX_c : ContinuousOn (fun y : ℝ ↦ max ‖XE ω₁ (q_r : ℂ) (y : ℂ)‖ 1)
            ((fun y : ℝ ↦ (y : ℂ)) ⁻¹' (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ) :=
          (((hX_d.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hy ↦ hy).norm).sup
            continuousOn_const)
        exact ((((differentiable_sigmaE ω₁ hqC1).continuous.comp
          Complex.continuous_ofReal).norm.pow 2).continuousOn).mul hX_c
      have hca := hcont_on.continuousAt (hopen.mem_nhds hmem)
      refine hca.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with y hy
      dsimp [F]; rw [ite_eq_right hy]
  -- Bound `|Real.log (F x)| / 2` over the compact period interval `[0, ω₁]`:
  have hlogF_cont : Continuous (fun x : ℝ ↦ |(1 / 2 : ℝ) * Real.log (F x)|) :=
    continuous_abs.comp (continuous_const.mul (hF_cont.log fun x ↦ (hF_pos x).ne'))
  have hcomp_Icc : IsCompact (Set.Icc (0 : ℝ) ω₁) := isCompact_Icc
  have hne_Icc : (Set.Icc (0 : ℝ) ω₁).Nonempty := ⟨0, Set.left_mem_Icc.mpr hω₁.le⟩
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    hcomp_Icc.exists_isMaxOn hne_Icc hlogF_cont.continuousOn
  set B₀ : ℝ := |(1 / 2 : ℝ) * Real.log (F x_max)|
  refine ⟨B₀, abs_nonneg _, fun x hx_not_lat ↦ ?_⟩
  let m : ℤ := ⌊x / ω₁⌋
  let y : ℝ := x - (m : ℝ) * ω₁
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) ω₁ := by
    dsimp [y, m]
    have h1 : (⌊x / ω₁⌋ : ℝ) ≤ x / ω₁ := Int.floor_le (x / ω₁)
    have h2 : x / ω₁ < (⌊x / ω₁⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / ω₁)
    have hm1 := (le_div_iff₀ hω₁).mp h1
    have hm2 := (div_lt_iff₀ hω₁).mp h2
    exact ⟨by linarith, by linarith⟩
  have hFy : F y = F x := by
    have hper_fn : Function.Periodic F ω₁ := hF_per
    have h := hper_fn.int_mul m y
    have hyx : y + (m : ℝ) * ω₁ = x := by dsimp [y]; ring
    rw [hyx] at h
    exact h.symm
  have hle_B₀ : |(1 / 2 : ℝ) * Real.log (F x)| ≤ B₀ := by
    rw [← hFy]
    exact hx_max hy_Icc
  have hFx_val : (1 / 2 : ℝ) * Real.log (F x) =
      Real.log ‖sigmaE ω₁ (q_r : ℂ) (x : ℂ)‖ +
        (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ (q_r : ℂ) (x : ℂ)‖ 1) := by
    dsimp [F]
    rw [ite_eq_right hx_not_lat]
    have hsig_pos : 0 < ‖sigmaE ω₁ (q_r : ℂ) (x : ℂ)‖ := by
      rw [norm_pos_iff, ← hq_eq]
      exact fun h0 ↦ hx_not_lat ((sigmaE_eq_zero_iff hω₁ τ (x : ℂ)).mp h0)
    have hmax_pos : 0 < max ‖XE ω₁ (q_r : ℂ) (x : ℂ)‖ 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Real.log_mul (pow_ne_zero 2 hsig_pos.ne') hmax_pos.ne',
      Real.log_pow]
    push_cast; ring
  rwa [← hFx_val]

theorem mapShortRatPoint_ne_zero_of_ne_zero (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {P : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point} (hP : P ≠ 0) :
    mapShortRatPoint A B ℂ P ≠ 0 := by
  rcases P with _ | ⟨x, y, hns⟩
  · exact (hP rfl).elim
  · obtain ⟨hnsC, hmap⟩ := mapShortRatPoint_some A B ℂ x y hns
    rw [hmap]
    intro h0; nomatch h0

/-- **Archimedean Canonical Height Formula (`ĥ_E(S) = log d(S) - log ‖σ_E(z_S)‖`)**:
For any non-torsion point `S` on `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`A, B ∈ ℤ`)
such that every prime `q' ∣ 2(4 A³ + 27 B²)` divides `shortDen A B S`, and any real uniformizing
coordinate `z_S : ℝ` with `ellipticParamPoint hω₁ τ hA_τ hB_τ (z_S : ℂ) = mapShortRatPoint A B ℂ S`,
`neronTateHeight E S = Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖`. -/
theorem neronTateHeight_eq_log_shortDen_sub_log_sigmaE {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hω₁ : 0 < ω₁)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder S)
    (hbad : ∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
      q' ∣ shortDen A B S)
    {z_S : ℝ}
    (hz_S_pt : ellipticParamPoint hω₁ τ hA_τ hB_τ (z_S : ℂ) = mapShortRatPoint A B ℂ S) :
    neronTateHeight (shortWeierstrassCurve (A : ℚ) (B : ℚ)) S =
      Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖ := by
  have : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := by
    have hΔQ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hΔQ
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [shortWeierstrassCurve_Δ]
    intro h0
    apply hΔQ
    have hZ : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
      have hc : (((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℂ)) = 0 := by push_cast; exact h0
      have h16 := Int.cast_eq_zero.mp hc
      omega
    have hQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hZ
    rw [hQ, mul_zero]
  let S_seq : ℕ → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point :=
    fun k ↦ (2 ^ k : ℕ) • S
  let z_seq : ℕ → ℝ := fun k ↦ (2 ^ k : ℝ) * z_S
  have hS_ne0 : ∀ n : ℕ, 1 ≤ n → n • S ≠ 0 := fun n hn h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, by omega, h0⟩)
  have hpt_seq : ∀ k : ℕ,
      ellipticParamPoint hω₁ τ hA_τ hB_τ (z_seq k : ℂ) = mapShortRatPoint A B ℂ (S_seq k) := by
    intro k
    dsimp [z_seq, S_seq]
    have hc : (((2 ^ k : ℝ) * z_S : ℝ) : ℂ) = ((2 ^ k : ℕ) : ℂ) * (z_S : ℂ) := by
      push_cast; rfl
    rw [hc, ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ (2 ^ k) (z_S : ℂ), hz_S_pt, map_nsmul]
  have hnot_lat_seq : ∀ k : ℕ,
      (z_seq k : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
        2 * (z_seq k : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro k
    have h1 : S_seq k ≠ 0 := hS_ne0 (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
    have h2 : S_seq (k + 1) ≠ 0 := hS_ne0 (2 ^ (k + 1)) (Nat.one_le_pow _ 2 (by norm_num))
    refine ⟨?_, ?_⟩
    · rw [← ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ, hpt_seq k]
      exact mapShortRatPoint_ne_zero_of_ne_zero A B h1
    · have h2z : 2 * (z_seq k : ℂ) = (z_seq (k + 1) : ℂ) := by
        dsimp [z_seq]; push_cast; ring
      rw [h2z, ← ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ, hpt_seq (k + 1)]
      exact mapShortRatPoint_ne_zero_of_ne_zero A B h2
  -- Bad-prime divisibility and telescoping invariant across all `k : ℕ`:
  have hinv_seq : ∀ k : ℕ,
      (∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
        q' ∣ shortDen A B (S_seq k)) ∧
      Real.log (shortDen A B (S_seq k) : ℝ) -
        Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ =
      (4 : ℝ) ^ k * (Real.log (shortDen A B S : ℝ) -
        Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖) := by
    intro k
    induction k with
    | zero =>
      dsimp [S_seq, z_seq]
      simp only [pow_zero, one_nsmul, one_mul]
      exact ⟨hbad, trivial⟩
    | succ k ih =>
      obtain ⟨hbad_k, hlog_k⟩ := ih
      have hSk1_eq : S_seq (k + 1) = (2 : ℕ) • S_seq k := by
        dsimp [S_seq]; rw [pow_succ, mul_nsmul]
      have hden_step : shortDen A B (S_seq (k + 1)) =
          2 * (shortYNum A B (S_seq k)).natAbs * shortDen A B (S_seq k) := by
        rw [hSk1_eq]; exact shortDen_two_nsmul_eq_of_bad_primes_dvd A B (S_seq k) hbad_k
      have hbad_k1 : ∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
          q' ∣ shortDen A B (S_seq (k + 1)) := fun q' hqp hdvd ↦ by
        rw [hden_step]
        exact dvd_mul_of_dvd_right (hbad_k q' hqp hdvd) _
      refine ⟨hbad_k1, ?_⟩
      -- Relate `2 * ‖YE (z_seq k)‖` to `shortDen (S_seq (k + 1)) / (shortDen (S_seq k))^3`:
      have hSk_ne0 : S_seq k ≠ 0 := hS_ne0 (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
      cases hSk_pt : S_seq k with
      | zero => exact (hSk_ne0 hSk_pt).elim
      | some xk yk hnsk =>
        obtain ⟨hdk_pos, _, hydk, _, _, _⟩ := short_point_den_structure A B hnsk
        set dk : ℕ := yk.den / xk.den
        have hdk_eq : shortDen A B (S_seq k) = dk := by rw [hSk_pt]; rfl
        have hynum_eq : shortYNum A B (S_seq k) = yk.num := by rw [hSk_pt]; rfl
        obtain ⟨hnsC_param, hparam⟩ :=
          ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ (hnot_lat_seq k).1
        obtain ⟨hnsC_map, hmap_k⟩ := mapShortRatPoint_some A B ℂ xk yk hnsk
        have hpt_eq : Point.some (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_seq k : ℂ))
            (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_seq k : ℂ)) hnsC_param =
            Point.some (algebraMap ℚ ℂ xk) (algebraMap ℚ ℂ yk) hnsC_map := by
          rw [← hparam, hpt_seq k, hSk_pt, hmap_k]
        have hYE_eq : YE ω₁ (q_r : ℂ) (z_seq k : ℂ) = (yk : ℂ) := by
          have hy := (Point.some.inj hpt_eq).2
          rwa [hq_eq] at hy
        have hden_k1_pos : 0 < shortDen A B (S_seq (k + 1)) := by
          cases hSk1_pt : S_seq (k + 1) with
          | zero => simp [shortDen]
          | some x1 y1 h1 => exact (short_point_den_structure A B h1).1
        have hnorm_YE : 2 * ‖YE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ =
            (shortDen A B (S_seq (k + 1)) : ℝ) / ((dk : ℝ) ^ 4) := by
          rw [hYE_eq]
          have hy_rat : (yk : ℂ) = (yk.num : ℂ) / ((dk : ℂ) ^ 3) := by
            have hr : yk = (yk.num : ℚ) / ((dk : ℚ) ^ 3) := by
              calc yk = (yk.num : ℚ) / (yk.den : ℚ) := yk.num_div_den.symm
                _ = (yk.num : ℚ) / ((dk : ℚ) ^ 3) := by rw [hydk]; push_cast; rfl
            conv_lhs => rw [hr]
            push_cast; rfl
          rw [hy_rat, norm_div, norm_pow, Complex.norm_intCast, Complex.norm_natCast]
          have habs_num : |(yk.num : ℝ)| = (yk.num.natAbs : ℝ) := by
            have hc : ((yk.num.natAbs : ℕ) : ℝ) = |(yk.num : ℝ)| := by simp
            exact hc.symm
          rw [habs_num, hden_step, hynum_eq, hdk_eq]
          push_cast
          have hdk_r : (dk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdk_pos.ne'
          field_simp [hdk_r]
        have hzk1 : (z_seq (k + 1) : ℂ) = 2 * (z_seq k : ℂ) := by
          dsimp [z_seq]; push_cast; ring
        have hsig_step : ‖sigmaE ω₁ (q_r : ℂ) (z_seq (k + 1) : ℂ)‖ =
            ((shortDen A B (S_seq (k + 1)) : ℝ) / ((dk : ℝ) ^ 4)) *
              ‖sigmaE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ ^ 4 := by
          have hn := norm_sigmaE_two_mul hω₁ τ hA_τ hB_τ (hnot_lat_seq k).2
          dsimp only at hn
          rw [hq_eq, ← hzk1, hnorm_YE] at hn
          exact hn
        have hsig_k_pos : 0 < ‖sigmaE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ := by
          rw [norm_pos_iff, ← hq_eq]
          exact fun h0 ↦ (hnot_lat_seq k).1 ((sigmaE_eq_zero_iff hω₁ τ _).mp h0)
        have hdk1_r_ne : (shortDen A B (S_seq (k + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hden_k1_pos.ne'
        have hdk_r_ne : (dk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdk_pos.ne'
        rw [hsig_step, Real.log_mul (div_ne_zero hdk1_r_ne (pow_ne_zero 4 hdk_r_ne))
          (pow_ne_zero 4 hsig_k_pos.ne'),
          Real.log_div hdk1_r_ne (pow_ne_zero 4 hdk_r_ne),
          Real.log_pow, Real.log_pow, ← hdk_eq]
        push_cast
        linear_combination 4 * hlog_k
  -- Compare `(1 / 2) * (1 / 4) ^ k * Point.naiveHeight (S_seq k)` with the telescoping invariant:
  obtain ⟨B₀, _, hB₀⟩ := exists_real_sigmaE_height_bound hω₁ hq1 τ hq_eq
  have hnaive_decomp : ∀ k : ℕ,
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight (S_seq k) -
        (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖) =
      (1 / 4 : ℝ) ^ k *
        (Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ +
          (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ 1)) := by
    intro k
    have hSk_ne0 : S_seq k ≠ 0 := hS_ne0 (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
    cases hSk_pt : S_seq k with
    | zero => exact (hSk_ne0 hSk_pt).elim
    | some xk yk hnsk =>
      obtain ⟨hdk_pos, hxdk, _, _, _, _⟩ := short_point_den_structure A B hnsk
      set dk : ℕ := yk.den / xk.den
      have hdk_eq : shortDen A B (S_seq k) = dk := by rw [hSk_pt]; rfl
      obtain ⟨hnsC_param, hparam⟩ :=
        ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ (hnot_lat_seq k).1
      obtain ⟨hnsC_map, hmap_k⟩ := mapShortRatPoint_some A B ℂ xk yk hnsk
      have hpt_eq : Point.some (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_seq k : ℂ))
          (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_seq k : ℂ)) hnsC_param =
          Point.some (algebraMap ℚ ℂ xk) (algebraMap ℚ ℂ yk) hnsC_map := by
        rw [← hparam, hpt_seq k, hSk_pt, hmap_k]
      have hXE_eq : XE ω₁ (q_r : ℂ) (z_seq k : ℂ) = (xk : ℂ) := by
        have hx := (Point.some.inj hpt_eq).1
        rwa [hq_eq] at hx
      have hdk2_pos : (0 : ℝ) < (dk : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hdk_pos) 2
      have hnorm_XE : ‖XE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ =
          (xk.num.natAbs : ℝ) / ((dk : ℝ) ^ 2) := by
        rw [hXE_eq]
        have hx_rat : (xk : ℂ) = (xk.num : ℂ) / ((dk : ℂ) ^ 2) := by
          have hr : xk = (xk.num : ℚ) / ((dk : ℚ) ^ 2) := by
            calc xk = (xk.num : ℚ) / (xk.den : ℚ) := xk.num_div_den.symm
              _ = (xk.num : ℚ) / ((dk : ℚ) ^ 2) := by rw [hxdk]; push_cast; rfl
          conv_lhs => rw [hr]
          push_cast; rfl
        rw [hx_rat, norm_div, norm_pow, Complex.norm_intCast, Complex.norm_natCast]
        have hc : |(xk.num : ℝ)| = (xk.num.natAbs : ℝ) := by simp
        rw [hc]
      have hnaive_k : (1 / 2 : ℝ) * Point.naiveHeight (Point.some xk yk hnsk) =
          Real.log (dk : ℝ) +
            (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ 1) := by
        rw [naiveHeight_some_point]
        have hmax_cast : (((max xk.num.natAbs xk.den : ℕ) : ℝ)) =
            ((dk : ℝ) ^ 2) * max ‖XE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ 1 := by
          rw [hxdk, hnorm_XE]
          push_cast
          have hmul := mul_max_of_nonneg ((xk.num.natAbs : ℝ) / ((dk : ℝ) ^ 2)) 1 hdk2_pos.le
          rw [mul_div_cancel₀ _ hdk2_pos.ne', mul_one] at hmul
          exact hmul.symm
        have hmax_pos : 0 < max ‖XE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ 1 :=
          lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        rw [hmax_cast, Real.log_mul hdk2_pos.ne' hmax_pos.ne', Real.log_pow]
        push_cast; ring
      have hinv_k := (hinv_seq k).2
      rw [hdk_eq] at hinv_k
      have h4k : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight (Point.some xk yk hnsk) -
            (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖)
          = (1 / 4 : ℝ) ^ k * ((1 / 2 : ℝ) * Point.naiveHeight (Point.some xk yk hnsk)) -
              (1 / 4 : ℝ) ^ k * ((4 : ℝ) ^ k *
                (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖)) := by
              have h1 : ((1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k) *
                  (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖) =
                  (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖) := by
                rw [h4k, one_mul]
              linear_combination h1
        _ = (1 / 4 : ℝ) ^ k *
              (Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ +
                (1 / 2 : ℝ) * Real.log (max ‖XE ω₁ (q_r : ℂ) (z_seq k : ℂ)‖ 1)) := by
              rw [hnaive_k, ← hinv_k]; ring
  have hdiff_zero : Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight (S_seq k) -
        (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖))
      atTop (𝓝 0) := by
    have h40 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * B₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const B₀
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h40)
    rw [hnaive_decomp k, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num) k)]
    exact mul_le_mul_of_nonneg_left (hB₀ (z_seq k) (hnot_lat_seq k).1)
      (pow_nonneg (by norm_num) k)
  have ht_lim : Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * Point.naiveHeight (S_seq k))
      atTop (𝓝 (Real.log (shortDen A B S : ℝ) - Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖)) := by
    have hadd := hdiff_zero.add
      (tendsto_const_nhds (x := Real.log (shortDen A B S : ℝ) -
        Real.log ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖))
    simpa only [sub_add_cancel, zero_add] using hadd
  exact tendsto_nhds_unique (tendsto_neronTateHeight _ S) ht_lim

/-- Meromorphic third-kind theta ratio `Ψ_S(z) = θ_sym(z - z_S) / θ_sym(z + z_S)`. -/
def psiTheta (ω₁ : ℝ) (q z_S z : ℂ) : ℂ :=
  thetaSym ω₁ q (z - z_S) / thetaSym ω₁ q (z + z_S)

theorem psiTheta_eq_sigmaE_div (ω₁ : ℝ) {q : ℂ} (hder : deriv (thetaSym ω₁ q) 0 ≠ 0)
    (z_S z : ℂ) :
    psiTheta ω₁ q z_S z = sigmaE ω₁ q (z - z_S) / sigmaE ω₁ q (z + z_S) := by
  unfold psiTheta sigmaE
  exact (div_div_div_cancel_right₀ hder _ _).symm

/-- Explicit positive rational factor `r_S = |4 y_S y_{2S} d(S)^4 / (x_{2S} - x_S)| ∈ ℚ_{> 0}`
appearing in `4 ĥ_E(S) = log ‖Ψ_S(3 z_S) / Ψ_S(2 z_S)‖ + log r_S`. -/
def heightRatFactor (x_S y_S x_2S y_2S : ℚ) (d_S : ℕ) : ℚ :=
  |4 * y_S * y_2S * (d_S : ℚ) ^ 4 / (x_2S - x_S)|

/-- **Exact Third-Kind Theta-Ratio Canonical Height Identity**:
For any non-torsion rational point `S = (x_S, y_S)` on `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`(2 : ℕ) • S = (x_{2S}, y_{2S})`) with all bad primes `q' ∣ 2(4 A³ + 27 B²)` dividing
`shortDen A B S` and real uniformizing coordinate `z_S : ℝ`:
1. `0 < heightRatFactor x_S y_S x_2S y_2S (shortDen A B S)`,
2. `psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (3 * (z_S : ℂ)) / psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (2 * (z_S : ℂ))`
   is non-zero and real (`im = 0`), and
3. `4 * neronTateHeight E S = Real.log ‖psiTheta ... (3 * z_S) / psiTheta ... (2 * z_S)‖ + Real.log (heightRatFactor ...)`. -/
theorem four_mul_neronTateHeight_eq_psiTheta_and_rat {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hω₁ : 0 < ω₁)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder S)
    (hbad : ∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
      q' ∣ shortDen A B S)
    {x_S y_S x_2S y_2S : ℚ}
    {hns_S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_S y_S}
    {hns_2S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_2S y_2S}
    (hS_eq : S = Point.some x_S y_S hns_S)
    (h2S_eq : (2 : ℕ) • S = Point.some x_2S y_2S hns_2S)
    {z_S : ℝ}
    (hz_S_pt : ellipticParamPoint hω₁ τ hA_τ hB_τ (z_S : ℂ) = mapShortRatPoint A B ℂ S) :
    let q := (q_r : ℂ)
    let r_S := heightRatFactor x_S y_S x_2S y_2S (shortDen A B S)
    let ratio := psiTheta ω₁ q (z_S : ℂ) (3 * (z_S : ℂ)) /
      psiTheta ω₁ q (z_S : ℂ) (2 * (z_S : ℂ))
    0 < r_S ∧ ratio ≠ 0 ∧ ratio.im = 0 ∧
      4 * neronTateHeight (shortWeierstrassCurve (A : ℚ) (B : ℚ)) S =
        Real.log ‖ratio‖ + Real.log (r_S : ℝ) := by
  dsimp only
  have : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := by
    have hΔQ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hΔQ
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [shortWeierstrassCurve_Δ]
    intro h0; apply hΔQ
    have hZ : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
      have hc : (((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℂ)) = 0 := by push_cast; exact h0
      have h16 := Int.cast_eq_zero.mp hc; omega
    have hQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hZ
    rw [hQ, mul_zero]
  have hqC1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq1
  have hS_ne : ∀ n : ℕ, 1 ≤ n → n • S ≠ 0 := fun n hn h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, by omega, h0⟩)
  have hmul_not_lat : ∀ n : ℕ, 1 ≤ n →
      ((n : ℂ) * (z_S : ℂ)) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro n hn
    rw [← ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ,
      ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n (z_S : ℂ), hz_S_pt, ← map_nsmul]
    exact mapShortRatPoint_ne_zero_of_ne_zero A B (hS_ne n hn)
  have hz1 : (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    simpa using hmul_not_lat 1 le_rfl
  have hz2 : 2 * (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    simpa using hmul_not_lat 2 (by omega)
  have hz3 : 3 * (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    simpa using hmul_not_lat 3 (by omega)
  have hz4 : 4 * (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    simpa using hmul_not_lat 4 (by omega)
  -- Match `(XE z_S, YE z_S) = (x_S, y_S)` and `(XE (2 z_S), YE (2 z_S)) = (x_{2S}, y_{2S})`:
  have hcoords_S : XE ω₁ (q_r : ℂ) (z_S : ℂ) = (x_S : ℂ) ∧
      YE ω₁ (q_r : ℂ) (z_S : ℂ) = (y_S : ℂ) := by
    obtain ⟨hns1, hp1⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz1
    obtain ⟨hns2, hm1⟩ := mapShortRatPoint_some A B ℂ x_S y_S hns_S
    have heq : Point.some _ _ hns1 = Point.some (algebraMap ℚ ℂ x_S) (algebraMap ℚ ℂ y_S) hns2 := by
      rw [← hp1, hz_S_pt, hS_eq, hm1]
    have hinj := Point.some.inj heq
    rw [hq_eq] at hinj
    simpa using hinj
  have hcoords_2S : XE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) = (x_2S : ℂ) ∧
      YE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) = (y_2S : ℂ) := by
    obtain ⟨hns1, hp1⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz2
    obtain ⟨hns2, hm2⟩ := mapShortRatPoint_some A B ℂ x_2S y_2S hns_2S
    have hpt2 : ellipticParamPoint hω₁ τ hA_τ hB_τ (2 * (z_S : ℂ)) =
        mapShortRatPoint A B ℂ ((2 : ℕ) • S) := by
      have h2eq : (2 : ℂ) * (z_S : ℂ) = ((2 : ℕ) : ℂ) * (z_S : ℂ) := by norm_num
      rw [h2eq, ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ 2 (z_S : ℂ), hz_S_pt, map_nsmul]
    have heq : Point.some _ _ hns1 =
        Point.some (algebraMap ℚ ℂ x_2S) (algebraMap ℚ ℂ y_2S) hns2 := by
      rw [← hp1, hpt2, h2S_eq, hm2]
    have hinj := Point.some.inj heq
    rw [hq_eq] at hinj
    simpa using hinj
  -- Nonvanishing of `y_S`, `y_{2S}`, `x_{2S} - x_S`, and `d_S`:
  have hyS_ne0 : y_S ≠ 0 := by
    intro h0
    have hc : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_S : ℂ) = 0 := by
      rw [hq_eq, hcoords_S.2, h0]; simp
    exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz1 hz2).1 hc
  have hy2S_ne0 : y_2S ≠ 0 := by
    intro h0
    have h22 : 2 * (2 * (z_S : ℂ)) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
      have h4 : 2 * (2 * (z_S : ℂ)) = 4 * (z_S : ℂ) := by ring
      rwa [h4]
    have hc : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (2 * (z_S : ℂ)) = 0 := by
      rw [hq_eq, hcoords_2S.2, h0]; simp
    exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz2 h22).1 hc
  have hx_diff_ne0 : x_2S - x_S ≠ 0 := by
    intro h0
    have hxeq : x_2S = x_S := sub_eq_zero.mp h0
    have hcurve1 : y_S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
      have he := hns_S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; linarith
    have hcurve2 : y_2S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
      have he := hns_2S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; rw [hxeq] at he; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcurve2.trans hcurve1.symm) with hyeq | hyneg
    · have hsame : (2 : ℕ) • S = S := by
        rw [h2S_eq, hS_eq]; congr 1
      have h10 : (1 : ℕ) • S = 0 := by
        rw [one_nsmul]; exact add_left_cancel (by rw [add_zero, ← two_nsmul]; exact hsame)
      exact hS_ne 1 le_rfl h10
    · have h30 : (3 : ℕ) • S = 0 := by
        have h3 : (3 : ℕ) • S = (2 : ℕ) • S + S := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
        rw [h3, h2S_eq, hS_eq]
        have hnegY : y_2S = (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.negY x_S y_S := by
          simp [Affine.negY, shortWeierstrassCurve, hyneg]
        exact Affine.Point.add_of_Y_eq hxeq hnegY
      exact hS_ne 3 (by omega) h30
  have hdS_pos : 0 < shortDen A B S := by
    rw [hS_eq]; exact (short_point_den_structure A B hns_S).1
  have hrS_pos : 0 < heightRatFactor x_S y_S x_2S y_2S (shortDen A B S) := by
    unfold heightRatFactor
    exact abs_pos.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hyS_ne0) hy2S_ne0)
        (pow_ne_zero 4 (Nat.cast_ne_zero.mpr hdS_pos.ne')))
      hx_diff_ne0)
  -- Express `psiTheta (3 z_S) / psiTheta (2 z_S)` exactly in terms of `sigmaE z_S ^ 4`:
  obtain ⟨C_doub, hC2, hDoub⟩ := exists_sigmaE_two_mul hω₁ τ hA_τ hB_τ
  have h22_lat : 2 * (2 * (z_S : ℂ)) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    have h4 : 2 * (2 * (z_S : ℂ)) = 4 * (z_S : ℂ) := by ring
    rwa [h4]
  have hsig_ne : ∀ n : ℕ, 1 ≤ n → sigmaE ω₁ (q_r : ℂ) ((n : ℂ) * (z_S : ℂ)) ≠ 0 := by
    intro n hn h0
    rw [← hq_eq] at h0
    exact hmul_not_lat n hn ((sigmaE_eq_zero_iff hω₁ τ _).mp h0)
  have hs1_ne : sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ≠ 0 := by simpa using hsig_ne 1 le_rfl
  have hs2_ne : sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) ≠ 0 := by simpa using hsig_ne 2 (by omega)
  have hs3_ne : sigmaE ω₁ (q_r : ℂ) (3 * (z_S : ℂ)) ≠ 0 := by simpa using hsig_ne 3 (by omega)
  have hs4_ne : sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) ≠ 0 := by simpa using hsig_ne 4 (by omega)
  have hs2_eq : sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) =
      C_doub * (y_S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4 := by
    have hd := hDoub hz2
    rw [hq_eq, hcoords_S.2] at hd
    linear_combination hd
  have hs4_eq : sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) =
      C_doub * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) ^ 4 := by
    have hd := hDoub h22_lat
    have h4eq : (2 : ℂ) * (2 * (z_S : ℂ)) = 4 * (z_S : ℂ) := by ring
    rw [hq_eq, h4eq, hcoords_2S.2] at hd
    linear_combination hd
  have hs3_mul : sigmaE ω₁ (q_r : ℂ) (3 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) =
      -((x_2S : ℂ) - (x_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) ^ 2 *
        sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 2 := by
    have hadd_eq : 2 * (z_S : ℂ) + (z_S : ℂ) = 3 * (z_S : ℂ) := by ring
    have hsub_eq : 2 * (z_S : ℂ) - (z_S : ℂ) = (z_S : ℂ) := by ring
    have h3t := sigmaE_add_mul_sub hω₁ τ hz2 hz1 (by rwa [hadd_eq]) (by rwa [hsub_eq])
    dsimp only at h3t
    rw [hq_eq, hadd_eq, hsub_eq, hcoords_2S.1, hcoords_S.1] at h3t
    exact h3t
  have hder0_ne : deriv (thetaSym ω₁ (q_r : ℂ)) 0 ≠ 0 :=
    deriv_thetaSym_zero_ne_zero hω₁ hqC1
  have hC4 : C_doub ^ 4 = 16 := by
    calc C_doub ^ 4 = (C_doub ^ 2) ^ 2 := by ring
      _ = 16 := by rw [hC2]; norm_num
  have hratio_formula :
      psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (3 * (z_S : ℂ)) /
        psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (2 * (z_S : ℂ)) =
      -((x_2S : ℂ) - (x_S : ℂ)) /
        (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) := by
    rw [psiTheta_eq_sigmaE_div ω₁ hder0_ne, psiTheta_eq_sigmaE_div ω₁ hder0_ne]
    have h3m1 : 3 * (z_S : ℂ) - (z_S : ℂ) = 2 * (z_S : ℂ) := by ring
    have h3p1 : 3 * (z_S : ℂ) + (z_S : ℂ) = 4 * (z_S : ℂ) := by ring
    have h2m1 : 2 * (z_S : ℂ) - (z_S : ℂ) = (z_S : ℂ) := by ring
    have h2p1 : 2 * (z_S : ℂ) + (z_S : ℂ) = 3 * (z_S : ℂ) := by ring
    rw [h3m1, h3p1, h2m1, h2p1]
    have hyS_c : (y_S : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hyS_ne0
    have hy2S_c : (y_2S : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hy2S_ne0
    have hs3_div : sigmaE ω₁ (q_r : ℂ) (3 * (z_S : ℂ)) =
        -((x_2S : ℂ) - (x_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) ^ 2 *
          sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) := by
      apply mul_right_cancel₀ hs1_ne
      linear_combination hs3_mul
    have hD_ne : 4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hyS_c) hy2S_c) (pow_ne_zero 4 hs1_ne)
    have hdiv4 :
        sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) / sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) /
          (sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) / sigmaE ω₁ (q_r : ℂ) (3 * (z_S : ℂ))) =
        (sigmaE ω₁ (q_r : ℂ) (2 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (3 * (z_S : ℂ))) /
          (sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) := by
      field_simp [hs1_ne, hs3_ne, hs4_ne]
    rw [hdiv4, div_eq_iff (mul_ne_zero hs4_ne hs1_ne)]
    apply mul_right_cancel₀ hD_ne
    have hrhs_cancel :
        -((x_2S : ℂ) - (x_S : ℂ)) /
          (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) *
          (sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) *
          (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) =
        -((x_2S : ℂ) - (x_S : ℂ)) *
          (sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) := by
      calc -((x_2S : ℂ) - (x_S : ℂ)) /
            (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) *
            (sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) *
            (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4)
          = (-((x_2S : ℂ) - (x_S : ℂ)) /
              (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) *
              (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4)) *
              (sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) := by ring
        _ = -((x_2S : ℂ) - (x_S : ℂ)) *
              (sigmaE ω₁ (q_r : ℂ) (4 * (z_S : ℂ)) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) := by
              rw [div_mul_cancel₀ _ hD_ne]
    rw [hrhs_cancel, hs4_eq, hs3_div, hs2_eq]
    have h4C3 : 4 * C_doub ^ 3 = C_doub ^ 5 := by rw [← hC2]; ring
    calc (C_doub * (y_S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4 *
            (-((x_2S : ℂ) - (x_S : ℂ)) *
              (C_doub * (y_S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) ^ 2 *
              sigmaE ω₁ (q_r : ℂ) (z_S : ℂ))) *
          (4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4)
        = -((x_2S : ℂ) - (x_S : ℂ)) * (4 * C_doub ^ 3) * (y_S : ℂ) ^ 4 * (y_2S : ℂ) *
            sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 17 := by ring
      _ = -((x_2S : ℂ) - (x_S : ℂ)) * (C_doub ^ 5) * (y_S : ℂ) ^ 4 * (y_2S : ℂ) *
            sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 17 := by rw [h4C3]
      _ = -((x_2S : ℂ) - (x_S : ℂ)) *
            (C_doub * (y_2S : ℂ) *
              (C_doub * (y_S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4) ^ 4 *
              sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) := by ring
  set ratio := psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (3 * (z_S : ℂ)) /
    psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (2 * (z_S : ℂ))
  have hratio_ne0 : ratio ≠ 0 := by
    rw [hratio_formula]
    have hx_c : -((x_2S : ℂ) - (x_S : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hx_diff_ne0 (sub_eq_zero.mpr (Rat.cast_injective h)))
    have hden_c : 4 * (y_S : ℂ) * (y_2S : ℂ) * sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) ^ 4 ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hyS_ne0))
          (Rat.cast_ne_zero.mpr hy2S_ne0))
        (pow_ne_zero 4 hs1_ne)
    exact div_ne_zero hx_c hden_c
  have hratio_im0 : ratio.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [hratio_formula]
    have hconj_sig : starRingEnd ℂ (sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)) =
        sigmaE ω₁ (q_r : ℂ) (z_S : ℂ) :=
      Complex.conj_eq_iff_im.mpr (im_sigmaE_ofReal hω₁ hq1 z_S)
    simp only [map_div₀, map_neg, map_sub, map_mul, map_pow, map_ofNat,
      map_ratCast, hconj_sig]
  refine ⟨hrS_pos, hratio_ne0, hratio_im0, ?_⟩
  -- Substitute `neronTateHeight_eq_log_shortDen_sub_log_sigmaE` into `4 * neronTateHeight E S`:
  have hNT := neronTateHeight_eq_log_shortDen_sub_log_sigmaE hq1 hq_eq hω₁ hA_τ hB_τ
    hS_inf hbad hz_S_pt
  have hnorm_ratio : ‖ratio‖ =
      (|(x_2S : ℝ) - (x_S : ℝ)| / (4 * |(y_S : ℝ)| * |(y_2S : ℝ)|)) /
        (‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖ ^ 4) := by
    rw [hratio_formula, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow]
    have h1 : ‖((x_2S : ℂ) - (x_S : ℂ))‖ = |(x_2S : ℝ) - (x_S : ℝ)| := by
      have hc : (x_2S : ℂ) - (x_S : ℂ) = (((x_2S : ℝ) - (x_S : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(y_S : ℂ)‖ = |(y_S : ℝ)| := by
      have hc : (y_S : ℂ) = ((y_S : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖(y_2S : ℂ)‖ = |(y_2S : ℝ)| := by
      have hc : (y_2S : ℂ) = ((y_2S : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h1, h2, h3, h4, div_div]
  have hrS_cast : ((heightRatFactor x_S y_S x_2S y_2S (shortDen A B S) : ℚ) : ℝ) =
      (4 * |(y_S : ℝ)| * |(y_2S : ℝ)| * (shortDen A B S : ℝ) ^ 4) /
        |(x_2S : ℝ) - (x_S : ℝ)| := by
    unfold heightRatFactor
    push_cast
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_pow, Nat.abs_cast]
  have hx_r_pos : 0 < |(x_2S : ℝ) - (x_S : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hx_diff_ne0 (sub_eq_zero.mpr (Rat.cast_injective h)))
  have hyS_r_pos : 0 < |(y_S : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hyS_ne0)
  have hy2S_r_pos : 0 < |(y_2S : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hy2S_ne0)
  have hdS_r_pos : 0 < (shortDen A B S : ℝ) := Nat.cast_pos.mpr hdS_pos
  have hsig_r_pos : 0 < ‖sigmaE ω₁ (q_r : ℂ) (z_S : ℂ)‖ := norm_pos_iff.mpr hs1_ne
  rw [hNT, hnorm_ratio, hrS_cast,
    Real.log_div (div_ne_zero hx_r_pos.ne' (by positivity)) (pow_ne_zero 4 hsig_r_pos.ne'),
    Real.log_div hx_r_pos.ne' (by positivity),
    Real.log_div (by positivity) hx_r_pos.ne',
    Real.log_mul (by positivity) (pow_ne_zero 4 hdS_r_pos.ne'),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

end SymmetricThetaDoublingAndArchimedeanHeight

/-! ## Section 3: Punctured Elliptic Cover, Lattice-Quotient Covering, and Third-Kind Period Formula -/

section ThirdKindLegendrePeriodIdentity

open KaehlerDifferential
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open TruthMines.Core.NumberTheory.Transcendence.Analytic

/-- **Liouville Rigidity on `ℂ / Λ`**:
Every entire function `g : ℂ → ℂ` invariant under `periodLattice ω₁ (ω₁ * τ)` is constant. -/
theorem eq_const_of_differentiable_and_periodLattice {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    (τ : UpperHalfPlane) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hper : ∀ z : ℂ, ∀ lam ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)), g (z + lam) = g z)
    (z w : ℂ) : g z = g w := by
  let ω₂ : ℂ := (ω₁ : ℂ) * (τ : ℂ)
  let parMap : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (ω₁ : ℂ) + (p.2 : ℂ) * ω₂
  have hpar_cont : Continuous parMap := by
    dsimp [parMap]
    fun_prop
  let K_sq : Set ℂ := parMap '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact (g '' K_sq) :=
    ((isCompact_Icc.prod isCompact_Icc).image hpar_cont).image hg.continuous
  have hrange_sub : Set.range g ⊆ g '' K_sq := by
    rintro _ ⟨u, rfl⟩
    have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
    let t₂ : ℝ := u.im / (ω₁ * τ.im)
    let m₂ : ℤ := ⌊t₂⌋
    let r₂ : ℝ := t₂ - (m₂ : ℝ)
    have hr₂_Icc : r₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t₂), by linarith [Int.lt_floor_add_one t₂]⟩
    let u₁ : ℂ := u - (m₂ : ℂ) * ω₂ - (r₂ : ℂ) * ω₂
    have hu₁_im : u₁.im = 0 := by
      have hω₂_im : ω₂.im = ω₁ * τ.im := by
        dsimp [ω₂]
        simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      have him1 : ((m₂ : ℂ) * ω₂).im = (m₂ : ℝ) * (ω₁ * τ.im) := by
        rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, hω₂_im]
      have him2 : ((r₂ : ℂ) * ω₂).im = r₂ * (ω₁ * τ.im) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hω₂_im]
      change (u - (m₂ : ℂ) * ω₂ - (r₂ : ℂ) * ω₂).im = 0
      rw [Complex.sub_im, Complex.sub_im, him1, him2]
      dsimp only [r₂, t₂]
      have hcancel : u.im / (ω₁ * τ.im) * (ω₁ * τ.im) = u.im :=
        div_mul_cancel₀ u.im hH_pos.ne'
      linarith
    let x₁ : ℝ := u₁.re
    have hu₁_eq : u₁ = (x₁ : ℂ) := Complex.ext rfl (by simp [hu₁_im])
    let t₁ : ℝ := x₁ / ω₁
    let m₁ : ℤ := ⌊t₁⌋
    let r₁ : ℝ := t₁ - (m₁ : ℝ)
    have hr₁_Icc : r₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t₁), by linarith [Int.lt_floor_add_one t₁]⟩
    have hx₁_decomp : x₁ = r₁ * ω₁ + (m₁ : ℝ) * ω₁ := by
      dsimp [r₁, t₁]
      have hc : x₁ / ω₁ * ω₁ = x₁ := div_mul_cancel₀ x₁ hω₁.ne'
      linarith
    let z_red : ℂ := parMap (r₁, r₂)
    let lam : ℂ := (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ω₂
    have hlam_mem : lam ∈ periodLattice ω₁ ω₂ := ⟨m₁, m₂, rfl⟩
    have hu_decomp : u = z_red + lam := by
      have hc1 : (x₁ : ℂ) = (r₁ : ℂ) * (ω₁ : ℂ) + (m₁ : ℂ) * (ω₁ : ℂ) := by
        exact_mod_cast hx₁_decomp
      have hc2 : u = u₁ + (m₂ : ℂ) * ω₂ + (r₂ : ℂ) * ω₂ := by dsimp [u₁]; ring
      rw [hc2, hu₁_eq, hc1]
      dsimp [z_red, parMap, lam]; ring
    refine ⟨z_red, ⟨(r₁, r₂), ⟨hr₁_Icc, hr₂_Icc⟩, rfl⟩, ?_⟩
    rw [hu_decomp, hper z_red lam hlam_mem]
  exact hg.apply_eq_apply_of_bounded (hK_comp.isBounded.subset hrange_sub) z w

/-- **Complex Surjectivity of `XE`**:
For every `x₀ : ℂ`, there exists `z ∉ periodLattice ω₁ (ω₁ * τ)` with
`XE ω₁ (cexp (2 * π * I * τ)) z = x₀`. -/
theorem exists_XE_eq_of_not_mem {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (x₀ : ℂ) :
    ∃ z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)),
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z = x₀ := by
  classical
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  by_contra hno
  have hno' : ∀ z ∉ Λ, XE ω₁ q z ≠ x₀ := fun z hz h ↦ hno ⟨z, hz, h⟩
  let g : ℂ → ℂ := fun z ↦ if z ∈ Λ then 0 else (XE ω₁ q z - x₀)⁻¹
  have hper : ∀ z : ℂ, ∀ lam ∈ Λ, g (z + lam) = g z := by
    intro z lam hlam
    have hiff : z + lam ∈ Λ ↔ z ∈ Λ :=
      ⟨fun h ↦ by simpa using add_mem_periodLattice h (neg_mem_periodLattice hlam),
       fun h ↦ add_mem_periodLattice h hlam⟩
    dsimp only [g]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz, XE_add_period hω₁ τ z hlam]
  have hd0 : HasDerivAt g 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hg0 : g 0 = 0 := ite_eq_left (zero_mem_periodLattice _ _)
    have hX := tendsto_sq_mul_XE_zero hω₁ hq1
    have hid0 : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun t : ℂ ↦ t ^ 2 * XE ω₁ q t - x₀ * t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℂ ↦ x₀ * t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (x₀ * 0 ^ 2)) :=
        (hid0.pow 2).const_mul x₀
      have h1 := hX.sub h0
      simpa using h1
    have hquot : Tendsto (fun t : ℂ ↦ t / (t ^ 2 * XE ω₁ q t - x₀ * t ^ 2))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hdiv := Filter.Tendsto.div hid0 hden one_ne_zero
      rwa [zero_div] at hdiv
    refine hquot.congr' ?_
    filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ,
      self_mem_nhdsWithin] with t ht_Λ ht_ne
    have ht_ne' : t ≠ 0 := ht_ne
    have hsub_ne : XE ω₁ q t - x₀ ≠ 0 := sub_ne_zero.mpr (hno' t ht_Λ)
    change t / (t ^ 2 * XE ω₁ q t - x₀ * t ^ 2) = t⁻¹ • (g (0 + t) - g 0)
    rw [zero_add, hg0, sub_zero]
    dsimp only [g]
    rw [ite_eq_right ht_Λ, smul_eq_mul]
    field_simp [ht_ne', hsub_ne]
  have hg_diff : Differentiable ℂ g := by
    intro z₀
    by_cases hz₀ : z₀ ∈ Λ
    · have hsub_d : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := by
        simpa using (hasDerivAt_id z₀).sub_const z₀
      have hd0' : HasDerivAt g 0 ((fun z : ℂ ↦ z - z₀) z₀) := by
        dsimp only; rw [sub_self]; exact hd0
      have hd_shift : HasDerivAt (g ∘ fun z : ℂ ↦ z - z₀) (0 * 1) z₀ :=
        HasDerivAt.comp (h := fun z : ℂ ↦ z - z₀) z₀ hd0' hsub_d
      have heq : g = (g ∘ fun z : ℂ ↦ z - z₀) := by
        ext z
        dsimp only [Function.comp_apply]
        have hp := hper (z - z₀) z₀ hz₀
        rwa [sub_add_cancel] at hp
      rw [heq]
      exact hd_shift.differentiableAt
    · have hopen : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
      have hd_inv : DifferentiableAt ℂ (fun z : ℂ ↦ (XE ω₁ q z - x₀)⁻¹) z₀ :=
        ((((differentiableOn_XE hω₁ τ).differentiableAt (hopen.mem_nhds hz₀)).sub_const x₀).inv
          (sub_ne_zero.mpr (hno' z₀ hz₀)))
      refine hd_inv.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz₀] with z hz
      dsimp only [g]
      exact ite_eq_right hz
  have hhalf_not : ((ω₁ / 2 : ℝ) : ℂ) ∉ Λ := by
    rintro ⟨m₁, m₂, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_im,
      Complex.intCast_re, Complex.ofReal_re, mul_zero, add_zero, zero_mul, zero_add] at him
    have hm₂0 : (m₂ : ℝ) = 0 :=
      (mul_eq_zero.mp him.symm).resolve_right (mul_pos hω₁ τ.im_pos).ne'
    have hm₂_z : m₂ = 0 := Int.cast_eq_zero.mp hm₂0
    rw [hm₂_z] at hm
    have hre := congrArg Complex.re hm
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have h2m : (2 * m₁ : ℝ) = 1 := by
      apply mul_right_cancel₀ hω₁.ne'
      linarith
    have hZ : 2 * m₁ = 1 := by exact_mod_cast h2m
    omega
  have heq0 := eq_const_of_differentiable_and_periodLattice hω₁ τ hg_diff hper
    ((ω₁ / 2 : ℝ) : ℂ) 0
  have hg0 : g 0 = 0 := ite_eq_left (zero_mem_periodLattice _ _)
  have hgh : g ((ω₁ / 2 : ℝ) : ℂ) ≠ 0 := by
    dsimp only [g]
    rw [ite_eq_right hhalf_not]
    exact inv_ne_zero (sub_ne_zero.mpr (hno' _ hhalf_not))
  exact hgh (heq0.trans hg0)

/-- Short Weierstrass cubic polynomial `X³ + A X + B ∈ k[X]`. -/
def ellCubicPoly (k : Type) [Field k] (A B : ℤ) : k[X] :=
  X ^ 3 + C (A : k) * X + C (B : k)

theorem ellCubicPoly_monic (k : Type) [Field k] (A B : ℤ) :
    (ellCubicPoly k A B).Monic := by
  unfold ellCubicPoly
  rw [add_assoc]
  have hdeg : ((C (A : k) * X + C (B : k) : k[X])).degree < (X ^ 3 : k[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  exact (monic_X_pow 3).add_of_left hdeg

/-- Degree-4 denominator polynomial `(X³ + A X + B)(X - x_S) ∈ k[X]` puncturing `2`-torsion and `±S`. -/
def puncturedEllipticPoly (k : Type) [Field k] (A B : ℤ) (x_S : ℚ) : k[X] :=
  ellCubicPoly k A B * (X - C (x_S : k))

theorem puncturedEllipticPoly_monic (k : Type) [Field k] (A B : ℤ) (x_S : ℚ) :
    (puncturedEllipticPoly k A B x_S).Monic :=
  (ellCubicPoly_monic k A B).mul (monic_X_sub_C _)

/-- Punctured affine `x`-line `L_S` over `k` with `L_S.d = (X³ + A X + B)(X - x_S)`. -/
def puncturedEllipticLine (k : Type) [Field k] (A B : ℤ) (x_S : ℚ) : Line k where
  d := puncturedEllipticPoly k A B x_S
  ne := (puncturedEllipticPoly_monic k A B x_S).ne_zero

theorem isUnit_ellCubicPoly_in_line (k : Type) [Field k] (A B : ℤ) (x_S : ℚ) :
    IsUnit (algebraMap k[X] (puncturedEllipticLine k A B x_S).R (ellCubicPoly k A B)) := by
  have hd : IsUnit (algebraMap k[X] (puncturedEllipticLine k A B x_S).R
      (puncturedEllipticLine k A B x_S).d) :=
    (puncturedEllipticLine k A B x_S).d_unit
  change IsUnit (algebraMap k[X] _ (ellCubicPoly k A B * (X - C (x_S : k)))) at hd
  rw [map_mul] at hd
  exact isUnit_of_mul_isUnit_left hd

theorem isUnit_subXs_in_line (k : Type) [Field k] (A B : ℤ) (x_S : ℚ) :
    IsUnit (algebraMap k[X] (puncturedEllipticLine k A B x_S).R (X - C (x_S : k))) := by
  have hd : IsUnit (algebraMap k[X] (puncturedEllipticLine k A B x_S).R
      (puncturedEllipticLine k A B x_S).d) :=
    (puncturedEllipticLine k A B x_S).d_unit
  change IsUnit (algebraMap k[X] _ (ellCubicPoly k A B * (X - C (x_S : k)))) at hd
  rw [map_mul] at hd
  exact isUnit_of_mul_isUnit_right hd

/-- Quadratic Kummer datum `Y² = X³ + A X + B` over `(puncturedEllipticLine k A B x_S).R`. -/
abbrev puncturedEllipticEtRoot (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    EtRoot (puncturedEllipticLine k A B x_S).R where
  n := 2
  ne := two_ne_zero
  t := algebraMap k[X] (puncturedEllipticLine k A B x_S).R (ellCubicPoly k A B)
  t_unit := isUnit_ellCubicPoly_in_line k A B x_S
  n_unit := by
    rw [← map_natCast (algebraMap k (puncturedEllipticLine k A B x_S).R)]
    exact ((Nat.cast_ne_zero.mpr (two_ne_zero : (2 : ℕ) ≠ 0)).isUnit).map _

/-- Finite étale degree-2 cover `A_S : Cover L_S` representing `E \ (E[2] ∪ {±S})` over `k`. -/
abbrev puncturedEllipticCover (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    Cover (puncturedEllipticLine k A B x_S) :=
  Cover.ofRing (puncturedEllipticLine k A B x_S) (puncturedEllipticEtRoot k A B x_S).Alg

/-- Regular coordinate `X` on `puncturedEllipticCover k A B x_S`. -/
def ellCoordX (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    puncturedEllipticCover k A B x_S :=
  (puncturedEllipticCover k A B x_S).t

/-- Regular coordinate `Y` on `puncturedEllipticCover k A B x_S`. -/
def ellCoordY (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    puncturedEllipticCover k A B x_S :=
  (puncturedEllipticEtRoot k A B x_S).root

theorem ellCoordY_sq (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    (ellCoordY k A B x_S) ^ 2 =
      (ellCoordX k A B x_S) ^ 3 +
        algebraMap k (puncturedEllipticCover k A B x_S) (A : k) * ellCoordX k A B x_S +
        algebraMap k (puncturedEllipticCover k A B x_S) (B : k) := by
  let L := puncturedEllipticLine k A B x_S
  let A_S := puncturedEllipticCover k A B x_S
  have hpow : (ellCoordY k A B x_S) ^ 2 =
      algebraMap L.R A_S (algebraMap k[X] L.R (ellCubicPoly k A B)) :=
    (puncturedEllipticEtRoot k A B x_S).root_pow
  rw [hpow, ← IsScalarTower.algebraMap_apply k[X] L.R A_S]
  unfold ellCubicPoly
  simp only [map_add, map_mul, map_pow]
  have hX : algebraMap k[X] A_S X = ellCoordX k A B x_S := (A_S.t_eq).symm
  have hC : ∀ c : k, algebraMap k[X] A_S (C c) = algebraMap k A_S c := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] A_S]
  rw [hX, hC, hC]

/-- Explicit regular inverse `(2 Y)⁻¹` on `puncturedEllipticCover k A B x_S`. -/
def ellInvTwoY (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    puncturedEllipticCover k A B x_S :=
  algebraMap k (puncturedEllipticCover k A B x_S) (2⁻¹ : k) *
    algebraMap (puncturedEllipticLine k A B x_S).R (puncturedEllipticCover k A B x_S)
      (↑((isUnit_ellCubicPoly_in_line k A B x_S).unit⁻¹)) *
    ellCoordY k A B x_S

private theorem commRing_two_mul_inv_rearrange {R : Type*} [CommRing R] (c y invu : R) :
    (2 * y) * (c * invu * y) = (2 * c) * (y ^ 2 * invu) := by ring

theorem two_mul_ellCoordY_mul_ellInvTwoY (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    (2 * ellCoordY k A B x_S) * ellInvTwoY k A B x_S = 1 := by
  unfold ellInvTwoY
  set u := (isUnit_ellCubicPoly_in_line k A B x_S).unit
  have hu : (u : (puncturedEllipticLine k A B x_S).R) * ↑(u⁻¹) = 1 := Units.mul_inv u
  have hpow : (ellCoordY k A B x_S) ^ 2 =
      algebraMap (puncturedEllipticLine k A B x_S).R (puncturedEllipticCover k A B x_S) ↑u :=
    (puncturedEllipticEtRoot k A B x_S).root_pow
  have h2 : (2 : puncturedEllipticCover k A B x_S) *
      algebraMap k (puncturedEllipticCover k A B x_S) (2⁻¹ : k) = 1 := by
    rw [← map_ofNat (algebraMap k (puncturedEllipticCover k A B x_S)) 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  rw [commRing_two_mul_inv_rearrange, h2, hpow, one_mul, ← map_mul, hu, map_one]

/-- Explicit regular inverse `(X - x_S)⁻¹` on `puncturedEllipticCover k A B x_S`. -/
def ellInvSubXs (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    puncturedEllipticCover k A B x_S :=
  algebraMap (puncturedEllipticLine k A B x_S).R (puncturedEllipticCover k A B x_S)
    (↑((isUnit_subXs_in_line k A B x_S).unit⁻¹))

theorem sub_mul_ellInvSubXs (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    (ellCoordX k A B x_S -
      algebraMap k (puncturedEllipticCover k A B x_S) (x_S : k)) *
      ellInvSubXs k A B x_S = 1 := by
  unfold ellInvSubXs
  set u := (isUnit_subXs_in_line k A B x_S).unit
  have hu : (u : (puncturedEllipticLine k A B x_S).R) * ↑(u⁻¹) = 1 := Units.mul_inv u
  let L := puncturedEllipticLine k A B x_S
  let A_S := puncturedEllipticCover k A B x_S
  have hsub_eq : ellCoordX k A B x_S - algebraMap k A_S (x_S : k) =
      algebraMap L.R A_S (↑u) := by
    change A_S.t - algebraMap k A_S (x_S : k) =
      algebraMap L.R A_S (algebraMap k[X] L.R (X - C (x_S : k)))
    rw [← IsScalarTower.algebraMap_apply k[X] L.R A_S, map_sub, ← A_S.t_eq,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] A_S]
  rw [hsub_eq, ← map_mul, hu, map_one]

/-- Extensionality of points on `puncturedEllipticCover`: determined by `ellCoordX` and `ellCoordY`. -/
theorem puncturedEllipticCover_pt_ext {k M : Type} [Field k] [CharZero k] [CommRing M]
    {A B : ℤ} {x_S : ℚ} {ι : k →+* M}
    {p₁ p₂ : (puncturedEllipticCover k A B x_S).Pt ι}
    (hX : p₁ (ellCoordX k A B x_S) = p₂ (ellCoordX k A B x_S))
    (hY : p₁ (ellCoordY k A B x_S) = p₂ (ellCoordY k A B x_S)) :
    p₁ = p₂ := by
  let L := puncturedEllipticLine k A B x_S
  let P := puncturedEllipticEtRoot k A B x_S
  let A_S := puncturedEllipticCover k A B x_S
  have hres : A_S.res p₁ = A_S.res p₂ := L.sol_ext hX
  have hrh : p₁.toRingHom = p₂.toRingHom :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ DFunLike.congr_fun hres r) hY
  exact Sol.ext fun a ↦ DFunLike.congr_fun hrh a

theorem mkEllipticCoverPt_d_unit {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : ℚ) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι (x_S : k))) :
    IsUnit ((puncturedEllipticLine k A B x_S).d.eval₂ ι x₀) := by
  have hd_eval : (puncturedEllipticLine k A B x_S).d.eval₂ ι x₀ =
      (y₀ ^ 2) * (x₀ - ι (x_S : k)) := by
    change (puncturedEllipticPoly k A B x_S).eval₂ ι x₀ = _
    unfold puncturedEllipticPoly ellCubicPoly
    simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [heq]
  rw [hd_eval]
  exact (hy.pow 2).mul hx

theorem mkEllipticCoverPt_pow {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : ℚ) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι (x_S : k))) :
    y₀ ^ (puncturedEllipticEtRoot k A B x_S).n =
      ((puncturedEllipticLine k A B x_S).eval ι x₀
        (mkEllipticCoverPt_d_unit A B x_S ι x₀ y₀ heq hy hx)).toRingHom
        (puncturedEllipticEtRoot k A B x_S).t := by
  let L := puncturedEllipticLine k A B x_S
  change y₀ ^ 2 = L.eval ι x₀ _ (algebraMap k[X] L.R (ellCubicPoly k A B))
  rw [L.sol_poly, L.eval_t]
  unfold ellCubicPoly
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  exact heq

/-- Lift a pair `(x₀, y₀) ∈ M × M` with `y₀² = x₀³ + A x₀ + B`, `IsUnit y₀`, and `IsUnit (x₀ - x_S)`
to an `M`-valued point of `puncturedEllipticCover k A B x_S`. -/
def mkEllipticCoverPt {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : ℚ) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι (x_S : k))) :
    (puncturedEllipticCover k A B x_S).Pt ι :=
  let L := puncturedEllipticLine k A B x_S
  let P := puncturedEllipticEtRoot k A B x_S
  let A_S := puncturedEllipticCover k A B x_S
  let hd_unit := mkEllipticCoverPt_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPt_pow A B x_S ι x₀ y₀ heq hy hx
  let q_lift := P.lift (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t
  ⟨q_lift.toRingHom, fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k L.R A_S]
    exact (q_lift.commutes _).trans ((L.eval ι x₀ hd_unit).commutes a)⟩

@[simp] theorem mkEllipticCoverPt_coordX {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : ℚ) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx) :
    mkEllipticCoverPt A B x_S ι x₀ y₀ heq hy hx (ellCoordX k A B x_S) = x₀ := by
  let L := puncturedEllipticLine k A B x_S
  let P := puncturedEllipticEtRoot k A B x_S
  let hd_unit := mkEllipticCoverPt_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPt_pow A B x_S ι x₀ y₀ heq hy hx
  exact ((P.lift (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t).commutes L.t).trans
    (L.eval_t ι x₀ hd_unit)

@[simp] theorem mkEllipticCoverPt_coordY {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : ℚ) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx) :
    mkEllipticCoverPt A B x_S ι x₀ y₀ heq hy hx (ellCoordY k A B x_S) = y₀ := by
  let L := puncturedEllipticLine k A B x_S
  let P := puncturedEllipticEtRoot k A B x_S
  let hd_unit := mkEllipticCoverPt_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPt_pow A B x_S ι x₀ y₀ heq hy hx
  exact P.lift_root (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t

theorem mkEllipticCoverPt_invTwoY {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : ℚ) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx)
    (h2y : IsUnit (2 * y₀)) :
    mkEllipticCoverPt A B x_S ι x₀ y₀ heq hy hx (ellInvTwoY k A B x_S) =
      ↑(h2y.unit⁻¹) := by
  let pt := mkEllipticCoverPt A B x_S ι x₀ y₀ heq hy hx
  have h1 : (2 * y₀) * pt (ellInvTwoY k A B x_S) = 1 := by
    have hm := congrArg pt (two_mul_ellCoordY_mul_ellInvTwoY k A B x_S)
    simpa only [pt, map_mul, map_ofNat, map_one, mkEllipticCoverPt_coordY] using hm
  have h2 : (2 * y₀) * ↑(h2y.unit⁻¹) = 1 := IsUnit.mul_val_inv h2y
  exact h2y.mul_left_cancel (h1.trans h2.symm)

/-- `k`-rational point `(x_P, y_P) ∈ E(ℚ)` (`y_P ≠ 0`, `x_P ≠ x_S`) on `puncturedEllipticCover`. -/
def ellRatPoint (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ)
    (x_P y_P : ℚ) (hcurve : y_P ^ 2 = x_P ^ 3 + (A : ℚ) * x_P + (B : ℚ))
    (hy : y_P ≠ 0) (hx : x_P ≠ x_S) :
    Sol (RingHom.id k) (puncturedEllipticCover k A B x_S) :=
  mkEllipticCoverPt A B x_S (RingHom.id k) (x_P : k) (y_P : k)
    (by simp only [RingHom.id_apply]; exact_mod_cast hcurve)
    ((Rat.cast_ne_zero.mpr hy).isUnit)
    ((sub_ne_zero.mpr fun h ↦ hx (Rat.cast_injective h)).isUnit)

/-- First-kind invariant differential `ω_inv = dX / (2 Y)` on `puncturedEllipticCover`. -/
def ellFormInv (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    KaehlerDifferential k (puncturedEllipticCover k A B x_S) :=
  ellInvTwoY k A B x_S • KaehlerDifferential.D k _ (ellCoordX k A B x_S)

/-- Second-kind differential `ω_X = X dX / (2 Y)` on `puncturedEllipticCover`. -/
def ellFormX (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    KaehlerDifferential k (puncturedEllipticCover k A B x_S) :=
  (ellCoordX k A B x_S * ellInvTwoY k A B x_S) •
    KaehlerDifferential.D k _ (ellCoordX k A B x_S)

/-- Third-kind differential `ξ_S = 2 y_S dX / ((X - x_S)(2 Y))` with residue `+1` at `S` and `-1` at `-S`. -/
def ellFormThird (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S y_S : ℚ) :
    KaehlerDifferential k (puncturedEllipticCover k A B x_S) :=
  (algebraMap k (puncturedEllipticCover k A B x_S) (2 * (y_S : k)) *
    ellInvSubXs k A B x_S * ellInvTwoY k A B x_S) •
    KaehlerDifferential.D k _ (ellCoordX k A B x_S)

/-- Puncture set `Λ ∪ (2⁻¹ • Λ) ∪ (z_S + Λ) ∪ (-z_S + Λ)` in `ℂ` (the universal cover of the
unpunctured elliptic curve). -/
def ellBadSet (ω₁ : ℝ) (τ : UpperHalfPlane) (z_S : ℂ) : Set ℂ :=
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  Λ ∪ ((fun w ↦ 2 * w) ⁻¹' Λ) ∪ ((fun w ↦ w - z_S) ⁻¹' Λ) ∪ ((fun w ↦ w + z_S) ⁻¹' Λ)

theorem isClosed_ellBadSet {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z_S : ℂ) :
    IsClosed (ellBadSet ω₁ τ z_S) := by
  have hΛ := isClosed_periodLattice hω₁ τ
  exact (((hΛ.union (hΛ.preimage (by fun_prop))).union
    (hΛ.preimage (by fun_prop))).union (hΛ.preimage (by fun_prop)))

theorem countable_ellBadSet (ω₁ : ℝ) (τ : UpperHalfPlane) (z_S : ℂ) :
    (ellBadSet ω₁ τ z_S).Countable := by
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hΛ : Λ.Countable := countable_periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hsub2 : ((fun w : ℂ ↦ 2 * w) ⁻¹' Λ) ⊆ (fun v : ℂ ↦ v / 2) '' Λ :=
    fun w hw ↦ ⟨2 * w, hw, by ring⟩
  have hsub3 : ((fun w : ℂ ↦ w - z_S) ⁻¹' Λ) ⊆ (fun v : ℂ ↦ v + z_S) '' Λ :=
    fun w hw ↦ ⟨w - z_S, hw, by ring⟩
  have hsub4 : ((fun w : ℂ ↦ w + z_S) ⁻¹' Λ) ⊆ (fun v : ℂ ↦ v - z_S) '' Λ :=
    fun w hw ↦ ⟨w + z_S, hw, by ring⟩
  exact (((hΛ.union (Set.Countable.mono hsub2 (hΛ.image _))).union
    (Set.Countable.mono hsub3 (hΛ.image _))).union
    (Set.Countable.mono hsub4 (hΛ.image _)))

/-- Punctured uniformization domain `U_S = ℂ \ ellBadSet ω₁ τ z_S` (not simply connected, since
loops around punctures are non-contractible; forms a `ℤ × ℤ` lattice-quotient covering of the
punctured elliptic curve). -/
abbrev EllUniformDomain (ω₁ : ℝ) (τ : UpperHalfPlane) (z_S : ℂ) : Type :=
  {w : ℂ // w ∉ ellBadSet ω₁ τ z_S}

theorem mem_ellUniformDomain_iff {ω₁ : ℝ} {τ : UpperHalfPlane} {z_S w : ℂ} :
    w ∉ ellBadSet ω₁ τ z_S ↔
      w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      2 * w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      w - z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      w + z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  simp only [ellBadSet, Set.mem_union, Set.mem_preimage]
  tauto

theorem add_period_not_mem_ellBadSet {ω₁ : ℝ} {τ : UpperHalfPlane} {z_S w : ℂ}
    (hw : w ∉ ellBadSet ω₁ τ z_S) (m : ℤ × ℤ) :
    w + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) ∉ ellBadSet ω₁ τ z_S := by
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let lam : ℂ := (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
  have hlam : lam ∈ Λ := ⟨m.1, m.2, rfl⟩
  have h2lam : 2 * lam ∈ Λ := by
    rw [two_mul]; exact add_mem_periodLattice hlam hlam
  obtain ⟨h1, h2, h3, h4⟩ := mem_ellUniformDomain_iff.mp hw
  refine mem_ellUniformDomain_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hw_eq : w = (w + lam) + (-lam) := by ring
    exact h1 (hw_eq ▸ add_mem_periodLattice h (neg_mem_periodLattice hlam))
  · intro h
    have h' : 2 * w + 2 * lam ∈ Λ := by
      have heq : 2 * w + 2 * lam = 2 * (w + lam) := by ring
      rwa [heq]
    have hw_eq : 2 * w = (2 * w + 2 * lam) + (-(2 * lam)) := by ring
    exact h2 (hw_eq ▸ add_mem_periodLattice h' (neg_mem_periodLattice h2lam))
  · intro h
    have h' : (w - z_S) + lam ∈ Λ := by
      have heq : (w - z_S) + lam = w + lam - z_S := by ring
      rwa [heq]
    have hw_eq : w - z_S = ((w - z_S) + lam) + (-lam) := by ring
    exact h3 (hw_eq ▸ add_mem_periodLattice h' (neg_mem_periodLattice hlam))
  · intro h
    have h' : (w + z_S) + lam ∈ Λ := by
      have heq : (w + z_S) + lam = w + lam + z_S := by ring
      rwa [heq]
    have hw_eq : w + z_S = ((w + z_S) + lam) + (-lam) := by ring
    exact h4 (hw_eq ▸ add_mem_periodLattice h' (neg_mem_periodLattice hlam))

instance instAddActionIntProdEllUniformDomain (ω₁ : ℝ) (τ : UpperHalfPlane) (z_S : ℂ) :
    AddAction (ℤ × ℤ) (EllUniformDomain ω₁ τ z_S) where
  vadd m u := ⟨u.1 + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))),
    add_period_not_mem_ellBadSet u.2 m⟩
  zero_vadd u := Subtype.ext (by
    change u.1 + (((0 : ℤ) : ℂ) * (ω₁ : ℂ) + ((0 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) = u.1
    simp)
  add_vadd m₁ m₂ u := Subtype.ext (by
    change u.1 + (((m₁.1 + m₂.1 : ℤ) : ℂ) * (ω₁ : ℂ) + ((m₁.2 + m₂.2 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) =
      (u.1 + ((m₂.1 : ℂ) * (ω₁ : ℂ) + (m₂.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) +
        ((m₁.1 : ℂ) * (ω₁ : ℂ) + (m₁.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))
    push_cast; ring)

@[simp] theorem coe_vadd_ellUniformDomain (ω₁ : ℝ) (τ : UpperHalfPlane) (z_S : ℂ)
    (m : ℤ × ℤ) (u : EllUniformDomain ω₁ τ z_S) :
    ((m +ᵥ u : EllUniformDomain ω₁ τ z_S) : ℂ) =
      u.1 + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := rfl

instance instContinuousConstVAddEllUniformDomain (ω₁ : ℝ) (τ : UpperHalfPlane) (z_S : ℂ) :
    ContinuousConstVAdd (ℤ × ℤ) (EllUniformDomain ω₁ τ z_S) where
  continuous_const_vadd m := by
    change Continuous fun u : EllUniformDomain ω₁ τ z_S ↦
      (⟨u.1 + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))),
        add_period_not_mem_ellBadSet u.2 m⟩ : EllUniformDomain ω₁ τ z_S)
    exact Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _

theorem pathConnectedSpace_ellUniformDomain {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z_S : ℂ) :
    PathConnectedSpace (EllUniformDomain ω₁ τ z_S) := by
  have hopen : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
  have hpre : IsPreconnected (ellBadSet ω₁ τ z_S)ᶜ :=
    isPreconnected_compl_of_countable (countable_ellBadSet ω₁ τ z_S)
  have hne : (ellBadSet ω₁ τ z_S)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hunc : ¬ (Set.univ : Set ℂ).Countable := by
      intro hc
      have hsub_R : (Set.univ : Set ℝ) ⊆ Complex.re '' (Set.univ : Set ℂ) :=
        fun x _ ↦ ⟨(x : ℂ), trivial, Complex.ofReal_re x⟩
      exact Cardinal.not_countable_real (Set.Countable.mono hsub_R (hc.image Complex.re))
    exact hunc (hemp ▸ countable_ellBadSet ω₁ τ z_S)
  have hpc : IsPathConnected (ellBadSet ω₁ τ z_S)ᶜ :=
    hopen.isConnected_iff_isPathConnected.mp ⟨hne, hpre⟩
  exact isPathConnected_iff_pathConnectedSpace.mp hpc

theorem isAnalyticCurve_ellUniformDomain {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z_S : ℂ) :
    IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
  IsAnalyticCurve.of_isOpen (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl

/-- Holomorphic lattice-quotient covering map `U_S → (puncturedEllipticCover k A B x_S).Pt ι`
(restriction of the complex elliptic uniformization to `U_S`) sending `u ↦ (XE ω₁ q u, YE ω₁ q u)`. -/
def ellCoverMap {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u : EllUniformDomain ω₁ τ z_S) :
    (puncturedEllipticCover k A B x_S).Pt ι := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  obtain ⟨hu_Λ, hu_2Λ, hu_sub, hu_add⟩ := mem_ellUniformDomain_iff.mp u.2
  have hA_ι : ι (A : k) = (A : ℂ) := by simp
  have hB_ι : ι (B : k) = (B : ℂ) := by simp
  have hx_S_ι : ι (x_S : k) = (x_S : ℂ) := by simp
  have hcubic : YE ω₁ q u.1 ^ 2 = XE ω₁ q u.1 ^ 3 + ι (A : k) * XE ω₁ q u.1 + ι (B : k) := by
    rw [hA_ι, hB_ι]
    exact YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hu_Λ
  have hy_ne : YE ω₁ q u.1 ≠ 0 := (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu_Λ hu_2Λ).1
  have hx_ne : XE ω₁ q u.1 - ι (x_S : k) ≠ 0 := by
    rw [hx_S_ι, ← hx_S]
    intro h0
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hxeq : tateShortX (uParam ω₁ u.1) q = tateShortX (uParam ω₁ z_S) q :=
      mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) (sub_eq_zero.mp h0)
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u.1 ≠ 1 := fun m hm ↦
      hu_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u.1).mpr ⟨m, hm⟩)
    have hz_p : ∀ m : ℤ, q ^ m * uParam ω₁ z_S ≠ 1 := fun m hm ↦
      hz_S ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z_S).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u.1) (uParam_ne_zero ω₁ z_S)
        hu_p hz_p hxeq with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hu_sub ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u.1 - z_S)).mpr
        ⟨m, by rwa [uParam_sub hω₁]⟩)
    · exact hu_add ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u.1 + z_S)).mpr
        ⟨m, by rwa [uParam_add hω₁]⟩)
  exact mkEllipticCoverPt A B x_S ι (XE ω₁ q u.1) (YE ω₁ q u.1) hcubic hy_ne.isUnit hx_ne.isUnit

@[simp] theorem ellCoverMap_coordX {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellCoordX k A B x_S) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 := by
  unfold ellCoverMap
  dsimp only
  exact mkEllipticCoverPt_coordX ..

@[simp] theorem ellCoverMap_coordY {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellCoordY k A B x_S) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 := by
  unfold ellCoverMap
  dsimp only
  exact mkEllipticCoverPt_coordY ..

theorem ellCoverMap_invTwoY {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellInvTwoY k A B x_S) =
      (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1)⁻¹ := by
  obtain ⟨hu_Λ, hu_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u.2
  have h2y : 2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 ≠ 0 :=
    mul_ne_zero two_ne_zero (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu_Λ hu_2Λ).1
  rw [ellCoverMap, mkEllipticCoverPt_invTwoY _ _ _ _ _ _ _ _ _ h2y.isUnit]
  exact mul_left_cancel₀ h2y (by rw [IsUnit.mul_val_inv h2y.isUnit, mul_inv_cancel₀ h2y])

theorem ellCoverMap_invSubXs {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellInvSubXs k A B x_S) =
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - (x_S : ℂ))⁻¹ := by
  let pt := ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  have h1 : (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - (x_S : ℂ)) *
      pt (ellInvSubXs k A B x_S) = 1 := by
    have hm := congrArg pt (sub_mul_ellInvSubXs k A B x_S)
    simpa only [pt, map_mul, map_sub, Sol.commutes, map_ratCast, map_one, ellCoverMap_coordX] using hm
  have hne : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - (x_S : ℂ) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h1; exact h1.symm)
  exact mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)

theorem holAt_ellCoverMap {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u₀ : EllUniformDomain ω₁ τ z_S) :
    HolAt (ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) u₀ := by
  let φ := ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hΛ_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hX_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) v := fun v ↦
    (holAt_iff.mpr ((differentiableOn_XE hω₁ τ).analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp v.2).1))).comp regAt_subtype_val
  have hY_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ YE ω₁ q u.1) v := fun v ↦
    (holAt_iff.mpr ((differentiableOn_YE hω₁ τ).analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp v.2).1))).comp regAt_subtype_val
  have hpow_hol : ∀ {f : EllUniformDomain ω₁ τ z_S → ℂ},
      (∀ v, HolAt f v) → ∀ (n : ℕ) v, HolAt (fun u ↦ f u ^ n) v := by
    intro f hf n
    induction n with
    | zero => intro v; simpa only [pow_zero] using regAt_const
    | succ n ih => intro v; simpa only [pow_succ] using (ih v).mul (hf v)
  let L := puncturedEllipticLine k A B x_S
  let P := puncturedEllipticEtRoot k A B x_S
  let A_S := puncturedEllipticCover k A B x_S
  have hpoly_hol : ∀ (p : k[X]) v, HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦
      φ u (algebraMap L.R A_S (algebraMap k[X] L.R p))) v := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro v
      have hadd : (fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R (p₁ + p₂)))) =
          fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R p₁)) +
            φ u (algebraMap L.R A_S (algebraMap k[X] L.R p₂)) := by
        ext u; simp only [map_add]
      rw [hadd]
      exact (ih₁ v).add (ih₂ v)
    | monomial n c =>
      have heq : (fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R (monomial n c)))) =
          fun u ↦ ι c * (XE ω₁ q u.1) ^ n := by
        ext u
        rw [← IsScalarTower.algebraMap_apply k[X] L.R A_S, ← C_mul_X_pow_eq_monomial,
          map_mul, map_pow, ← A_S.t_eq, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k k[X] A_S, map_mul, (φ u).commutes, map_pow]
        exact congrArg (ι c * · ^ n) (ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [heq]
      intro v; exact regAt_const.mul (hpow_hol hX_hol n v)
  have hLR_hol : ∀ (r : L.R) v, HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦
      φ u (algebraMap L.R A_S r)) v := by
    intro r
    obtain ⟨⟨p, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers L.d) r
    obtain ⟨m, hsm⟩ := s.2
    have hsm' : (s : k[X]) = L.d ^ m := hsm.symm
    have hd_ne : ∀ u : EllUniformDomain ω₁ τ z_S,
        φ u (algebraMap L.R A_S (algebraMap k[X] L.R (L.d ^ m))) ≠ 0 := by
      intro u
      have hu1 : IsUnit (algebraMap k[X] L.R (L.d ^ m)) := by
        rw [map_pow]; exact L.d_unit.pow m
      exact ((hu1.map (algebraMap L.R A_S)).map (φ u)).ne_zero
    have heq : (fun u ↦ φ u (algebraMap L.R A_S r)) =
        fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R p)) *
          (φ u (algebraMap L.R A_S (algebraMap k[X] L.R (L.d ^ m))))⁻¹ := by
      ext u
      rw [← div_eq_mul_inv]
      apply eq_div_of_mul_eq (hd_ne u)
      rw [← map_mul, ← map_mul, ← hsm', hr]
    rw [heq]
    intro v
    exact (hpoly_hol p v).mul ((hpoly_hol (L.d ^ m) v).inv (hd_ne v))
  refine Sol.regAt_iff.mpr (Filter.Eventually.of_forall fun v a ↦ ?_)
  change HolAt (fun u ↦ φ u (a : P.Alg)) v
  induction a using AdjoinRoot.induction_on with
  | ih q_poly =>
    induction q_poly using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hadd : (fun u ↦ φ u (AdjoinRoot.mk P.poly (q₁ + q₂))) =
          fun u ↦ φ u (AdjoinRoot.mk P.poly q₁) + φ u (AdjoinRoot.mk P.poly q₂) := by
        ext u
        rw [map_add]
        exact map_add (φ u).toRingHom _ _
      rw [hadd]
      exact ih₁.add ih₂
    | monomial n r =>
      have heq : (fun u ↦ φ u (AdjoinRoot.mk P.poly (monomial n r))) =
          fun u ↦ φ u (algebraMap L.R A_S r) * (YE ω₁ q u.1) ^ n := by
        ext u
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        change (φ u).toRingHom (algebraMap L.R A_S r * (ellCoordY k A B x_S) ^ n) = _
        rw [map_mul, map_pow]
        exact congrArg (φ u (algebraMap L.R A_S r) * · ^ n)
          (ellCoverMap_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [heq]
      exact (hLR_hol r v).mul (hpow_hol hY_hol n v)

theorem continuous_ellCoverMap {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ)) :
    Continuous (ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (holAt_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).continuousAt

theorem YE_eq_zero_of_two_mul_mem_periodLattice {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {w : ℂ} (h2 : 2 * w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) w = 0 := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hneg : YE ω₁ q (-w) = YE ω₁ q w := by
    have heq : w = -w + 2 * w := by ring
    conv_rhs => rw [heq]
    exact (YE_add_period hω₁ τ (-w) h2).symm
  rw [YE_neg ω₁ hq1] at hneg
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [mul_zero, two_mul]
  exact add_eq_zero_iff_eq_neg.mpr hneg.symm

/-- **Punctured Lattice-Quotient Covering Theorem (`IsAddQuotientCoveringMap`)**:
`ellCoverMap : EllUniformDomain ω₁ τ z_S → (puncturedEllipticCover k A B x_S).Pt ι`
is an additive quotient covering map with deck transformation group `ℤ × ℤ`. -/
theorem isAddQuotientCoveringMap_ellCoverMap {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ)) :
    IsAddQuotientCoveringMap
      (ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) (ℤ × ℤ) := by
  let φ := ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let A_S := puncturedEllipticCover k A B x_S
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hφ_cont : Continuous φ := continuous_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S
  -- 1. Surjectivity of `φ` via `exists_XE_eq_of_not_mem`:
  have hφ_surj : Function.Surjective φ := by
    intro pt
    let x₀ := pt (ellCoordX k A B x_S)
    let y₀ := pt (ellCoordY k A B x_S)
    have hpt_curve : y₀ ^ 2 = x₀ ^ 3 + (A : ℂ) * x₀ + (B : ℂ) := by
      have hc := congrArg pt (ellCoordY_sq k A B x_S)
      simpa only [x₀, y₀, map_pow, map_add, map_mul, Sol.commutes, map_intCast] using hc
    have hy₀_ne : y₀ ≠ 0 := by
      have hm := congrArg pt (two_mul_ellCoordY_mul_ellInvTwoY k A B x_S)
      simp only [map_mul, map_ofNat, map_one] at hm
      intro h0
      change pt (ellCoordY k A B x_S) = 0 at h0
      rw [h0, mul_zero, zero_mul] at hm
      exact zero_ne_one hm
    have hx₀_ne : x₀ ≠ (x_S : ℂ) := by
      have hm := congrArg pt (sub_mul_ellInvSubXs k A B x_S)
      simp only [map_mul, map_sub, Sol.commutes, map_ratCast, map_one] at hm
      intro h0
      change pt (ellCoordX k A B x_S) = (x_S : ℂ) at h0
      rw [h0, sub_self, zero_mul] at hm
      exact zero_ne_one hm
    obtain ⟨w₀, hw₀_Λ, hw₀_X⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hw₀_Y_sq : YE ω₁ q w₀ ^ 2 = y₀ ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw₀_Λ, hw₀_X, hpt_curve]
    have hmk_u : ∀ w : ℂ, w ∉ Λ → XE ω₁ q w = x₀ → YE ω₁ q w = y₀ →
        ∃ u : EllUniformDomain ω₁ τ z_S, φ u = pt := by
      intro w hw_Λ hwX hwY
      have hw_2Λ : 2 * w ∉ Λ := fun h2 ↦
        hy₀_ne (hwY ▸ YE_eq_zero_of_two_mul_mem_periodLattice hω₁ τ h2)
      have hw_sub : w - z_S ∉ Λ := by
        intro hsub
        have hXeq : XE ω₁ q w = XE ω₁ q z_S := by
          have heq : w = z_S + (w - z_S) := by ring
          conv_lhs => rw [heq]
          exact XE_add_period hω₁ τ z_S hsub
        exact hx₀_ne (hwX ▸ hXeq.trans hx_S)
      have hw_add : w + z_S ∉ Λ := by
        intro hadd
        have hXeq : XE ω₁ q w = XE ω₁ q z_S := by
          have heq : w = -z_S + (w + z_S) := by ring
          conv_lhs => rw [heq]
          rw [XE_add_period hω₁ τ (-z_S) hadd, XE_neg]
        exact hx₀_ne (hwX ▸ hXeq.trans hx_S)
      refine ⟨⟨w, mem_ellUniformDomain_iff.mpr ⟨hw_Λ, hw_2Λ, hw_sub, hw_add⟩⟩, ?_⟩
      exact puncturedEllipticCover_pt_ext
        ((ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S _).trans hwX)
        ((ellCoverMap_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S _).trans hwY)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw₀_Y_sq with hY_pos | hY_neg
    · exact hmk_u w₀ hw₀_Λ hw₀_X hY_pos
    · refine hmk_u (-w₀) (fun hm ↦ hw₀_Λ (by simpa using neg_mem_periodLattice hm))
        (by rw [XE_neg, hw₀_X]) (by rw [YE_neg ω₁ hq1, hY_neg, neg_neg])
  -- 2. Openness of `φ` via `A_S.chart` and `HasStrictDerivAt.map_nhds_eq`:
  have hφ_open : IsOpenMap φ := by
    rw [isOpenMap_iff_nhds_le]
    intro u₀
    obtain ⟨hu₀_Λ, hu₀_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₀.2
    let e := A_S.chart ι (φ u₀)
    have hmem_src : φ u₀ ∈ e.source := A_S.mem_chart_source ι (φ u₀)
    have hU_open : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
    have hΛ_open : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
    have han_X : AnalyticAt ℂ (XE ω₁ q) u₀.1 :=
      (differentiableOn_XE hω₁ τ).analyticAt (hΛ_open.mem_nhds hu₀_Λ)
    have hsd_X : HasStrictDerivAt (XE ω₁ q) (2 * YE ω₁ q u₀.1) u₀.1 := by
      have h1 := han_X.hasStrictDerivAt
      rwa [((hasDerivAt_ZE_and_XE hω₁ τ hu₀_Λ).2).deriv] at h1
    have h2Y_ne : 2 * YE ω₁ q u₀.1 ≠ 0 :=
      mul_ne_zero two_ne_zero (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu₀_Λ hu₀_2Λ).1
    have hnhds_val : Filter.map Subtype.val (𝓝 u₀) = 𝓝 u₀.1 :=
      (hU_open.isOpenEmbedding_subtypeVal).map_nhds_eq u₀
    have hnhds_X : Filter.map (fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) (𝓝 u₀) =
        𝓝 (XE ω₁ q u₀.1) := by
      change Filter.map ((XE ω₁ q) ∘ Subtype.val) (𝓝 u₀) = 𝓝 (XE ω₁ q u₀.1)
      rw [← Filter.map_map, hnhds_val]
      exact hsd_X.map_nhds_eq h2Y_ne
    have hnhds_symm : Filter.map e.symm (𝓝 (XE ω₁ q u₀.1)) = 𝓝 (φ u₀) := by
      have he_eq : e (φ u₀) = XE ω₁ q u₀.1 :=
        (A_S.chart_apply ι (φ u₀) (φ u₀)).trans
          (ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)
      rw [← he_eq]
      exact e.toOpenPartialHomeomorph.symm_map_nhds_eq hmem_src
    have hcongr : (fun u : EllUniformDomain ω₁ τ z_S ↦ e.symm (XE ω₁ q u.1)) =ᶠ[𝓝 u₀] φ := by
      filter_upwards [hφ_cont.continuousAt (e.open_source.mem_nhds hmem_src)] with u hu
      have heu : e (φ u) = XE ω₁ q u.1 :=
        (A_S.chart_apply ι (φ u₀) (φ u)).trans
          (ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [← heu, e.left_inv hu]
    have hmap_eq : Filter.map φ (𝓝 u₀) = 𝓝 (φ u₀) := by
      rw [← Filter.map_congr hcongr]
      change Filter.map (e.symm ∘ fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) (𝓝 u₀) =
        𝓝 (φ u₀)
      rw [← Filter.map_map, hnhds_X, hnhds_symm]
    exact hmap_eq.ge
  -- 3. Fiber characterization `φ u₁ = φ u₂ ↔ u₁ ∈ AddAction.orbit (ℤ × ℤ) u₂`:
  have horbit : ∀ {u₁ u₂ : EllUniformDomain ω₁ τ z_S},
      φ u₁ = φ u₂ ↔ u₁ ∈ AddAction.orbit (ℤ × ℤ) u₂ := by
    intro u₁ u₂
    obtain ⟨hu₁_Λ, hu₁_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₁.2
    obtain ⟨hu₂_Λ, hu₂_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₂.2
    constructor
    · intro hfeq
      have hXeq : XE ω₁ q u₁.1 = XE ω₁ q u₂.1 := by
        simpa only [φ, q, ellCoverMap_coordX] using congrArg (· (ellCoordX k A B x_S)) hfeq
      have hYeq : YE ω₁ q u₁.1 = YE ω₁ q u₂.1 := by
        simpa only [φ, q, ellCoverMap_coordY] using congrArg (· (ellCoordY k A B x_S)) hfeq
      have hx_t : tateShortX (uParam ω₁ u₁.1) q = tateShortX (uParam ω₁ u₂.1) q :=
        mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hXeq
      have hp1 : ∀ m : ℤ, q ^ m * uParam ω₁ u₁.1 ≠ 1 := fun m hm ↦
        hu₁_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u₁.1).mpr ⟨m, hm⟩)
      have hp2 : ∀ m : ℤ, q ^ m * uParam ω₁ u₂.1 ≠ 1 := fun m hm ↦
        hu₂_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u₂.1).mpr ⟨m, hm⟩)
      rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u₁.1)
          (uParam_ne_zero ω₁ u₂.1) hp1 hp2 hx_t with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiff_Λ : u₁.1 - u₂.1 ∈ Λ :=
          (mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u₁.1 - u₂.1)).mpr
            ⟨m, by rwa [uParam_sub hω₁]⟩
        rcases hdiff_Λ with ⟨m₁, m₂, hm_eq⟩
        refine ⟨(m₁, m₂), Subtype.ext ?_⟩
        rw [coe_vadd_ellUniformDomain, ← hm_eq]; ring
      · exfalso
        have hsum_Λ : u₁.1 + u₂.1 ∈ Λ :=
          (mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u₁.1 + u₂.1)).mpr
            ⟨m, by rwa [uParam_add hω₁]⟩
        have hY_neg : YE ω₁ q u₁.1 = -YE ω₁ q u₂.1 := by
          have heq : u₁.1 = -u₂.1 + (u₁.1 + u₂.1) := by ring
          conv_lhs => rw [heq]
          rw [YE_add_period hω₁ τ (-u₂.1) hsum_Λ, YE_neg ω₁ hq1]
        have hY2_0 : YE ω₁ q u₂.1 = 0 := by
          apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
          rw [mul_zero, two_mul]
          exact add_eq_zero_iff_eq_neg.mpr (hYeq.symm.trans hY_neg)
        exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu₂_Λ hu₂_2Λ).1 hY2_0
    · rintro ⟨⟨m₁, m₂⟩, rfl⟩
      have hlam : (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := ⟨m₁, m₂, rfl⟩
      exact puncturedEllipticCover_pt_ext
        (by rw [ellCoverMap_coordX, ellCoverMap_coordX, coe_vadd_ellUniformDomain]
            exact XE_add_period hω₁ τ u₂.1 hlam)
        (by rw [ellCoverMap_coordY, ellCoverMap_coordY, coe_vadd_ellUniformDomain]
            exact YE_add_period hω₁ τ u₂.1 hlam)
  -- 4. Disjointness of small open neighborhoods under `ℤ × ℤ`-translations:
  have hdisj : ∀ u : EllUniformDomain ω₁ τ z_S,
      ∃ V ∈ 𝓝 u, ∀ m : ℤ × ℤ, ((m +ᵥ ·) '' V ∩ V).Nonempty → m = 0 := by
    intro u
    have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
    let δ : ℝ := min ω₁ (ω₁ * τ.im) / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let V : Set (EllUniformDomain ω₁ τ z_S) := Subtype.val ⁻¹' Metric.ball u.1 δ
    have hV_nhds : V ∈ 𝓝 u :=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds u.1 hδ_pos)
    refine ⟨V, hV_nhds, ?_⟩
    rintro ⟨m₁, m₂⟩ ⟨_, ⟨v, hv, rfl⟩, hv'⟩
    simp only [V, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hv hv'
    let lam : ℂ := (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hlam_eq : lam = (((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1) - (v.1 - u.1) := by
      rw [coe_vadd_ellUniformDomain]; dsimp [lam]; ring
    have hnorm_lam : ‖lam‖ < 2 * δ := by
      calc ‖lam‖ = ‖(((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1) - (v.1 - u.1)‖ := by
              rw [hlam_eq]
        _ ≤ ‖((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1‖ + ‖v.1 - u.1‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hv' hv
        _ = 2 * δ := by ring
    have hm₂_0 : m₂ = 0 := by
      by_contra hm₂_ne
      have hm₂_ge1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
        have ha : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
        have hc : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have him_lam : |lam.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
        have hli : lam.im = (m₂ : ℝ) * (ω₁ * τ.im) := by
          dsimp [lam]
          simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
            mul_zero, zero_mul, add_zero, zero_add]
        rw [hli, abs_mul, abs_of_pos hH_pos]
      have h1 : ω₁ * τ.im ≤ ‖lam‖ :=
        calc ω₁ * τ.im = 1 * (ω₁ * τ.im) := (one_mul _).symm
          _ ≤ |(m₂ : ℝ)| * (ω₁ * τ.im) := mul_le_mul_of_nonneg_right hm₂_ge1 hH_pos.le
          _ = |lam.im| := him_lam.symm
          _ ≤ ‖lam‖ := Complex.abs_im_le_norm lam
      have h2 : 2 * δ ≤ (2 / 3 : ℝ) * (ω₁ * τ.im) := by
        dsimp [δ]
        have hm := min_le_right ω₁ (ω₁ * τ.im)
        linarith
      linarith
    have hm₁_0 : m₁ = 0 := by
      by_contra hm₁_ne
      have hm₁_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
        have ha : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
        have hc : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have hnorm_m1 : ‖lam‖ = |(m₁ : ℝ)| * ω₁ := by
        have hle : lam = (m₁ : ℂ) * (ω₁ : ℂ) := by
          dsimp [lam]; rw [hm₂_0]; simp
        rw [hle, norm_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hω₁]
      have h1 : ω₁ ≤ ‖lam‖ := by
        rw [hnorm_m1]
        nlinarith
      have h2 : 2 * δ ≤ (2 / 3 : ℝ) * ω₁ := by
        dsimp [δ]
        have hm := min_le_left ω₁ (ω₁ * τ.im)
        linarith
      linarith
    exact Prod.ext hm₁_0 hm₂_0
  exact {
    toIsQuotientMap := hφ_open.isQuotientMap hφ_cont hφ_surj
    continuous_const_vadd := (instContinuousConstVAddEllUniformDomain ω₁ τ z_S).1
    apply_eq_iff_mem_orbit := horbit
    disjoint := hdisj
  }

/-- Bundled continuous lattice-quotient covering map
`C(EllUniformDomain ω₁ τ z_S, (puncturedEllipticCover k A B x_S).Pt ι)`. -/
abbrev ellCoverContMap {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ)) :
    C(EllUniformDomain ω₁ τ z_S, (puncturedEllipticCover k A B x_S).Pt ι) :=
  ⟨ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S,
    continuous_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S⟩

theorem hasPathDerivAt_cexp {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}
    {F : PathFn x ℂ} {γ : πpath x y} {ω : (ℂ → C) → ℂ → ℂ}
    (h : HasPathDerivAt F γ ω) :
    HasPathDerivAt (fun _ δ ↦ cexp (F δ)) γ (fun p z ↦ cexp (F γ) * ω p z) := by
  obtain ⟨g, hg, dg⟩ := h
  refine ⟨cexp ∘ g, hg.comp cexp, fun p z e hp ↦ ?_⟩
  simpa only [Function.comp_apply, e, hg.self] using (dg e hp).cexp

/-- Evaluation of the pullback of `g_alg • dX` along `ellCoverContMap` on any holomorphic plot
`p : ℂ → EllUniformDomain ω₁ τ z_S`. -/
theorem pull_smul_D_ellCoordX_eval {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (g_alg : puncturedEllipticCover k A B x_S)
    {p : ℂ → EllUniformDomain ω₁ τ z_S} {t : ℂ} (hp : HolAt p t) :
    (OneForm.pull (ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S)
      (holAt_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S)
      (oneForm ι (g_alg • KaehlerDifferential.D k _ (ellCoordX k A B x_S)))).eval p t =
      ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t) g_alg *
        (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 *
          deriv (fun s ↦ (p s).1) t) := by
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  rw [OneForm.pull_eval φ hφ _ hp, oneForm_eval_smul]
  change ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t) g_alg *
      (oneForm ι (KaehlerDifferential.D k _ (ellCoordX k A B x_S))).eval
        (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S ∘ p) t = _
  rw [oneForm_eval_D ι ((hφ (p t)).comp hp)]
  have hcoord :
      (fun s : ℂ ↦ (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S ∘ p) s (ellCoordX k A B x_S)) =
        ((XE ω₁ q) ∘ fun s : ℂ ↦ (p s).1) := by
    ext s
    exact ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S (p s)
  rw [hcoord]
  have hp_an : AnalyticAt ℂ (fun s : ℂ ↦ (p s).1) t := (hp.subtype_val).analyticAt
  have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
    hp_an.differentiableAt.hasDerivAt
  have hX_der : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q ((fun s : ℂ ↦ (p s).1) t))
      ((fun s : ℂ ↦ (p s).1) t) :=
    (hasDerivAt_ZE_and_XE hω₁ τ (mem_ellUniformDomain_iff.mp (p t).2).1).2
  have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hX_der hp_der
  rw [hcomp_der.deriv]

/-- Integration of `ellFormInv = dX / (2 Y)` along any lifted path `δ` in `EllUniformDomain`. -/
theorem regularWord_map_ellFormInv {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    [IsAnalyticCurve ((puncturedEllipticCover k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    regularWord (δ.map (ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
      [ellFormInv k A B x_S] = u₁.1 - u₀.1 := by
  have : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  have hform : OneForm.pull φ hφ (oneForm ι (ellFormInv k A B x_S)) =
      OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1) (fun _ ↦ regAt_subtype_val) := by
    ext p t hp
    unfold ellFormInv
    rw [pull_smul_D_ellCoordX_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
      ellCoverMap_invTwoY ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t),
      OneForm.d_eval _ _ hp]
    have h2y : 2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    dsimp only [Function.comp_def]
    rw [← mul_assoc, inv_mul_cancel₀ h2y, one_mul]
  rw [hform, Curves.single_d]

/-- Quasi-period slope constant `c_η = (2 π i / ω₁)² · (2 s₁(q) - 1/12)` such that
`deriv (ZE ω₁ q w - c_η w) = XE ω₁ q w`. -/
def ellEtaScale (ω₁ : ℝ) (q : ℂ) : ℂ :=
  scaleLam ω₁ ^ 2 * (2 * tateS 1 q - 1 / 12)

/-- Holomorphic primitive `ZE ω₁ q w - ellEtaScale ω₁ q * w` of `XE ω₁ q` on `ℂ \ Λ`. -/
def ellZetaPrim (ω₁ : ℝ) (q w : ℂ) : ℂ :=
  ZE ω₁ q w - ellEtaScale ω₁ q * w

theorem hasDerivAt_ellZetaPrim {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {w : ℂ} (hw : w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    HasDerivAt (ellZetaPrim ω₁ q) (XE ω₁ q w) w := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hdZ := (hasDerivAt_ZE_and_XE hω₁ τ hw).1
  have hdL : HasDerivAt (fun v : ℂ ↦ ellEtaScale ω₁ q * v) (ellEtaScale ω₁ q * 1) w :=
    (hasDerivAt_id w).const_mul (ellEtaScale ω₁ q)
  have hsub := hdZ.sub hdL
  have hval : scaleLam ω₁ ^ 2 * (tateShortX (uParam ω₁ w) q + 2 * tateS 1 q - 1 / 12) -
      ellEtaScale ω₁ q * 1 = XE ω₁ q w := by
    unfold XE ellEtaScale; ring
  rwa [hval] at hsub

theorem ZE_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q w : ℂ) :
    ZE ω₁ q (w + (ω₁ : ℂ)) = ZE ω₁ q w := by
  unfold ZE
  rw [uParam_add_omega1 hω₁]

theorem ZE_add_omega2 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {w : ℂ} (hw : w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ZE ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ)) = ZE ω₁ q w + scaleLam ω₁ := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hlam : (ω₁ : ℂ) * (τ : ℂ) ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
    ⟨0, 1, by simp⟩
  have hw2 : w + (ω₁ : ℂ) * (τ : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro hm
    have heq : w = (w + (ω₁ : ℂ) * (τ : ℂ)) + (-((ω₁ : ℂ) * (τ : ℂ))) := by ring
    exact hw (heq ▸ add_mem_periodLattice hm (neg_mem_periodLattice hlam))
  have hth_ne : thetaSym ω₁ q w ≠ 0 := fun h0 ↦ hw ((thetaSym_eq_zero_iff hω₁ τ w).mp h0)
  have hth2_ne : thetaSym ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ)) ≠ 0 :=
    fun h0 ↦ hw2 ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hd_th : HasDerivAt (thetaSym ω₁ q) (-ZE ω₁ q w * thetaSym ω₁ q w) w := by
    have hd := (differentiable_thetaSym ω₁ hq1 w).hasDerivAt
    have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw
    dsimp only at hld
    rw [logDeriv_apply, div_eq_iff hth_ne] at hld
    rwa [hld] at hd
  have hd_shift1 : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v + (ω₁ : ℂ) * (τ : ℂ)))
      (-ZE ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ)) * thetaSym ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ))) w := by
    have hd2 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ)) * thetaSym ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ)))
        (w + (ω₁ : ℂ) * (τ : ℂ)) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w + (ω₁ : ℂ) * (τ : ℂ))).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw2
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth2_ne] at hld
      rwa [hld] at hd
    have hadd_d : HasDerivAt (fun v : ℂ ↦ v + (ω₁ : ℂ) * (τ : ℂ)) 1 w := by
      simpa using (hasDerivAt_id w).add_const ((ω₁ : ℂ) * (τ : ℂ))
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v + (ω₁ : ℂ) * (τ : ℂ)) w hd2 hadd_d
    rwa [mul_one] at hc
  have hd_uinv : HasDerivAt (fun v : ℂ ↦ (uParam ω₁ v)⁻¹)
      (-scaleLam ω₁ * (uParam ω₁ w)⁻¹) w := by
    have heq : (fun v : ℂ ↦ (uParam ω₁ v)⁻¹) = fun v : ℂ ↦ cexp (-scaleLam ω₁ * v) := by
      ext v; rw [← uParam_neg, uParam_eq_cexp_scaleLam]; congr 1; ring
    rw [heq]
    have hlin : HasDerivAt (fun v : ℂ ↦ -scaleLam ω₁ * v) (-scaleLam ω₁ * 1) w :=
      (hasDerivAt_id w).const_mul (-scaleLam ω₁)
    have hexp := hlin.cexp
    rw [mul_one] at hexp
    have hmul : cexp (-scaleLam ω₁ * w) * (-scaleLam ω₁) = -scaleLam ω₁ * (uParam ω₁ w)⁻¹ := by
      rw [← congrFun heq w, mul_comm]
    rwa [hmul] at hexp
  have hd_shift2 : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v + (ω₁ : ℂ) * (τ : ℂ)))
      ((-cexp (-Real.pi * I * (τ : ℂ))) *
        ((-scaleLam ω₁ * (uParam ω₁ w)⁻¹) * thetaSym ω₁ q w +
          (uParam ω₁ w)⁻¹ * (-ZE ω₁ q w * thetaSym ω₁ q w))) w := by
    have hfun : (fun v : ℂ ↦ thetaSym ω₁ q (v + (ω₁ : ℂ) * (τ : ℂ))) =
        fun v : ℂ ↦ (-cexp (-Real.pi * I * (τ : ℂ))) * ((uParam ω₁ v)⁻¹ * thetaSym ω₁ q v) := by
      ext v
      have h := thetaSym_add_omega2 hω₁ τ v
      dsimp only at h
      rw [h]; ring
    rw [hfun]
    exact (hd_uinv.mul hd_th).const_mul (-cexp (-Real.pi * I * (τ : ℂ)))
  have hder_eq := hd_shift1.unique hd_shift2
  have hval2 := thetaSym_add_omega2 hω₁ τ w
  dsimp only at hval2
  rw [hval2] at hder_eq
  have hfac_ne : (-cexp (-Real.pi * I * (τ : ℂ))) * (uParam ω₁ w)⁻¹ * thetaSym ω₁ q w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (inv_ne_zero (uParam_ne_zero ω₁ w))) hth_ne
  apply mul_right_cancel₀ hfac_ne
  linear_combination -hder_eq

theorem ellZetaPrim_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q w : ℂ) :
    ellZetaPrim ω₁ q (w + (ω₁ : ℂ)) - ellZetaPrim ω₁ q w = -ellEtaScale ω₁ q * (ω₁ : ℂ) := by
  unfold ellZetaPrim
  rw [ZE_add_omega1 hω₁]
  ring

theorem ellZetaPrim_add_omega2 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {w : ℂ} (hw : w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ellZetaPrim ω₁ q (w + (ω₁ : ℂ) * (τ : ℂ)) - ellZetaPrim ω₁ q w =
      scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ)) := by
  dsimp only
  unfold ellZetaPrim
  rw [ZE_add_omega2 hω₁ τ hw]
  ring

theorem ellZetaPrim_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {w : ℂ} (hw : w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) (m : ℤ × ℤ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ellZetaPrim ω₁ q (w + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) -
      ellZetaPrim ω₁ q w =
      (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
        (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq_def : cexp (2 * Real.pi * I * (τ : ℂ)) = q := rfl
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have h1_step : ∀ (z : ℂ) (k : ℤ),
      ellZetaPrim ω₁ q (z + (k : ℂ) * (ω₁ : ℂ)) - ellZetaPrim ω₁ q z =
        (k : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) := by
    intro z k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : z + (((n : ℤ) + 1 : ℤ) : ℂ) * (ω₁ : ℂ) =
          (z + ((n : ℤ) : ℂ) * (ω₁ : ℂ)) + (ω₁ : ℂ) := by
        push_cast; ring
      have hs := ellZetaPrim_add_omega1 hω₁ q (z + ((n : ℤ) : ℂ) * (ω₁ : ℂ))
      calc ellZetaPrim ω₁ q (z + (((n : ℤ) + 1 : ℤ) : ℂ) * (ω₁ : ℂ)) - ellZetaPrim ω₁ q z
          = (ellZetaPrim ω₁ q ((z + ((n : ℤ) : ℂ) * (ω₁ : ℂ)) + (ω₁ : ℂ)) -
              ellZetaPrim ω₁ q (z + ((n : ℤ) : ℂ) * (ω₁ : ℂ))) +
            (ellZetaPrim ω₁ q (z + ((n : ℤ) : ℂ) * (ω₁ : ℂ)) - ellZetaPrim ω₁ q z) := by
              rw [heq]; ring
        _ = -ellEtaScale ω₁ q * (ω₁ : ℂ) +
              ((n : ℤ) : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) := by rw [hs, ih]
        _ = (((n : ℤ) + 1 : ℤ) : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) := by push_cast; ring
    | pred n ih =>
      have heq : (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (ω₁ : ℂ)) + (ω₁ : ℂ) =
          z + ((-(n : ℤ) : ℤ) : ℂ) * (ω₁ : ℂ) := by push_cast; ring
      have hs := ellZetaPrim_add_omega1 hω₁ q (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (ω₁ : ℂ))
      rw [heq] at hs
      calc ellZetaPrim ω₁ q (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (ω₁ : ℂ)) - ellZetaPrim ω₁ q z
          = (ellZetaPrim ω₁ q (z + ((-(n : ℤ) : ℤ) : ℂ) * (ω₁ : ℂ)) - ellZetaPrim ω₁ q z) -
            (ellZetaPrim ω₁ q (z + ((-(n : ℤ) : ℤ) : ℂ) * (ω₁ : ℂ)) -
              ellZetaPrim ω₁ q (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (ω₁ : ℂ))) := by ring
        _ = ((-(n : ℤ) : ℤ) : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) -
              (-ellEtaScale ω₁ q * (ω₁ : ℂ)) := by rw [ih, hs]
        _ = ((-(n : ℤ) - 1 : ℤ) : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) := by push_cast; ring
  have h2_step : ∀ (k : ℤ),
      ellZetaPrim ω₁ q (w + (k : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) - ellZetaPrim ω₁ q w =
        (k : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hw_n : w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∉ Λ := by
        intro hm
        have hlam : ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := ⟨0, (n : ℤ), by simp⟩
        have hw_eq : w = (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
            (-(((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) := by ring
        exact hw (hw_eq ▸ add_mem_periodLattice hm (neg_mem_periodLattice hlam))
      have heq : w + (((n : ℤ) + 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
          (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) + (ω₁ : ℂ) * (τ : ℂ) := by
        push_cast; ring
      have hs := ellZetaPrim_add_omega2 hω₁ τ hw_n
      dsimp only at hs
      rw [hq_def] at hs
      calc ellZetaPrim ω₁ q (w + (((n : ℤ) + 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
            ellZetaPrim ω₁ q w
          = (ellZetaPrim ω₁ q ((w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
                (ω₁ : ℂ) * (τ : ℂ)) -
              ellZetaPrim ω₁ q (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) +
            (ellZetaPrim ω₁ q (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
              ellZetaPrim ω₁ q w) := by rw [heq]; ring
        _ = (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) +
              ((n : ℤ) : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by
              rw [hs, ih]
        _ = (((n : ℤ) + 1 : ℤ) : ℂ) *
              (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by push_cast; ring
    | pred n ih =>
      have hw_n : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∉ Λ := by
        intro hm
        have hlam : ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ :=
          ⟨0, -(n : ℤ) - 1, by simp⟩
        have hw_eq : w = (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
            (-((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := by ring
        have hneg_lam : -((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := by
          have hrw : -((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
              -((((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) := by ring
          rw [hrw]; exact neg_mem_periodLattice hlam
        exact hw (hw_eq ▸ add_mem_periodLattice hm hneg_lam)
      have heq : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
          (ω₁ : ℂ) * (τ : ℂ) = w + ((-(n : ℤ) : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
        push_cast; ring
      have hs := ellZetaPrim_add_omega2 hω₁ τ hw_n
      dsimp only at hs
      rw [hq_def, heq] at hs
      calc ellZetaPrim ω₁ q (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
            ellZetaPrim ω₁ q w
          = (ellZetaPrim ω₁ q (w + ((-(n : ℤ) : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
              ellZetaPrim ω₁ q w) -
            (ellZetaPrim ω₁ q (w + ((-(n : ℤ) : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
              ellZetaPrim ω₁ q (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) := by
              ring
        _ = ((-(n : ℤ) : ℤ) : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) -
              (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by rw [ih, hs]
        _ = ((-(n : ℤ) - 1 : ℤ) : ℂ) *
              (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by push_cast; ring
  have hrearr : w + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) =
      (w + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) + (m.1 : ℂ) * (ω₁ : ℂ) := by ring
  rw [hrearr]
  linear_combination h1_step (w + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) m.1 + h2_step m.2

/-- Integration of `ellFormX = X dX / (2 Y)` along any lifted path `δ` in `EllUniformDomain`. -/
theorem regularWord_map_ellFormX {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    [IsAnalyticCurve ((puncturedEllipticCover k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    regularWord (δ.map (ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
      [ellFormX k A B x_S] = ellZetaPrim ω₁ q u₁.1 - ellZetaPrim ω₁ q u₀.1 := by
  dsimp only
  have : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hΛ_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hdiff_prim : DifferentiableOn ℂ (ellZetaPrim ω₁ q)
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    fun _ hw ↦ (hasDerivAt_ellZetaPrim hω₁ τ hw).differentiableAt.differentiableWithinAt
  have hf_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ ellZetaPrim ω₁ q u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_prim.analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp v.2).1))).comp regAt_subtype_val
  rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  have hform : OneForm.pull φ hφ (oneForm ι (ellFormX k A B x_S)) =
      OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ ellZetaPrim ω₁ q u.1) hf_hol := by
    ext p t hp
    unfold ellFormX
    rw [pull_smul_D_ellCoordX_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
      map_mul, ellCoverMap_coordX, ellCoverMap_invTwoY,
      OneForm.d_eval _ _ hp]
    have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
      (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
    have hZ_der : HasDerivAt (ellZetaPrim ω₁ q) (XE ω₁ q ((fun s : ℂ ↦ (p s).1) t))
        ((fun s : ℂ ↦ (p s).1) t) :=
      hasDerivAt_ellZetaPrim hω₁ τ (mem_ellUniformDomain_iff.mp (p t).2).1
    have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hZ_der hp_der
    change XE ω₁ q (p t).1 * (2 * YE ω₁ q (p t).1)⁻¹ *
        (2 * YE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t) =
      deriv ((ellZetaPrim ω₁ q) ∘ fun s : ℂ ↦ (p s).1) t
    rw [hcomp_der.deriv]
    calc XE ω₁ q (p t).1 * (2 * YE ω₁ q (p t).1)⁻¹ *
          (2 * YE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t)
        = XE ω₁ q (p t).1 * ((2 * YE ω₁ q (p t).1)⁻¹ * (2 * YE ω₁ q (p t).1)) *
            deriv (fun s : ℂ ↦ (p s).1) t := by ring
      _ = XE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t := by
            rw [inv_mul_cancel₀ h2y, mul_one]
  rw [hform, Curves.single_d]

theorem ZE_chord_slope {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hz₂ : z₂ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hz₁₂ : z₁ + z₂ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hX_ne : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ≠
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₂) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ZE ω₁ q (z₁ + z₂) = ZE ω₁ q z₁ + ZE ω₁ q z₂ -
      (YE ω₁ q z₁ - YE ω₁ q z₂) / (XE ω₁ q z₁ - XE ω₁ q z₂) := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hu₁ : ∀ m : ℤ, q ^ m * uParam ω₁ z₁ ≠ 1 := fun m hm ↦
    hz₁ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z₁).mpr ⟨m, hm⟩)
  have hu₂ : ∀ m : ℤ, q ^ m * uParam ω₁ z₂ ≠ 1 := fun m hm ↦
    hz₂ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z₂).mpr ⟨m, hm⟩)
  have hu₁₂ : ∀ m : ℤ, q ^ m * (uParam ω₁ z₁ * uParam ω₁ z₂) ≠ 1 := fun m hm ↦
    hz₁₂ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (z₁ + z₂)).mpr
      ⟨m, by rwa [uParam_add hω₁]⟩)
  have hch := complex_tateZeta_chord_slope hq0 hq1
    (uParam_ne_zero ω₁ z₁) (uParam_ne_zero ω₁ z₂) hu₁ hu₂ hu₁₂
  have hsub_ne : XE ω₁ q z₁ - XE ω₁ q z₂ ≠ 0 := sub_ne_zero.mpr hX_ne
  apply mul_right_cancel₀ hsub_ne
  rw [sub_mul, div_mul_cancel₀ _ hsub_ne]
  unfold XE YE ZE
  rw [uParam_add hω₁]
  linear_combination -(scaleLam ω₁ ^ 3) * hch

theorem psiTheta_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z_S w : ℂ) :
    psiTheta ω₁ q z_S (w + (ω₁ : ℂ)) = psiTheta ω₁ q z_S w := by
  unfold psiTheta
  have h1 : w + (ω₁ : ℂ) - z_S = (w - z_S) + (ω₁ : ℂ) := by ring
  have h2 : w + (ω₁ : ℂ) + z_S = (w + z_S) + (ω₁ : ℂ) := by ring
  rw [h1, h2, thetaSym_add_omega1 hω₁, thetaSym_add_omega1 hω₁, neg_div_neg_eq]

theorem psiTheta_add_omega2 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z_S w : ℂ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S (w + (ω₁ : ℂ) * (τ : ℂ)) =
      cexp (2 * scaleLam ω₁ * z_S) * psiTheta ω₁ q z_S w := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  unfold psiTheta
  have h1 : w + (ω₁ : ℂ) * (τ : ℂ) - z_S = (w - z_S) + (ω₁ : ℂ) * (τ : ℂ) := by ring
  have h2 : w + (ω₁ : ℂ) * (τ : ℂ) + z_S = (w + z_S) + (ω₁ : ℂ) * (τ : ℂ) := by ring
  have ht1 := thetaSym_add_omega2 hω₁ τ (w - z_S)
  have ht2 := thetaSym_add_omega2 hω₁ τ (w + z_S)
  dsimp only at ht1 ht2
  rw [h1, h2, ht1, ht2]
  have hc_ne : -cexp (-Real.pi * I * (τ : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hu1_ne : (uParam ω₁ (w - z_S))⁻¹ ≠ 0 := inv_ne_zero (uParam_ne_zero ω₁ _)
  have hu2_ne : (uParam ω₁ (w + z_S))⁻¹ ≠ 0 := inv_ne_zero (uParam_ne_zero ω₁ _)
  have hratio_u : (uParam ω₁ (w - z_S))⁻¹ / (uParam ω₁ (w + z_S))⁻¹ =
      cexp (2 * scaleLam ω₁ * z_S) := by
    rw [uParam_eq_cexp_scaleLam, uParam_eq_cexp_scaleLam, ← Complex.exp_neg, ← Complex.exp_neg,
      ← Complex.exp_sub]
    congr 1; ring
  calc (-cexp (-Real.pi * I * (τ : ℂ)) * (uParam ω₁ (w - z_S))⁻¹ * thetaSym ω₁ q (w - z_S)) /
        (-cexp (-Real.pi * I * (τ : ℂ)) * (uParam ω₁ (w + z_S))⁻¹ * thetaSym ω₁ q (w + z_S))
      = ((-cexp (-Real.pi * I * (τ : ℂ))) *
          ((uParam ω₁ (w - z_S))⁻¹ * thetaSym ω₁ q (w - z_S))) /
        ((-cexp (-Real.pi * I * (τ : ℂ))) *
          ((uParam ω₁ (w + z_S))⁻¹ * thetaSym ω₁ q (w + z_S))) := by
          simp only [mul_assoc]
    _ = ((uParam ω₁ (w - z_S))⁻¹ * thetaSym ω₁ q (w - z_S)) /
          ((uParam ω₁ (w + z_S))⁻¹ * thetaSym ω₁ q (w + z_S)) :=
          mul_div_mul_left _ _ hc_ne
    _ = ((uParam ω₁ (w - z_S))⁻¹ / (uParam ω₁ (w + z_S))⁻¹) *
          (thetaSym ω₁ q (w - z_S) / thetaSym ω₁ q (w + z_S)) := mul_div_mul_comm _ _ _ _
    _ = cexp (2 * scaleLam ω₁ * z_S) *
          (thetaSym ω₁ q (w - z_S) / thetaSym ω₁ q (w + z_S)) := by rw [hratio_u]

theorem psiTheta_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z_S w : ℂ)
    (m : ℤ × ℤ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S (w + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))) =
      cexp ((m.2 : ℂ) * (2 * scaleLam ω₁ * z_S)) * psiTheta ω₁ q z_S w := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq_def : cexp (2 * Real.pi * I * (τ : ℂ)) = q := rfl
  have h1_step : ∀ (z : ℂ) (k : ℤ),
      psiTheta ω₁ q z_S (z + (k : ℂ) * (ω₁ : ℂ)) = psiTheta ω₁ q z_S z := by
    intro z k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : z + (((n : ℤ) + 1 : ℤ) : ℂ) * (ω₁ : ℂ) =
          (z + ((n : ℤ) : ℂ) * (ω₁ : ℂ)) + (ω₁ : ℂ) := by
        push_cast; ring
      rw [heq, psiTheta_add_omega1 hω₁, ih]
    | pred n ih =>
      have heq : (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (ω₁ : ℂ)) + (ω₁ : ℂ) =
          z + ((-(n : ℤ) : ℤ) : ℂ) * (ω₁ : ℂ) := by push_cast; ring
      rw [← psiTheta_add_omega1 hω₁ q z_S (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (ω₁ : ℂ)), heq, ih]
  have h2_step : ∀ (k : ℤ),
      psiTheta ω₁ q z_S (w + (k : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) =
        cexp ((k : ℂ) * (2 * scaleLam ω₁ * z_S)) * psiTheta ω₁ q z_S w := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : w + (((n : ℤ) + 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
          (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) + (ω₁ : ℂ) * (τ : ℂ) := by
        push_cast; ring
      have hs := psiTheta_add_omega2 hω₁ τ z_S (w + ((n : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))
      dsimp only at hs
      rw [hq_def] at hs
      rw [heq, hs, ih, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    | pred n ih =>
      have heq : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
          (ω₁ : ℂ) * (τ : ℂ) = w + ((-(n : ℤ) : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
        push_cast; ring
      have hs := psiTheta_add_omega2 hω₁ τ z_S
        (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)))
      dsimp only at hs
      rw [hq_def, heq, ih] at hs
      apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * scaleLam ω₁ * z_S))
      rw [← hs]
      symm
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hrearr : w + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) =
      (w + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) + (m.1 : ℂ) * (ω₁ : ℂ) := by ring
  rw [hrearr, h1_step, h2_step]

theorem hasDerivAt_psiTheta_of_not_mem_ellBadSet {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    {x_S y_S : ℚ}
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (y_S : ℂ))
    {w : ℂ} (hw : w ∉ ellBadSet ω₁ τ z_S) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S w ≠ 0 ∧
      HasDerivAt (psiTheta ω₁ q z_S)
        ((2 * (y_S : ℂ) * (XE ω₁ q w - (x_S : ℂ))⁻¹ + 2 * ZE ω₁ q z_S) *
          psiTheta ω₁ q z_S w) w := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨hw_Λ, _, hw_sub, hw_add⟩ := mem_ellUniformDomain_iff.mp hw
  have hth_sub_ne : thetaSym ω₁ q (w - z_S) ≠ 0 :=
    fun h0 ↦ hw_sub ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hth_add_ne : thetaSym ω₁ q (w + z_S) ≠ 0 :=
    fun h0 ↦ hw_add ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hpsi_ne : psiTheta ω₁ q z_S w ≠ 0 := div_ne_zero hth_sub_ne hth_add_ne
  have hd_sub : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v - z_S))
      (-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) w := by
    have hd1 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) (w - z_S) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w - z_S)).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw_sub
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth_sub_ne] at hld
      rwa [hld] at hd
    have hlin : HasDerivAt (fun v : ℂ ↦ v - z_S) 1 w := by
      simpa using (hasDerivAt_id w).sub_const z_S
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v - z_S) w hd1 hlin
    rwa [mul_one] at hc
  have hd_add : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v + z_S))
      (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S)) w := by
    have hd1 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S)) (w + z_S) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w + z_S)).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw_add
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth_add_ne] at hld
      rwa [hld] at hd
    have hlin : HasDerivAt (fun v : ℂ ↦ v + z_S) 1 w := by
      simpa using (hasDerivAt_id w).add_const z_S
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v + z_S) w hd1 hlin
    rwa [mul_one] at hc
  have hd_div := hd_sub.div hd_add hth_add_ne
  have hX_ne : XE ω₁ q w ≠ XE ω₁ q z_S := by
    intro hxeq
    have hxt : tateShortX (uParam ω₁ w) q = tateShortX (uParam ω₁ z_S) q :=
      mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hxeq
    have hpw : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mpr ⟨m, hm⟩)
    have hpz : ∀ m : ℤ, q ^ m * uParam ω₁ z_S ≠ 1 := fun m hm ↦
      hz_S ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z_S).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ w) (uParam_ne_zero ω₁ z_S)
        hpw hpz hxt with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hw_sub ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (w - z_S)).mpr
        ⟨m, by rwa [uParam_sub hω₁]⟩)
    · exact hw_add ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (w + z_S)).mpr
        ⟨m, by rwa [uParam_add hω₁]⟩)
  have hz_neg : -z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
    fun hm ↦ hz_S (by simpa using neg_mem_periodLattice hm)
  have hq_def : cexp (2 * Real.pi * I * (τ : ℂ)) = q := rfl
  have hch_pos := ZE_chord_slope hω₁ τ hw_Λ hz_S hw_add hX_ne
  have hch_neg := ZE_chord_slope hω₁ τ hw_Λ hz_neg
    (by simpa only [sub_eq_add_neg] using hw_sub) (by rwa [XE_neg])
  dsimp only at hch_pos hch_neg
  rw [ ← sub_eq_add_neg, ZE_neg hω₁ τ hz_S, XE_neg, YE_neg ω₁ hq1, hx_S, hy_S, hq_def ] at hch_neg
  rw [hx_S, hy_S, hq_def] at hch_pos
  have hsub_ne : XE ω₁ q w - (x_S : ℂ) ≠ 0 := by rwa [← hx_S, sub_ne_zero]
  have hZ_diff : ZE ω₁ q (w + z_S) - ZE ω₁ q (w - z_S) =
      2 * (y_S : ℂ) * (XE ω₁ q w - (x_S : ℂ))⁻¹ + 2 * ZE ω₁ q z_S := by
    rw [hch_pos, hch_neg]
    field_simp [hsub_ne]
    ring
  refine ⟨hpsi_ne, ?_⟩
  have hder_eq : ((-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) * thetaSym ω₁ q (w + z_S) -
      thetaSym ω₁ q (w - z_S) * (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S))) /
      thetaSym ω₁ q (w + z_S) ^ 2 =
      (2 * (y_S : ℂ) * (XE ω₁ q w - (x_S : ℂ))⁻¹ + 2 * ZE ω₁ q z_S) *
        psiTheta ω₁ q z_S w := by
    rw [← hZ_diff]
    unfold psiTheta
    field_simp [hth_add_ne]
    ring
  rw [← hder_eq]
  exact hd_div

/-- Exponential integration law for `ellFormThird = 2 y_S dX / ((X - x_S)(2 Y))` along any
lifted path `δ` in `EllUniformDomain`. -/
theorem psiTheta_eq_mul_cexp_regularWord_map_ellFormThird
    {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S y_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (y_S : ℂ))
    [IsAnalyticCurve ((puncturedEllipticCover k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S u₁.1 =
      psiTheta ω₁ q z_S u₀.1 *
        cexp (regularWord (δ.map (ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
          [ellFormThird k A B x_S y_S] + 2 * ZE ω₁ q z_S * (u₁.1 - u₀.1)) := by
  dsimp only
  have : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let ω₃ := OneForm.pull φ hφ (oneForm ι (ellFormThird k A B x_S y_S))
  have hU_open : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
  have hdiff_psi : DifferentiableOn ℂ (psiTheta ω₁ q z_S) (ellBadSet ω₁ τ z_S)ᶜ :=
    fun _ hw ↦ (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ hz_S hx_S hy_S hw).2.differentiableAt.differentiableWithinAt
  have hpsi_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_psi.analyticAt (hU_open.mem_nhds v.2))).comp regAt_subtype_val
  let E_fn : PathFn u₀ ℂ := fun u δ' ↦
    (-1 : ℂ) * (iteratedIntegral δ' [ω₃] + (2 * ZE ω₁ q z_S) * (u.1 - u₀.1))
  let G_fn : PathFn u₀ ℂ := fun u δ' ↦ cexp (E_fn δ') * psiTheta ω₁ q z_S u.1
  have hG_const : ∀ ⦃v : EllUniformDomain ω₁ τ z_S⦄ (δ' : πpath u₀ v),
      HasPathDerivAt G_fn δ' (fun _ _ ↦ 0) := by
    intro v δ'
    have hd_int : HasPathDerivAt (fun _ η ↦ iteratedIntegral η [ω₃]) δ' ω₃.eval :=
      Curves.single_deriv δ' ω₃
    have hd_val : HasPathDerivAt (fun u _ ↦ u.1 - u₀.1) δ'
        (fun p t ↦ (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
          (fun _ ↦ regAt_subtype_val)).eval p t - 0) :=
      (Curves.pathDeriv_of_hol (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
        (fun _ ↦ regAt_subtype_val) δ').sub (HasPathDerivAt.const δ' u₀.1)
    have hd_E : HasPathDerivAt E_fn δ'
        (fun p t ↦ (-1 : ℂ) * (ω₃.eval p t +
          (2 * ZE ω₁ q z_S) * ((OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
            (fun _ ↦ regAt_subtype_val)).eval p t - 0))) :=
      (hd_int.add (hd_val.const_mul (2 * ZE ω₁ q z_S))).const_mul (-1 : ℂ)
    have hd_psi := Curves.pathDeriv_of_hol
      (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1) hpsi_hol δ'
    refine ((hasPathDerivAt_cexp hd_E).mul hd_psi).congr fun p t hpt hp ↦ ?_
    have hω₃_eval : ω₃.eval p t =
        2 * (y_S : ℂ) * (XE ω₁ q (p t).1 - (x_S : ℂ))⁻¹ * deriv (fun s ↦ (p s).1) t := by
      dsimp only [ω₃]
      unfold ellFormThird
      rw [pull_smul_D_ellCoordX_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
        map_mul, map_mul, Sol.commutes, map_mul, map_ofNat, map_ratCast,
        ellCoverMap_invSubXs, ellCoverMap_invTwoY]
      have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
        mul_ne_zero two_ne_zero
          (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
            (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
      calc 2 * (y_S : ℂ) * (XE ω₁ q (p t).1 - (x_S : ℂ))⁻¹ * (2 * YE ω₁ q (p t).1)⁻¹ *
            (2 * YE ω₁ q (p t).1 * deriv (fun s ↦ (p s).1) t)
          = 2 * (y_S : ℂ) * (XE ω₁ q (p t).1 - (x_S : ℂ))⁻¹ *
              ((2 * YE ω₁ q (p t).1)⁻¹ * (2 * YE ω₁ q (p t).1)) *
              deriv (fun s ↦ (p s).1) t := by ring
        _ = 2 * (y_S : ℂ) * (XE ω₁ q (p t).1 - (x_S : ℂ))⁻¹ * deriv (fun s ↦ (p s).1) t := by
              rw [inv_mul_cancel₀ h2y, mul_one]
    have hd_u : (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
        (fun _ ↦ regAt_subtype_val)).eval p t = deriv (fun s ↦ (p s).1) t := by
      rw [OneForm.d_eval _ _ hp]; rfl
    have hd_psi_eval : (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1)
        hpsi_hol).eval p t =
        ((2 * (y_S : ℂ) * (XE ω₁ q (p t).1 - (x_S : ℂ))⁻¹ + 2 * ZE ω₁ q z_S) *
          psiTheta ω₁ q z_S (p t).1) * deriv (fun s ↦ (p s).1) t := by
      rw [OneForm.d_eval _ _ hp]
      have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
        (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
      have hpsi_der : HasDerivAt (psiTheta ω₁ q z_S)
          ((2 * (y_S : ℂ) * (XE ω₁ q ((fun s : ℂ ↦ (p s).1) t) - (x_S : ℂ))⁻¹ +
            2 * ZE ω₁ q z_S) * psiTheta ω₁ q z_S ((fun s : ℂ ↦ (p s).1) t))
          ((fun s : ℂ ↦ (p s).1) t) :=
        (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ hz_S hx_S hy_S (p t).2).2
      have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hpsi_der hp_der
      exact hcomp_der.deriv
    rw [hω₃_eval, hd_u, hd_psi_eval, hpt]
    ring
  have hconst := PathFn.const_of_deriv_zero hG_const δ
  have hrefl : G_fn (.refl u₀) = psiTheta ω₁ q z_S u₀.1 := by
    dsimp only [G_fn, E_fn]
    rw [iteratedIntegral_refl_cons, sub_self, mul_zero, add_zero, mul_zero,
      Complex.exp_zero, one_mul]
  rw [hrefl] at hconst
  have hint_eq : iteratedIntegral δ [ω₃] =
      regularWord (δ.map φ) [ellFormThird k A B x_S y_S] := by
    rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  dsimp only [G_fn, E_fn] at hconst
  rw [hint_eq] at hconst
  set A_exp := regularWord (δ.map φ) [ellFormThird k A B x_S y_S] +
    2 * ZE ω₁ q z_S * (u₁.1 - u₀.1)
  calc psiTheta ω₁ q z_S u₁.1
      = (cexp ((-1 : ℂ) * A_exp) * psiTheta ω₁ q z_S u₁.1) * cexp A_exp := by
        rw [mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
        have h0 : (-1 : ℂ) * A_exp + A_exp = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
    _ = psiTheta ω₁ q z_S u₀.1 * cexp A_exp := by rw [hconst]

/-- Path-lifting lemma for `ellCoverContMap`: every path class `γ : πpath (φ u₀) y` on
`puncturedEllipticCover` lifts uniquely to a path class `δ : πpath u₀ u₁` on `EllUniformDomain`. -/
theorem exists_lift_path_ellUniformDomain {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (u₀ : EllUniformDomain ω₁ τ z_S)
    {y : (puncturedEllipticCover k A B x_S).Pt ι}
    (γ : πpath (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀) y) :
    ∃ (u₁ : EllUniformDomain ω₁ τ z_S)
      (hu₁ : ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u₁ = y)
      (δ : πpath u₀ u₁),
      (δ.map (ellCoverContMap ι hω₁ τ hA_τ hB_τ hz_S hx_S)).cast rfl hu₁.symm = γ := by
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  have hCov := (isAddQuotientCoveringMap_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S).isCoveringMap
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    obtain ⟨Γ, hΓ_comp, hΓ0⟩ := hCov.exists_path_lifts p.toContinuousMap u₀ p.source
    let u₁ : EllUniformDomain ω₁ τ z_S := Γ 1
    have hu₁ : ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u₁ = y :=
      (congrFun hΓ_comp 1).trans p.target
    let p_lift : Path u₀ u₁ := ⟨Γ, hΓ0, rfl⟩
    refine ⟨u₁, hu₁, .mk p_lift, ?_⟩
    have hp_eq : (p_lift.map φ.continuous).cast rfl hu₁.symm = p := by
      apply Path.ext
      funext s
      exact congrFun hΓ_comp s
    change Path.Homotopic.Quotient.mk ((p_lift.map φ.continuous).cast rfl hu₁.symm) =
      Path.Homotopic.Quotient.mk p
    rw [hp_eq]

/-- **Complete Loop Period Formula on `puncturedEllipticCover`**:
Every loop `γ` based at `φ u₀` has a unique deck-shift pair `m ∈ ℤ × ℤ` and integer winding
number `w_S ∈ ℤ` giving explicit formulas for the periods of `ellFormInv`, `ellFormX`, and
`ellFormThird`. -/
theorem loop_periods_on_puncturedEllipticCover
    {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S y_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (y_S : ℂ))
    [IsAnalyticCurve ((puncturedEllipticCover k A B x_S).Pt ι)]
    (u₀ : EllUniformDomain ω₁ τ z_S)
    (γ : πpath (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)
      (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ∃ (m : ℤ × ℤ) (w_S : ℤ),
      (∃ (δ : πpath u₀ (m +ᵥ u₀)),
        (δ.map (ellCoverContMap ι hω₁ τ hA_τ hB_τ hz_S hx_S)).cast rfl
          ((isAddQuotientCoveringMap_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S).apply_eq_iff_mem_orbit.mpr
            ⟨m, rfl⟩).symm = γ) ∧
      regularWord γ [ellFormInv k A B x_S] =
        (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∧
      regularWord γ [ellFormX k A B x_S] =
        (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
          (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) ∧
      regularWord γ [ellFormThird k A B x_S y_S] =
        -2 * ZE ω₁ q z_S *
          ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
          (m.2 : ℂ) * (2 * scaleLam ω₁ * z_S) + (w_S : ℂ) * (2 * Real.pi * I) := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  have hQ := isAddQuotientCoveringMap_ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  obtain ⟨u₁, hu₁, δ, hδ⟩ :=
    exists_lift_path_ellUniformDomain ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀ γ
  obtain ⟨m, rfl⟩ := hQ.apply_eq_iff_mem_orbit.mp hu₁
  have hdiff : ((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1 =
      (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [coe_vadd_ellUniformDomain]; ring
  have hInv : regularWord γ [ellFormInv k A B x_S] =
      (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [← hδ, regularWord.cast,
      regularWord_map_ellFormInv ι hω₁ τ hA_τ hB_τ hz_S hx_S δ, hdiff]
  have hX : regularWord γ [ellFormX k A B x_S] =
      (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
        (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by
    rw [← hδ, regularWord.cast,
      regularWord_map_ellFormX ι hω₁ τ hA_τ hB_τ hz_S hx_S δ, coe_vadd_ellUniformDomain]
    exact ellZetaPrim_add_period hω₁ τ (mem_ellUniformDomain_iff.mp u₀.2).1 m
  have hpsi_ne := (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ hz_S hx_S hy_S u₀.2).1
  have hpsi1 := psiTheta_eq_mul_cexp_regularWord_map_ellFormThird
    (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S hy_S δ
  dsimp only at hpsi1
  have hThird_cast : regularWord (δ.map φ) [ellFormThird k A B x_S y_S] =
      regularWord γ [ellFormThird k A B x_S y_S] := by
    rw [← hδ, regularWord.cast]
  rw [hThird_cast, hdiff] at hpsi1
  have hpsi2 := psiTheta_add_period hω₁ τ z_S u₀.1 m
  dsimp only at hpsi2
  rw [coe_vadd_ellUniformDomain, hpsi2, mul_comm (cexp _) (psiTheta ω₁ q z_S u₀.1)] at hpsi1
  have hexp_eq := mul_left_cancel₀ hpsi_ne hpsi1.symm
  have hexp_one : cexp (regularWord γ [ellFormThird k A B x_S y_S] +
      2 * ZE ω₁ q z_S * ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
      (m.2 : ℂ) * (2 * scaleLam ω₁ * z_S)) = 1 := by
    rw [Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨w_S, hw_S⟩ := Complex.exp_eq_one_iff.mp hexp_one
  refine ⟨m, w_S, ⟨δ, hδ⟩, hInv, hX, ?_⟩
  linear_combination hw_S

/-- **Exact Depth-1 Canonical Height Period Identity on `puncturedEllipticCover`**:
Connects `8 * (ω₁ : ℂ) * (neronTateHeight E S : ℂ)` and all loop periods of `ellFormThird` to
depth-1 `regularWord` periods between `k`-rational points `(x_{2S}, y_{2S})` and
`(x_{3S}, y_{3S})` on `puncturedEllipticCover k A B x_S`, with rational coefficients and zero
appearance of `τ` in the loop formula for `ellFormThird`. -/
theorem eight_mul_omega1_neronTateHeight_period_identity
    {k : Type} [Field k] [CharZero k] (ι : k →+* ℂ)
    {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hω₁ : 0 < ω₁)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder S)
    (hbad : ∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
      q' ∣ shortDen A B S)
    {x_S y_S x_2S y_2S x_3S y_3S : ℚ}
    {hns_S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_S y_S}
    {hns_2S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_2S y_2S}
    {hns_3S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_3S y_3S}
    (hS_eq : S = Point.some x_S y_S hns_S)
    (h2S_eq : (2 : ℕ) • S = Point.some x_2S y_2S hns_2S)
    (h3S_eq : (3 : ℕ) • S = Point.some x_3S y_3S hns_3S)
    {z_S : ℝ}
    (hz_S_pt : ellipticParamPoint hω₁ τ hA_τ hB_τ (z_S : ℂ) = mapShortRatPoint A B ℂ S)
    [IsAnalyticCurve ((puncturedEllipticCover k A B x_S).Pt ι)] :
    let r_S := heightRatFactor x_S y_S x_2S y_2S (shortDen A B S)
    let lam_S : ℚ := (y_2S - y_S) / (x_2S - x_S)
    0 < r_S ∧
    ∃ (pt2 pt3 : Sol (RingHom.id k) (puncturedEllipticCover k A B x_S))
      (hz_S_lat : (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
      (hx_S_param : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_S : ℂ) = (x_S : ℂ))
      (u₂ u₃ : EllUniformDomain ω₁ τ (z_S : ℂ))
      (hφ_2 : ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S_lat hx_S_param u₂ = pt2.extend ι)
      (hφ_3 : ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S_lat hx_S_param u₃ = pt3.extend ι),
      u₂.1 = 2 * (z_S : ℂ) ∧
      u₃.1 = 3 * (z_S : ℂ) ∧
      ∃ (γ₁ γ₂ : πpath (pt2.extend ι) (pt2.extend ι))
        (p_S : πpath (pt2.extend ι) (pt3.extend ι))
        (k_S : ℤ),
        (∃ δ_p : πpath u₂ u₃,
          (δ_p.map (ellCoverContMap ι hω₁ τ hA_τ hB_τ hz_S_lat hx_S_param)).cast
            hφ_2.symm hφ_3.symm = p_S) ∧
        regularWord γ₁ [ellFormInv k A B x_S] = (ω₁ : ℂ) ∧
        regularWord γ₂ [ellFormInv k A B x_S] = (ω₁ : ℂ) * (τ : ℂ) ∧
        regularWord γ₁ [ellFormInv k A B x_S] * regularWord γ₂ [ellFormX k A B x_S] -
          regularWord γ₂ [ellFormInv k A B x_S] * regularWord γ₁ [ellFormX k A B x_S] =
          2 * Real.pi * I ∧
        regularWord p_S [ellFormInv k A B x_S] = (z_S : ℂ) ∧
        (∀ γ : πpath (pt2.extend ι) (pt2.extend ι),
          ∃ (m : ℤ × ℤ) (w_S : ℤ),
            (∃ δ : πpath u₂ (m +ᵥ u₂),
              (δ.map (ellCoverContMap ι hω₁ τ hA_τ hB_τ hz_S_lat hx_S_param)).cast
                hφ_2.symm
                (((isAddQuotientCoveringMap_ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S_lat hx_S_param).apply_eq_iff_mem_orbit.mpr
                  ⟨m, rfl⟩).trans hφ_2).symm = γ) ∧
            regularWord γ [ellFormInv k A B x_S] =
              (m.1 : ℂ) * regularWord γ₁ [ellFormInv k A B x_S] +
                (m.2 : ℂ) * regularWord γ₂ [ellFormInv k A B x_S] ∧
            regularWord γ [ellFormX k A B x_S] =
              (m.1 : ℂ) * regularWord γ₁ [ellFormX k A B x_S] +
                (m.2 : ℂ) * regularWord γ₂ [ellFormX k A B x_S] ∧
            regularWord γ [ellFormThird k A B x_S y_S] =
              -2 * (regularWord p_S [ellFormX k A B x_S] + (lam_S : ℂ)) *
                regularWord γ [ellFormInv k A B x_S] +
                2 * regularWord p_S [ellFormInv k A B x_S] *
                  regularWord γ [ellFormX k A B x_S] +
                (w_S : ℂ) * (2 * Real.pi * I)) ∧
        8 * (ω₁ : ℂ) *
          (neronTateHeight (shortWeierstrassCurve (A : ℚ) (B : ℚ)) S : ℂ) =
          2 * regularWord γ₁ [ellFormInv k A B x_S] *
              regularWord p_S [ellFormThird k A B x_S y_S] +
            4 * regularWord γ₁ [ellFormInv k A B x_S] *
              regularWord p_S [ellFormX k A B x_S] *
              regularWord p_S [ellFormInv k A B x_S] -
            4 * regularWord γ₁ [ellFormX k A B x_S] *
              (regularWord p_S [ellFormInv k A B x_S]) ^ 2 +
            4 * (lam_S : ℂ) * regularWord γ₁ [ellFormInv k A B x_S] *
              regularWord p_S [ellFormInv k A B x_S] +
            2 * regularWord γ₁ [ellFormInv k A B x_S] * (Real.log (r_S : ℝ) : ℂ) -
            (k_S : ℂ) * regularWord γ₁ [ellFormInv k A B x_S] * (2 * Real.pi * I) := by
  dsimp only
  have : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := by
    have hΔQ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hΔQ
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [shortWeierstrassCurve_Δ]
    intro h0; apply hΔQ
    have hZ : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
      have hc : (((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℂ)) = 0 := by push_cast; exact h0
      have h16 := Int.cast_eq_zero.mp hc; omega
    have hQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hZ
    rw [hQ, mul_zero]
  obtain ⟨hrS_pos, hratio_ne0, hratio_im0, h4h⟩ :=
    four_mul_neronTateHeight_eq_psiTheta_and_rat hq1 hq_eq hω₁ hA_τ hB_τ
      hS_inf hbad hS_eq h2S_eq hz_S_pt
  refine ⟨hrS_pos, ?_⟩
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hS_ne : ∀ n : ℕ, 1 ≤ n → n • S ≠ 0 := fun n hn h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, by omega, h0⟩)
  have hmul_not_lat : ∀ n : ℕ, 1 ≤ n → ((n : ℂ) * (z_S : ℂ)) ∉ Λ := by
    intro n hn
    rw [← ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ,
      ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n (z_S : ℂ), hz_S_pt, ← map_nsmul]
    exact mapShortRatPoint_ne_zero_of_ne_zero A B (hS_ne n hn)
  have hz1 : (z_S : ℂ) ∉ Λ := by simpa using hmul_not_lat 1 le_rfl
  have hz2 : 2 * (z_S : ℂ) ∉ Λ := by simpa using hmul_not_lat 2 (by omega)
  have hz3 : 3 * (z_S : ℂ) ∉ Λ := by simpa using hmul_not_lat 3 (by omega)
  have hz4 : 4 * (z_S : ℂ) ∉ Λ := by simpa using hmul_not_lat 4 (by omega)
  have hz6 : 6 * (z_S : ℂ) ∉ Λ := by simpa using hmul_not_lat 6 (by omega)
  have hcoords : ∀ (n : ℕ) (hn : 1 ≤ n) (x_n y_n : ℚ)
      (hns_n : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_n y_n),
      n • S = Point.some x_n y_n hns_n →
      XE ω₁ q ((n : ℂ) * (z_S : ℂ)) = (x_n : ℂ) ∧
        YE ω₁ q ((n : ℂ) * (z_S : ℂ)) = (y_n : ℂ) := by
    intro n hn x_n y_n hns_n hn_eq
    obtain ⟨hns1, hp1⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ (hmul_not_lat n hn)
    obtain ⟨hns2, hm1⟩ := mapShortRatPoint_some A B ℂ x_n y_n hns_n
    have hpt : ellipticParamPoint hω₁ τ hA_τ hB_τ ((n : ℂ) * (z_S : ℂ)) =
        mapShortRatPoint A B ℂ (n • S) := by
      rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n (z_S : ℂ), hz_S_pt, map_nsmul]
    have heq : Point.some _ _ hns1 =
        Point.some (algebraMap ℚ ℂ x_n) (algebraMap ℚ ℂ y_n) hns2 := by
      rw [← hp1, hpt, hn_eq, hm1]
    simpa using Point.some.inj heq
  have hcoords_S : XE ω₁ q (z_S : ℂ) = (x_S : ℂ) ∧ YE ω₁ q (z_S : ℂ) = (y_S : ℂ) := by
    simpa using hcoords 1 le_rfl x_S y_S hns_S (by rw [one_nsmul]; exact hS_eq)
  have hcoords_2S : XE ω₁ q (2 * (z_S : ℂ)) = (x_2S : ℂ) ∧ YE ω₁ q (2 * (z_S : ℂ)) = (y_2S : ℂ) := by
    simpa using hcoords 2 (by omega) x_2S y_2S hns_2S h2S_eq
  have hcoords_3S : XE ω₁ q (3 * (z_S : ℂ)) = (x_3S : ℂ) ∧ YE ω₁ q (3 * (z_S : ℂ)) = (y_3S : ℂ) := by
    simpa using hcoords 3 (by omega) x_3S y_3S hns_3S h3S_eq
  have hu₂_mem : 2 * (z_S : ℂ) ∉ ellBadSet ω₁ τ (z_S : ℂ) := by
    refine mem_ellUniformDomain_iff.mpr ⟨hz2, ?_, ?_, ?_⟩
    · have h : 2 * (2 * (z_S : ℂ)) = 4 * (z_S : ℂ) := by ring
      rwa [h]
    · have h : 2 * (z_S : ℂ) - (z_S : ℂ) = (z_S : ℂ) := by ring
      rwa [h]
    · have h : 2 * (z_S : ℂ) + (z_S : ℂ) = 3 * (z_S : ℂ) := by ring
      rwa [h]
  have hu₃_mem : 3 * (z_S : ℂ) ∉ ellBadSet ω₁ τ (z_S : ℂ) := by
    refine mem_ellUniformDomain_iff.mpr ⟨hz3, ?_, ?_, ?_⟩
    · have h : 2 * (3 * (z_S : ℂ)) = 6 * (z_S : ℂ) := by ring
      rwa [h]
    · have h : 3 * (z_S : ℂ) - (z_S : ℂ) = 2 * (z_S : ℂ) := by ring
      rwa [h]
    · have h : 3 * (z_S : ℂ) + (z_S : ℂ) = 4 * (z_S : ℂ) := by ring
      rwa [h]
  let u₂ : EllUniformDomain ω₁ τ (z_S : ℂ) := ⟨2 * (z_S : ℂ), hu₂_mem⟩
  let u₃ : EllUniformDomain ω₁ τ (z_S : ℂ) := ⟨3 * (z_S : ℂ), hu₃_mem⟩
  have hy2_ne : y_2S ≠ 0 := by
    intro h0
    have hc : YE ω₁ q u₂.1 = 0 := by rw [hcoords_2S.2, h0]; simp
    exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz2 (mem_ellUniformDomain_iff.mp hu₂_mem).2.1).1 hc
  have hy3_ne : y_3S ≠ 0 := by
    intro h0
    have hc : YE ω₁ q u₃.1 = 0 := by rw [hcoords_3S.2, h0]; simp
    exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz3 (mem_ellUniformDomain_iff.mp hu₃_mem).2.1).1 hc
  have hx2_ne : x_2S ≠ x_S := by
    intro heq
    have hcurve1 : y_S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
      have he := hns_S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; linarith
    have hcurve2 : y_2S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
      have he := hns_2S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; rw [heq] at he; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcurve2.trans hcurve1.symm) with hyeq | hyneg
    · have hsame : (2 : ℕ) • S = S := by rw [h2S_eq, hS_eq]; congr 1
      exact hS_ne 1 le_rfl (by rw [one_nsmul]; exact add_left_cancel (by rw [add_zero, ← two_nsmul]; exact hsame))
    · have h30 : (3 : ℕ) • S = 0 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2S_eq, hS_eq]
        exact Affine.Point.add_of_Y_eq heq (by simp [Affine.negY, shortWeierstrassCurve, hyneg])
      exact hS_ne 3 (by omega) h30
  have hx3_ne : x_3S ≠ x_S := by
    intro heq
    have hcurve1 : y_S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
      have he := hns_S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; linarith
    have hcurve3 : y_3S ^ 2 = x_S ^ 3 + (A : ℚ) * x_S + (B : ℚ) := by
      have he := hns_3S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; rw [heq] at he; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcurve3.trans hcurve1.symm) with hyeq | hyneg
    · have hsame : (3 : ℕ) • S = S := by rw [h3S_eq, hS_eq]; congr 1
      have h20 : (2 : ℕ) • S = 0 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul] at hsame
        exact add_right_cancel (b := S) (by rw [zero_add]; exact hsame)
      exact hS_ne 2 (by omega) h20
    · have h40 : (4 : ℕ) • S = 0 := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul, h3S_eq, hS_eq]
        exact Affine.Point.add_of_Y_eq heq (by simp [Affine.negY, shortWeierstrassCurve, hyneg])
      exact hS_ne 4 (by omega) h40
  have hcurve_2S : y_2S ^ 2 = x_2S ^ 3 + (A : ℚ) * x_2S + (B : ℚ) := by
    have he := hns_2S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
    dsimp [shortWeierstrassCurve] at he; linarith
  have hcurve_3S : y_3S ^ 2 = x_3S ^ 3 + (A : ℚ) * x_3S + (B : ℚ) := by
    have he := hns_3S.1; rw [WeierstrassCurve.Affine.equation_iff] at he
    dsimp [shortWeierstrassCurve] at he; linarith
  let pt2 := ellRatPoint k A B x_S x_2S y_2S hcurve_2S hy2_ne hx2_ne
  let pt3 := ellRatPoint k A B x_S x_3S y_3S hcurve_3S hy3_ne hx3_ne
  have hφ_u₂ : ellCoverMap ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 u₂ = pt2.extend ι := by
    refine puncturedEllipticCover_pt_ext ?_ ?_
    · rw [ellCoverMap_coordX, Sol.extend_apply]
      dsimp only [u₂, pt2, ellRatPoint]
      rw [hcoords_2S.1, mkEllipticCoverPt_coordX, map_ratCast]
    · rw [ellCoverMap_coordY, Sol.extend_apply]
      dsimp only [u₂, pt2, ellRatPoint]
      rw [hcoords_2S.2, mkEllipticCoverPt_coordY, map_ratCast]
  have hφ_u₃ : ellCoverMap ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 u₃ = pt3.extend ι := by
    refine puncturedEllipticCover_pt_ext ?_ ?_
    · rw [ellCoverMap_coordX, Sol.extend_apply]
      dsimp only [u₃, pt3, ellRatPoint]
      rw [hcoords_3S.1, mkEllipticCoverPt_coordX, map_ratCast]
    · rw [ellCoverMap_coordY, Sol.extend_apply]
      dsimp only [u₃, pt3, ellRatPoint]
      rw [hcoords_3S.2, mkEllipticCoverPt_coordY, map_ratCast]
  have : PathConnectedSpace (EllUniformDomain ω₁ τ (z_S : ℂ)) :=
    pathConnectedSpace_ellUniformDomain hω₁ τ (z_S : ℂ)
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1
  have hQ := isAddQuotientCoveringMap_ellCoverMap (k := k) ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1
  let δ₁ : πpath u₂ (((1, 0) : ℤ × ℤ) +ᵥ u₂) := .mk (PathConnectedSpace.somePath u₂ (((1, 0) : ℤ × ℤ) +ᵥ u₂))
  let δ₂ : πpath u₂ (((0, 1) : ℤ × ℤ) +ᵥ u₂) := .mk (PathConnectedSpace.somePath u₂ (((0, 1) : ℤ × ℤ) +ᵥ u₂))
  let δ_p : πpath u₂ u₃ := .mk (PathConnectedSpace.somePath u₂ u₃)
  have hφ_10 : φ (((1, 0) : ℤ × ℤ) +ᵥ u₂) = pt2.extend ι :=
    (hQ.apply_eq_iff_mem_orbit.mpr ⟨((1, 0) : ℤ × ℤ), rfl⟩).trans hφ_u₂
  have hφ_01 : φ (((0, 1) : ℤ × ℤ) +ᵥ u₂) = pt2.extend ι :=
    (hQ.apply_eq_iff_mem_orbit.mpr ⟨((0, 1) : ℤ × ℤ), rfl⟩).trans hφ_u₂
  let γ₁ : πpath (pt2.extend ι) (pt2.extend ι) := (δ₁.map φ).cast hφ_u₂.symm hφ_10.symm
  let γ₂ : πpath (pt2.extend ι) (pt2.extend ι) := (δ₂.map φ).cast hφ_u₂.symm hφ_01.symm
  let p_S : πpath (pt2.extend ι) (pt3.extend ι) := (δ_p.map φ).cast hφ_u₂.symm hφ_u₃.symm
  have hγ₁_inv : regularWord γ₁ [ellFormInv k A B x_S] = (ω₁ : ℂ) := by
    dsimp only [γ₁]
    rw [regularWord.cast, regularWord_map_ellFormInv ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₁,
      coe_vadd_ellUniformDomain]
    simp
  have hγ₂_inv : regularWord γ₂ [ellFormInv k A B x_S] = (ω₁ : ℂ) * (τ : ℂ) := by
    dsimp only [γ₂]
    rw [regularWord.cast, regularWord_map_ellFormInv ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₂,
      coe_vadd_ellUniformDomain]
    simp
  have hγ₁_X : regularWord γ₁ [ellFormX k A B x_S] = -ellEtaScale ω₁ q * (ω₁ : ℂ) := by
    dsimp only [γ₁]
    rw [regularWord.cast, regularWord_map_ellFormX ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₁,
      coe_vadd_ellUniformDomain]
    have hp := ellZetaPrim_add_period hω₁ τ hz2 (1, 0)
    dsimp only at hp
    simpa using hp
  have hγ₂_X : regularWord γ₂ [ellFormX k A B x_S] =
      scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ)) := by
    dsimp only [γ₂]
    rw [regularWord.cast, regularWord_map_ellFormX ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₂,
      coe_vadd_ellUniformDomain]
    have hp := ellZetaPrim_add_period hω₁ τ hz2 (0, 1)
    dsimp only at hp
    simpa using hp
  have hLegendre : regularWord γ₁ [ellFormInv k A B x_S] * regularWord γ₂ [ellFormX k A B x_S] -
      regularWord γ₂ [ellFormInv k A B x_S] * regularWord γ₁ [ellFormX k A B x_S] =
      2 * Real.pi * I := by
    rw [hγ₁_inv, hγ₂_inv, hγ₁_X, hγ₂_X]
    have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
    have hlam_mul : (ω₁ : ℂ) * scaleLam ω₁ = 2 * Real.pi * I := by
      unfold scaleLam
      exact mul_div_cancel₀ _ hω₁_ne
    calc (ω₁ : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) -
          (ω₁ : ℂ) * (τ : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ))
        = (ω₁ : ℂ) * scaleLam ω₁ := by ring
      _ = 2 * Real.pi * I := hlam_mul
  have hp_inv : regularWord p_S [ellFormInv k A B x_S] = (z_S : ℂ) := by
    dsimp only [p_S]
    rw [regularWord.cast, regularWord_map_ellFormInv ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ_p]
    dsimp only [u₂, u₃]; ring
  have hp_X : regularWord p_S [ellFormX k A B x_S] =
      ZE ω₁ q (z_S : ℂ) - (((y_2S - y_S) / (x_2S - x_S) : ℚ) : ℂ) -
        ellEtaScale ω₁ q * (z_S : ℂ) := by
    dsimp only [p_S]
    rw [regularWord.cast, regularWord_map_ellFormX ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ_p]
    dsimp only [u₂, u₃, ellZetaPrim]
    have h2p1 : 2 * (z_S : ℂ) + (z_S : ℂ) = 3 * (z_S : ℂ) := by ring
    have hX2_ne : XE ω₁ q (2 * (z_S : ℂ)) ≠ XE ω₁ q (z_S : ℂ) := by
      rw [hcoords_2S.1, hcoords_S.1]
      exact fun h ↦ hx2_ne (Rat.cast_injective h)
    have hch := ZE_chord_slope hω₁ τ hz2 hz1 (by rwa [h2p1]) hX2_ne
    dsimp only at hch
    rw [h2p1, hcoords_2S.1, hcoords_2S.2, hcoords_S.1, hcoords_S.2] at hch
    rw [hch]
    push_cast; ring
  have hloops : ∀ γ : πpath (pt2.extend ι) (pt2.extend ι),
      ∃ (m : ℤ × ℤ) (w_S : ℤ),
        (∃ δ : πpath u₂ (m +ᵥ u₂),
          (δ.map φ).cast hφ_u₂.symm ((hQ.apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans hφ_u₂).symm = γ) ∧
        regularWord γ [ellFormInv k A B x_S] =
          (m.1 : ℂ) * regularWord γ₁ [ellFormInv k A B x_S] +
            (m.2 : ℂ) * regularWord γ₂ [ellFormInv k A B x_S] ∧
        regularWord γ [ellFormX k A B x_S] =
          (m.1 : ℂ) * regularWord γ₁ [ellFormX k A B x_S] +
            (m.2 : ℂ) * regularWord γ₂ [ellFormX k A B x_S] ∧
        regularWord γ [ellFormThird k A B x_S y_S] =
          -2 * (regularWord p_S [ellFormX k A B x_S] + (((y_2S - y_S) / (x_2S - x_S) : ℚ) : ℂ)) *
            regularWord γ [ellFormInv k A B x_S] +
            2 * regularWord p_S [ellFormInv k A B x_S] *
              regularWord γ [ellFormX k A B x_S] +
            (w_S : ℂ) * (2 * Real.pi * I) := by
    intro γ
    let γ' : πpath (φ u₂) (φ u₂) := γ.cast hφ_u₂ hφ_u₂
    obtain ⟨m, w_S, ⟨δ, hδ⟩, hI1, hI2, hI3⟩ :=
      loop_periods_on_puncturedEllipticCover ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 hcoords_S.2 u₂ γ'
    have hδ_γ : (δ.map φ).cast hφ_u₂.symm
        ((hQ.apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans hφ_u₂).symm = γ := by
      have hcast_back : ∀ {x₀ x₁ : (puncturedEllipticCover k A B x_S).Pt ι}
          (η : πpath x₀ x₀) (he : x₁ = x₀),
          (η.cast he he).cast he.symm he.symm = η := by
        intro _ _ η he; subst he
        induction η using Path.Homotopic.Quotient.ind with
        | _ p => rfl
      have hc := congrArg (fun η : πpath (φ u₂) (φ u₂) ↦ η.cast hφ_u₂.symm hφ_u₂.symm) hδ
      rw [Path.Homotopic.Quotient.cast_cast] at hc
      exact hc.trans (hcast_back γ hφ_u₂)
    have hcw_inv : regularWord γ [ellFormInv k A B x_S] = regularWord γ' [ellFormInv k A B x_S] :=
      (regularWord.cast γ hφ_u₂ hφ_u₂ _).symm
    have hcw_X : regularWord γ [ellFormX k A B x_S] = regularWord γ' [ellFormX k A B x_S] :=
      (regularWord.cast γ hφ_u₂ hφ_u₂ _).symm
    have hcw_3 : regularWord γ [ellFormThird k A B x_S y_S] =
        regularWord γ' [ellFormThird k A B x_S y_S] :=
      (regularWord.cast γ hφ_u₂ hφ_u₂ _).symm
    refine ⟨m, w_S, ⟨δ, hδ_γ⟩, ?_, ?_, ?_⟩
    · rw [hcw_inv, hI1, hγ₁_inv, hγ₂_inv]
    · rw [hcw_X, hI2, hγ₁_X, hγ₂_X]
    · rw [hcw_3, hI3, hcw_inv, hI1, hcw_X, hI2, hp_inv, hp_X]
      ring
  -- Exponential square identity connecting `2 * I_S + 4 * ZE(z_S) * z_S` to `2 * log ‖ratio‖`:
  set ratio := psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (3 * (z_S : ℂ)) /
    psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (2 * (z_S : ℂ))
  have hpsi_p := psiTheta_eq_mul_cexp_regularWord_map_ellFormThird
    (k := k) ι hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 hcoords_S.2 δ_p
  dsimp only at hpsi_p
  have hp_3_cast : regularWord (δ_p.map φ) [ellFormThird k A B x_S y_S] =
      regularWord p_S [ellFormThird k A B x_S y_S] := by
    dsimp only [p_S]; rw [regularWord.cast]
  have hu_diff : u₃.1 - u₂.1 = (z_S : ℂ) := by dsimp only [u₂, u₃]; ring
  have hpsi_u2_ne : psiTheta ω₁ (q_r : ℂ) (z_S : ℂ) (2 * (z_S : ℂ)) ≠ 0 := by
    rw [← hq_eq]
    exact (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ hz1 hcoords_S.1 hcoords_S.2 hu₂_mem).1
  rw [hp_3_cast, hu_diff, hq_eq] at hpsi_p
  have hratio_cexp : ratio =
      cexp (regularWord p_S [ellFormThird k A B x_S y_S] +
        2 * ZE ω₁ (q_r : ℂ) (z_S : ℂ) * (z_S : ℂ)) := by
    dsimp only [ratio, u₂, u₃] at hpsi_p ⊢
    rw [div_eq_iff hpsi_u2_ne, mul_comm (cexp _)]
    exact hpsi_p
  have hratio_sq : ratio ^ 2 = cexp (2 * (Real.log ‖ratio‖ : ℂ)) := by
    have hre_eq : ratio = (ratio.re : ℂ) := Complex.ext rfl (by simp [hratio_im0])
    have hre_ne : ratio.re ≠ 0 := fun h0 ↦ hratio_ne0 (by rw [hre_eq, h0]; simp)
    have hnorm_eq : ‖ratio‖ = |ratio.re| :=
      (congrArg Norm.norm hre_eq).trans (Complex.norm_real ratio.re)
    have hreal_sq : ratio.re ^ 2 = Real.exp (2 * Real.log ‖ratio‖) := by
      rw [show (2 : ℝ) * Real.log ‖ratio‖ = Real.log ‖ratio‖ + Real.log ‖ratio‖ by ring,
        Real.exp_add, hnorm_eq, Real.exp_log (abs_pos.mpr hre_ne), ← sq, sq_abs]
    calc ratio ^ 2 = ((ratio.re ^ 2 : ℝ) : ℂ) := by rw [hre_eq]; push_cast; rfl
      _ = ((Real.exp (2 * Real.log ‖ratio‖) : ℝ) : ℂ) := by rw [hreal_sq]
      _ = cexp (2 * (Real.log ‖ratio‖ : ℂ)) := by
            rw [Complex.ofReal_exp]; push_cast; rfl
  have hexp_sq : cexp (2 * regularWord p_S [ellFormThird k A B x_S y_S] +
      4 * ZE ω₁ (q_r : ℂ) (z_S : ℂ) * (z_S : ℂ) -
      2 * (Real.log ‖ratio‖ : ℂ)) = 1 := by
    rw [Complex.exp_sub, ← hratio_sq, hratio_cexp, sq, ← Complex.exp_add]
    have heq_e : 2 * regularWord p_S [ellFormThird k A B x_S y_S] +
        4 * ZE ω₁ (q_r : ℂ) (z_S : ℂ) * (z_S : ℂ) =
        (regularWord p_S [ellFormThird k A B x_S y_S] +
          2 * ZE ω₁ (q_r : ℂ) (z_S : ℂ) * (z_S : ℂ)) +
        (regularWord p_S [ellFormThird k A B x_S y_S] +
          2 * ZE ω₁ (q_r : ℂ) (z_S : ℂ) * (z_S : ℂ)) := by ring
    rw [heq_e]
    exact div_self (Complex.exp_ne_zero _)
  obtain ⟨k_S, hk_S⟩ := Complex.exp_eq_one_iff.mp hexp_sq
  refine ⟨pt2, pt3, hz1, hcoords_S.1, u₂, u₃, hφ_u₂, hφ_u₃, rfl, rfl,
    γ₁, γ₂, p_S, k_S, ⟨δ_p, rfl⟩, hγ₁_inv, hγ₂_inv, hLegendre, hp_inv, hloops, ?_⟩
  have h4h_C : 4 * (neronTateHeight (shortWeierstrassCurve (A : ℚ) (B : ℚ)) S : ℂ) =
      (Real.log ‖ratio‖ : ℂ) + (Real.log ((heightRatFactor x_S y_S x_2S y_2S (shortDen A B S) : ℚ) : ℝ) : ℂ) := by
    exact_mod_cast h4h
  have hZE_q : ZE ω₁ q (z_S : ℂ) = ZE ω₁ (q_r : ℂ) (z_S : ℂ) := by dsimp [q]; rw [hq_eq]
  rw [hγ₁_inv, hγ₁_X, hp_inv, hp_X, hZE_q]
  have hq_eta : ellEtaScale ω₁ q = ellEtaScale ω₁ (q_r : ℂ) := by dsimp [q]; rw [hq_eq]
  rw [hq_eta]
  linear_combination (ω₁ : ℂ) * (2 * h4h_C - hk_S)

end ThirdKindLegendrePeriodIdentity

end TruthMines.MultiplicativeBsdRegulator

end
