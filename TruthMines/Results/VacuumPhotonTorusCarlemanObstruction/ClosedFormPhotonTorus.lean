/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.CarlemanSweepNoGo
public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.OpticalGaussianCurvature

/-!
# Infinite Closed-Form Rational 4D Pure-Vacuum Photon-Torus Family (`n ≥ 1`)

Proves **`Claim.closed_form_vacuum_photon_torus_family`** and discharges the `n = 1` closed-form
quasi-periodic zero-energy null geodesic hypothesis of
**`Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus`**:

1. By polynomial induction on `n : ℕ`, `u_n(x, y) = Re((x + i y)^n)` and
   `v_n(x, y) = Im((x + i y)^n)` are smooth (`C^∞`) harmonic polynomials satisfying the
   Cauchy–Riemann system, so `C_n(x, y) = |1 - w^n|² = (1 - u_n)² + v_n² > 0` on `unitDisk2`
   satisfies `C_n ΔC_n = |∇C_n|²` everywhere on `ℝ²`, while
   `X_n(x, y) = (1 - (x² + y²)^n) / C_n(x, y) = 2 (1 - u_n) / C_n(x, y) - 1 > 0` is harmonic on
   `unitDisk2`. Applying `satisfiesEinsteinVacuum4_brinkmann_unit` proves that `photonTorusMetric4 n`
   is a smooth 4D Lorentzian pure-vacuum (`Ric(g_n) = 0`) metric on `photonTorusDomain4` with
   commuting Killing fields `T = ∂₀`, `Z = ∂₁`, global temporal coordinate `t`
   (`g_n⁻¹(dt, dt) = -(X_n + 2) < -2`), and no `2π`-quotient closed causal curves.
2. For `r_n = (n + 1)^{-1 / (2 n)}`, the circle `θ ↦ (r_n cos θ, r_n sin θ)` in `unitDisk2` is a
   `2π`-periodic closed conformal geodesic of `E_n(x, y) = 1 - (x² + y²)^n`, `K_{E_n} > 0` on
   `unitDisk2 \ {(0, 0)}`, and `2π ∫_0^{r_n} K_{E_n}(r, 0) E_n(r, 0) r dr = 2π`.
3. Inverting the strictly increasing smooth diffeomorphism
   `S_n(θ) = (r_n / √E₀) ((1 + 1 / (n + 1)) θ - (2 r_n^n / n) sin(n θ))` (`E₀ = n / (n + 1)`) gives
   `θ_n = S_n⁻¹ ∈ C^∞(ℝ)` and an explicit global zero-energy 4D null geodesic
   `γ_n(s) = (s + r_n √E₀ θ_n(s), -r_n √E₀ θ_n(s), r_n cos(θ_n(s)), r_n sin(θ_n(s)))` permanently
   trapped on `|w|^{2 n} = 1 / (n + 1)` whose `n = 1` member closes in the `2π`-azimuthal quotient
   with `γ₁(s + 6π) = γ₁(s) + 8π e₀ - 2π e₁`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-! ### 1. Polynomial Cauchy–Riemann & Harmonic Calculus of `(x + i y)^n` -/

/-- Real part `u_n(x, y) = Re((x + i y)^n)` on `ℝ × ℝ`. -/
def holoPowRe2 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (((⟨p.1, p.2⟩ : ℂ) ^ n)).re

/-- Imaginary part `v_n(x, y) = Im((x + i y)^n)` on `ℝ × ℝ`. -/
def holoPowIm2 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (((⟨p.1, p.2⟩ : ℂ) ^ n)).im

lemma holoPowDenomSq2_eq_re_im (n : ℕ) (p : ℝ × ℝ) :
    holoPowDenomSq2 n p = (1 - holoPowRe2 n p) ^ 2 + (holoPowIm2 n p) ^ 2 := rfl

lemma holoPowRe2_zero (p : ℝ × ℝ) : holoPowRe2 0 p = 1 := by
  unfold holoPowRe2
  rw [pow_zero]
  rfl

lemma holoPowIm2_zero (p : ℝ × ℝ) : holoPowIm2 0 p = 0 := by
  unfold holoPowIm2
  rw [pow_zero]
  rfl

lemma holoPowRe2_succ (n : ℕ) (p : ℝ × ℝ) :
    holoPowRe2 (n + 1) p = holoPowRe2 n p * p.1 - holoPowIm2 n p * p.2 := by
  unfold holoPowRe2 holoPowIm2
  rw [pow_succ, Complex.mul_re]

lemma holoPowIm2_succ (n : ℕ) (p : ℝ × ℝ) :
    holoPowIm2 (n + 1) p = holoPowRe2 n p * p.2 + holoPowIm2 n p * p.1 := by
  unfold holoPowRe2 holoPowIm2
  rw [pow_succ, Complex.mul_im]

lemma holoPow_normSq_eq (n : ℕ) (p : ℝ × ℝ) :
    (holoPowRe2 n p) ^ 2 + (holoPowIm2 n p) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) ^ n := by
  induction n with
  | zero =>
    rw [holoPowRe2_zero, holoPowIm2_zero, pow_zero]
    norm_num
  | succ k ih =>
    rw [holoPowRe2_succ, holoPowIm2_succ, pow_succ (p.1 ^ 2 + p.2 ^ 2) k, ← ih]
    ring

lemma holoPow_polar_eq (n : ℕ) (r θ : ℝ) :
    holoPowRe2 n (r * Real.cos θ, r * Real.sin θ) = r ^ n * Real.cos ((n : ℝ) * θ) ∧
    holoPowIm2 n (r * Real.cos θ, r * Real.sin θ) = r ^ n * Real.sin ((n : ℝ) * θ) := by
  induction n with
  | zero =>
    rw [holoPowRe2_zero, holoPowIm2_zero, pow_zero, Nat.cast_zero, zero_mul,
      Real.cos_zero, Real.sin_zero]
    exact ⟨by ring, by ring⟩
  | succ k ih =>
    rw [holoPowRe2_succ, holoPowIm2_succ, ih.1, ih.2, pow_succ, Nat.cast_succ]
    have harg : ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ := by ring
    rw [harg, Real.cos_add, Real.sin_add]
    exact ⟨by ring, by ring⟩

lemma contDiff_holoPow (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (holoPowRe2 n) ∧ ContDiff ℝ (⊤ : ℕ∞) (holoPowIm2 n) := by
  induction n with
  | zero =>
    have hre : holoPowRe2 0 = fun _ => (1 : ℝ) := funext holoPowRe2_zero
    have him : holoPowIm2 0 = fun _ => (0 : ℝ) := funext holoPowIm2_zero
    rw [hre, him]
    exact ⟨contDiff_const, contDiff_const⟩
  | succ k ih =>
    have hre : holoPowRe2 (k + 1) =
        fun p : ℝ × ℝ => holoPowRe2 k p * p.1 - holoPowIm2 k p * p.2 :=
      funext (holoPowRe2_succ k)
    have him : holoPowIm2 (k + 1) =
        fun p : ℝ × ℝ => holoPowRe2 k p * p.2 + holoPowIm2 k p * p.1 :=
      funext (holoPowIm2_succ k)
    rw [hre, him]
    exact ⟨(ih.1.mul contDiff_fst).sub (ih.2.mul contDiff_snd),
      (ih.1.mul contDiff_snd).add (ih.2.mul contDiff_fst)⟩

lemma hasFDerivAt_holoPow :
    ∀ (n : ℕ) (p : ℝ × ℝ),
      HasFDerivAt (holoPowRe2 n)
        (((n : ℝ) * holoPowRe2 (n - 1) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-(n : ℝ) * holoPowIm2 (n - 1) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      HasFDerivAt (holoPowIm2 n)
        (((n : ℝ) * holoPowIm2 (n - 1) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         ((n : ℝ) * holoPowRe2 (n - 1) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p
  | 0, p => by
    have hre : holoPowRe2 0 = fun _ => (1 : ℝ) := funext holoPowRe2_zero
    have him : holoPowIm2 0 = fun _ => (0 : ℝ) := funext holoPowIm2_zero
    constructor
    · rw [hre]
      refine (hasFDerivAt_const (1 : ℝ) p).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [Nat.cast_zero, zero_mul, neg_zero, zero_smul, add_zero, _root_.zero_apply]
    · rw [him]
      refine (hasFDerivAt_const (0 : ℝ) p).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, _root_.zero_apply]
  | 1, p => by
    have hre : holoPowRe2 1 = Prod.fst := by
      funext q
      rw [holoPowRe2_succ 0 q, holoPowRe2_zero, holoPowIm2_zero]
      ring
    have him : holoPowIm2 1 = Prod.snd := by
      funext q
      rw [holoPowIm2_succ 0 q, holoPowRe2_zero, holoPowIm2_zero]
      ring
    constructor
    · rw [hre]
      refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      simp only [Nat.sub_self, holoPowRe2_zero, holoPowIm2_zero, Nat.cast_one, mul_one, mul_zero,
        one_smul, zero_smul, add_zero]
    · rw [him]
      refine (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      simp only [Nat.sub_self, holoPowRe2_zero, holoPowIm2_zero, Nat.cast_one, mul_one, mul_zero,
        one_smul, zero_smul, zero_add]
  | m + 2, p => by
    obtain ⟨ih_re, ih_im⟩ := hasFDerivAt_holoPow (m + 1) p
    have hre_fn : holoPowRe2 (m + 2) =
        fun q : ℝ × ℝ => holoPowRe2 (m + 1) q * q.1 - holoPowIm2 (m + 1) q * q.2 :=
      funext (holoPowRe2_succ (m + 1))
    have him_fn : holoPowIm2 (m + 2) =
        fun q : ℝ × ℝ => holoPowRe2 (m + 1) q * q.2 + holoPowIm2 (m + 1) q * q.1 :=
      funext (holoPowIm2_succ (m + 1))
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    constructor
    · rw [hre_fn]
      have hfd_re : HasFDerivAt
          (fun q : ℝ × ℝ => holoPowRe2 (m + 1) q * q.1 - holoPowIm2 (m + 1) q * q.2) _ p :=
        (ih_re.fun_mul hf1).fun_sub (ih_im.fun_mul hf2)
      change HasFDerivAt
        (fun q : ℝ × ℝ => holoPowRe2 (m + 1) q * q.1 - holoPowIm2 (m + 1) q * q.2)
        ((((m + 2 : ℕ) : ℝ) * holoPowRe2 (m + 1) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-((m + 2 : ℕ) : ℝ) * holoPowIm2 (m + 1) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p
      refine hfd_re.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Nat.add_sub_cancel]
      rw [holoPowRe2_succ m p, holoPowIm2_succ m p]
      push_cast
      ring
    · rw [him_fn]
      have hfd_im : HasFDerivAt
          (fun q : ℝ × ℝ => holoPowRe2 (m + 1) q * q.2 + holoPowIm2 (m + 1) q * q.1) _ p :=
        (ih_re.fun_mul hf2).fun_add (ih_im.fun_mul hf1)
      change HasFDerivAt
        (fun q : ℝ × ℝ => holoPowRe2 (m + 1) q * q.2 + holoPowIm2 (m + 1) q * q.1)
        ((((m + 2 : ℕ) : ℝ) * holoPowIm2 (m + 1) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (((m + 2 : ℕ) : ℝ) * holoPowRe2 (m + 1) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p
      refine hfd_im.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Nat.add_sub_cancel]
      rw [holoPowRe2_succ m p, holoPowIm2_succ m p]
      push_cast
      ring

lemma pderiv2_holoPow (n : ℕ) (p : ℝ × ℝ) :
    pderiv2_1 (holoPowRe2 n) p = (n : ℝ) * holoPowRe2 (n - 1) p ∧
    pderiv2_2 (holoPowRe2 n) p = -(n : ℝ) * holoPowIm2 (n - 1) p ∧
    pderiv2_1 (holoPowIm2 n) p = (n : ℝ) * holoPowIm2 (n - 1) p ∧
    pderiv2_2 (holoPowIm2 n) p = (n : ℝ) * holoPowRe2 (n - 1) p := by
  obtain ⟨hre, him⟩ := hasFDerivAt_holoPow n p
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pderiv2_1; rw [hre.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
  · unfold pderiv2_2; rw [hre.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add]
  · unfold pderiv2_1; rw [him.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
  · unfold pderiv2_2; rw [him.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add]

lemma cauchyRiemann_and_harmonic_holoPow (n : ℕ) (p : ℝ × ℝ) :
    pderiv2_1 (holoPowRe2 n) p = pderiv2_2 (holoPowIm2 n) p ∧
    pderiv2_2 (holoPowRe2 n) p = -pderiv2_1 (holoPowIm2 n) p ∧
    pderiv2_1 (pderiv2_1 (holoPowRe2 n)) p + pderiv2_2 (pderiv2_2 (holoPowRe2 n)) p = 0 ∧
    pderiv2_1 (pderiv2_1 (holoPowIm2 n)) p + pderiv2_2 (pderiv2_2 (holoPowIm2 n)) p = 0 := by
  have h1 := pderiv2_holoPow n p
  have hre1 : pderiv2_1 (holoPowRe2 n) = fun q => (n : ℝ) * holoPowRe2 (n - 1) q :=
    funext fun q => (pderiv2_holoPow n q).1
  have hre2 : pderiv2_2 (holoPowRe2 n) = fun q => -(n : ℝ) * holoPowIm2 (n - 1) q :=
    funext fun q => (pderiv2_holoPow n q).2.1
  have him1 : pderiv2_1 (holoPowIm2 n) = fun q => (n : ℝ) * holoPowIm2 (n - 1) q :=
    funext fun q => (pderiv2_holoPow n q).2.2.1
  have him2 : pderiv2_2 (holoPowIm2 n) = fun q => (n : ℝ) * holoPowRe2 (n - 1) q :=
    funext fun q => (pderiv2_holoPow n q).2.2.2
  have hm := pderiv2_holoPow (n - 1) p
  refine ⟨by linarith [h1.1, h1.2.2.2], by linarith [h1.2.1, h1.2.2.1], ?_, ?_⟩
  · rw [hre1, hre2, (pderiv2_const_mul (n : ℝ) (holoPowRe2 (n - 1)) p).1,
      (pderiv2_const_mul (-(n : ℝ)) (holoPowIm2 (n - 1)) p).2, hm.1, hm.2.2.2]
    ring
  · rw [him1, him2, (pderiv2_const_mul (n : ℝ) (holoPowIm2 (n - 1)) p).1,
      (pderiv2_const_mul (n : ℝ) (holoPowRe2 (n - 1)) p).2, hm.2.2.1, hm.2.1]
    ring

/-! ### 2. Pure Vacuum (`Ric = 0`), Killing Fields, and Causality of `photonTorusMetric4 n` -/

lemma holoPowDenomSq2_and_norm_pos_on_unitDisk2 {n : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ}
    (hp : p ∈ unitDisk2) :
    0 < photonTorusOpticalFactor2 n p ∧
    0 < holoPowDenomSq2 n p ∧
    0 < photonTorusNorm2 n p := by
  have hr_lt : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  have hr_nonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)
  have hpow_lt : (p.1 ^ 2 + p.2 ^ 2) ^ n < 1 :=
    pow_lt_one₀ hr_nonneg hr_lt (by omega)
  have hE_pos : 0 < photonTorusOpticalFactor2 n p := by
    unfold photonTorusOpticalFactor2; linarith
  have hre_sq : (holoPowRe2 n p) ^ 2 < 1 := by
    have hsum := holoPow_normSq_eq n p
    nlinarith [sq_nonneg (holoPowIm2 n p)]
  have hre_lt : holoPowRe2 n p < 1 := by
    by_contra hge
    have h1 : 1 ≤ holoPowRe2 n p := le_of_not_gt hge
    nlinarith
  have hC_pos : 0 < holoPowDenomSq2 n p := by
    rw [holoPowDenomSq2_eq_re_im]
    have hsub : 0 < 1 - holoPowRe2 n p := by linarith
    nlinarith [sq_pos_of_pos hsub, sq_nonneg (holoPowIm2 n p)]
  refine ⟨hE_pos, hC_pos, ?_⟩
  unfold photonTorusNorm2
  exact div_pos hE_pos hC_pos

lemma contDiff_holoPowDenomSq2 (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (holoPowDenomSq2 n) := by
  have hfn : holoPowDenomSq2 n =
      fun p : ℝ × ℝ => (1 - holoPowRe2 n p) ^ 2 + (holoPowIm2 n p) ^ 2 :=
    funext (holoPowDenomSq2_eq_re_im n)
  rw [hfn]
  obtain ⟨hre, him⟩ := contDiff_holoPow n
  exact ((contDiff_const.sub hre).pow 2).add (him.pow 2)

lemma contDiffOn_photonTorusNorm2 {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (photonTorusNorm2 n) unitDisk2 := by
  unfold photonTorusNorm2
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - (p.1 ^ 2 + p.2 ^ 2) ^ n) :=
    contDiff_const.sub (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow n)
  exact hnum.contDiffOn.div (contDiff_holoPowDenomSq2 n).contDiffOn fun p hp =>
    (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hp).2.1.ne'

private lemma pderiv2_const (c : ℝ) (p : ℝ × ℝ) :
    pderiv2_1 (fun _ : ℝ × ℝ => c) p = 0 ∧
    pderiv2_2 (fun _ : ℝ × ℝ => c) p = 0 := by
  unfold pderiv2_1 pderiv2_2
  rw [(hasFDerivAt_const c p).fderiv]
  exact ⟨rfl, rfl⟩

private lemma pderiv2_holoPowDenomSq2 (n : ℕ) (p : ℝ × ℝ) :
    let U := fun q : ℝ × ℝ => 1 - holoPowRe2 n q
    let V := holoPowIm2 n
    pderiv2_1 (holoPowDenomSq2 n) p =
      -2 * U p * pderiv2_1 (holoPowRe2 n) p + 2 * V p * pderiv2_1 V p ∧
    pderiv2_2 (holoPowDenomSq2 n) p =
      -2 * U p * pderiv2_2 (holoPowRe2 n) p + 2 * V p * pderiv2_2 V p := by
  intro U V
  obtain ⟨hre, him⟩ := hasFDerivAt_holoPow n p
  have hU : HasFDerivAt U (-fderiv ℝ (holoPowRe2 n) p) p := by
    have hc := (hasFDerivAt_const (1 : ℝ) p).fun_sub hre.differentiableAt.hasFDerivAt
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change (0 : ℝ) - (fderiv ℝ (holoPowRe2 n) p) v = -((fderiv ℝ (holoPowRe2 n) p) v)
    exact zero_sub _
  have hV : HasFDerivAt V (fderiv ℝ (holoPowIm2 n) p) p :=
    him.differentiableAt.hasFDerivAt
  have hfn : holoPowDenomSq2 n = fun q : ℝ × ℝ => U q * U q + V q * V q := by
    funext q; rw [holoPowDenomSq2_eq_re_im]; dsimp only [U, V]; ring
  have hfd := (hU.fun_mul hU).fun_add (hV.fun_mul hV)
  constructor
  · unfold pderiv2_1; rw [hfn, hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul]
    dsimp only [V]
    ring
  · unfold pderiv2_2; rw [hfn, hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul]
    dsimp only [V]
    ring

lemma logHarmonic_holoPowDenomSq2 (n : ℕ) (p : ℝ × ℝ) :
    holoPowDenomSq2 n p * laplacian2 (holoPowDenomSq2 n) p =
      gradSq2 (holoPowDenomSq2 n) p := by
  let U : ℝ × ℝ → ℝ := fun q => 1 - holoPowRe2 n q
  let V : ℝ × ℝ → ℝ := holoPowIm2 n
  have hC1 : pderiv2_1 (holoPowDenomSq2 n) =
      fun q => (-2 * U q) * pderiv2_1 (holoPowRe2 n) q + (2 * V q) * pderiv2_1 V q := by
    funext q; have h := (pderiv2_holoPowDenomSq2 n q).1; dsimp only at h; linarith
  have hC2 : pderiv2_2 (holoPowDenomSq2 n) =
      fun q => (-2 * U q) * pderiv2_2 (holoPowRe2 n) q + (2 * V q) * pderiv2_2 V q := by
    funext q; have h := (pderiv2_holoPowDenomSq2 n q).2; dsimp only at h; linarith
  obtain ⟨hre_cd, him_cd⟩ := contDiff_holoPow n
  have hd_re := (hre_cd.contDiffAt (x := p)).differentiableAt (by simp)
  have hd_im := (him_cd.contDiffAt (x := p)).differentiableAt (by simp)
  have hd_re_p := differentiableAt_pderiv2_of_contDiffAt2
    ((hre_cd.contDiffAt (x := p)).of_le (by simp))
  have hd_im_p := differentiableAt_pderiv2_of_contDiffAt2
    ((him_cd.contDiffAt (x := p)).of_le (by simp))
  have hd_m2U : HasFDerivAt (fun q => -2 * U q) (2 • fderiv ℝ (holoPowRe2 n) p) p := by
    have hc := ((hasFDerivAt_const (1 : ℝ) p).fun_sub hd_re.hasFDerivAt).const_mul (-2 : ℝ)
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.zero_apply, smul_eq_mul]
    ring
  have hd_2V : HasFDerivAt (fun q => 2 * V q) ((2 : ℝ) • fderiv ℝ (holoPowIm2 n) p) p :=
    hd_im.hasFDerivAt.const_mul (2 : ℝ)
  have hC11 :
      pderiv2_1 (pderiv2_1 (holoPowDenomSq2 n)) p =
        2 * (pderiv2_1 (holoPowRe2 n) p) ^ 2 - 2 * U p * pderiv2_1 (pderiv2_1 (holoPowRe2 n)) p +
          2 * (pderiv2_1 V p) ^ 2 + 2 * V p * pderiv2_1 (pderiv2_1 V) p := by
    change fderiv ℝ (pderiv2_1 (holoPowDenomSq2 n)) p (1, 0) = _
    rw [hC1]
    dsimp only [V]
    have hfd := (hd_m2U.fun_mul hd_re_p.1.hasFDerivAt).fun_add (hd_2V.fun_mul hd_im_p.1.hasFDerivAt)
    change fderiv ℝ (fun q => (-2 * U q) * pderiv2_1 (holoPowRe2 n) q +
      (2 * holoPowIm2 n q) * pderiv2_1 (holoPowIm2 n) q) p (1, 0) = _
    rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    unfold pderiv2_1
    ring
  have hC22 :
      pderiv2_2 (pderiv2_2 (holoPowDenomSq2 n)) p =
        2 * (pderiv2_2 (holoPowRe2 n) p) ^ 2 - 2 * U p * pderiv2_2 (pderiv2_2 (holoPowRe2 n)) p +
          2 * (pderiv2_2 V p) ^ 2 + 2 * V p * pderiv2_2 (pderiv2_2 V) p := by
    change fderiv ℝ (pderiv2_2 (holoPowDenomSq2 n)) p (0, 1) = _
    rw [hC2]
    dsimp only [V]
    have hfd := (hd_m2U.fun_mul hd_re_p.2.hasFDerivAt).fun_add (hd_2V.fun_mul hd_im_p.2.hasFDerivAt)
    change fderiv ℝ (fun q => (-2 * U q) * pderiv2_2 (holoPowRe2 n) q +
      (2 * holoPowIm2 n q) * pderiv2_2 (holoPowIm2 n) q) p (0, 1) = _
    rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    unfold pderiv2_2
    ring
  obtain ⟨hcr1, hcr2, hharm_re, hharm_im⟩ := cauchyRiemann_and_harmonic_holoPow n p
  have hre22 : pderiv2_2 (pderiv2_2 (holoPowRe2 n)) p =
      -pderiv2_1 (pderiv2_1 (holoPowRe2 n)) p := by linarith
  have him22 : pderiv2_2 (pderiv2_2 V) p = -pderiv2_1 (pderiv2_1 V) p := by
    dsimp only [V]; linarith
  unfold laplacian2 gradSq2
  rw [holoPowDenomSq2_eq_re_im, hC11, hC22,
    (pderiv2_holoPowDenomSq2 n p).1, (pderiv2_holoPowDenomSq2 n p).2]
  dsimp only [U, V] at hcr1 hcr2 hre22 him22 ⊢
  rw [hcr1, hcr2, hre22, him22]
  ring

lemma harmonic_photonTorusNorm2 {n : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ} (hp : p ∈ unitDisk2) :
    laplacian2 (photonTorusNorm2 n) p = 0 := by
  let U : ℝ × ℝ → ℝ := fun q => 1 - holoPowRe2 n q
  let V : ℝ × ℝ → ℝ := holoPowIm2 n
  let C : ℝ × ℝ → ℝ := holoPowDenomSq2 n
  have hCp_pos : 0 < C p := (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hp).2.1
  have hX_eq : ∀ q ∈ unitDisk2, photonTorusNorm2 n q = 2 * U q / C q - 1 := by
    intro q hq
    have hCq_ne : C q ≠ 0 := (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hq).2.1.ne'
    unfold photonTorusNorm2
    rw [← holoPow_normSq_eq n q]
    dsimp only [C, U] at hCq_ne ⊢
    rw [div_sub_one hCq_ne]
    congr 1
    rw [holoPowDenomSq2_eq_re_im]
    ring
  obtain ⟨hre_cd, _⟩ := contDiff_holoPow n
  have hC_cd := contDiff_holoPowDenomSq2 n
  have h2U_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q => 2 * U q) :=
    contDiff_const.mul (contDiff_const.sub hre_cd)
  have hQ_ev : photonTorusNorm2 n =ᶠ[nhds p] fun q => 2 * U q / C q + (-1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_unitDisk2.mem_nhds hp) fun q hq => by
      rw [hX_eq q hq]; ring
  have hQ_cd : ContDiffOn ℝ 2 (fun q => 2 * U q / C q) unitDisk2 :=
    ((h2U_cd.contDiffOn.of_le (by simp)).div (hC_cd.contDiffOn.of_le (by simp)) fun q hq =>
      (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hq).2.1.ne')
  rw [laplacian2_eventuallyEq hQ_ev,
    laplacian2_add_on isOpen_unitDisk2 hQ_cd contDiffOn_const hp]
  have hconst0 : laplacian2 (fun _ : ℝ × ℝ => (-1 : ℝ)) p = 0 := by
    unfold laplacian2
    have h1 : pderiv2_1 (fun _ : ℝ × ℝ => (-1 : ℝ)) = fun _ => 0 :=
      funext fun q => (pderiv2_const (-1 : ℝ) q).1
    have h2 : pderiv2_2 (fun _ : ℝ × ℝ => (-1 : ℝ)) = fun _ => 0 :=
      funext fun q => (pderiv2_const (-1 : ℝ) q).2
    rw [h1, h2, (pderiv2_const 0 p).1, (pderiv2_const 0 p).2, add_zero]
  rw [hconst0, add_zero]
  let N1 : ℝ × ℝ → ℝ := fun q => pderiv2_1 (fun r => 2 * U r) q * C q - (2 * U q) * pderiv2_1 C q
  let N2 : ℝ × ℝ → ℝ := fun q => pderiv2_2 (fun r => 2 * U r) q * C q - (2 * U q) * pderiv2_2 C q
  let D2 : ℝ × ℝ → ℝ := fun q => (C q) ^ 2
  have hQ1_ev : pderiv2_1 (fun q => 2 * U q / C q) =ᶠ[nhds p] fun q => N1 q / D2 q :=
    Filter.eventually_of_mem (isOpen_unitDisk2.mem_nhds hp) fun q hq => by
      have hdN := (h2U_cd.contDiffAt (x := q)).differentiableAt (by simp)
      have hdC := (hC_cd.contDiffAt (x := q)).differentiableAt (by simp)
      have hCq_ne := (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hq).2.1.ne'
      unfold pderiv2_1
      exact fderiv_div_real_apply hdN hdC hCq_ne (1, 0)
  have hQ2_ev : pderiv2_2 (fun q => 2 * U q / C q) =ᶠ[nhds p] fun q => N2 q / D2 q :=
    Filter.eventually_of_mem (isOpen_unitDisk2.mem_nhds hp) fun q hq => by
      have hdN := (h2U_cd.contDiffAt (x := q)).differentiableAt (by simp)
      have hdC := (hC_cd.contDiffAt (x := q)).differentiableAt (by simp)
      have hCq_ne := (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hq).2.1.ne'
      unfold pderiv2_2
      exact fderiv_div_real_apply hdN hdC hCq_ne (0, 1)
  have hd_2U := (h2U_cd.contDiffAt (x := p)).differentiableAt (by simp)
  have hd_2Up := differentiableAt_pderiv2_of_contDiffAt2
    ((h2U_cd.contDiffAt (x := p)).of_le (by simp))
  have hd_C := (hC_cd.contDiffAt (x := p)).differentiableAt (by simp)
  have hd_Cp := differentiableAt_pderiv2_of_contDiffAt2
    ((hC_cd.contDiffAt (x := p)).of_le (by simp))
  have hd_N1 : DifferentiableAt ℝ N1 p :=
    (hd_2Up.1.fun_mul hd_C).fun_sub (hd_2U.fun_mul hd_Cp.1)
  have hd_N2 : DifferentiableAt ℝ N2 p :=
    (hd_2Up.2.fun_mul hd_C).fun_sub (hd_2U.fun_mul hd_Cp.2)
  have hD2_fn : D2 = fun q => C q * C q := by funext q; dsimp only [D2]; ring
  have hd_D2 : DifferentiableAt ℝ D2 p := by rw [hD2_fn]; exact hd_C.fun_mul hd_C
  have hD2_ne : D2 p ≠ 0 := pow_ne_zero 2 hCp_pos.ne'
  have hQ11 : pderiv2_1 (pderiv2_1 (fun q => 2 * U q / C q)) p =
      (pderiv2_1 N1 p * D2 p - N1 p * pderiv2_1 D2 p) / (D2 p) ^ 2 := by
    change fderiv ℝ (pderiv2_1 (fun q => 2 * U q / C q)) p (1, 0) = _
    rw [hQ1_ev.fderiv_eq, fderiv_div_real_apply hd_N1 hd_D2 hD2_ne (1, 0)]
    rfl
  have hQ22 : pderiv2_2 (pderiv2_2 (fun q => 2 * U q / C q)) p =
      (pderiv2_2 N2 p * D2 p - N2 p * pderiv2_2 D2 p) / (D2 p) ^ 2 := by
    change fderiv ℝ (pderiv2_2 (fun q => 2 * U q / C q)) p (0, 1) = _
    rw [hQ2_ev.fderiv_eq, fderiv_div_real_apply hd_N2 hd_D2 hD2_ne (0, 1)]
    rfl
  have h2U_fn : (fun r => 2 * U r) = fun r => 2 + (-2 : ℝ) * holoPowRe2 n r := by
    funext r; dsimp only [U]; ring
  have hp_2U1 : pderiv2_1 (fun r => 2 * U r) = fun q => (-2 : ℝ) * pderiv2_1 (holoPowRe2 n) q := by
    funext q; rw [h2U_fn]
    unfold pderiv2_1
    have hqd := (hre_cd.contDiffAt (x := q)).differentiableAt (by simp)
    rw [((hasFDerivAt_const (2 : ℝ) q).fun_add (hqd.hasFDerivAt.const_mul (-2 : ℝ))).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul]
    ring
  have hp_2U2 : pderiv2_2 (fun r => 2 * U r) = fun q => (-2 : ℝ) * pderiv2_2 (holoPowRe2 n) q := by
    funext q; rw [h2U_fn]
    unfold pderiv2_2
    have hqd := (hre_cd.contDiffAt (x := q)).differentiableAt (by simp)
    rw [((hasFDerivAt_const (2 : ℝ) q).fun_add (hqd.hasFDerivAt.const_mul (-2 : ℝ))).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul]
    ring
  have hN1_1 : pderiv2_1 N1 p =
      pderiv2_1 (pderiv2_1 (fun r => 2 * U r)) p * C p -
        (2 * U p) * pderiv2_1 (pderiv2_1 C) p := by
    change fderiv ℝ N1 p (1, 0) = _
    dsimp only [N1, C] at hd_C hd_Cp ⊢
    rw [((hd_2Up.1.hasFDerivAt.fun_mul hd_C.hasFDerivAt).fun_sub
      (hd_2U.hasFDerivAt.fun_mul hd_Cp.1.hasFDerivAt)).fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    unfold pderiv2_1
    ring
  have hN2_2 : pderiv2_2 N2 p =
      pderiv2_2 (pderiv2_2 (fun r => 2 * U r)) p * C p -
        (2 * U p) * pderiv2_2 (pderiv2_2 C) p := by
    change fderiv ℝ N2 p (0, 1) = _
    dsimp only [N2, C] at hd_C hd_Cp ⊢
    rw [((hd_2Up.2.hasFDerivAt.fun_mul hd_C.hasFDerivAt).fun_sub
      (hd_2U.hasFDerivAt.fun_mul hd_Cp.2.hasFDerivAt)).fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    unfold pderiv2_2
    ring
  have hD2_1 : pderiv2_1 D2 p = 2 * C p * pderiv2_1 C p := by
    rw [hD2_fn]; unfold pderiv2_1
    rw [(hd_C.hasFDerivAt.fun_mul hd_C.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
  have hD2_2 : pderiv2_2 D2 p = 2 * C p * pderiv2_2 C p := by
    rw [hD2_fn]; unfold pderiv2_2
    rw [(hd_C.hasFDerivAt.fun_mul hd_C.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
  obtain ⟨hcr1, hcr2, hharm_re, -⟩ := cauchyRiemann_and_harmonic_holoPow n p
  have hC_lap_eq : pderiv2_1 (pderiv2_1 C) p + pderiv2_2 (pderiv2_2 C) p =
      ((pderiv2_1 C p) ^ 2 + (pderiv2_2 C p) ^ 2) / C p := by
    rw [eq_div_iff hCp_pos.ne', mul_comm]
    exact logHarmonic_holoPowDenomSq2 n p
  have hC_22 : pderiv2_2 (pderiv2_2 C) p =
      ((pderiv2_1 C p) ^ 2 + (pderiv2_2 C p) ^ 2) / C p - pderiv2_1 (pderiv2_1 C) p := by
    linarith [hC_lap_eq]
  have h2U_11 : pderiv2_1 (pderiv2_1 (fun r => 2 * U r)) p =
      (-2 : ℝ) * pderiv2_1 (pderiv2_1 (holoPowRe2 n)) p := by
    rw [hp_2U1]; exact (pderiv2_const_mul (-2 : ℝ) (pderiv2_1 (holoPowRe2 n)) p).1
  have h2U_22 : pderiv2_2 (pderiv2_2 (fun r => 2 * U r)) p =
      (2 : ℝ) * pderiv2_1 (pderiv2_1 (holoPowRe2 n)) p := by
    rw [hp_2U2, (pderiv2_const_mul (-2 : ℝ) (pderiv2_2 (holoPowRe2 n)) p).2]
    linarith [hharm_re]
  unfold laplacian2
  rw [hQ11, hQ22, hN1_1, hN2_2, hD2_1, hD2_2]
  dsimp only [N1, N2, D2]
  rw [h2U_11, h2U_22, hC_22,
    congr_fun hp_2U1 p, congr_fun hp_2U2 p]
  have hC1_val := (pderiv2_holoPowDenomSq2 n p).1
  have hC2_val := (pderiv2_holoPowDenomSq2 n p).2
  dsimp only [C] at hC_22 hCp_pos ⊢
  field_simp [hCp_pos.ne']
  rw [hC1_val, hC2_val, holoPowDenomSq2_eq_re_im n p]
  dsimp only [U, V] at hcr1 hcr2 ⊢
  rw [hcr1, hcr2]
  ring

theorem satisfiesEinsteinVacuum4_photonTorusMetric4 {n : ℕ} (hn : 1 ≤ n) :
    SatisfiesEinsteinVacuum4 (photonTorusMetric4 n) photonTorusDomain4 := by
  exact satisfiesEinsteinVacuum4_brinkmann_unit isOpen_unitDisk2
    (contDiffOn_photonTorusNorm2 hn)
    (contDiff_holoPowDenomSq2 n).contDiffOn
    (fun p hp => (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hp).2.1)
    (fun p hp => harmonic_photonTorusNorm2 hn hp)
    (fun p _ => logHarmonic_holoPowDenomSq2 n p)

/-! ### 3. Closed Optical Geodesic Circle, Positive Gaussian Curvature, and Gauss–Bonnet `2π` -/

/-- Photon-circle radius `r_n = (n + 1)^{-1 / (2 n)}` in `unitDisk2`. -/
def photonTorusRadius (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ))))

lemma photonTorusRadius_props {n : ℕ} (hn : 1 ≤ n) :
    0 < photonTorusRadius n ∧
    (photonTorusRadius n) ^ (2 * n) = 1 / ((n : ℝ) + 1) ∧
    ((photonTorusRadius n) ^ n) ^ 2 = 1 / ((n : ℝ) + 1) ∧
    (photonTorusRadius n) ^ n < 1 ∧
    (photonTorusRadius n) ^ 2 < 1 ∧
    photonTorusRadius n < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hr_pos : 0 < photonTorusRadius n := Real.rpow_pos_of_pos hn1_pos _
  have hr_2n : (photonTorusRadius n) ^ (2 * n) = 1 / ((n : ℝ) + 1) := by
    unfold photonTorusRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
    have hexp : -(1 / (2 * (n : ℝ))) * ((2 * n : ℕ) : ℝ) = -1 := by
      push_cast
      field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_neg_one, one_div]
  have hr_n_sq : ((photonTorusRadius n) ^ n) ^ 2 = 1 / ((n : ℝ) + 1) := by
    rw [← pow_mul, mul_comm, hr_2n]
  have hinv_lt : 1 / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one hn1_pos]; linarith
  have hr_n_lt : (photonTorusRadius n) ^ n < 1 := by
    by_contra hge
    have h1 : 1 ≤ (photonTorusRadius n) ^ n := le_of_not_gt hge
    nlinarith
  have hr_sq_lt : (photonTorusRadius n) ^ 2 < 1 := by
    by_contra hge
    have h1 : 1 ≤ (photonTorusRadius n) ^ 2 := le_of_not_gt hge
    have hpow : 1 ≤ ((photonTorusRadius n) ^ 2) ^ n := one_le_pow₀ h1
    rw [← pow_mul, hr_2n] at hpow
    linarith
  have hr_lt : photonTorusRadius n < 1 := by
    by_contra hge
    have h1 : 1 ≤ photonTorusRadius n := le_of_not_gt hge
    nlinarith
  exact ⟨hr_pos, hr_2n, hr_n_sq, hr_n_lt, hr_sq_lt, hr_lt⟩

private lemma hasFDerivAt_radSqPow (m : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) ^ m)
      ((2 * (m : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (m - 1) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (m : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (m - 1) * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hd := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.coe_fst', _root_.smul_apply, smul_eq_mul]
    ring
  have hs2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hd := (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.coe_snd', _root_.smul_apply, smul_eq_mul]
    ring
  have hc := (hasDerivAt_pow m (p.1 ^ 2 + p.2 ^ 2)).comp_hasFDerivAt p (hf2.fun_add hs2)
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

lemma hasFDerivAt_photonTorusOpticalFactor2 (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (photonTorusOpticalFactor2 n)
      ((-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  unfold photonTorusOpticalFactor2
  have hc := (hasFDerivAt_const (1 : ℝ) p).fun_sub (hasFDerivAt_radSqPow n p)
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    _root_.zero_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

lemma pderiv2_photonTorusOpticalFactor2 (n : ℕ) (p : ℝ × ℝ) :
    pderiv2_1 (photonTorusOpticalFactor2 n) p =
      -2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.1 ∧
    pderiv2_2 (photonTorusOpticalFactor2 n) p =
      -2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.2 := by
  have hfd := hasFDerivAt_photonTorusOpticalFactor2 n p
  constructor
  · unfold pderiv2_1; rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
  · unfold pderiv2_2; rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add]

lemma laplacian2_photonTorusOpticalFactor2 {n : ℕ} (hn : 1 ≤ n) (p : ℝ × ℝ) :
    laplacian2 (photonTorusOpticalFactor2 n) p =
      -4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) := by
  have h1_fn : pderiv2_1 (photonTorusOpticalFactor2 n) =
      fun q : ℝ × ℝ => (-2 * (n : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ (n - 1)) * q.1 := by
    funext q; rw [(pderiv2_photonTorusOpticalFactor2 n q).1]
  have h2_fn : pderiv2_2 (photonTorusOpticalFactor2 n) =
      fun q : ℝ × ℝ => (-2 * (n : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ (n - 1)) * q.2 := by
    funext q; rw [(pderiv2_photonTorusOpticalFactor2 n q).2]
  have hrad := (hasFDerivAt_radSqPow (n - 1) p).const_mul (-2 * (n : ℝ))
  have h11 : pderiv2_1 (pderiv2_1 (photonTorusOpticalFactor2 n)) p =
      (-2 * (n : ℝ)) * (2 * ((n - 1 : ℕ) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1 - 1) * p.1) * p.1 +
        (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)) := by
    rw [h1_fn]; unfold pderiv2_1
    have hfd := hrad.fun_mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    change fderiv ℝ (fun q : ℝ × ℝ =>
      (-2 * (n : ℝ)) * (q.1 ^ 2 + q.2 ^ 2) ^ (n - 1) *
        (ContinuousLinearMap.fst ℝ ℝ ℝ) q) p (1, 0) = _
    rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  have h22 : pderiv2_2 (pderiv2_2 (photonTorusOpticalFactor2 n)) p =
      (-2 * (n : ℝ)) * (2 * ((n - 1 : ℕ) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1 - 1) * p.2) * p.2 +
        (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)) := by
    rw [h2_fn]; unfold pderiv2_2
    have hfd := hrad.fun_mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    change fderiv ℝ (fun q : ℝ × ℝ =>
      (-2 * (n : ℝ)) * (q.1 ^ 2 + q.2 ^ 2) ^ (n - 1) *
        (ContinuousLinearMap.snd ℝ ℝ ℝ) q) p (0, 1) = _
    rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add]
    ring
  unfold laplacian2
  rw [h11, h22]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one, pow_zero]
    ring
  · have hm : 1 ≤ n - 1 := by omega
    have hpow : (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1 - 1) * (p.1 ^ 2 + p.2 ^ 2) =
        (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    calc (-2 * (n : ℝ)) * (2 * ((n - 1 : ℕ) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1 - 1) * p.1) * p.1 +
          (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)) +
          ((-2 * (n : ℝ)) * (2 * ((n - 1 : ℕ) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1 - 1) * p.2) * p.2 +
            (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)))
        = -4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
            ((p.1 ^ 2 + p.2 ^ 2) ^ (n - 1 - 1) * (p.1 ^ 2 + p.2 ^ 2)) -
            4 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) := by ring
      _ = -4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) := by
            rw [hpow, hcast]; ring

lemma conformalGaussianCurvature2_photonTorusOpticalFactor2 {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ unitDisk2) :
    conformalGaussianCurvature2 (photonTorusOpticalFactor2 n) p =
      2 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) /
        (1 - (p.1 ^ 2 + p.2 ^ 2) ^ n) ^ 3 := by
  have hE_cd : ContDiffOn ℝ 2 (photonTorusOpticalFactor2 n) unitDisk2 := by
    unfold photonTorusOpticalFactor2
    exact (contDiff_const.sub (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow n)).contDiffOn
  have hE_pos : ∀ q ∈ unitDisk2, 0 < photonTorusOpticalFactor2 n q :=
    fun q hq => (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hq).1
  have hEp_pos : 0 < photonTorusOpticalFactor2 n p := hE_pos p hp
  unfold conformalGaussianCurvature2
  rw [laplacian2_log_pos isOpen_unitDisk2 hE_cd hE_pos hp,
    laplacian2_photonTorusOpticalFactor2 hn p]
  unfold gradSq2
  rw [(pderiv2_photonTorusOpticalFactor2 n p).1, (pderiv2_photonTorusOpticalFactor2 n p).2]
  unfold photonTorusOpticalFactor2 at hEp_pos ⊢
  have hpow_n : (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * (p.1 ^ 2 + p.2 ^ 2) =
      (p.1 ^ 2 + p.2 ^ 2) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hnum :
      (1 - (p.1 ^ 2 + p.2 ^ 2) ^ n) * (-4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)) -
        ((-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.1) ^ 2 +
         (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.2) ^ 2) =
      -4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) := by
    calc (1 - (p.1 ^ 2 + p.2 ^ 2) ^ n) * (-4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)) -
          ((-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.1) ^ 2 +
           (-2 * (n : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * p.2) ^ 2)
        = (1 - (p.1 ^ 2 + p.2 ^ 2) ^ n) * (-4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1)) -
            4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) *
              ((p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) * (p.1 ^ 2 + p.2 ^ 2)) := by ring
      _ = -4 * (n : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (n - 1) := by rw [hpow_n]; ring
  rw [hnum]
  field_simp [hEp_pos.ne']
  ring

lemma isClosedConformalGeodesic2_photonTorus {n : ℕ} (hn : 1 ≤ n) :
    IsClosedConformalGeodesic2 (photonTorusOpticalFactor2 n) unitDisk2 (2 * Real.pi)
      (fun θ => (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ)) := by
  let r_n := photonTorusRadius n
  let c : ℝ → ℝ × ℝ := fun θ => (r_n * Real.cos θ, r_n * Real.sin θ)
  obtain ⟨hr_pos, hr_2n, -, -, hr_sq_lt, -⟩ := photonTorusRadius_props hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hc_rad : ∀ θ : ℝ, (c θ).1 ^ 2 + (c θ).2 ^ 2 = r_n ^ 2 := by
    intro θ; dsimp only [c]
    calc (r_n * Real.cos θ) ^ 2 + (r_n * Real.sin θ) ^ 2
        = r_n ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
      _ = r_n ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hc_E : ∀ θ : ℝ, photonTorusOpticalFactor2 n (c θ) = (n : ℝ) / ((n : ℝ) + 1) := by
    intro θ
    unfold photonTorusOpticalFactor2
    rw [hc_rad θ, ← pow_mul, hr_2n]
    field_simp [hn1_pos.ne']
    ring
  have h_fst_d : ∀ θ : ℝ, HasDerivAt (Prod.fst ∘ c) (-r_n * Real.sin θ) θ := by
    intro θ
    have hd := (Real.hasDerivAt_cos θ).const_mul r_n
    exact hd.congr_deriv (by ring)
  have h_snd_d : ∀ θ : ℝ, HasDerivAt (Prod.snd ∘ c) (r_n * Real.cos θ) θ := by
    intro θ
    exact (Real.hasDerivAt_sin θ).const_mul r_n
  have h_dfst : deriv (Prod.fst ∘ c) = fun θ => -r_n * Real.sin θ :=
    funext fun θ => (h_fst_d θ).deriv
  have h_dsnd : deriv (Prod.snd ∘ c) = fun θ => r_n * Real.cos θ :=
    funext fun θ => (h_snd_d θ).deriv
  have hr_pow_sub : (r_n ^ 2) ^ (n - 1) * r_n ^ 2 = 1 / ((n : ℝ) + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hn, ← pow_mul, hr_2n]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)
  · intro θ; change (c θ).1 ^ 2 + (c θ).2 ^ 2 < 1; rw [hc_rad θ]; exact hr_sq_lt
  · intro θ; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro θ
    rw [h_dfst, h_dsnd]
    have hcs : (-r_n * Real.sin θ) ^ 2 + (r_n * Real.cos θ) ^ 2 = r_n ^ 2 := by
      calc (-r_n * Real.sin θ) ^ 2 + (r_n * Real.cos θ) ^ 2
          = r_n ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
        _ = r_n ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hcs]; exact sq_pos_of_pos hr_pos
  · intro θ
    rw [h_dfst, h_dsnd]
    have hd2 := ((Real.hasDerivAt_sin θ).const_mul (-r_n))
    refine hd2.congr_deriv ?_
    rw [hc_E θ, (pderiv2_photonTorusOpticalFactor2 n (c θ)).1,
      (pderiv2_photonTorusOpticalFactor2 n (c θ)).2, hc_rad θ]
    have hsin_sq : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    have halg :
        (1 / 2 : ℝ) * (-2 * (n : ℝ) * (r_n ^ 2) ^ (n - 1) * (r_n * Real.cos θ)) *
            ((-r_n * Real.sin θ) ^ 2 - (r_n * Real.cos θ) ^ 2) +
          (-2 * (n : ℝ) * (r_n ^ 2) ^ (n - 1) * (r_n * Real.sin θ)) *
            (-r_n * Real.sin θ) * (r_n * Real.cos θ) =
        (n : ℝ) * ((r_n ^ 2) ^ (n - 1) * r_n ^ 2) * r_n * Real.cos θ *
          ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by ring
    rw [halg, hr_pow_sub, hsin_sq]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  · intro θ
    rw [h_dfst, h_dsnd]
    have hd2 := (Real.hasDerivAt_cos θ).const_mul r_n
    refine hd2.congr_deriv ?_
    rw [hc_E θ, (pderiv2_photonTorusOpticalFactor2 n (c θ)).1,
      (pderiv2_photonTorusOpticalFactor2 n (c θ)).2, hc_rad θ]
    have hsin_sq : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    have halg :
        (1 / 2 : ℝ) * (-2 * (n : ℝ) * (r_n ^ 2) ^ (n - 1) * (r_n * Real.sin θ)) *
            ((r_n * Real.cos θ) ^ 2 - (-r_n * Real.sin θ) ^ 2) +
          (-2 * (n : ℝ) * (r_n ^ 2) ^ (n - 1) * (r_n * Real.cos θ)) *
            (-r_n * Real.sin θ) * (r_n * Real.cos θ) =
        (n : ℝ) * ((r_n ^ 2) ^ (n - 1) * r_n ^ 2) * r_n * Real.sin θ *
          ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by ring
    rw [halg, hr_pow_sub, hsin_sq]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring

lemma gaussBonnet_integral_photonTorus {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.pi *
      ∫ r in (0 : ℝ)..photonTorusRadius n,
        conformalGaussianCurvature2 (photonTorusOpticalFactor2 n) (r, 0) *
          photonTorusOpticalFactor2 n (r, 0) * r = 2 * Real.pi := by
  let r_n := photonTorusRadius n
  let E_n := photonTorusOpticalFactor2 n
  obtain ⟨hr_pos, hr_2n, -, -, hr_sq_lt, -⟩ := photonTorusRadius_props hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let Φ : ℝ → ℝ := fun r => (n : ℝ) * r ^ (2 * n) / (1 - r ^ (2 * n))
  let Φ' : ℝ → ℝ := fun r => conformalGaussianCurvature2 E_n (r, 0) * E_n (r, 0) * r
  have huIcc : Set.uIcc (0 : ℝ) r_n = Icc (0 : ℝ) r_n := Set.uIcc_of_le hr_pos.le
  have hr_mem : ∀ r ∈ Icc (0 : ℝ) r_n, (r, (0 : ℝ)) ∈ unitDisk2 ∧ 0 < 1 - r ^ (2 * n) := by
    intro r hr
    have hr_sq : r ^ 2 < 1 := by nlinarith [hr.1, hr.2, hr_sq_lt]
    have hdisk : (r, (0 : ℝ)) ∈ unitDisk2 := by
      change r ^ 2 + (0 : ℝ) ^ 2 < 1; linarith
    have hpow : r ^ (2 * n) < 1 := by
      rw [pow_mul]
      exact pow_lt_one₀ (sq_nonneg r) hr_sq (by omega)
    exact ⟨hdisk, by linarith⟩
  have hΦ'_eq : ∀ r ∈ Icc (0 : ℝ) r_n,
      Φ' r = 2 * (n : ℝ) ^ 2 * r ^ (2 * n - 1) / (1 - r ^ (2 * n)) ^ 2 := by
    intro r hr
    obtain ⟨hdisk, hden_pos⟩ := hr_mem r hr
    dsimp only [Φ', E_n]
    rw [conformalGaussianCurvature2_photonTorusOpticalFactor2 hn hdisk]
    unfold photonTorusOpticalFactor2
    have h0 : r ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 := by ring
    rw [h0]
    have hpow1 : (r ^ 2) ^ (n - 1) * r = r ^ (2 * n - 1) := by
      rw [← pow_mul]
      calc r ^ (2 * (n - 1)) * r
          = r ^ (2 * (n - 1) + 1) := (pow_succ r (2 * (n - 1))).symm
        _ = r ^ (2 * n - 1) := by congr 1; omega
    have hpow2 : (r ^ 2) ^ n = r ^ (2 * n) := (pow_mul r 2 n).symm
    rw [hpow2]
    calc 2 * (n : ℝ) ^ 2 * (r ^ 2) ^ (n - 1) / (1 - r ^ (2 * n)) ^ 3 *
          (1 - r ^ (2 * n)) * r
        = 2 * (n : ℝ) ^ 2 * ((r ^ 2) ^ (n - 1) * r) * (1 - r ^ (2 * n)) /
            (1 - r ^ (2 * n)) ^ 3 := by ring
      _ = 2 * (n : ℝ) ^ 2 * r ^ (2 * n - 1) / (1 - r ^ (2 * n)) ^ 2 := by
          rw [hpow1]; field_simp [hden_pos.ne']
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) r_n, HasDerivAt Φ (Φ' r) r := by
    rw [huIcc]
    intro r hr
    have hden_pos := (hr_mem r hr).2
    have hd_num : HasDerivAt (fun u : ℝ => (n : ℝ) * u ^ (2 * n))
        ((n : ℝ) * (((2 * n : ℕ) : ℝ) * r ^ (2 * n - 1))) r :=
      (hasDerivAt_pow (2 * n) r).const_mul (n : ℝ)
    have hd_den : HasDerivAt (fun u : ℝ => 1 - u ^ (2 * n))
        (0 - ((2 * n : ℕ) : ℝ) * r ^ (2 * n - 1)) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow (2 * n) r)
    have hdiv := hd_num.div hd_den hden_pos.ne'
    refine hdiv.congr_deriv ?_
    rw [hΦ'_eq r hr]
    push_cast
    field_simp [hden_pos.ne']
    ring
  have hcont : ContinuousOn Φ' (Set.uIcc (0 : ℝ) r_n) := by
    rw [huIcc]
    have hcont_rat : ContinuousOn
        (fun r : ℝ => 2 * (n : ℝ) ^ 2 * r ^ (2 * n - 1) / (1 - r ^ (2 * n)) ^ 2)
        (Icc (0 : ℝ) r_n) := by
      refine ContinuousOn.div
        ((continuous_const.mul (continuous_pow (2 * n - 1))).continuousOn)
        (((continuous_const.sub (continuous_pow (2 * n))).pow 2).continuousOn) ?_
      intro r hr
      exact pow_ne_zero 2 (hr_mem r hr).2.ne'
    exact hcont_rat.congr fun r hr => hΦ'_eq r hr
  have hint : ∫ r in (0 : ℝ)..r_n, Φ' r = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [Φ]
    have h2n_ne : 2 * n ≠ 0 := by omega
    rw [hr_2n, zero_pow h2n_ne]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  change 2 * Real.pi * ∫ r in (0 : ℝ)..r_n, Φ' r = 2 * Real.pi
  rw [hint, mul_one]

/-! ### 4. Global Smooth Inverse `θ_n = S_n⁻¹`, 4D Null Geodesic Lift `γ_n`, and `n = 1` Closure -/

private lemma smooth_surjInv_of_pos_deriv {S S' : ℝ → ℝ}
    (hS_cd : ContDiff ℝ (⊤ : ℕ∞) S)
    (hS_deriv : ∀ θ : ℝ, HasDerivAt S (S' θ) θ)
    (hS'_pos : ∀ θ : ℝ, 0 < S' θ)
    (hS_surj : Function.Surjective S) :
    let invS := Function.surjInv hS_surj
    Function.Bijective S ∧
    ContDiff ℝ (⊤ : ℕ∞) invS ∧
    ∀ s : ℝ, HasDerivAt invS ((S' (invS s))⁻¹) s := by
  intro invS
  have hmono : StrictMono S := strictMono_of_deriv_pos fun θ => by
    rw [(hS_deriv θ).deriv]; exact hS'_pos θ
  have hbij : Function.Bijective S := ⟨hmono.injective, hS_surj⟩
  have hright : ∀ s : ℝ, S (invS s) = s := Function.surjInv_eq hS_surj
  refine ⟨hbij, contDiff_iff_contDiffAt.mpr fun s => ?_, fun s => ?_⟩
  · let θ := invS s
    have hne : S' θ ≠ 0 := (hS'_pos θ).ne'
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (S' θ) hne)
    have hfd : HasFDerivAt S (e : ℝ →L[ℝ] ℝ) θ := by
      refine (hS_deriv θ).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change v * S' θ = e v
      simp only [e, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) S θ := hS_cd.contDiffAt
    have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞) (hcd_at.localInverse hfd (by simp)) (S θ) :=
      hcd_at.to_localInverse hfd (by simp)
    have hstr : HasStrictFDerivAt S (e : ℝ →L[ℝ] ℝ) θ := by
      have hs0 := hcd_at.hasStrictFDerivAt (by simp)
      rwa [hfd.fderiv] at hs0
    have hev_right : ∀ᶠ y in nhds (S θ), S (hcd_at.localInverse hfd (by simp) y) = y :=
      hstr.eventually_right_inverse
    have hev_eq : (hcd_at.localInverse hfd (by simp)) =ᶠ[nhds s] invS := by
      rw [← hright s]
      exact hev_right.mono fun y hy => hbij.1 (hy.trans (hright y).symm)
    rw [hright s] at hloc_cd
    exact hloc_cd.congr_of_eventuallyEq hev_eq.symm
  · let θ := invS s
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) S θ := hS_cd.contDiffAt
    have hstr : HasStrictDerivAt S (S' θ) θ := by
      have hs0 := hcd_at.hasStrictDerivAt (by simp)
      rwa [(hS_deriv θ).deriv] at hs0
    have hne : S' θ ≠ 0 := (hS'_pos θ).ne'
    have hloc_d : HasStrictDerivAt (hstr.localInverse S (S' θ) θ hne) (S' θ)⁻¹ (S θ) :=
      hstr.to_localInverse hne
    have hev_right : ∀ᶠ y in nhds (S θ), S (hstr.localInverse S (S' θ) θ hne y) = y :=
      hstr.eventually_right_inverse hne
    have hev_eq : (hstr.localInverse S (S' θ) θ hne) =ᶠ[nhds s] invS := by
      rw [← hright s]
      exact hev_right.mono fun y hy => hbij.1 (hy.trans (hright y).symm)
    rw [hright s] at hloc_d
    exact hloc_d.hasDerivAt.congr_of_eventuallyEq hev_eq.symm

/-- Constant optical conformal value `E₀(n) = n / (n + 1)` on the photon circle `|w|^{2 n} = 1 / (n + 1)`. -/
def photonTorusE0 (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 1)

/-- Positive square root `√E₀(n) = √(n / (n + 1))`. -/
def photonTorusSqrtE0 (n : ℕ) : ℝ :=
  Real.sqrt (photonTorusE0 n)

/-- Strictly increasing smooth affine-parameter map
`S_n(θ) = (r_n / √E₀) ((1 + 1 / (n + 1)) θ - (2 r_n^n / n) sin(n θ))`. -/
def photonTorusAffineMap (n : ℕ) (θ : ℝ) : ℝ :=
  (photonTorusRadius n / photonTorusSqrtE0 n) *
    ((1 + 1 / ((n : ℝ) + 1)) * θ -
      (2 * (photonTorusRadius n) ^ n / (n : ℝ)) * Real.sin ((n : ℝ) * θ))

lemma photonTorusAffineMap_props {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (photonTorusAffineMap n) ∧
    (∀ θ : ℝ,
      HasDerivAt (photonTorusAffineMap n)
        ((photonTorusRadius n / photonTorusSqrtE0 n) *
          holoPowDenomSq2 n
            (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ)) θ) ∧
    (∀ θ : ℝ,
      0 < (photonTorusRadius n / photonTorusSqrtE0 n) *
        holoPowDenomSq2 n
          (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ)) ∧
    Function.Surjective (photonTorusAffineMap n) := by
  obtain ⟨hr_pos, hr_2n, hr_n_sq, hr_n_lt, hr_sq_lt, -⟩ := photonTorusRadius_props hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hE0_pos : 0 < photonTorusE0 n := div_pos hn_pos hn1_pos
  have hsE_pos : 0 < photonTorusSqrtE0 n := Real.sqrt_pos.mpr hE0_pos
  have hcoef_pos : 0 < photonTorusRadius n / photonTorusSqrtE0 n := div_pos hr_pos hsE_pos
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (photonTorusAffineMap n) := by
    unfold photonTorusAffineMap
    exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hC_circle : ∀ θ : ℝ,
      holoPowDenomSq2 n (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ) =
        1 + 1 / ((n : ℝ) + 1) - 2 * (photonTorusRadius n) ^ n * Real.cos ((n : ℝ) * θ) := by
    intro θ
    rw [holoPowDenomSq2_eq_re_im, (holoPow_polar_eq n (photonTorusRadius n) θ).1,
      (holoPow_polar_eq n (photonTorusRadius n) θ).2]
    have hcs := Real.cos_sq_add_sin_sq ((n : ℝ) * θ)
    calc (1 - (photonTorusRadius n) ^ n * Real.cos ((n : ℝ) * θ)) ^ 2 +
          ((photonTorusRadius n) ^ n * Real.sin ((n : ℝ) * θ)) ^ 2
        = 1 - 2 * (photonTorusRadius n) ^ n * Real.cos ((n : ℝ) * θ) +
            ((photonTorusRadius n) ^ n) ^ 2 *
              ((Real.cos ((n : ℝ) * θ)) ^ 2 + (Real.sin ((n : ℝ) * θ)) ^ 2) := by ring
      _ = 1 + 1 / ((n : ℝ) + 1) - 2 * (photonTorusRadius n) ^ n * Real.cos ((n : ℝ) * θ) := by
          rw [hcs, mul_one, hr_n_sq]; ring
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (photonTorusAffineMap n)
        ((photonTorusRadius n / photonTorusSqrtE0 n) *
          holoPowDenomSq2 n
            (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ)) θ := by
    intro θ
    unfold photonTorusAffineMap
    have h1 : HasDerivAt (fun u : ℝ => (1 + 1 / ((n : ℝ) + 1)) * u)
        (1 + 1 / ((n : ℝ) + 1)) θ := by
      have hd := (hasDerivAt_id θ).const_mul (1 + 1 / ((n : ℝ) + 1))
      exact hd.congr_deriv (by ring)
    have h2 : HasDerivAt
        (fun u : ℝ => (2 * (photonTorusRadius n) ^ n / (n : ℝ)) * Real.sin ((n : ℝ) * u))
        ((2 * (photonTorusRadius n) ^ n / (n : ℝ)) *
          (Real.cos ((n : ℝ) * θ) * (n : ℝ))) θ := by
      have hlin : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) θ := by
        have hd := (hasDerivAt_id θ).const_mul (n : ℝ)
        exact hd.congr_deriv (by ring)
      exact ((Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ hlin).const_mul
        (2 * (photonTorusRadius n) ^ n / (n : ℝ))
    refine ((h1.sub h2).const_mul (photonTorusRadius n / photonTorusSqrtE0 n)).congr_deriv ?_
    rw [hC_circle θ]
    field_simp [hn_pos.ne']
  have hpos_d : ∀ θ : ℝ,
      0 < (photonTorusRadius n / photonTorusSqrtE0 n) *
        holoPowDenomSq2 n
          (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ) := by
    intro θ
    have hmem : (photonTorusRadius n * Real.cos θ, photonTorusRadius n * Real.sin θ) ∈
        unitDisk2 := by
      change (photonTorusRadius n * Real.cos θ) ^ 2 + (photonTorusRadius n * Real.sin θ) ^ 2 < 1
      calc (photonTorusRadius n * Real.cos θ) ^ 2 + (photonTorusRadius n * Real.sin θ) ^ 2
          = (photonTorusRadius n) ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
        _ = (photonTorusRadius n) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ < 1 := hr_sq_lt
    exact mul_pos hcoef_pos (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hmem).2.1
  have hsurj : Function.Surjective (photonTorusAffineMap n) := by
    intro y
    let a : ℝ := (photonTorusRadius n / photonTorusSqrtE0 n) * (1 + 1 / ((n : ℝ) + 1))
    let M : ℝ := (photonTorusRadius n / photonTorusSqrtE0 n) *
      (2 * (photonTorusRadius n) ^ n / (n : ℝ))
    have ha_pos : 0 < a := mul_pos hcoef_pos (by positivity)
    have hM_nonneg : 0 ≤ M := mul_nonneg hcoef_pos.le (by positivity)
    have hbnd : ∀ θ : ℝ, a * θ - M ≤ photonTorusAffineMap n θ ∧
        photonTorusAffineMap n θ ≤ a * θ + M := by
      intro θ
      unfold photonTorusAffineMap
      have hs1 : -1 ≤ Real.sin ((n : ℝ) * θ) := Real.neg_one_le_sin _
      have hs2 : Real.sin ((n : ℝ) * θ) ≤ 1 := Real.sin_le_one _
      dsimp only [a, M]
      have hK_nonneg : 0 ≤ (photonTorusRadius n / photonTorusSqrtE0 n) *
          (2 * (photonTorusRadius n) ^ n / (n : ℝ)) := hM_nonneg
      constructor <;> nlinarith
    let θ₁ : ℝ := (y - M - 1) / a
    let θ₂ : ℝ := (y + M + 1) / a
    have hθ_le : θ₁ ≤ θ₂ :=
      (div_le_div_iff_of_pos_right ha_pos).mpr (by linarith)
    have hS₁ : photonTorusAffineMap n θ₁ ≤ y := by
      have h := (hbnd θ₁).2
      have ha1 : a * θ₁ = y - M - 1 := mul_div_cancel₀ (y - M - 1) ha_pos.ne'
      linarith
    have hS₂ : y ≤ photonTorusAffineMap n θ₂ := by
      have h := (hbnd θ₂).1
      have ha2 : a * θ₂ = y + M + 1 := mul_div_cancel₀ (y + M + 1) ha_pos.ne'
      linarith
    obtain ⟨θ, -, hSθ⟩ := intermediate_value_Icc hθ_le hcd.continuous.continuousOn ⟨hS₁, hS₂⟩
    exact ⟨θ, hSθ⟩
  exact ⟨hcd, hderiv, hpos_d, hsurj⟩

/-- Global smooth inverse angle function `θ_n(s) = S_n⁻¹(s)` for `1 ≤ n`. -/
def photonTorusAngle (n : ℕ) (hn : 1 ≤ n) : ℝ → ℝ :=
  Function.surjInv (photonTorusAffineMap_props hn).2.2.2

/-- Explicit closed-form 4D zero-energy affine null geodesic `γ_n : ℝ → photonTorusDomain4`
trapped forever on the photon torus `|w|^{2 n} = 1 / (n + 1)`. -/
def photonTorusGeodesic4 (n : ℕ) (hn : 1 ≤ n) (s : ℝ) : Vec4 :=
  let r_n := photonTorusRadius n
  let sE := photonTorusSqrtE0 n
  let θ := photonTorusAngle n hn s
  mkVec4 (s + r_n * sE * θ) (-r_n * sE * θ) (r_n * Real.cos θ) (r_n * Real.sin θ)

private lemma mkVec4_eq_sum_basisVec4 (a b c d : ℝ) :
    mkVec4 a b c d =
      a • basisVec4 0 + b • basisVec4 1 + c • basisVec4 2 + d • basisVec4 3 := by
  ext μ
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite,
      mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3,
      mul_one, mul_zero, add_zero, zero_add]

private lemma hasDerivAt_mkVec4 {a b c d : ℝ → ℝ} {a' b' c' d' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (hc : HasDerivAt c c' s) (hd : HasDerivAt d d' s) :
    HasDerivAt (fun u => mkVec4 (a u) (b u) (c u) (d u)) (mkVec4 a' b' c' d') s := by
  have hfn : (fun u => mkVec4 (a u) (b u) (c u) (d u)) =
      fun u => a u • basisVec4 0 + b u • basisVec4 1 + c u • basisVec4 2 + d u • basisVec4 3 :=
    funext fun u => mkVec4_eq_sum_basisVec4 (a u) (b u) (c u) (d u)
  rw [hfn, mkVec4_eq_sum_basisVec4 a' b' c' d']
  exact (((ha.smul_const (basisVec4 0)).add (hb.smul_const (basisVec4 1))).add
    (hc.smul_const (basisVec4 2))).add (hd.smul_const (basisVec4 3))

private lemma photonTorusMetric4_christoffel_quad {n : ℕ} (hn : 1 ≤ n)
    {x : Vec4} (hx : x ∈ photonTorusDomain4) (v : Vec4) :
    let p : ℝ × ℝ := (x 2, x 3)
    let X := photonTorusNorm2 n
    let C := holoPowDenomSq2 n
    let u₀ := v 0 + v 1
    (-∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 (photonTorusMetric4 n) x 0 μ ν * v μ * v ν =
      u₀ * (pderiv2_1 X p * v 2 + pderiv2_2 X p * v 3)) ∧
    (-∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 (photonTorusMetric4 n) x 1 μ ν * v μ * v ν =
      -u₀ * (pderiv2_1 X p * v 2 + pderiv2_2 X p * v 3)) ∧
    (-∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 (photonTorusMetric4 n) x 2 μ ν * v μ * v ν =
      (pderiv2_1 X p * u₀ ^ 2 - pderiv2_1 C p * ((v 2) ^ 2 - (v 3) ^ 2) -
        2 * pderiv2_2 C p * v 2 * v 3) / (2 * C p)) ∧
    (-∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 (photonTorusMetric4 n) x 3 μ ν * v μ * v ν =
      (pderiv2_2 X p * u₀ ^ 2 + pderiv2_2 C p * ((v 2) ^ 2 - (v 3) ^ 2) -
        2 * pderiv2_1 C p * v 2 * v 3) / (2 * C p)) := by
  intro p X C u₀
  have hCp_pos : 0 < C p := (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hx).2.1
  have hg_eq : photonTorusMetric4 n =
      stationaryAxisymMetric4 X (fun q => X q + (fun _ => (1 : ℝ)) q)
        (fun q => X q + 2 * (fun _ => (1 : ℝ)) q) C := by
    funext z; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        photonTorusMetric4, stationaryAxisymMetric4, X, C, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hchr : ∀ σ μ ν : Fin 4,
      christoffel4 (photonTorusMetric4 n) x σ μ ν =
        ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
            brinkmannChristoffelFormula2 X (fun _ => (1 : ℝ)) C p τ α β := by
    intro σ μ ν
    rw [hg_eq, christoffel4_congruence_brinkmann isOpen_unitDisk2
      (contDiffOn_photonTorusNorm2 hn) contDiffOn_const (contDiff_holoPowDenomSq2 n).contDiffOn
      (fun _ _ => zero_lt_one)
      (fun q hq => (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hq).2.1) hx σ μ ν]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    rw [christoffel4_brinkmannBlock_eq isOpen_unitDisk2
      ((contDiffOn_photonTorusNorm2 hn).of_le (by simp)) contDiffOn_const
      ((contDiff_holoPowDenomSq2 n).contDiffOn.of_le (by simp)) hx zero_lt_one hCp_pos τ α β]
  have hR1 : pderiv2_1 (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := (pderiv2_const 1 p).1
  have hR2 : pderiv2_2 (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := (pderiv2_const 1 p).2
  simp_rw [hchr]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Fin.sum_univ_four, Fin.isValue, brinkmannShearInvMat4, brinkmannShearMat4,
      brinkmannChristoffelFormula2, hR1, hR2, Fin.reduceEq,
      and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_pow, one_mul, div_one]
    dsimp only [u₀]
    field_simp [hCp_pos.ne']
    ring

theorem isZeroEnergyNullGeodesic4_photonTorusGeodesic4 {n : ℕ} (hn : 1 ≤ n) :
    IsZeroEnergyNullGeodesic4 (photonTorusMetric4 n) stationaryVec4 photonTorusDomain4
      (photonTorusGeodesic4 n hn) ∧
    (∀ s : ℝ,
      (((photonTorusGeodesic4 n hn s) 2) ^ 2 + ((photonTorusGeodesic4 n hn s) 3) ^ 2) ^ n =
        1 / ((n : ℝ) + 1)) := by
  let r_n := photonTorusRadius n
  let E0 := photonTorusE0 n
  let sE := photonTorusSqrtE0 n
  let θ_n := photonTorusAngle n hn
  let γ := photonTorusGeodesic4 n hn
  let C := holoPowDenomSq2 n
  let X := photonTorusNorm2 n
  let E := photonTorusOpticalFactor2 n
  obtain ⟨hr_pos, hr_2n, -, -, hr_sq_lt, -⟩ := photonTorusRadius_props hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hE0_pos : 0 < E0 := div_pos hn_pos hn1_pos
  have hsE_pos : 0 < sE := Real.sqrt_pos.mpr hE0_pos
  have hsE_sq : sE ^ 2 = E0 := Real.sq_sqrt hE0_pos.le
  obtain ⟨hS_cd, hS_d, hS_pos, hS_surj⟩ := photonTorusAffineMap_props hn
  obtain ⟨_, hθ_cd, hθ_d_raw⟩ := smooth_surjInv_of_pos_deriv hS_cd hS_d hS_pos hS_surj
  have hθ_eq : photonTorusAngle n hn = Function.surjInv hS_surj := rfl
  rw [← hθ_eq] at hθ_cd hθ_d_raw
  let c_n : ℝ → ℝ × ℝ := fun θ => (r_n * Real.cos θ, r_n * Real.sin θ)
  have hc_rad : ∀ θ : ℝ, (c_n θ).1 ^ 2 + (c_n θ).2 ^ 2 = r_n ^ 2 := by
    intro θ; dsimp only [c_n]
    calc (r_n * Real.cos θ) ^ 2 + (r_n * Real.sin θ) ^ 2
        = r_n ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
      _ = r_n ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hc_mem : ∀ θ : ℝ, c_n θ ∈ unitDisk2 := by
    intro θ; change (c_n θ).1 ^ 2 + (c_n θ).2 ^ 2 < 1; rw [hc_rad θ]; exact hr_sq_lt
  have hc_C_pos : ∀ θ : ℝ, 0 < C (c_n θ) :=
    fun θ => (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn (hc_mem θ)).2.1
  have hc_E : ∀ θ : ℝ, E (c_n θ) = E0 := by
    intro θ; dsimp only [E, E0]; unfold photonTorusOpticalFactor2 photonTorusE0
    rw [hc_rad θ, ← pow_mul, hr_2n]
    field_simp [hn1_pos.ne']
    ring
  have hc_X : ∀ θ : ℝ, X (c_n θ) = E0 / C (c_n θ) := by
    intro θ; dsimp only [X]; unfold photonTorusNorm2
    change E (c_n θ) / C (c_n θ) = E0 / C (c_n θ)
    rw [hc_E θ]
  have hθ_d : ∀ s : ℝ, HasDerivAt θ_n ((sE / r_n) / C (c_n (θ_n s))) s := by
    intro s
    refine (hθ_d_raw s).congr_deriv ?_
    have hCp_ne : C (c_n (θ_n s)) ≠ 0 := (hc_C_pos (θ_n s)).ne'
    change ((r_n / sE) * C (c_n (θ_n s)))⁻¹ = (sE / r_n) / C (c_n (θ_n s))
    field_simp [hr_pos.ne', hsE_pos.ne', hCp_ne]
  have hr_ne : r_n ≠ 0 := hr_pos.ne'
  have hγ_d : ∀ s : ℝ,
      HasDerivAt γ
        (mkVec4
          (1 + E0 / C (c_n (θ_n s)))
          (-E0 / C (c_n (θ_n s)))
          (-sE * Real.sin (θ_n s) / C (c_n (θ_n s)))
          (sE * Real.cos (θ_n s) / C (c_n (θ_n s)))) s := by
    intro s
    have hCp_ne : C (c_n (θ_n s)) ≠ 0 := (hc_C_pos (θ_n s)).ne'
    have hd0 : HasDerivAt (fun u => u + r_n * sE * θ_n u)
        (1 + E0 / C (c_n (θ_n s))) s := by
      refine ((hasDerivAt_id s).add ((hθ_d s).const_mul (r_n * sE))).congr_deriv ?_
      rw [← hsE_sq]
      field_simp [hr_ne, hCp_ne]
    have hd1 : HasDerivAt (fun u => -r_n * sE * θ_n u)
        (-E0 / C (c_n (θ_n s))) s := by
      refine ((hθ_d s).const_mul (-r_n * sE)).congr_deriv ?_
      rw [← hsE_sq]
      field_simp [hr_ne, hCp_ne]
    have hd2 : HasDerivAt (fun u => r_n * Real.cos (θ_n u))
        (-sE * Real.sin (θ_n s) / C (c_n (θ_n s))) s := by
      refine (((Real.hasDerivAt_cos (θ_n s)).comp s (hθ_d s)).const_mul r_n).congr_deriv ?_
      field_simp [hr_ne, hCp_ne]
    have hd3 : HasDerivAt (fun u => r_n * Real.sin (θ_n u))
        (sE * Real.cos (θ_n s) / C (c_n (θ_n s))) s := by
      refine (((Real.hasDerivAt_sin (θ_n s)).comp s (hθ_d s)).const_mul r_n).congr_deriv ?_
      field_simp [hr_ne, hCp_ne]
    exact hasDerivAt_mkVec4 hd0 hd1 hd2 hd3
  have hγ_deriv : ∀ s : ℝ,
      deriv γ s =
        mkVec4
          (1 + E0 / C (c_n (θ_n s)))
          (-E0 / C (c_n (θ_n s)))
          (-sE * Real.sin (θ_n s) / C (c_n (θ_n s)))
          (sE * Real.cos (θ_n s) / C (c_n (θ_n s))) :=
    fun s => (hγ_d s).deriv
  have hrad_n : ∀ s : ℝ, (((γ s) 2) ^ 2 + ((γ s) 3) ^ 2) ^ n = 1 / ((n : ℝ) + 1) := by
    intro s
    change ((c_n (θ_n s)).1 ^ 2 + (c_n (θ_n s)).2 ^ 2) ^ n = 1 / ((n : ℝ) + 1)
    rw [hc_rad (θ_n s), ← pow_mul, hr_2n]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrad_n⟩
  · change ContDiff ℝ (⊤ : ℕ∞) γ
    have hfn : γ = fun s =>
        (s + r_n * sE * θ_n s) • basisVec4 0 +
        (-r_n * sE * θ_n s) • basisVec4 1 +
        (r_n * Real.cos (θ_n s)) • basisVec4 2 +
        (r_n * Real.sin (θ_n s)) • basisVec4 3 :=
      funext fun s => mkVec4_eq_sum_basisVec4 _ _ _ _
    rw [hfn]
    exact (((((contDiff_id.add (contDiff_const.mul hθ_cd)).smul contDiff_const).add
      ((contDiff_const.mul hθ_cd).smul contDiff_const)).add
      ((contDiff_const.mul (Real.contDiff_cos.comp hθ_cd)).smul contDiff_const)).add
      ((contDiff_const.mul (Real.contDiff_sin.comp hθ_cd)).smul contDiff_const))
  · intro s
    change c_n (θ_n s) ∈ unitDisk2
    exact hc_mem (θ_n s)
  · intro s hzero
    have h0 : deriv γ s 0 = 0 := by rw [hzero]; rfl
    rw [hγ_deriv s, mkVec4_apply_0] at h0
    have hpos : 0 < 1 + E0 / C (c_n (θ_n s)) :=
      add_pos zero_lt_one (div_pos hE0_pos (hc_C_pos (θ_n s)))
    linarith
  · intro s
    change 0 < dirDeriv4 temporalCoord4 (γ s) (deriv γ s)
    have hdt : ∀ μ : Fin 4, pderiv4 μ temporalCoord4 (γ s) = if μ = 0 then 1 else 0 := by
      intro μ
      unfold pderiv4 temporalCoord4
      have hfn : (fun z : Vec4 => z 0) = (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ) := rfl
      rw [hfn, (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).fderiv]
      change basisVec4 μ 0 = _
      rw [basisVec4_apply_ite μ 0]
      fin_cases μ <;> rfl
    unfold dirDeriv4
    simp only [Fin.sum_univ_four, Fin.isValue, hdt, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    rw [hγ_deriv s, mkVec4_apply_0]
    exact add_pos zero_lt_one (div_pos hE0_pos (hc_C_pos (θ_n s)))
  · intro s
    change quadForm4 (photonTorusMetric4 n (γ s)) (deriv γ s) = 0
    have hCp_ne : C (c_n (θ_n s)) ≠ 0 := (hc_C_pos (θ_n s)).ne'
    have hproj2 : γ s 2 = r_n * Real.cos (θ_n s) := rfl
    have hproj3 : γ s 3 = r_n * Real.sin (θ_n s) := rfl
    unfold quadForm4 bilinForm4 photonTorusMetric4 stationaryAxisymMetric4
    rw [hγ_deriv s]
    simp only [Fin.sum_univ_four, Fin.isValue, hproj2, hproj3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3,
      zero_mul, add_zero, zero_add]
    change X (c_n (θ_n s)) * (1 + E0 / C (c_n (θ_n s))) * (1 + E0 / C (c_n (θ_n s))) +
        (X (c_n (θ_n s)) + 1) * (1 + E0 / C (c_n (θ_n s))) * (-E0 / C (c_n (θ_n s))) +
        ((X (c_n (θ_n s)) + 1) * (-E0 / C (c_n (θ_n s))) * (1 + E0 / C (c_n (θ_n s))) +
         (X (c_n (θ_n s)) + 2) * (-E0 / C (c_n (θ_n s))) * (-E0 / C (c_n (θ_n s)))) +
        C (c_n (θ_n s)) * (-sE * Real.sin (θ_n s) / C (c_n (θ_n s))) *
          (-sE * Real.sin (θ_n s) / C (c_n (θ_n s))) +
        C (c_n (θ_n s)) * (sE * Real.cos (θ_n s) / C (c_n (θ_n s))) *
          (sE * Real.cos (θ_n s) / C (c_n (θ_n s))) = 0
    rw [hc_X (θ_n s)]
    have hsin_sq : (Real.sin (θ_n s)) ^ 2 = 1 - (Real.cos (θ_n s)) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (θ_n s)]
    field_simp [hCp_ne]
    rw [hsE_sq, hsin_sq]
    ring
  · intro s
    change bilinForm4 (photonTorusMetric4 n (γ s)) (stationaryVec4 (γ s)) (deriv γ s) = 0
    have hproj2 : γ s 2 = r_n * Real.cos (θ_n s) := rfl
    have hproj3 : γ s 3 = r_n * Real.sin (θ_n s) := rfl
    unfold bilinForm4 stationaryVec4 photonTorusMetric4 stationaryAxisymMetric4
    rw [hγ_deriv s]
    simp only [Fin.sum_univ_four, Fin.isValue, hproj2, hproj3,
      basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3,
      mul_one, mul_zero, zero_mul, add_zero]
    change X (c_n (θ_n s)) * (1 + E0 / C (c_n (θ_n s))) +
      (X (c_n (θ_n s)) + 1) * (-E0 / C (c_n (θ_n s))) = 0
    rw [hc_X (θ_n s)]
    have hCp_ne : C (c_n (θ_n s)) ≠ 0 := (hc_C_pos (θ_n s)).ne'
    field_simp [hCp_ne]
    ring
  · intro s σ
    let θ := θ_n s
    let p := c_n θ
    have hproj : (γ s 2, γ s 3) = p := rfl
    have hx_mem : γ s ∈ photonTorusDomain4 := hc_mem θ
    have hCp_pos : 0 < C p := hc_C_pos θ
    have hCp_ne : C p ≠ 0 := hCp_pos.ne'
    -- Derivative of `u ↦ C (c_n (θ_n u))` at `s`:
    have hd_cn : HasDerivAt (fun u => c_n (θ_n u))
        (-sE * Real.sin θ / C p, sE * Real.cos θ / C p) s := by
      have hd_x : HasDerivAt (fun u => r_n * Real.cos (θ_n u))
          (-sE * Real.sin θ / C p) s := by
        refine (((Real.hasDerivAt_cos θ).comp s (hθ_d s)).const_mul r_n).congr_deriv ?_
        dsimp only [θ, p]
        field_simp [hr_ne, hCp_ne]
      have hd_y : HasDerivAt (fun u => r_n * Real.sin (θ_n u))
          (sE * Real.cos θ / C p) s := by
        refine (((Real.hasDerivAt_sin θ).comp s (hθ_d s)).const_mul r_n).congr_deriv ?_
        dsimp only [θ, p]
        field_simp [hr_ne, hCp_ne]
      exact hd_x.prodMk hd_y
    have hd_C_p : DifferentiableAt ℝ C p :=
      ((contDiff_holoPowDenomSq2 n).contDiffAt (x := p)).differentiableAt (by simp)
    have hd_Cc : HasDerivAt (fun u => C (c_n (θ_n u)))
        (pderiv2_1 C p * (-sE * Real.sin θ / C p) +
         pderiv2_2 C p * (sE * Real.cos θ / C p)) s := by
      have hc := hd_C_p.hasFDerivAt.comp_hasDerivAt s hd_cn
      refine hc.congr_deriv ?_
      have hdecomp : (-sE * Real.sin θ / C p, sE * Real.cos θ / C p) =
          (-sE * Real.sin θ / C p) • ((1 : ℝ), (0 : ℝ)) +
          (sE * Real.cos θ / C p) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_add]
      rw [hdecomp, map_add, map_smul, map_smul]
      unfold pderiv2_1 pderiv2_2
      simp only [smul_eq_mul]
      ring
    -- Exact partials of `X = E / C` at `p = c_n θ`:
    have hd_E_p : DifferentiableAt ℝ E p :=
      (hasFDerivAt_photonTorusOpticalFactor2 n p).differentiableAt
    have hr_pow_sub : (r_n ^ 2) ^ (n - 1) * r_n ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hn, ← pow_mul, hr_2n]
    have hEx_p : pderiv2_1 E p = -(2 * E0 / r_n) * Real.cos θ := by
      rw [(pderiv2_photonTorusOpticalFactor2 n p).1, hc_rad θ]
      dsimp only [p, c_n, E0]; unfold photonTorusE0
      have h1 : -2 * (n : ℝ) * (r_n ^ 2) ^ (n - 1) * (r_n * Real.cos θ) =
          -2 * (n : ℝ) * ((r_n ^ 2) ^ (n - 1) * r_n ^ 2) / r_n * Real.cos θ := by
        field_simp [hr_pos.ne']
      rw [h1, hr_pow_sub]
      field_simp [hr_pos.ne', hn1_pos.ne']
    have hEy_p : pderiv2_2 E p = -(2 * E0 / r_n) * Real.sin θ := by
      rw [(pderiv2_photonTorusOpticalFactor2 n p).2, hc_rad θ]
      dsimp only [p, c_n, E0]; unfold photonTorusE0
      have h1 : -2 * (n : ℝ) * (r_n ^ 2) ^ (n - 1) * (r_n * Real.sin θ) =
          -2 * (n : ℝ) * ((r_n ^ 2) ^ (n - 1) * r_n ^ 2) / r_n * Real.sin θ := by
        field_simp [hr_pos.ne']
      rw [h1, hr_pow_sub]
      field_simp [hr_pos.ne', hn1_pos.ne']
    have hXx_p : pderiv2_1 X p =
        (-(2 * E0 / r_n) * Real.cos θ * C p - E0 * pderiv2_1 C p) / (C p) ^ 2 := by
      change fderiv ℝ (fun q => E q / C q) p (1, 0) = _
      rw [fderiv_div_real_apply hd_E_p hd_C_p hCp_ne (1, 0)]
      change (pderiv2_1 E p * C p - E p * pderiv2_1 C p) / (C p) ^ 2 = _
      rw [hEx_p, hc_E θ]
    have hXy_p : pderiv2_2 X p =
        (-(2 * E0 / r_n) * Real.sin θ * C p - E0 * pderiv2_2 C p) / (C p) ^ 2 := by
      change fderiv ℝ (fun q => E q / C q) p (0, 1) = _
      rw [fderiv_div_real_apply hd_E_p hd_C_p hCp_ne (0, 1)]
      change (pderiv2_2 E p * C p - E p * pderiv2_2 C p) / (C p) ^ 2 = _
      rw [hEy_p, hc_E θ]
    obtain ⟨hq0, hq1, hq2, hq3⟩ := photonTorusMetric4_christoffel_quad hn hx_mem (deriv γ s)
    dsimp only at hq0 hq1 hq2 hq3
    rw [hproj] at hq0 hq1 hq2 hq3
    have hu0_eq : deriv γ s 0 + deriv γ s 1 = 1 := by
      rw [hγ_deriv s, mkVec4_apply_0, mkVec4_apply_1]; ring
    have hv2_eq : deriv γ s 2 = -sE * Real.sin θ / C p := by
      rw [hγ_deriv s, mkVec4_apply_2]
    have hv3_eq : deriv γ s 3 = sE * Real.cos θ / C p := by
      rw [hγ_deriv s, mkVec4_apply_3]
    fin_cases σ
    · change HasDerivAt (fun u => deriv γ u 0)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 (photonTorusMetric4 n) (γ s) 0 μ ν * deriv γ s μ * deriv γ s ν) s
      have hfn0 : (fun u => deriv γ u 0) = fun u => 1 + E0 / C (c_n (θ_n u)) := by
        funext u; rw [hγ_deriv u, mkVec4_apply_0]
      rw [hfn0, hq0, hu0_eq, hv2_eq, hv3_eq]
      dsimp only [X, C] at hXx_p hXy_p ⊢
      rw [hXx_p, hXy_p]
      dsimp only [C, p, θ] at hd_Cc hCp_ne ⊢
      have hd := (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_const s E0).div hd_Cc hCp_ne)
      refine hd.congr_deriv ?_
      field_simp [hr_ne, hCp_ne]
      ring
    · change HasDerivAt (fun u => deriv γ u 1)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 (photonTorusMetric4 n) (γ s) 1 μ ν * deriv γ s μ * deriv γ s ν) s
      have hfn1 : (fun u => deriv γ u 1) = fun u => (-E0) / C (c_n (θ_n u)) := by
        funext u; rw [hγ_deriv u, mkVec4_apply_1]
      rw [hfn1, hq1, hu0_eq, hv2_eq, hv3_eq]
      dsimp only [X, C] at hXx_p hXy_p ⊢
      rw [hXx_p, hXy_p]
      dsimp only [C, p, θ] at hd_Cc hCp_ne ⊢
      have hd := (hasDerivAt_const s (-E0)).div hd_Cc hCp_ne
      refine hd.congr_deriv ?_
      field_simp [hr_ne, hCp_ne]
      ring
    · change HasDerivAt (fun u => deriv γ u 2)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 (photonTorusMetric4 n) (γ s) 2 μ ν * deriv γ s μ * deriv γ s ν) s
      have hfn2 : (fun u => deriv γ u 2) =
          fun u => (-sE * Real.sin (θ_n u)) / C (c_n (θ_n u)) := by
        funext u; rw [hγ_deriv u, mkVec4_apply_2]
      rw [hfn2, hq2, hu0_eq, hv2_eq, hv3_eq]
      dsimp only [X, C] at hXx_p ⊢
      rw [hXx_p]
      have hd_num : HasDerivAt (fun u => -sE * Real.sin (θ_n u))
          (-sE * (Real.cos (θ_n s) * ((sE / r_n) / C (c_n (θ_n s))))) s :=
        ((Real.hasDerivAt_sin (θ_n s)).comp s (hθ_d s)).const_mul (-sE)
      dsimp only [C, p, θ] at hd_num hd_Cc hCp_ne ⊢
      refine (hd_num.div hd_Cc hCp_ne).congr_deriv ?_
      have hsin_sq : (Real.sin (θ_n s)) ^ 2 = 1 - (Real.cos (θ_n s)) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (θ_n s)]
      field_simp [hr_ne, hCp_ne]
      dsimp only [θ_n] at hsin_sq ⊢
      ring_nf
      rw [hsE_sq, hsin_sq]
      ring
    · change HasDerivAt (fun u => deriv γ u 3)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 (photonTorusMetric4 n) (γ s) 3 μ ν * deriv γ s μ * deriv γ s ν) s
      have hfn3 : (fun u => deriv γ u 3) =
          fun u => (sE * Real.cos (θ_n u)) / C (c_n (θ_n u)) := by
        funext u; rw [hγ_deriv u, mkVec4_apply_3]
      rw [hfn3, hq3, hu0_eq, hv2_eq, hv3_eq]
      dsimp only [X, C] at hXy_p ⊢
      rw [hXy_p]
      have hd_num : HasDerivAt (fun u => sE * Real.cos (θ_n u))
          (sE * (-Real.sin (θ_n s) * ((sE / r_n) / C (c_n (θ_n s))))) s :=
        ((Real.hasDerivAt_cos (θ_n s)).comp s (hθ_d s)).const_mul sE
      dsimp only [C, p, θ] at hd_num hd_Cc hCp_ne ⊢
      refine (hd_num.div hd_Cc hCp_ne).congr_deriv ?_
      have hsin_sq : (Real.sin (θ_n s)) ^ 2 = 1 - (Real.cos (θ_n s)) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (θ_n s)]
      field_simp [hr_ne, hCp_ne]
      dsimp only [θ_n] at hsin_sq ⊢
      ring_nf
      rw [hsE_sq, hsin_sq]
      ring

/-! ### 5. Proof of `Claim.closed_form_vacuum_photon_torus_family` and `n = 1` Closure -/

theorem closed_form_vacuum_photon_torus_family_holds :
    Claim.closed_form_vacuum_photon_torus_family := by
  intro n hn
  let g_n := photonTorusMetric4 n
  let E_n := photonTorusOpticalFactor2 n
  let X_n := photonTorusNorm2 n
  let C_n := holoPowDenomSq2 n
  have hX_cd : ContDiffOn ℝ 1 X_n unitDisk2 := (contDiffOn_photonTorusNorm2 hn).of_le (by simp)
  have hh_cd : ContDiffOn ℝ 1 (fun p => X_n p + 1) unitDisk2 := hX_cd.add contDiffOn_const
  have hY_cd : ContDiffOn ℝ 1 (fun p => X_n p + 2) unitDisk2 := hX_cd.add contDiffOn_const
  have hC_cd : ContDiffOn ℝ 1 C_n unitDisk2 :=
    (contDiff_holoPowDenomSq2 n).contDiffOn.of_le (by simp)
  obtain ⟨hKT, hKZ⟩ := isKillingField4_stationary_and_axial isOpen_unitDisk2 hX_cd hh_cd hY_cd hC_cd
  obtain ⟨hgeo, hgeo_rad⟩ := isZeroEnergyNullGeodesic4_photonTorusGeodesic4 hn
  refine ⟨satisfiesEinsteinVacuum4_photonTorusMetric4 hn, hKT, hKZ, ?_, ?_, ?_,
    isClosedConformalGeodesic2_photonTorus hn, ?_, gaussBonnet_integral_photonTorus hn,
    ⟨photonTorusGeodesic4 n hn, hgeo, hgeo_rad⟩⟩
  · intro P x hx
    have h2 : (azimuthalShift4 P x) 2 = x 2 := by
      simp only [azimuthalShift4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    have h3 : (azimuthalShift4 P x) 3 = x 3 := by
      simp only [azimuthalShift4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    refine ⟨?_, ?_⟩
    · change ((azimuthalShift4 P x) 2, (azimuthalShift4 P x) 3) ∈ unitDisk2
      rw [h2, h3]; exact hx
    · unfold photonTorusMetric4 stationaryAxisymMetric4
      dsimp only
      rw [h2, h3]
  · intro x hx
    have hp := holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hx
    have hXp : 0 < X_n (x 2, x 3) := hp.2.2
    have hCp : 0 < C_n (x 2, x 3) := hp.2.1
    have hKT_norm : killingNorm4 stationaryVec4 g_n x = X_n (x 2, x 3) := by
      unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4 g_n photonTorusMetric4
        stationaryAxisymMetric4
      simp only [Fin.sum_univ_four, Fin.isValue, basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_one, mul_zero, add_zero]
      rfl
    have hKZ_norm : killingNorm4 axialVec4 g_n x = X_n (x 2, x 3) + 2 := by
      unfold killingNorm4 quadForm4 bilinForm4 axialVec4 g_n photonTorusMetric4
        stationaryAxisymMetric4
      simp only [Fin.sum_univ_four, Fin.isValue, basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_one, mul_zero, add_zero, zero_add]
      rfl
    have harea : (g_n x 0 1) ^ 2 - g_n x 0 0 * g_n x 1 1 = 1 := by
      unfold g_n photonTorusMetric4 stationaryAxisymMetric4
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hD : 0 < (X_n (x 2, x 3) + 1) ^ 2 - X_n (x 2, x 3) * (X_n (x 2, x 3) + 2) := by
      linarith [show (X_n (x 2, x 3) + 1) ^ 2 - X_n (x 2, x 3) * (X_n (x 2, x 3) + 2) = 1 by ring]
    have hgrad : gradNormSq4 g_n temporalCoord4 x < -2 := by
      unfold g_n photonTorusMetric4
      rw [gradNormSq4_temporalCoord4_axisym hD hCp]
      have h1 : (photonTorusNorm2 n (x 2, x 3) + 1) ^ 2 -
          photonTorusNorm2 n (x 2, x 3) * (photonTorusNorm2 n (x 2, x 3) + 2) = 1 := by ring
      rw [h1, div_one]
      change -(X_n (x 2, x 3) + 2) < -2
      linarith
    rw [hKT_norm, hKZ_norm]
    exact ⟨hXp, by linarith, harea, hgrad⟩
  · exact noQuotientClosedCausalCurve4_axisym (2 * Real.pi)
      (fun p hp => by linarith [(holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hp).2.2])
      (fun p hp => (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hp).2.1)
  · intro p hp hne
    rw [conformalGaussianCurvature2_photonTorusOpticalFactor2 hn hp]
    have hr_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases hne with h1 | h2
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg p.2]
      · nlinarith [sq_nonneg p.1, sq_pos_of_ne_zero h2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hden_pos : 0 < 1 - (p.1 ^ 2 + p.2 ^ 2) ^ n :=
      (holoPowDenomSq2_and_norm_pos_on_unitDisk2 hn hp).1
    exact div_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hn_pos))
      (pow_pos hr_pos (n - 1))) (pow_pos hden_pos 3)

lemma photonTorusGeodesic4_one_quasiPeriodic :
    ∀ s : ℝ,
      photonTorusGeodesic4 1 le_rfl (s + 6 * Real.pi) =
        photonTorusGeodesic4 1 le_rfl s +
          (8 * Real.pi) • basisVec4 0 +
          (((-1 : ℤ) : ℝ) * (2 * Real.pi)) • basisVec4 1 := by
  obtain ⟨hr_pos, hr_2, -, -, -, -⟩ := photonTorusRadius_props (n := 1) le_rfl
  have hr_sq : (photonTorusRadius 1) ^ 2 = 1 / 2 := by
    have h := hr_2
    norm_num at h ⊢
    exact h
  have hE0_1 : photonTorusE0 1 = 1 / 2 := by
    unfold photonTorusE0; norm_num
  have hsE_pos : 0 < photonTorusSqrtE0 1 := by
    unfold photonTorusSqrtE0; rw [hE0_1]; positivity
  have hsE_sq : (photonTorusSqrtE0 1) ^ 2 = 1 / 2 := by
    unfold photonTorusSqrtE0; rw [hE0_1]; exact Real.sq_sqrt (by norm_num)
  have hr_eq_sE : photonTorusRadius 1 = photonTorusSqrtE0 1 := by
    nlinarith
  have hr_div_sE : photonTorusRadius 1 / photonTorusSqrtE0 1 = 1 := by
    rw [hr_eq_sE]; exact div_self hsE_pos.ne'
  obtain ⟨hS_cd, hS_d, hS_pos, hS_surj⟩ := photonTorusAffineMap_props (n := 1) le_rfl
  obtain ⟨hS_bij, _, _⟩ := smooth_surjInv_of_pos_deriv hS_cd hS_d hS_pos hS_surj
  have hS_shift : ∀ θ : ℝ,
      photonTorusAffineMap 1 (θ + 4 * Real.pi) = photonTorusAffineMap 1 θ + 6 * Real.pi := by
    intro θ
    unfold photonTorusAffineMap
    rw [hr_div_sE, hr_eq_sE]
    simp only [Nat.cast_one, pow_one, one_mul, div_one]
    have hsin4 : Real.sin (θ + 4 * Real.pi) = Real.sin θ := by
      have hsplit : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
      rw [hsplit, Real.sin_add_two_pi, Real.sin_add_two_pi]
    rw [hsin4]
    ring
  have hθ_shift : ∀ s : ℝ,
      photonTorusAngle 1 le_rfl (s + 6 * Real.pi) =
        photonTorusAngle 1 le_rfl s + 4 * Real.pi := by
    intro s
    apply hS_bij.1
    have hright : ∀ u : ℝ, photonTorusAffineMap 1 (photonTorusAngle 1 le_rfl u) = u :=
      Function.surjInv_eq hS_surj
    rw [hright (s + 6 * Real.pi), hS_shift (photonTorusAngle 1 le_rfl s), hright s]
  intro s
  unfold photonTorusGeodesic4
  dsimp only
  rw [hθ_shift s, ← hr_eq_sE]
  have hcos4 : Real.cos (photonTorusAngle 1 le_rfl s + 4 * Real.pi) =
      Real.cos (photonTorusAngle 1 le_rfl s) := by
    have hsplit : photonTorusAngle 1 le_rfl s + 4 * Real.pi =
        (photonTorusAngle 1 le_rfl s + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [hsplit, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hsin4 : Real.sin (photonTorusAngle 1 le_rfl s + 4 * Real.pi) =
      Real.sin (photonTorusAngle 1 le_rfl s) := by
    have hsplit : photonTorusAngle 1 le_rfl s + 4 * Real.pi =
        (photonTorusAngle 1 le_rfl s + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [hsplit, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [hcos4, hsin4]
  have hr_prod : photonTorusRadius 1 * photonTorusRadius 1 = 1 / 2 := by
    nlinarith [hr_sq]
  have hneg_prod : -photonTorusRadius 1 * photonTorusRadius 1 = -(1 / 2 : ℝ) := by
    linarith [hr_prod]
  ext μ
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite,
      mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3,
      Int.cast_neg, Int.cast_one]
  · rw [hr_prod]; ring
  · rw [hneg_prod]; ring
  · ring
  · ring

theorem no_t_invariant_carleman_sweep_across_vacuum_photon_torus_holds :
    Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus := by
  refine no_t_invariant_carleman_sweep_across_vacuum_photon_torus_of_geodesic1
    ⟨photonTorusGeodesic4 1 le_rfl,
      (isZeroEnergyNullGeodesic4_photonTorusGeodesic4 (n := 1) le_rfl).1,
      fun s => by
        have h := (isZeroEnergyNullGeodesic4_photonTorusGeodesic4 (n := 1) le_rfl).2 s
        rw [pow_one] at h
        norm_num at h ⊢
        exact h,
      photonTorusGeodesic4_one_quasiPeriodic⟩

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
