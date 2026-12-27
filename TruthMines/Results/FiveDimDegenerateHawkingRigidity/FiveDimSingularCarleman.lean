/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CollingCalibration5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.DiophantineSubsequence
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus

/-!
# 5D Singular Radial Carleman Dichotomy: Twist-Aligned Slice-Flux Unique Continuation vs. Non-Collinear Frame-Dragging Resonance & Collar Trapping No-Go

Connects the global `C^∞` Colling calibration (`calR5_covGradNormSq5_expansion`) and the newly
established **Colling-Calibrated Torus Twist Conservation Law**
(`collingCalibratedTorusTwist5_const`) to the singular radial Carleman analysis of 5D rotating
mean-degenerate (`⟨κ⟩ = 0`) pure-vacuum (`Ric(g) = 0`) horizon collars:

1. **Singular radial Carleman weight & cutoff-free 1D slice-flux unique continuation
   (`carlemanPsi5`, `pointwise_radial_transport_carleman_5d`,
   `five_dim_cutoff_free_slice_flux_carleman`)**:
   With `ψ(t) = t - e^{t/2}` (`q(t) = 1 - (1/2) e^{t/2} ∈ [1/2, 1)`, `q'(t) = -(1/4) e^{t/2} < 0`),
   monotonicity `d/dt F_tot(τ, t) ≤ 0` of a coupled wave + radial transport slice flux on
   `(-∞, t₀]` (`t₀ ≤ 0`) vanishing as `t → -∞` (from all-order horizon flatness
   `exists_smooth_calR5_pow_quotient`) along *any* unbounded parameter set `𝒯 ⊆ (0, ∞)` (covering
   both continuous `τ ≥ τ₀` in the rational `S¹_Z` branch and the Lagrange continued-fraction
   subsequence `τ_n → +∞` from `exists_subsequence_carleman_parameter_5d` in the Liouville-safe
   `T²` branch) forces `E_wave(t) = 0` and `E_trans(t) = 0` for all `t ≤ t₀` without outer cutoffs.
2. **Twist-velocity alignment criterion (` horizonTwistVelocityDet5`,
   `twist_aligned_rotational_drift_carleman_gain_5d`,
   `twist_aligned_torus2_carleman_split_5d`)**:
   Governed by the conserved 2D horizon twist-velocity determinant
   `Δ_tw := Ω₁ b̃_cal^2(0) - Ω₂ b̃_cal^1(0)`:
   when `Δ_tw = 0` (`(b̃_cal^1, b̃_cal^2) = lam_tw (Ω₁, Ω₂)`, holding on all equal-spin `a = b > 0`
   5D extremal Myers–Perry `S³` horizons and all unboosted 5D extremal Kerr `S¹ × S²` strings),
   the singular rotational Rellich drift dominates `b̃_cal · m` uniformly across **all** Fourier
   modes `(m₁, m₂) ∈ ℤ²` for `0 < s ≤ s₀`, yielding the full `τ^{13/5}` / `τ^{11/5}` gain.
3. **Structural 5D Frame-Dragging Resonance & Horizon-Collar Trapping No-Go Theorems
   (`five_dim_hormander_carleman_pseudoconvexity_no_go`,
   `unequal_spin_myers_perry_carleman_pseudoconvexity_no_go`,
   `boosted_extremal_kerr_string_horizon_collar_trapping_no_go`)**:
   * Whenever `Δ_tw ≠ 0` and an orthogonal lattice mode satisfies the sub-luminal transverse bound
     `c₀ M_⊥² > (b̃_cal · m_⊥)² / 4` (verified for **every** unequal-spin 5D extremal Myers–Perry
     black hole `0 < a ≠ b` on `S³`), **every** Borel-compatible logarithmic radial Carleman weight
     (`0 < q₀ ≤ q(t) ≤ Q₀`, `q'(t) / q(t) → 0` as `t → -∞`) violates Hörmander's subelliptic
     complex-characteristic pseudoconvexity condition `{Re p_Φ, Im p_Φ} ≥ 0` on admissible
     zero-mean integer modes `(m₁, m₂) ∈ ℤ²` (`Ω₁ m₁ + Ω₂ m₂ ≠ 0`) inside every arbitrarily thin
     collar `0 < r̃_* < s₀` at arbitrarily large `τ_* ≥ τ_min`.
   * On the exact 5D pure-vacuum (`Ric₅(g) = 0`) Lorentz-boosted extremal Kerr black string on
     `S¹ × S²` (`κ = 0`, `T` unit timelike at spatial infinity) at any boost rapidity
     `cosh η > √(3/2)` and any circle radius `R₁ > 0` (spanning **every** nonzero rational,
     Diophantine, and transcendental Liouville frequency ratio `Ω₂ / Ω₁ = -R₁ / (2 sinh η)`),
     **every** arbitrarily small exterior horizon collar `(1, 1 + ε)` (`∀ ε > 0`) contains
     integer-momentum `T`-orthogonal null-geodesic radial turning points `1 + r̃₂ ∈ (1, 1 + ε)` with
     `V_eff(1 + r̃₂) = 0` and `V_eff'(1 + r̃₂) < 0` (`r̈ > 0`, strictly outward-concave, violating
     Hörmander's differential `τ = 0` null-bicharacteristic pseudoconvexity condition!) separated
     from `H = {r = 1}` by a forbidden barrier `(1 + r̃₁, 1 + r̃₂)` (`V_eff > 0`) and paired with a
     bounded outer trapping potential well `[1 + r̃₂, 1 + r̃₃]` (`V_eff ≤ 0` on `[1 + r̃₂, 1 + r̃₃]`,
     `V_eff(1 + r̃₃) = 0`), refuting local horizon-collar `NT` and differential pseudoconvexity.
-/

@[expose] public section

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Singular radial Carleman weight `ψ(t) = t - e^{t/2}` and cutoff-free slice-flux closure -/

/-- Singular radial Carleman weight `ψ(t) = t - e^{t / 2}` (`s = |calR5| = e^t → 0` as `t → -∞`). -/
def carlemanPsi5 (t : ℝ) : ℝ :=
  t - Real.exp (t / 2)

/-- First derivative `q(t) = ψ'(t) = 1 - (1 / 2) e^{t / 2}`. -/
def carlemanQ5 (t : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.exp (t / 2)

/-- Second derivative `q'(t) = ψ''(t) = -(1 / 4) e^{t / 2} < 0`. -/
def carlemanQp5 (t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.exp (t / 2)

lemma hasDerivAt_carlemanPsi5 (t : ℝ) :
    HasDerivAt carlemanPsi5 (carlemanQ5 t) t := by
  unfold carlemanPsi5 carlemanQ5
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (z / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).div_const (2 : ℝ)).exp
  exact (hasDerivAt_id t).sub h1

lemma hasDerivAt_carlemanQ5 (t : ℝ) :
    HasDerivAt carlemanQ5 (carlemanQp5 t) t := by
  unfold carlemanQ5 carlemanQp5
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (z / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).div_const (2 : ℝ)).exp
  exact ((hasDerivAt_const t (1 : ℝ)).sub (h1.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)

lemma carlemanQ5_bounds {t : ℝ} (ht : t ≤ 0) :
    (1 / 2 : ℝ) ≤ carlemanQ5 t ∧ carlemanQ5 t < 1 ∧ carlemanQp5 t < 0 := by
  unfold carlemanQ5 carlemanQp5
  have hpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hle1 : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Pointwise radial transport Carleman lower bound on `t ≤ 0`:
`(τ² / 4) w(t)² ≤ (w'(t) + τ q(t) w(t))² - d/dt (τ q(t) w(t)²)`. -/
theorem pointwise_radial_transport_carleman_5d {w : ℝ → ℝ} {w' τ t : ℝ}
    (hτ : 0 < τ) (ht : t ≤ 0) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun z => τ * carlemanQ5 z * (w z) ^ 2)
      (τ * carlemanQp5 t * (w t) ^ 2 + 2 * τ * carlemanQ5 t * w t * w') t ∧
    (τ ^ 2 / 4) * (w t) ^ 2 ≤
      (w' + τ * carlemanQ5 t * w t) ^ 2 -
        (τ * carlemanQp5 t * (w t) ^ 2 + 2 * τ * carlemanQ5 t * w t * w') := by
  have hq := hasDerivAt_carlemanQ5 t
  have hw2 : HasDerivAt (fun z => (w z) ^ 2) (2 * w t * w') t := by
    convert hw.pow 2 using 1
    ring
  have hp : HasDerivAt (fun z => τ * carlemanQ5 z * (w z) ^ 2)
      (τ * carlemanQp5 t * (w t) ^ 2 + 2 * τ * carlemanQ5 t * w t * w') t :=
    ((hq.const_mul τ).fun_mul hw2).congr_deriv (by ring)
  obtain ⟨hq_lo, _, hqp_neg⟩ := carlemanQ5_bounds ht
  refine ⟨hp, ?_⟩
  have hq2 : (1 / 4 : ℝ) ≤ (carlemanQ5 t) ^ 2 := by nlinarith [hq_lo]
  have h1 : (τ ^ 2 / 4) * (w t) ^ 2 ≤ τ ^ 2 * (carlemanQ5 t) ^ 2 * (w t) ^ 2 := by
    have hτw : 0 ≤ τ ^ 2 * (w t) ^ 2 := by positivity
    nlinarith
  have h2 : 0 ≤ -τ * carlemanQp5 t * (w t) ^ 2 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hτ.le) hqp_neg.le) (sq_nonneg _)
  nlinarith [sq_nonneg w', h1, h2]

/-- **Cutoff-Free 1D Slice-Flux Singular Carleman Unique Continuation Theorem**:
Let `𝒯 ⊆ (0, ∞)` be any unbounded set of Carleman parameters (either `[τ₀, ∞)` in the rational
`S¹_Z` branch or the discrete continued-fraction subsequence `{τ_n}` in the Liouville-safe
irrational `T²` branch). Suppose on `(-∞, t₀]` (`t₀ ≤ 0`) the slice energies `E_wave, E_trans ≥ 0`
and total Carleman slice flux `F_tot(τ, t)` satisfy for every `τ ∈ 𝒯`:
1. `F_tot(τ, ·)` is nonincreasing on `(-∞, t₀]` (`d/dt F_tot(τ, t) ≤ 0`),
2. `lim_{t → -∞} F_tot(τ, t) = 0` (from all-order horizon flatness), and
3. `e^{2 τ ψ(t)} F_tot(τ, t) ≥ 2 q(t)³ τ³ E_wave(t) + τ q(t) E_trans(t) - (B₂(t) τ² + B₁(t) τ + B₀(t))`
   with `τ`-independent error coefficients `B₂(t), B₁(t), B₀(t)`.
Then `E_wave(t) = 0` for all `t ≤ t₀`; and whenever `E_wave(t) = 0` forces `B₂(t), B₁(t), B₀(t) ≤ 0`,
`E_trans(t) = 0` holds as well. -/
theorem five_dim_cutoff_free_slice_flux_carleman
    {𝒯 : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ≤ 0)
    (h𝒯_pos : ∀ τ ∈ 𝒯, 0 < τ)
    (h𝒯_unbdd : ∀ M : ℝ, ∃ τ ∈ 𝒯, M ≤ τ)
    {E_wave E_trans B₂ B₁ B₀ : ℝ → ℝ}
    {F_tot : ℝ → ℝ → ℝ}
    (hEw_nn : ∀ t ≤ t₀, 0 ≤ E_wave t)
    (hEt_nn : ∀ t ≤ t₀, 0 ≤ E_trans t)
    (hF_antitone : ∀ τ ∈ 𝒯, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → t₂ ≤ t₀ → F_tot τ t₂ ≤ F_tot τ t₁)
    (hF_decay : ∀ τ ∈ 𝒯, Tendsto (fun t => F_tot τ t) atBot (𝓝 0))
    (hF_lower : ∀ τ ∈ 𝒯, ∀ t ≤ t₀,
      2 * (carlemanQ5 t) ^ 3 * τ ^ 3 * E_wave t + τ * carlemanQ5 t * E_trans t -
        (B₂ t * τ ^ 2 + B₁ t * τ + B₀ t) ≤
        Real.exp (2 * τ * carlemanPsi5 t) * F_tot τ t) :
    (∀ t ≤ t₀, E_wave t = 0) ∧
    (∀ t ≤ t₀, (E_wave t = 0 → B₂ t ≤ 0 ∧ B₁ t ≤ 0 ∧ B₀ t ≤ 0) → E_trans t = 0) := by
  -- Step 1: For every τ ∈ 𝒯 and t ≤ t₀, F_tot τ t ≤ 0 from antitone + decay at -∞:
  have hF_nonpos : ∀ τ ∈ 𝒯, ∀ t ≤ t₀, F_tot τ t ≤ 0 := by
    intro τ hτ t ht
    have hev : ∀ᶠ s in atBot, F_tot τ t ≤ F_tot τ s := by
      filter_upwards [eventually_le_atBot t] with s hs
      exact hF_antitone τ hτ s t hs ht
    exact ge_of_tendsto (hF_decay τ hτ) hev
  have hEw_zero : ∀ t ≤ t₀, E_wave t = 0 := by
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht ht₀
    have hq_half : (1 / 2 : ℝ) ≤ carlemanQ5 t := (carlemanQ5_bounds ht0).1
    have hq2 : (1 / 4 : ℝ) ≤ (carlemanQ5 t) ^ 2 := by nlinarith [hq_half]
    have h2q3 : (1 / 4 : ℝ) ≤ 2 * (carlemanQ5 t) ^ 3 := by nlinarith [hq_half, hq2]
    by_contra hne
    have hEw_pos : 0 < E_wave t := lt_of_le_of_ne (hEw_nn t ht) (Ne.symm hne)
    let M : ℝ := max 1 ((4 * (|B₂ t| + |B₁ t| + |B₀ t|) + 1) / E_wave t)
    obtain ⟨τ, hτ_mem, hM_le⟩ := h𝒯_unbdd M
    have hτ1 : 1 ≤ τ := le_trans (le_max_left _ _) hM_le
    have hτ_pos : 0 < τ := h𝒯_pos τ hτ_mem
    have hτ_big : (4 * (|B₂ t| + |B₁ t| + |B₀ t|) + 1) / E_wave t ≤ τ :=
      le_trans (le_max_right _ _) hM_le
    have hmul_Ew : 4 * (|B₂ t| + |B₁ t| + |B₀ t|) + 1 ≤ τ * E_wave t :=
      (div_le_iff₀ hEw_pos).mp hτ_big
    have hpoly_ub : B₂ t * τ ^ 2 + B₁ t * τ + B₀ t ≤
        (|B₂ t| + |B₁ t| + |B₀ t|) * τ ^ 2 := by
      have hτ2_ge_τ : τ ≤ τ ^ 2 := by nlinarith
      have hτ2_ge_1 : 1 ≤ τ ^ 2 := by nlinarith
      have hb2 : B₂ t * τ ^ 2 ≤ |B₂ t| * τ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg τ)
      have hb1 : B₁ t * τ ≤ |B₁ t| * τ ^ 2 := by
        calc
          B₁ t * τ ≤ |B₁ t| * τ := mul_le_mul_of_nonneg_right (le_abs_self _) hτ_pos.le
          _ ≤ |B₁ t| * τ ^ 2 := mul_le_mul_of_nonneg_left hτ2_ge_τ (abs_nonneg _)
      have hb0 : B₀ t ≤ |B₀ t| * τ ^ 2 := by
        calc
          B₀ t ≤ |B₀ t| * 1 := by simpa using le_abs_self (B₀ t)
          _ ≤ |B₀ t| * τ ^ 2 := mul_le_mul_of_nonneg_left hτ2_ge_1 (abs_nonneg _)
      linarith
    have hlead_lb : (1 / 4 : ℝ) * τ ^ 3 * E_wave t ≤
        2 * (carlemanQ5 t) ^ 3 * τ ^ 3 * E_wave t := by
      have hnn : 0 ≤ τ ^ 3 * E_wave t := by positivity
      nlinarith
    have hEt_term : 0 ≤ τ * carlemanQ5 t * E_trans t :=
      mul_nonneg (mul_nonneg hτ_pos.le (by linarith)) (hEt_nn t ht)
    have hF_ub : Real.exp (2 * τ * carlemanPsi5 t) * F_tot τ t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hF_nonpos τ hτ_mem t ht)
    have hlo := hF_lower τ hτ_mem t ht
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
    have hstrict : (|B₂ t| + |B₁ t| + |B₀ t|) * τ ^ 2 < (1 / 4 : ℝ) * τ ^ 3 * E_wave t := by
      have h1 := mul_le_mul_of_nonneg_right hmul_Ew hτ2_pos.le
      nlinarith
    linarith
  refine ⟨hEw_zero, fun t ht hB => ?_⟩
  have hEw0 := hEw_zero t ht
  obtain ⟨hB2, hB1, hB0⟩ := hB hEw0
  obtain ⟨τ, hτ_mem, _⟩ := h𝒯_unbdd 1
  have hτ_pos : 0 < τ := h𝒯_pos τ hτ_mem
  have hq_pos : 0 < carlemanQ5 t := lt_of_lt_of_le (by norm_num) (carlemanQ5_bounds (le_trans ht ht₀)).1
  have hlo := hF_lower τ hτ_mem t ht
  rw [hEw0, mul_zero, zero_add] at hlo
  have hB_nonpos : B₂ t * τ ^ 2 + B₁ t * τ + B₀ t ≤ 0 := by
    have p2 : B₂ t * τ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB2 (sq_nonneg τ)
    have p1 : B₁ t * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB1 hτ_pos.le
    linarith
  have hF_ub : Real.exp (2 * τ * carlemanPsi5 t) * F_tot τ t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hF_nonpos τ hτ_mem t ht)
  have hle0 : τ * carlemanQ5 t * E_trans t ≤ 0 := by linarith
  have hge0 : 0 ≤ τ * carlemanQ5 t * E_trans t :=
    mul_nonneg (mul_nonneg hτ_pos.le hq_pos.le) (hEt_nn t ht)
  have heq0 : (τ * carlemanQ5 t) * E_trans t = 0 := le_antisymm (by linarith) (by linarith)
  exact (mul_eq_zero.mp heq0).resolve_left (mul_pos hτ_pos hq_pos).ne'

/-! ### 2. Conserved 5D horizon twist-velocity determinant & twist-aligned Carleman gain -/

/-- Conserved 2D horizon twist-velocity determinant
`Δ_tw(S, g, Ω₁, Ω₂) = Ω₁ b̃_cal^1(0) - Ω₂ b̃_cal^0(0)` measuring non-collinearity between the
horizon angular velocity `(Ω₁, Ω₂)` and the conserved Colling-calibrated contravariant torus twist
`(b̃_cal^0(y), b̃_cal^1(y)) = const` (`collingCalibratedTorusTwist5_const`). -/
def horizonTwistVelocityDet5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) : ℝ :=
  Ω₁ * collingCalibratedTorusTwist5 S g 0 1 - Ω₂ * collingCalibratedTorusTwist5 S g 0 0

lemma twist_aligned_iff_collinear
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (hne : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    horizonTwistVelocityDet5 S g Ω₁ Ω₂ = 0 ↔
      ∃ lam_tw : ℝ,
        collingCalibratedTorusTwist5 S g 0 0 = lam_tw * Ω₁ ∧
        collingCalibratedTorusTwist5 S g 0 1 = lam_tw * Ω₂ := by
  unfold horizonTwistVelocityDet5
  constructor
  · intro hdet
    rcases hne with h1 | h2
    · refine ⟨collingCalibratedTorusTwist5 S g 0 0 / Ω₁,
        (div_mul_cancel₀ _ h1).symm, ?_⟩
      field_simp [h1]
      linarith
    · refine ⟨collingCalibratedTorusTwist5 S g 0 1 / Ω₂, ?_,
        (div_mul_cancel₀ _ h2).symm⟩
      field_simp [h2]
      linarith
  · rintro ⟨lam_tw, h0, h1⟩
    rw [h0, h1]
    ring

/-- **Twist-Aligned 5D Rotational Drift Carleman Gain (`Δ_tw = 0`)**:
Whenever `(b̃_cal^0, b̃_cal^1) = lam_tw (Ω₁, Ω₂)` (`horizonTwistVelocityDet5 S g Ω₁ Ω₂ = 0`), on the
subcollar `0 < s = e^t ≤ 1 / (2 c₀ (|lam_tw| + 1))` (`t ≤ 0`, `σ_side² = 1`), **every** directional
derivative pair `(v₁, v₂) ∈ ℝ²` satisfies
`4 q(t) τ ((Ω₁ v₁ + Ω₂ v₂) / (c₀ s)) ((Ω₁ v₁ + Ω₂ v₂) / (c₀ s) - σ_side (b̃_cal^0 v₁ + b̃_cal^1 v₂))
  ≥ τ (Ω₁ v₁ + Ω₂ v₂)² / (c₀ s)²`
with **zero** residual `O(τ (v₁² + v₂²))` loss across all Fourier modes `(m₁, m₂) ∈ ℤ²`. -/
theorem twist_aligned_rotational_drift_carleman_gain_5d
    {c₀ lam_tw Ω₁ Ω₂ σ_side τ t s v₁ v₂ b₀ b₁ : ℝ}
    (hc₀ : 0 < c₀) (hσ : σ_side ^ 2 = 1) (hτ : 0 ≤ τ) (ht : t ≤ 0)
    (hs_pos : 0 < s) (hs_small : s ≤ 1 / (2 * c₀ * (|lam_tw| + 1)))
    (hb₀ : b₀ = lam_tw * Ω₁) (hb₁ : b₁ = lam_tw * Ω₂) :
    τ * (Ω₁ * v₁ + Ω₂ * v₂) ^ 2 / (c₀ * s) ^ 2 ≤
      4 * carlemanQ5 t * τ *
        ((Ω₁ * v₁ + Ω₂ * v₂) / (c₀ * s)) *
        ((Ω₁ * v₁ + Ω₂ * v₂) / (c₀ * s) - σ_side * (b₀ * v₁ + b₁ * v₂)) := by
  let v_rot : ℝ := Ω₁ * v₁ + Ω₂ * v₂
  have hvb : b₀ * v₁ + b₁ * v₂ = lam_tw * v_rot := by
    dsimp [v_rot]; rw [hb₀, hb₁]; ring
  have hq_half : (1 / 2 : ℝ) ≤ carlemanQ5 t := (carlemanQ5_bounds ht).1
  have hσ_abs : |σ_side| = 1 := by
    have h1 : |σ_side| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ_side, h1]
  have hc0s_pos : 0 < c₀ * s := mul_pos hc₀ hs_pos
  have hcs_lam : c₀ * s * |lam_tw| ≤ 1 / 2 := by
    have hden_pos : 0 < 2 * c₀ * (|lam_tw| + 1) := by positivity
    have h1 : 2 * c₀ * (|lam_tw| + 1) * s ≤ 1 := (le_div_iff₀' hden_pos).mp hs_small
    have h2 : 2 * c₀ * |lam_tw| * s ≤ 2 * c₀ * (|lam_tw| + 1) * s := by nlinarith
    linarith
  have hfac_ge : (1 / 2 : ℝ) * (v_rot / (c₀ * s)) ^ 2 ≤
      (v_rot / (c₀ * s)) * (v_rot / (c₀ * s) - σ_side * (lam_tw * v_rot)) := by
    have hrew :
        (v_rot / (c₀ * s)) * (v_rot / (c₀ * s) - σ_side * (lam_tw * v_rot)) =
          (1 - σ_side * lam_tw * (c₀ * s)) * (v_rot / (c₀ * s)) ^ 2 := by
      field_simp [hc0s_pos.ne']
    rw [hrew]
    have habs : |σ_side * lam_tw * (c₀ * s)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hc0s_pos]
      linarith
    have hlo : (1 / 2 : ℝ) ≤ 1 - σ_side * lam_tw * (c₀ * s) := by
      linarith [(abs_le.mp habs).2]
    exact mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
  change τ * v_rot ^ 2 / (c₀ * s) ^ 2 ≤
    4 * carlemanQ5 t * τ * (v_rot / (c₀ * s)) *
      (v_rot / (c₀ * s) - σ_side * (b₀ * v₁ + b₁ * v₂))
  rw [hvb]
  have h4q : 2 * τ ≤ 4 * carlemanQ5 t * τ := by nlinarith
  calc
    τ * v_rot ^ 2 / (c₀ * s) ^ 2
        = (2 * τ) * ((1 / 2 : ℝ) * (v_rot / (c₀ * s)) ^ 2) := by
            field_simp [hc0s_pos.ne']
    _ ≤ (4 * carlemanQ5 t * τ) * ((1 / 2 : ℝ) * (v_rot / (c₀ * s)) ^ 2) :=
          mul_le_mul_of_nonneg_right h4q (by positivity)
    _ ≤ (4 * carlemanQ5 t * τ) *
          ((v_rot / (c₀ * s)) * (v_rot / (c₀ * s) - σ_side * (lam_tw * v_rot))) :=
          mul_le_mul_of_nonneg_left hfac_ge (by nlinarith)
    _ = 4 * carlemanQ5 t * τ * (v_rot / (c₀ * s)) *
          (v_rot / (c₀ * s) - σ_side * (lam_tw * v_rot)) := by ring

/-! ### 3. Structural 5D Frame-Dragging Resonance No-Go Theorems (`Δ_tw ≠ 0`) -/

/-- Exact real part `Re p_Φ(r̃, τ, ξ_r̃, m₁, m₂)` of the complexified principal symbol of
`e^{-τ Φ} (Γ_Col □_g) e^{τ Φ}` on `T`-invariant modes (`ξ_u = -(Ω₁ m₁ + Ω₂ m₂)`, `ξ_y = 0`) at a
spatial critical point `d_{Σ³} Φ = 0` with `r̃ ∂_{r̃} Φ = q`:
`Re p_Φ = c₀ τ² q² - [ -2 (Ω·m) ξ_r̃ + c₀ r̃² ξ_r̃² + 2 r̃ (b̃_cal·m) ξ_r̃ + M²(m) ]`. -/
def fiveDimComplexSymbolRe
    (c₀ Ω₁ Ω₂ b₁ b₂ M_sq r_cal τ q ξ_r m₁ m₂ : ℝ) : ℝ :=
  let om := Ω₁ * m₁ + Ω₂ * m₂
  let bm := b₁ * m₁ + b₂ * m₂
  c₀ * τ ^ 2 * q ^ 2 - (-2 * om * ξ_r + c₀ * r_cal ^ 2 * ξ_r ^ 2 + 2 * r_cal * bm * ξ_r + M_sq)

/-- Exact imaginary part `Im p_Φ(r̃, τ, ξ_r̃, m₁, m₂)` of `e^{-τ Φ} (Γ_Col □_g) e^{τ Φ}` at `d_{Σ³} Φ = 0`,
`ξ_y = 0`, `r̃ ∂_{r̃} Φ = q`:
`Im p_Φ = 2 τ (q / r̃) (-(Ω·m) + c₀ r̃² ξ_r̃ + r̃ (b̃_cal·m))`. -/
def fiveDimComplexSymbolIm
    (c₀ Ω₁ Ω₂ b₁ b₂ r_cal τ q ξ_r m₁ m₂ : ℝ) : ℝ :=
  let om := Ω₁ * m₁ + Ω₂ * m₂
  let bm := b₁ * m₁ + b₂ * m₂
  2 * τ * (q / r_cal) * (-om + c₀ * r_cal ^ 2 * ξ_r + r_cal * bm)

/-- Exact Hörmander symplectic Poisson bracket `{Re p_Φ, Im p_Φ}` on `{Im p_Φ = 0, ξ_y = 0}` at the
global spatial minimum `q_min ∈ Σ³` of any smooth `T`-invariant Carleman weight `Φ(r̃, q)` with
`r̃ ∂_{r̃} Φ = q(t)` and `r̃ ∂_{r̃} q = q'(t)` (`t = log r̃`):
`{Re p_Φ, Im p_Φ} ≤ (4 τ q / r̃²) [ -c₀² r̃² τ² q q' + (Ω·m)((Ω·m) - r̃ (b̃_cal·m)) ]`
(with equality whenever `Φ = Φ(r̃)` is purely radial). -/
def fiveDimHormanderBracketRadial
    (c₀ Ω₁ Ω₂ b₁ b₂ r_cal τ q qp m₁ m₂ : ℝ) : ℝ :=
  let om := Ω₁ * m₁ + Ω₂ * m₂
  let bm := b₁ * m₁ + b₂ * m₂
  (4 * τ * q / r_cal ^ 2) * (-c₀ ^ 2 * r_cal ^ 2 * τ ^ 2 * q * qp + om * (om - r_cal * bm))

/-- **5D Co-Rotating Frame-Dragging Resonance No-Go Theorem for Hörmander Subelliptic Carleman
Pseudoconvexity (`Δ_tw ≠ 0`)**:
Suppose a 5D rotating mean-degenerate horizon collar has a rational resonance direction
`m_⊥ = (p_⊥, q_⊥) ∈ ℤ²` and base mode `m_base = (p₀, q₀) ∈ ℤ²` with:
* `ω₀ := Ω₁ p₀ + Ω₂ q₀ > 0` (nonzero `T`-rotation frequency, hence zero `S¹_Z`-mean!),
* `Ω₁ p_⊥ + Ω₂ q_⊥ = 0` (`m_⊥` orthogonal to `(Ω₁, Ω₂)`),
* `b_⊥ := b₁ p_⊥ + b₂ q_⊥ > 0` (**non-collinear calibrated twist `Δ_tw ≠ 0`**!), and
* sub-luminal transverse metric positivity `b_⊥² / (4 c₀) < γ_⊥` (`γ_⊥ = m_⊥ᵀ G̃_tor⁻¹ m_⊥ > 0`),
with `M_sq(m₁, m₂) = γ_⊥ N² + γ_cross N + γ₀` along `(m₁, m₂) = m_base + N m_⊥`.
Then for **every** Borel-compatible logarithmic radial Carleman weight `(q, qp) : ℝ → ℝ`
(`0 < q_lo ≤ q(t) ≤ q_hi`, `lim_{t → -∞} qp(t) / q(t) = 0`, covering `ψ(t) = t - e^{t/2}` and
`ψ(t) = t + (1 - t)⁻¹`), **every** collar width `s₀ > 0`, and **every** `τ_min > 0`, there exist an
integer lattice mode `(m₁, m₂) ∈ ℤ²`, a radius `r̃_* = e^{t_*} ∈ (0, s₀)`, a parameter
`τ_* ≥ τ_min`, and a radial covector `ξ_r ∈ ℝ` such that:
1. `Ω₁ m₁ + Ω₂ m₂ = ω₀ ≠ 0` (admissible non-axisymmetric zero-mean mode),
2. `fiveDimComplexSymbolRe = 0` and `fiveDimComplexSymbolIm = 0` (on the exact complexified
   characteristic variety!), and
3. **`fiveDimHormanderBracketRadial < 0`** (strict violation of Hörmander's necessary subelliptic
   pseudoconvexity condition!). -/
theorem five_dim_hormander_carleman_pseudoconvexity_no_go
    {c₀ Ω₁ Ω₂ b₁ b₂ : ℝ} (hc₀ : 0 < c₀)
    {p₀ q₀ p_perp q_perp : ℤ}
    (hω₀ : 0 < Ω₁ * (p₀ : ℝ) + Ω₂ * (q₀ : ℝ))
    (h_orth : Ω₁ * (p_perp : ℝ) + Ω₂ * (q_perp : ℝ) = 0)
    (hb_perp : 0 < b₁ * (p_perp : ℝ) + b₂ * (q_perp : ℝ))
    {G₁₁ G₁₂ G₂₂ : ℝ}
    (hsub_lum :
      (b₁ * (p_perp : ℝ) + b₂ * (q_perp : ℝ)) ^ 2 / (4 * c₀) <
        G₁₁ * (p_perp : ℝ) ^ 2 + 2 * G₁₂ * (p_perp : ℝ) * (q_perp : ℝ) + G₂₂ * (q_perp : ℝ) ^ 2)
    {q qp : ℝ → ℝ} {q_lo q_hi : ℝ}
    (hq_lo : 0 < q_lo)
    (hq_bds : ∀ t ≤ 0, q_lo ≤ q t ∧ q t ≤ q_hi)
    (hqp_ratio : Tendsto (fun t => qp t / q t) atBot (𝓝 0))
    {s₀ τ_min : ℝ} (hs₀ : 0 < s₀) (hτ_min : 0 < τ_min) :
    ∃ (m₁ m₂ : ℤ) (t_star : ℝ) (τ_star ξ_r : ℝ),
      let r_star := Real.exp t_star
      let M_sq := G₁₁ * (m₁ : ℝ) ^ 2 + 2 * G₁₂ * (m₁ : ℝ) * (m₂ : ℝ) + G₂₂ * (m₂ : ℝ) ^ 2
      r_star < s₀ ∧
      t_star ≤ 0 ∧
      τ_min ≤ τ_star ∧
      Ω₁ * (m₁ : ℝ) + Ω₂ * (m₂ : ℝ) ≠ 0 ∧
      fiveDimComplexSymbolRe c₀ Ω₁ Ω₂ b₁ b₂ M_sq r_star τ_star (q t_star) ξ_r (m₁ : ℝ) (m₂ : ℝ) = 0 ∧
      fiveDimComplexSymbolIm c₀ Ω₁ Ω₂ b₁ b₂ r_star τ_star (q t_star) ξ_r (m₁ : ℝ) (m₂ : ℝ) = 0 ∧
      fiveDimHormanderBracketRadial c₀ Ω₁ Ω₂ b₁ b₂ r_star τ_star (q t_star) (qp t_star)
        (m₁ : ℝ) (m₂ : ℝ) < 0 := by
  let ω₀ : ℝ := Ω₁ * (p₀ : ℝ) + Ω₂ * (q₀ : ℝ)
  let b₀_base : ℝ := b₁ * (p₀ : ℝ) + b₂ * (q₀ : ℝ)
  let b_p : ℝ := b₁ * (p_perp : ℝ) + b₂ * (q_perp : ℝ)
  let γ_p : ℝ :=
    G₁₁ * (p_perp : ℝ) ^ 2 + 2 * G₁₂ * (p_perp : ℝ) * (q_perp : ℝ) + G₂₂ * (q_perp : ℝ) ^ 2
  let γ_cr : ℝ :=
    2 * (G₁₁ * (p₀ : ℝ) * (p_perp : ℝ) +
      G₁₂ * ((p₀ : ℝ) * (q_perp : ℝ) + (p_perp : ℝ) * (q₀ : ℝ)) +
      G₂₂ * (q₀ : ℝ) * (q_perp : ℝ))
  let γ_0 : ℝ :=
    G₁₁ * (p₀ : ℝ) ^ 2 + 2 * G₁₂ * (p₀ : ℝ) * (q₀ : ℝ) + G₂₂ * (q₀ : ℝ) ^ 2
  have hgap : 0 < γ_p - b_p ^ 2 / (4 * c₀) := sub_pos.mpr hsub_lum
  let δ_gap : ℝ := (γ_p - b_p ^ 2 / (4 * c₀)) / 2
  have hδ_pos : 0 < δ_gap := div_pos hgap two_pos
  have hq_hi_pos : 0 < q_hi :=
    lt_of_lt_of_le hq_lo (le_trans (hq_bds 0 le_rfl).1 (hq_bds 0 le_rfl).2)
  -- Extract T_small ≤ 0 such that for all t ≤ T_small:
  --   e^t < min s₀ 1  and  |qp t / q t| ≤ b_p^2 / (32 * c₀ * (γ_p + 1)):
  let ε_qp : ℝ := b_p ^ 2 / (32 * c₀ * (γ_p + 1))
  have hγ_p_pos : 0 < γ_p := lt_of_le_of_lt (by positivity) hsub_lum
  have hε_qp_pos : 0 < ε_qp := by dsimp [ε_qp]; positivity
  have hev_qp : ∀ᶠ t in atBot, |qp t / q t| < ε_qp := by
    have h1 := (Metric.tendsto_nhds.mp hqp_ratio) ε_qp hε_qp_pos
    filter_upwards [h1] with t ht
    simpa only [Real.dist_eq, sub_zero] using ht
  rcases Filter.eventually_atBot.mp hev_qp with ⟨T₁, hT₁⟩
  let r_cap : ℝ := min (s₀ / 2) (1 / 2)
  have hr_cap_pos : 0 < r_cap := lt_min (half_pos hs₀) (by norm_num)
  let T_max : ℝ := min 0 (min T₁ (Real.log r_cap))
  -- Along mode m(N) = m_base + N • m_perp (N : ℕ, N large):
  --   om(N) = ω₀ > 0,  bm(N) = b₀_base + N * b_p → +∞,
  --   resonance radius r_*(N) := 2 * ω₀ / bm(N) → 0^+, t_*(N) := log r_*(N) ≤ T_max!
  -- Let's choose N : ℕ large enough that:
  --   (1) bm(N) ≥ (N : ℝ) * (b_p / 2) > 0 and bm(N) ≤ 2 * (N : ℝ) * b_p,
  --   (2) r_*(N) = 2 * ω₀ / bm(N) ≤ Real.exp T_max,
  --   (3) M_sq(N) - bm(N)^2 / (4 * c₀) ≥ δ_gap * (N : ℝ)^2 > 0 and ≤ (γ_p + 1) * (N : ℝ)^2,
  --   (4) √(δ_gap / c₀) * (N : ℝ) / q_hi ≥ τ_min.
  let N_bound : ℝ :=
    max 1
      (max ((2 * |b₀_base| + 1) / b_p)
        (max ((4 * ω₀ / Real.exp T_max + 1) / b_p)
          (max ((|γ_cr - b₀_base * b_p / (2 * c₀)| + |γ_0 - b₀_base ^ 2 / (4 * c₀)| + 1) /
              (min δ_gap 1))
            ((τ_min * q_hi) / Real.sqrt (δ_gap / c₀) + 1))))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt N_bound
  have hN_ge : N_bound ≤ (N : ℝ) := hN_gt.le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hNb1 : (2 * |b₀_base| + 1) / b_p ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hNb2 : (4 * ω₀ / Real.exp T_max + 1) / b_p ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN_ge
  have hNb3 :
      (|γ_cr - b₀_base * b_p / (2 * c₀)| + |γ_0 - b₀_base ^ 2 / (4 * c₀)| + 1) /
          (min δ_gap 1) ≤ (N : ℝ) :=
    le_trans
      (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hN_ge
  have hNb4 : (τ_min * q_hi) / Real.sqrt (δ_gap / c₀) + 1 ≤ (N : ℝ) :=
    le_trans
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hN_ge
  let m₁ : ℤ := p₀ + (N : ℤ) * p_perp
  let m₂ : ℤ := q₀ + (N : ℤ) * q_perp
  have hm1_cast : (m₁ : ℝ) = (p₀ : ℝ) + (N : ℝ) * (p_perp : ℝ) := by dsimp [m₁]; push_cast; ring
  have hm2_cast : (m₂ : ℝ) = (q₀ : ℝ) + (N : ℝ) * (q_perp : ℝ) := by dsimp [m₂]; push_cast; ring
  have hom_eq : Ω₁ * (m₁ : ℝ) + Ω₂ * (m₂ : ℝ) = ω₀ := by
    rw [hm1_cast, hm2_cast]
    dsimp [ω₀]
    linear_combination (N : ℝ) * h_orth
  let bm : ℝ := b₁ * (m₁ : ℝ) + b₂ * (m₂ : ℝ)
  have hbm_eq : bm = b₀_base + (N : ℝ) * b_p := by
    dsimp [bm, b₀_base, b_p]; rw [hm1_cast, hm2_cast]; ring
  have h2b0 : 2 * |b₀_base| + 1 ≤ (N : ℝ) * b_p := (div_le_iff₀ hb_perp).mp hNb1
  have hbm_lo : (N : ℝ) * (b_p / 2) ≤ bm := by
    rw [hbm_eq]
    have h1 : -|b₀_base| ≤ b₀_base := neg_abs_le _
    have h2 : (N : ℝ) * b_p = 2 * ((N : ℝ) * (b_p / 2)) := by ring
    linarith only [h2b0, h1, h2]
  have hbm_pos : 0 < bm := lt_of_lt_of_le (by positivity) hbm_lo
  let r_star : ℝ := 2 * ω₀ / bm
  have hr_pos : 0 < r_star := div_pos (mul_pos two_pos hω₀) hbm_pos
  let t_star : ℝ := Real.log r_star
  have hexp_t : Real.exp t_star = r_star := Real.exp_log hr_pos
  have hr_le_expT : r_star ≤ Real.exp T_max := by
    have h1 : 4 * ω₀ / Real.exp T_max + 1 ≤ (N : ℝ) * b_p := (div_le_iff₀ hb_perp).mp hNb2
    have h24 : 4 * ω₀ / Real.exp T_max = 2 * (2 * ω₀ / Real.exp T_max) := by ring
    have h2 : 2 * ω₀ / Real.exp T_max ≤ (N : ℝ) * (b_p / 2) := by
      have hhalf : (N : ℝ) * b_p = 2 * ((N : ℝ) * (b_p / 2)) := by ring
      linarith only [h1, h24, hhalf]
    have h3 : 2 * ω₀ / Real.exp T_max ≤ bm := le_trans h2 hbm_lo
    have hexp_pos : 0 < Real.exp T_max := Real.exp_pos _
    have h3' : 2 * ω₀ ≤ bm * Real.exp T_max := (div_le_iff₀ hexp_pos).mp h3
    dsimp [r_star]
    exact (div_le_iff₀ hbm_pos).mpr (by linarith only [h3', mul_comm bm (Real.exp T_max)])
  have ht_le_Tmax : t_star ≤ T_max := by
    rw [← Real.exp_le_exp, hexp_t]
    exact hr_le_expT
  have ht_le0 : t_star ≤ 0 := le_trans ht_le_Tmax (min_le_left _ _)
  have ht_le_T1 : t_star ≤ T₁ :=
    le_trans ht_le_Tmax (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_le_log : t_star ≤ Real.log r_cap :=
    le_trans ht_le_Tmax (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr_le_cap : r_star ≤ r_cap := by
    rw [← hexp_t, ← Real.exp_log hr_cap_pos]
    exact Real.exp_le_exp.mpr ht_le_log
  have hr_lt_s0 : r_star < s₀ :=
    lt_of_le_of_lt (le_trans hr_le_cap (min_le_left _ _)) (half_lt_self hs₀)
  -- Quadratic expansion of M_sq - bm^2 / (4 * c₀):
  let M_sq : ℝ := G₁₁ * (m₁ : ℝ) ^ 2 + 2 * G₁₂ * (m₁ : ℝ) * (m₂ : ℝ) + G₂₂ * (m₂ : ℝ) ^ 2
  have hM_diff_eq :
      M_sq - bm ^ 2 / (4 * c₀) =
        (γ_p - b_p ^ 2 / (4 * c₀)) * (N : ℝ) ^ 2 +
          (γ_cr - b₀_base * b_p / (2 * c₀)) * (N : ℝ) +
          (γ_0 - b₀_base ^ 2 / (4 * c₀)) := by
    dsimp [M_sq, γ_p, γ_cr, γ_0]
    rw [hbm_eq, hm1_cast, hm2_cast]
    field_simp [hc₀.ne']
    ring
  let E_lin : ℝ := |γ_cr - b₀_base * b_p / (2 * c₀)| + |γ_0 - b₀_base ^ 2 / (4 * c₀)|
  have hmin_pos : 0 < min δ_gap 1 := lt_min hδ_pos zero_lt_one
  have hE_le : E_lin + 1 ≤ (N : ℝ) * min δ_gap 1 := (div_le_iff₀ hmin_pos).mp hNb3
  have hE_N_δ : E_lin * (N : ℝ) ≤ δ_gap * (N : ℝ) ^ 2 := by
    have h1 : E_lin ≤ (N : ℝ) * δ_gap := by
      have hm : (N : ℝ) * min δ_gap 1 ≤ (N : ℝ) * δ_gap :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hN_pos.le
      linarith only [hE_le, hm]
    calc
      E_lin * (N : ℝ) ≤ ((N : ℝ) * δ_gap) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hN_pos.le
      _ = δ_gap * (N : ℝ) ^ 2 := by ring
  have hE_N_1 : E_lin * (N : ℝ) ≤ 1 * (N : ℝ) ^ 2 := by
    have h1 : E_lin ≤ (N : ℝ) * 1 := by
      have hm : (N : ℝ) * min δ_gap 1 ≤ (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hN_pos.le
      linarith only [hE_le, hm]
    calc
      E_lin * (N : ℝ) ≤ ((N : ℝ) * 1) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hN_pos.le
      _ = 1 * (N : ℝ) ^ 2 := by ring
  have hrem_abs :
      |(γ_cr - b₀_base * b_p / (2 * c₀)) * (N : ℝ) + (γ_0 - b₀_base ^ 2 / (4 * c₀))| ≤
        E_lin * (N : ℝ) := by
    calc
      |(γ_cr - b₀_base * b_p / (2 * c₀)) * (N : ℝ) + (γ_0 - b₀_base ^ 2 / (4 * c₀))|
          ≤ |(γ_cr - b₀_base * b_p / (2 * c₀)) * (N : ℝ)| + |γ_0 - b₀_base ^ 2 / (4 * c₀)| :=
            abs_add_le _ _
      _ = |γ_cr - b₀_base * b_p / (2 * c₀)| * (N : ℝ) + |γ_0 - b₀_base ^ 2 / (4 * c₀)| * 1 := by
            rw [abs_mul, abs_of_pos hN_pos, mul_one]
      _ ≤ |γ_cr - b₀_base * b_p / (2 * c₀)| * (N : ℝ) + |γ_0 - b₀_base ^ 2 / (4 * c₀)| * (N : ℝ) := by
            gcongr
      _ = E_lin * (N : ℝ) := by dsimp [E_lin]; ring
  have hM_diff_lo : δ_gap * (N : ℝ) ^ 2 ≤ M_sq - bm ^ 2 / (4 * c₀) := by
    rw [hM_diff_eq]
    have h2δ : γ_p - b_p ^ 2 / (4 * c₀) = 2 * δ_gap := by dsimp [δ_gap]; ring
    rw [h2δ]
    have hrem1 := (abs_le.mp hrem_abs).1
    have hsplit : 2 * δ_gap * (N : ℝ) ^ 2 = δ_gap * (N : ℝ) ^ 2 + δ_gap * (N : ℝ) ^ 2 := by ring
    linarith only [hrem1, hE_N_δ, hsplit]
  have hM_diff_hi : M_sq - bm ^ 2 / (4 * c₀) ≤ (γ_p + 1) * (N : ℝ) ^ 2 := by
    rw [hM_diff_eq]
    have hnn : 0 ≤ b_p ^ 2 / (4 * c₀) * (N : ℝ) ^ 2 := by positivity
    have hrem2 := (abs_le.mp hrem_abs).2
    have hsplit1 : (γ_p - b_p ^ 2 / (4 * c₀)) * (N : ℝ) ^ 2 =
        γ_p * (N : ℝ) ^ 2 - b_p ^ 2 / (4 * c₀) * (N : ℝ) ^ 2 := by ring
    have hsplit2 : (γ_p + 1) * (N : ℝ) ^ 2 = γ_p * (N : ℝ) ^ 2 + 1 * (N : ℝ) ^ 2 := by ring
    linarith only [hrem2, hE_N_1, hnn, hsplit1, hsplit2]
  have hM_diff_pos : 0 < M_sq - bm ^ 2 / (4 * c₀) :=
    lt_of_lt_of_le (by positivity) hM_diff_lo
  -- Define ξ_r and τ_star at t_star so Re p = 0 and Im p = 0 hold identically:
  obtain ⟨hq_t_lo, hq_t_hi⟩ := hq_bds t_star ht_le0
  have hq_t_pos : 0 < q t_star := lt_of_lt_of_le hq_lo hq_t_lo
  let ξ_r : ℝ := (ω₀ - r_star * bm) / (c₀ * r_star ^ 2)
  let τ_star : ℝ := Real.sqrt ((M_sq - bm ^ 2 / (4 * c₀)) / c₀) / q t_star
  have hτ_pos : 0 < τ_star := div_pos (Real.sqrt_pos.mpr (div_pos hM_diff_pos hc₀)) hq_t_pos
  have hτ_ge_min : τ_min ≤ τ_star := by
    have h1 : τ_min * q_hi / Real.sqrt (δ_gap / c₀) ≤ (N : ℝ) := by linarith only [hNb4]
    have hsq_pos : 0 < Real.sqrt (δ_gap / c₀) := Real.sqrt_pos.mpr (div_pos hδ_pos hc₀)
    have h2 : τ_min * q_hi ≤ (N : ℝ) * Real.sqrt (δ_gap / c₀) := (div_le_iff₀ hsq_pos).mp h1
    have h3 : (N : ℝ) * Real.sqrt (δ_gap / c₀) ≤
        Real.sqrt ((M_sq - bm ^ 2 / (4 * c₀)) / c₀) := by
      have hl : (N : ℝ) * Real.sqrt (δ_gap / c₀) = Real.sqrt ((δ_gap * (N : ℝ) ^ 2) / c₀) := by
        calc
          (N : ℝ) * Real.sqrt (δ_gap / c₀)
              = Real.sqrt ((N : ℝ) ^ 2) * Real.sqrt (δ_gap / c₀) := by
                  rw [Real.sqrt_sq hN_pos.le]
          _ = Real.sqrt ((N : ℝ) ^ 2 * (δ_gap / c₀)) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt ((δ_gap * (N : ℝ) ^ 2) / c₀) := by
                  congr 1; ring
      rw [hl]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM_diff_lo hc₀.le)
    have h4 : τ_min * q t_star ≤ Real.sqrt ((M_sq - bm ^ 2 / (4 * c₀)) / c₀) := by
      calc
        τ_min * q t_star ≤ τ_min * q_hi := mul_le_mul_of_nonneg_left hq_t_hi hτ_min.le
        _ ≤ (N : ℝ) * Real.sqrt (δ_gap / c₀) := h2
        _ ≤ Real.sqrt ((M_sq - bm ^ 2 / (4 * c₀)) / c₀) := h3
    exact (le_div_iff₀ hq_t_pos).mpr h4
  have hr_bm : r_star * bm = 2 * ω₀ := div_mul_cancel₀ (2 * ω₀) hbm_pos.ne'
  refine ⟨m₁, m₂, t_star, τ_star, ξ_r, ?_⟩
  dsimp only
  rw [hexp_t]
  refine ⟨hr_lt_s0, ht_le0, hτ_ge_min, by rw [hom_eq]; exact hω₀.ne', ?_, ?_, ?_⟩
  · -- Re p = 0:
    unfold fiveDimComplexSymbolRe
    change c₀ * τ_star ^ 2 * (q t_star) ^ 2 -
      (-2 * (Ω₁ * (m₁ : ℝ) + Ω₂ * (m₂ : ℝ)) * ξ_r + c₀ * r_star ^ 2 * ξ_r ^ 2 +
        2 * r_star * bm * ξ_r + M_sq) = 0
    rw [hom_eq]
    have hτq_sq : c₀ * τ_star ^ 2 * (q t_star) ^ 2 = M_sq - bm ^ 2 / (4 * c₀) := by
      dsimp [τ_star]
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hq_t_pos.ne'),
          Real.sq_sqrt (div_pos hM_diff_pos hc₀).le, mul_div_cancel₀ _ hc₀.ne']
    rw [hτq_sq]
    dsimp [ξ_r]
    have hω_eq : ω₀ = r_star * bm / 2 := by
      have hhalf : r_star * bm = 2 * (r_star * bm / 2) := by ring
      linarith only [hr_bm, hhalf]
    rw [hω_eq]
    field_simp [hc₀.ne', hr_pos.ne']
    ring
  · -- Im p = 0:
    unfold fiveDimComplexSymbolIm
    change 2 * τ_star * (q t_star / r_star) *
      (-(Ω₁ * (m₁ : ℝ) + Ω₂ * (m₂ : ℝ)) + c₀ * r_star ^ 2 * ξ_r + r_star * bm) = 0
    rw [hom_eq]
    dsimp [ξ_r]
    have hc0r2_ne : c₀ * r_star ^ 2 ≠ 0 := mul_ne_zero hc₀.ne' (pow_ne_zero 2 hr_pos.ne')
    rw [mul_div_cancel₀ _ hc0r2_ne]
    ring
  · -- Hörmander bracket < 0:
    unfold fiveDimHormanderBracketRadial
    change (4 * τ_star * q t_star / r_star ^ 2) *
      (-c₀ ^ 2 * r_star ^ 2 * τ_star ^ 2 * q t_star * qp t_star +
        (Ω₁ * (m₁ : ℝ) + Ω₂ * (m₂ : ℝ)) *
          ((Ω₁ * (m₁ : ℝ) + Ω₂ * (m₂ : ℝ)) - r_star * bm)) < 0
    rw [hom_eq]
    have hrot_neg : ω₀ * (ω₀ - r_star * bm) = -((r_star * bm) ^ 2 / 4) := by
      have hω_eq : ω₀ = r_star * bm / 2 := by
        have hhalf : r_star * bm = 2 * (r_star * bm / 2) := by ring
        linarith only [hr_bm, hhalf]
      rw [hω_eq]; ring
    rw [hrot_neg]
    have hτq_sq : c₀ * τ_star ^ 2 * (q t_star) ^ 2 = M_sq - bm ^ 2 / (4 * c₀) := by
      dsimp [τ_star]
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hq_t_pos.ne'),
          Real.sq_sqrt (div_pos hM_diff_pos hc₀).le, mul_div_cancel₀ _ hc₀.ne']
    have hqp_small : |qp t_star / q t_star| < ε_qp := hT₁ t_star ht_le_T1
    have hfirst_ub :
        -c₀ ^ 2 * r_star ^ 2 * τ_star ^ 2 * q t_star * qp t_star ≤
          c₀ * r_star ^ 2 * (M_sq - bm ^ 2 / (4 * c₀)) * ε_qp := by
      have hid : -c₀ ^ 2 * r_star ^ 2 * τ_star ^ 2 * q t_star * qp t_star =
          c₀ * r_star ^ 2 * (c₀ * τ_star ^ 2 * (q t_star) ^ 2) * (-(qp t_star / q t_star)) := by
        field_simp [hq_t_pos.ne']
      rw [hid, hτq_sq]
      have hneg_le : -(qp t_star / q t_star) ≤ ε_qp := by
        have hqp1 := (abs_lt.mp hqp_small).1
        linarith only [hqp1]
      exact mul_le_mul_of_nonneg_left hneg_le (by positivity)
    have hbm_sq_lo : (N : ℝ) ^ 2 * (b_p ^ 2 / 4) ≤ bm ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hbm_lo 2
      have h2 : ((N : ℝ) * (b_p / 2)) ^ 2 = (N : ℝ) ^ 2 * (b_p ^ 2 / 4) := by ring
      linarith only [h1, h2]
    have hsum_neg :
        c₀ * r_star ^ 2 * (M_sq - bm ^ 2 / (4 * c₀)) * ε_qp - (r_star * bm) ^ 2 / 4 < 0 := by
      have h1 : c₀ * r_star ^ 2 * (M_sq - bm ^ 2 / (4 * c₀)) * ε_qp ≤
          c₀ * r_star ^ 2 * ((γ_p + 1) * (N : ℝ) ^ 2) * ε_qp :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_diff_hi (by positivity))
          hε_qp_pos.le
      have h2 : c₀ * r_star ^ 2 * ((γ_p + 1) * (N : ℝ) ^ 2) * ε_qp =
          r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 32)) := by
        dsimp [ε_qp]
        have hγ1_ne : γ_p + 1 ≠ 0 := by positivity
        field_simp [hc₀.ne', hγ1_ne]
      have h3 : r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 16)) ≤ (r_star * bm) ^ 2 / 4 := by
        calc
          r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 16))
              = (r_star ^ 2 / 4) * ((N : ℝ) ^ 2 * (b_p ^ 2 / 4)) := by ring
          _ ≤ (r_star ^ 2 / 4) * bm ^ 2 :=
                mul_le_mul_of_nonneg_left hbm_sq_lo (by positivity)
          _ = (r_star * bm) ^ 2 / 4 := by ring
      have hpos_rN : 0 < r_star ^ 2 * (N : ℝ) ^ 2 * b_p ^ 2 := by positivity
      have hgap32 :
          r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 32)) <
            r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 16)) := by
        have hid :
            r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 16)) -
              r_star ^ 2 * ((N : ℝ) ^ 2 * (b_p ^ 2 / 32)) =
            (r_star ^ 2 * (N : ℝ) ^ 2 * b_p ^ 2) / 32 := by ring
        have hd32 : 0 < (r_star ^ 2 * (N : ℝ) ^ 2 * b_p ^ 2) / 32 :=
          div_pos hpos_rN (by norm_num)
        linarith only [hid, hd32]
      linarith only [h1, h2, h3, hgap32]
    have hpref_pos : 0 < 4 * τ_star * q t_star / r_star ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) hτ_pos) hq_t_pos) (sq_pos_of_pos hr_pos)
    have hbr_neg :
        -c₀ ^ 2 * r_star ^ 2 * τ_star ^ 2 * q t_star * qp t_star + -((r_star * bm) ^ 2 / 4) < 0 := by
      linarith only [hfirst_ub, hsum_neg]
    exact mul_neg_of_pos_of_neg hpref_pos hbr_neg

/-- **Instantiation on Every Unequal-Spin 5D Extremal Myers–Perry Black Hole (`0 < a, 0 < b, a ≠ b`)**:
At the equator `y = 0` of the exact 5D pure-vacuum (`Ric₅(g) = 0`) extremal Myers–Perry `S³`
horizon (`r_+ = √(a b)`, `Ω₁ = Ω₂ = 1 / (a + b)`, `c₀ = 4 / (a + b)²`,
`b̃_cal = (-2√(b/a)/(a+b)², -2√(a/b)/(a+b)²)`), whenever `a ≠ b`, **every** Borel-compatible
logarithmic radial Carleman weight (in particular `carlemanPsi5(t) = t - e^{t/2}`) violates
Hörmander's subelliptic pseudoconvexity condition inside every collar `0 < r̃_* < s₀` at arbitrarily
large `τ_* ≥ τ_min`. -/
theorem unequal_spin_myers_perry_carleman_pseudoconvexity_no_go
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {s₀ τ_min : ℝ} (hs₀ : 0 < s₀) (hτ_min : 0 < τ_min) :
    let c₀ := 4 / (a + b) ^ 2
    let Ω := 1 / (a + b)
    let b₁ := -2 * Real.sqrt b / (Real.sqrt a * (a + b) ^ 2)
    let b₂ := -2 * Real.sqrt a / (Real.sqrt b * (a + b) ^ 2)
    let G₁₁ := (a / 2 + b) / (a * (a + b) ^ 2)
    let G₁₂ := -1 / (2 * (a + b) ^ 2)
    let G₂₂ := (a + b / 2) / (b * (a + b) ^ 2)
    ∃ (m₁ m₂ : ℤ) (t_star : ℝ) (τ_star ξ_r : ℝ),
      let r_star := Real.exp t_star
      let M_sq := G₁₁ * (m₁ : ℝ) ^ 2 + 2 * G₁₂ * (m₁ : ℝ) * (m₂ : ℝ) + G₂₂ * (m₂ : ℝ) ^ 2
      r_star < s₀ ∧
      t_star ≤ 0 ∧
      τ_min ≤ τ_star ∧
      Ω * (m₁ : ℝ) + Ω * (m₂ : ℝ) ≠ 0 ∧
      fiveDimComplexSymbolRe c₀ Ω Ω b₁ b₂ M_sq r_star τ_star (carlemanQ5 t_star)
        ξ_r (m₁ : ℝ) (m₂ : ℝ) = 0 ∧
      fiveDimComplexSymbolIm c₀ Ω Ω b₁ b₂ r_star τ_star (carlemanQ5 t_star)
        ξ_r (m₁ : ℝ) (m₂ : ℝ) = 0 ∧
      fiveDimHormanderBracketRadial c₀ Ω Ω b₁ b₂ r_star τ_star (carlemanQ5 t_star)
        (carlemanQp5 t_star) (m₁ : ℝ) (m₂ : ℝ) < 0 := by
  intro c₀ Ω b₁ b₂ G₁₁ G₁₂ G₂₂
  have hab_pos : 0 < a + b := add_pos ha hb
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  -- Choose orthogonal direction (p_perp, q_perp) ∈ {(-1, 1), (1, -1)} so b₁ p_perp + b₂ q_perp > 0:
  let p_perp : ℤ := if a < b then -1 else 1
  let q_perp : ℤ := if a < b then 1 else -1
  have h_orth : Ω * (p_perp : ℝ) + Ω * (q_perp : ℝ) = 0 := by
    dsimp [p_perp, q_perp]
    split_ifs <;> simp
  have hb_perp : 0 < b₁ * (p_perp : ℝ) + b₂ * (q_perp : ℝ) := by
    dsimp [b₁, b₂, p_perp, q_perp]
    split_ifs with hlt
    · have h1 :
          (-2 * Real.sqrt b / (Real.sqrt a * (a + b) ^ 2)) * ((-1 : ℤ) : ℝ) +
          (-2 * Real.sqrt a / (Real.sqrt b * (a + b) ^ 2)) * ((1 : ℤ) : ℝ) =
          2 * (b - a) / (Real.sqrt a * Real.sqrt b * (a + b) ^ 2) := by
        push_cast
        field_simp [hsa.ne', hsb.ne', hab_pos.ne']
        rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
        ring
      rw [h1]
      exact div_pos (by linarith) (by positivity)
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      have h1 :
          (-2 * Real.sqrt b / (Real.sqrt a * (a + b) ^ 2)) * ((1 : ℤ) : ℝ) +
          (-2 * Real.sqrt a / (Real.sqrt b * (a + b) ^ 2)) * ((-1 : ℤ) : ℝ) =
          2 * (a - b) / (Real.sqrt a * Real.sqrt b * (a + b) ^ 2) := by
        push_cast
        field_simp [hsa.ne', hsb.ne', hab_pos.ne']
        rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
        ring
      rw [h1]
      exact div_pos (by linarith) (by positivity)
  have hsub_lum :
      (b₁ * (p_perp : ℝ) + b₂ * (q_perp : ℝ)) ^ 2 / (4 * c₀) <
        G₁₁ * (p_perp : ℝ) ^ 2 + 2 * G₁₂ * (p_perp : ℝ) * (q_perp : ℝ) + G₂₂ * (q_perp : ℝ) ^ 2 := by
    have hdiff :
        (G₁₁ * (p_perp : ℝ) ^ 2 + 2 * G₁₂ * (p_perp : ℝ) * (q_perp : ℝ) +
          G₂₂ * (q_perp : ℝ) ^ 2) -
        (b₁ * (p_perp : ℝ) + b₂ * (q_perp : ℝ)) ^ 2 / (4 * c₀) =
          (a + 3 * b) * (3 * a + b) / (4 * a * b * (a + b) ^ 2) := by
      dsimp [G₁₁, G₁₂, G₂₂, b₁, b₂, c₀, p_perp, q_perp]
      split_ifs <;> {
        push_cast
        field_simp [ha.ne', hb.ne', hsa.ne', hsb.ne', hab_pos.ne']
        rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
        ring
      }
    have hpos_rhs : 0 < (a + 3 * b) * (3 * a + b) / (4 * a * b * (a + b) ^ 2) := by positivity
    linarith
  have hqp_ratio : Tendsto (fun t => carlemanQp5 t / carlemanQ5 t) atBot (𝓝 0) := by
    have hdiv2 : Tendsto (fun t : ℝ => t / 2) atBot atBot :=
      (Filter.tendsto_id.atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun t => by dsimp only [id]; ring)
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (t / 2)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hdiv2
    have hnum : Tendsto carlemanQp5 atBot (𝓝 0) := by
      unfold carlemanQp5
      simpa only [mul_zero] using hexp0.const_mul (-(1 / 4 : ℝ))
    have hden : Tendsto carlemanQ5 atBot (𝓝 1) := by
      unfold carlemanQ5
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hexp0.const_mul (1 / 2 : ℝ))
    have hq := Filter.Tendsto.div hnum hden one_ne_zero
    rw [zero_div] at hq
    exact hq
  exact five_dim_hormander_carleman_pseudoconvexity_no_go hc₀_pos
    (p₀ := 0) (q₀ := 1) (p_perp := p_perp) (q_perp := q_perp)
    (by dsimp [Ω]; simp; positivity)
    h_orth hb_perp hsub_lum
    (q_lo := 1 / 2) (q_hi := 1) (by norm_num)
    (fun t ht => ⟨(carlemanQ5_bounds ht).1, (carlemanQ5_bounds ht).2.1.le⟩)
    hqp_ratio hs₀ hτ_min

/-! ### 4. Horizon-Collar `T`-Orthogonal Null Geodesic Trapping & Differential (`τ = 0`)
    Pseudoconvexity Breakdown on Exact 5D Pure-Vacuum Boosted Extremal Kerr Black Strings -/

/-- Exact equatorial (`y = 0`) `T`-orthogonal null-geodesic radial effective potential
`V_eff(1 + r̃; m₁, m₂)` (`2 H_null = g^{rr} p_r² + V_eff = 0`, classically allowed region
`V_eff ≤ 0`, radial acceleration `r̈ = -(1/2) g^{rr} V_eff'` at turning points `V_eff = 0`) on the
5D pure-vacuum (`Ric₅(g) = 0`) Lorentz-boosted extremal Kerr black string (`S¹ × S²`, `κ = 0`,
rapidity `(ch, sh)` with `ch² - sh² = 1`, circle radius `R₁ > 0`). -/
def boostedExtremalKerrStringNullPot
    (ch sh R₁ m₁ m₂ r_tilde : ℝ) : ℝ :=
  let P_num :=
    (R₁ * m₂ - 2 * sh * m₁) ^ 2 +
      (4 * sh ^ 2 * m₁ ^ 2 - R₁ ^ 2 * m₂ ^ 2) * r_tilde +
      (2 * ch ^ 2 - 3) * m₁ ^ 2 * r_tilde ^ 2 -
      m₁ ^ 2 * r_tilde ^ 3
  P_num / (-R₁ ^ 2 * r_tilde ^ 2 * (r_tilde + 1))

/-- **5D Pure-Vacuum Horizon-Collar Null-Geodesic Trapping & Differential Pseudoconvexity No-Go**:
For every boost rapidity `(ch, sh)` with `ch² - sh² = 1`, `sh > 0`, and `2 ch² > 3`
(`v = tanh η > 1 / √3`) and every `S¹` radius `R₁ > 0` (spanning **every** nonzero rational,
Diophantine, and transcendental Liouville horizon frequency ratio
`Ω₂ / Ω₁ = -R₁ / (2 sh) ∈ ℝ \ {0}`), and for **every** arbitrarily small horizon collar width
`ε > 0`, there exist nonzero integer angular momenta `(m₁, m₂) ∈ ℤ²` (`m₁ > 0`) and three strictly
ordered radial turning points `0 < r̃₁ < r̃₂ < ε` and `r̃₂ < r̃₃` such that:
1. `V_eff(1 + r̃₁) = 0`, `V_eff(1 + r̃₂) = 0`, and `V_eff(1 + r̃₃) = 0`;
2. **Forbidden barrier separating the horizon `H = {r̃ = 0}` from the outer well**: there exists
   `r̃_bar ∈ (r̃₁, r̃₂)` with `0 < V_eff(1 + r̃_bar)`;
3. **Failure of Hörmander differential (`τ = 0`) pseudoconvexity arbitrarily close to `H`**:
   `r̃₂ < ε` and `deriv (V_eff(1 + ·)) r̃₂ < 0` (hence `r̈ > 0` outward-concave away from `H`!);
4. **Bounded outer trapping well (failure of local horizon-collar `NT`)**: `V_eff(1 + r̃) ≤ 0` on
   the entire interval `[r̃₂, r̃₃]` with strict interior well `V_eff(1 + r̃_well) < 0` for some
   `r̃_well ∈ (r̃₂, r̃₃)` and inward-turning outer wall `0 < deriv (V_eff(1 + ·)) r̃₃`. -/
theorem boosted_extremal_kerr_string_horizon_collar_trapping_no_go
    {ch sh R₁ ε : ℝ}
    (hrel : ch ^ 2 - sh ^ 2 = 1) (hsh : 0 < sh) (hch : 3 < 2 * ch ^ 2)
    (hR₁ : 0 < R₁) (hε : 0 < ε) :
    ∃ (m₁ m₂ : ℤ) (r₁ r₂ r₃ r_bar r_well : ℝ),
      0 < m₁ ∧
      0 < r₁ ∧ r₁ < r_bar ∧ r_bar < r₂ ∧ r₂ < ε ∧ r₂ < r_well ∧ r_well < r₃ ∧
      boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r₁ = 0 ∧
      boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r₂ = 0 ∧
      boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r₃ = 0 ∧
      0 < boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r_bar ∧
      boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r_well < 0 ∧
      (∀ r ∈ Icc r₂ r₃,
        boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r ≤ 0) ∧
      deriv (boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ)) r₂ < 0 ∧
      0 < deriv (boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ)) r₃ := by
  let A : ℝ := 2 * ch ^ 2 - 3
  have hA_pos : 0 < A := sub_pos.mpr hch
  -- Choose δ₀ > 0 so that for δ = R₁ (m₂ / m₁) - 2 sh ∈ (δ₀ / 2, δ₀), the cubic numerator
  -- P(r) = m₁² (δ² - (4 sh δ + δ²) r + A r² - r³) alternates sign at
  -- 0 < r_bar = (2 sh / A) δ < r_test = (4 sh / A) δ < min ε (A / 2) < r_far = A + 1,
  -- yielding all three roots r₁ ∈ (0, r_bar), r₂ ∈ (r_bar, r_test) ⊂ (0, ε), r₃ ∈ (r_test, A + 1).
  let K_coef : ℝ := 4 * sh / A + 64 * sh ^ 3 / A ^ 3 + 1
  have hK_pos : 0 < K_coef := by dsimp [K_coef]; positivity
  let δ₀ : ℝ :=
    min (1 / (2 * K_coef))
      (min ((A * ε) / (8 * sh + 1)) ((A ^ 2) / (16 * sh + 1)))
  have hδ0_pos : 0 < δ₀ :=
    lt_min (div_pos one_pos (by positivity))
      (lt_min (div_pos (mul_pos hA_pos hε) (by positivity))
        (div_pos (sq_pos_of_pos hA_pos) (by positivity)))
  -- Find positive integers m₁, m₂ > 0 such that R₁ * m₂ / m₁ ∈ (2 * sh + δ₀ / 2, 2 * sh + δ₀):
  let lo_q : ℝ := (2 * sh + δ₀ / 2) / R₁
  let hi_q : ℝ := (2 * sh + δ₀) / R₁
  have hlo_lt_hi : lo_q < hi_q :=
    (div_lt_div_iff_of_pos_right hR₁).mpr (by linarith only [hδ0_pos])
  obtain ⟨q_rat, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  let m₁ : ℤ := (q_rat.den : ℤ)
  let m₂ : ℤ := q_rat.num
  have hm1_pos_z : 0 < m₁ := by dsimp [m₁]; exact_mod_cast q_rat.pos
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm1_pos_z
  have hrat_eq : (q_rat : ℝ) = (m₂ : ℝ) / (m₁ : ℝ) := by
    dsimp [m₁, m₂]; exact Rat.cast_def q_rat
  let δ : ℝ := R₁ * (m₂ : ℝ) / (m₁ : ℝ) - 2 * sh
  have hδ_lo : δ₀ / 2 < δ := by
    have h1 : 2 * sh + δ₀ / 2 < (q_rat : ℝ) * R₁ := (div_lt_iff₀ hR₁).mp hq_lo
    have h2 : (q_rat : ℝ) * R₁ = R₁ * (m₂ : ℝ) / (m₁ : ℝ) := by rw [hrat_eq]; ring
    dsimp [δ]
    linarith only [h1, h2]
  have hδ_hi : δ < δ₀ := by
    have h1 : (q_rat : ℝ) * R₁ < 2 * sh + δ₀ := (lt_div_iff₀ hR₁).mp hq_hi
    have h2 : (q_rat : ℝ) * R₁ = R₁ * (m₂ : ℝ) / (m₁ : ℝ) := by rw [hrat_eq]; ring
    dsimp [δ]
    linarith only [h1, h2]
  have hδ_pos : 0 < δ := lt_trans (half_pos hδ0_pos) hδ_lo
  have hRm2 : R₁ * (m₂ : ℝ) = (2 * sh + δ) * (m₁ : ℝ) := by
    dsimp [δ]; field_simp [hm1_pos.ne']; ring
  -- Define the cubic numerator P(r) = - R₁² * r² * (r + 1) * V_eff(r):
  let P : ℝ → ℝ := fun r =>
    (m₁ : ℝ) ^ 2 * (δ ^ 2 - (4 * sh * δ + δ ^ 2) * r + A * r ^ 2 - r ^ 3)
  have hP_num : ∀ r : ℝ,
      (R₁ * (m₂ : ℝ) - 2 * sh * (m₁ : ℝ)) ^ 2 +
        (4 * sh ^ 2 * (m₁ : ℝ) ^ 2 - R₁ ^ 2 * (m₂ : ℝ) ^ 2) * r +
        (2 * ch ^ 2 - 3) * (m₁ : ℝ) ^ 2 * r ^ 2 -
        (m₁ : ℝ) ^ 2 * r ^ 3 = P r := fun r => by
    have hRm2_sq : R₁ ^ 2 * (m₂ : ℝ) ^ 2 = (R₁ * (m₂ : ℝ)) ^ 2 := by ring
    rw [hRm2_sq, hRm2]
    dsimp [P, A]
    ring
  have hV_eq : ∀ r : ℝ,
      boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) r =
        P r / (-R₁ ^ 2 * r ^ 2 * (r + 1)) := fun r => by
    unfold boostedExtremalKerrStringNullPot
    rw [hP_num]
  have hden_neg : ∀ r : ℝ, 0 < r → -R₁ ^ 2 * r ^ 2 * (r + 1) < 0 := fun r hr => by
    have h1 : 0 < R₁ ^ 2 * r ^ 2 * (r + 1) := by positivity
    linarith
  -- Evaluate signs of P at 0 < r_bar < r_test < r_far:
  let r_bar : ℝ := 2 * sh * δ / A
  let r_test : ℝ := 4 * sh * δ / A
  let r_far : ℝ := A + 1
  have hr_bar_pos : 0 < r_bar := by dsimp [r_bar]; positivity
  have hr_bar_lt_test : r_bar < r_test := by
    dsimp [r_bar, r_test]
    have h1 : 2 * sh * δ < 4 * sh * δ := by nlinarith
    exact (div_lt_div_iff_of_pos_right hA_pos).mpr h1
  have hr_test_lt_eps : r_test < ε := by
    have h1 : δ < (A * ε) / (8 * sh + 1) :=
      lt_of_lt_of_le hδ_hi (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : δ * (8 * sh + 1) < A * ε := (lt_div_iff₀ (by positivity)).mp h1
    have h3 : 4 * sh * δ < ε * A := by nlinarith [hsh, hδ_pos, h2]
    dsimp [r_test]
    exact (div_lt_iff₀ hA_pos).mpr h3
  have hr_test_lt_A2 : r_test < A / 2 := by
    have h1 : δ < A ^ 2 / (16 * sh + 1) :=
      lt_of_lt_of_le hδ_hi (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : δ * (16 * sh + 1) < A ^ 2 := (lt_div_iff₀ (by positivity)).mp h1
    have h3 : 4 * sh * δ * 2 < A * A := by nlinarith [hsh, hδ_pos, h2]
    dsimp [r_test]
    exact (div_lt_div_iff₀ hA_pos two_pos).mpr h3
  have hr_test_lt_far : r_test < r_far := by
    dsimp [r_far]
    linarith only [hr_test_lt_A2, hA_pos]
  have hKδ_half : K_coef * δ < 1 / 2 := by
    have h1 : δ < 1 / (2 * K_coef) := lt_of_lt_of_le hδ_hi (min_le_left _ _)
    have h2 : δ * (2 * K_coef) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * K_coef)).mp h1
    have h3 : δ * (2 * K_coef) = 2 * (K_coef * δ) := by ring
    linarith only [h2, h3]
  have hP0_pos : 0 < P 0 := by
    dsimp [P]
    have h0 : δ ^ 2 - (4 * sh * δ + δ ^ 2) * 0 + A * 0 ^ 2 - 0 ^ 3 = δ ^ 2 := by ring
    rw [h0]
    exact mul_pos (sq_pos_of_pos hm1_pos) (sq_pos_of_pos hδ_pos)
  have hP_bar_neg : P r_bar < 0 := by
    have hid_gen : ∀ d : ℝ,
        d ^ 2 - (4 * sh * d + d ^ 2) * (2 * sh * d / A) +
          A * (2 * sh * d / A) ^ 2 - (2 * sh * d / A) ^ 3 =
        d ^ 2 * (-(2 * sh ^ 2 + 1) / A - (2 * sh / A + 8 * sh ^ 3 / A ^ 3) * d) := by
      intro d
      have hA_sh : A - 4 * sh ^ 2 = -(2 * sh ^ 2 + 1) := by dsimp [A]; linarith only [hrel]
      field_simp [hA_pos.ne']
      linear_combination d ^ 2 * A ^ 2 * hA_sh
    have hid := hid_gen δ
    dsimp [P]
    rw [hid]
    have hin_neg : -(2 * sh ^ 2 + 1) / A - (2 * sh / A + 8 * sh ^ 3 / A ^ 3) * δ < 0 := by
      have hnn : 0 ≤ (2 * sh / A + 8 * sh ^ 3 / A ^ 3) * δ := by positivity
      have hneg1 : -(2 * sh ^ 2 + 1) / A < 0 :=
        div_neg_of_neg_of_pos (by linarith) hA_pos
      linarith
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hm1_pos)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) hin_neg)
  have hP_test_pos : 0 < P r_test := by
    have hid_gen : ∀ d : ℝ,
        d ^ 2 - (4 * sh * d + d ^ 2) * (4 * sh * d / A) +
          A * (4 * sh * d / A) ^ 2 - (4 * sh * d / A) ^ 3 =
        d ^ 2 * (1 - (4 * sh / A + 64 * sh ^ 3 / A ^ 3) * d) := by
      intro d
      field_simp [hA_pos.ne']
      ring
    have hid := hid_gen δ
    dsimp [P]
    rw [hid]
    have hle_K : (4 * sh / A + 64 * sh ^ 3 / A ^ 3) * δ ≤ K_coef * δ := by
      dsimp [K_coef]
      linarith only [hδ_pos]
    have hpos_in : 0 < 1 - (4 * sh / A + 64 * sh ^ 3 / A ^ 3) * δ := by
      linarith only [hle_K, hKδ_half]
    exact mul_pos (sq_pos_of_pos hm1_pos) (mul_pos (sq_pos_of_pos hδ_pos) hpos_in)
  have hP_far_neg : P r_far < 0 := by
    have hid : δ ^ 2 - (4 * sh * δ + δ ^ 2) * r_far + A * r_far ^ 2 - r_far ^ 3 =
        -(A + 1) ^ 2 - (4 * sh * δ + δ ^ 2) * A - 4 * sh * δ := by
      dsimp [r_far]; ring
    dsimp [P]
    rw [hid]
    have hin : -(A + 1) ^ 2 - (4 * sh * δ + δ ^ 2) * A - 4 * sh * δ < 0 := by
      have h1 : 0 < (A + 1) ^ 2 := by positivity
      have h2 : 0 ≤ (4 * sh * δ + δ ^ 2) * A + 4 * sh * δ := by positivity
      linarith
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hm1_pos) hin
  -- Extract the three roots r₁ ∈ (0, r_bar), r₂ ∈ (r_bar, r_test), r₃ ∈ (r_test, r_far) via IVT:
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  obtain ⟨r₁, hr₁_mem, hPr₁⟩ := intermediate_value_Icc' hr_bar_pos.le hP_cont.continuousOn
    ⟨hP_bar_neg.le, hP0_pos.le⟩
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h => by
    rw [← h] at hPr₁; exact hP0_pos.ne' hPr₁
  have hr₁_lt_bar : r₁ < r_bar := lt_of_le_of_ne hr₁_mem.2 fun h => by
    rw [h] at hPr₁; exact hP_bar_neg.ne hPr₁
  obtain ⟨r₂, hr₂_mem, hPr₂⟩ := intermediate_value_Icc hr_bar_lt_test.le hP_cont.continuousOn
    ⟨hP_bar_neg.le, hP_test_pos.le⟩
  have hr₂_gt_bar : r_bar < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h => by
    rw [← h] at hPr₂; exact hP_bar_neg.ne hPr₂
  have hr₂_lt_test : r₂ < r_test := lt_of_le_of_ne hr₂_mem.2 fun h => by
    rw [h] at hPr₂; exact hP_test_pos.ne' hPr₂
  obtain ⟨r₃, hr₃_mem, hPr₃⟩ := intermediate_value_Icc' hr_test_lt_far.le hP_cont.continuousOn
    ⟨hP_far_neg.le, hP_test_pos.le⟩
  have hr₃_gt_test : r_test < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h => by
    rw [← h] at hPr₃; exact hP_test_pos.ne' hPr₃
  have hr₁₂ : r₁ < r₂ := lt_trans hr₁_lt_bar hr₂_gt_bar
  have hr₂₃ : r₂ < r₃ := lt_trans hr₂_lt_test hr₃_gt_test
  have hr₁₃ : r₁ < r₃ := lt_trans hr₁₂ hr₂₃
  -- Exact cubic factorization P r = -(m₁ : ℝ)^2 * (r - r₁) * (r - r₂) * (r - r₃):
  have hP_factor : ∀ r : ℝ,
      P r = -(m₁ : ℝ) ^ 2 * (r - r₁) * (r - r₂) * (r - r₃) := by
    -- Divide P r - P r₁ by (r - r₁), then by (r - r₂), then evaluate at r₃!
    have hm1_sq_ne : (m₁ : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hm1_pos).ne'
    have h1 : δ ^ 2 - (4 * sh * δ + δ ^ 2) * r₁ + A * r₁ ^ 2 - r₁ ^ 3 = 0 :=
      (mul_eq_zero.mp hPr₁).resolve_left hm1_sq_ne
    have h2 : δ ^ 2 - (4 * sh * δ + δ ^ 2) * r₂ + A * r₂ ^ 2 - r₂ ^ 3 = 0 :=
      (mul_eq_zero.mp hPr₂).resolve_left hm1_sq_ne
    have h3 : δ ^ 2 - (4 * sh * δ + δ ^ 2) * r₃ + A * r₃ ^ 2 - r₃ ^ 3 = 0 :=
      (mul_eq_zero.mp hPr₃).resolve_left hm1_sq_ne
    have h12 : -(4 * sh * δ + δ ^ 2) + A * (r₁ + r₂) - (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = 0 := by
      have hd : (r₂ - r₁) *
          (-(4 * sh * δ + δ ^ 2) + A * (r₁ + r₂) - (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) = 0 := by
        linear_combination h2 - h1
      exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hr₁₂.ne')
    have h13 : -(4 * sh * δ + δ ^ 2) + A * (r₁ + r₃) - (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2) = 0 := by
      have hd : (r₃ - r₁) *
          (-(4 * sh * δ + δ ^ 2) + A * (r₁ + r₃) - (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2)) = 0 := by
        linear_combination h3 - h1
      exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hr₁₃.ne')
    have hA_roots : A - (r₁ + r₂ + r₃) = 0 := by
      have hd : (r₃ - r₂) * (A - (r₁ + r₂ + r₃)) = 0 := by
        linear_combination h13 - h12
      exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hr₂₃.ne')
    intro r
    dsimp [P]
    linear_combination
      (m₁ : ℝ) ^ 2 * h1 +
      (m₁ : ℝ) ^ 2 * (r - r₁) * h12 +
      (m₁ : ℝ) ^ 2 * (r - r₁) * (r - r₂) * hA_roots
  -- Derivative of V_eff at any positive root r_root of P:
  have hderiv_at_root : ∀ {r₀ : ℝ}, 0 < r₀ → P r₀ = 0 →
      deriv (boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ)) r₀ =
        (-(m₁ : ℝ) ^ 2 *
          ((r₀ - r₂) * (r₀ - r₃) + (r₀ - r₁) * (r₀ - r₃) + (r₀ - r₁) * (r₀ - r₂))) /
        (-R₁ ^ 2 * r₀ ^ 2 * (r₀ + 1)) := by
    intro r₀ hr₀ hPr₀
    have hden0_ne : -R₁ ^ 2 * r₀ ^ 2 * (r₀ + 1) ≠ 0 := (hden_neg r₀ hr₀).ne
    have hdP : HasDerivAt P
        (-(m₁ : ℝ) ^ 2 *
          ((r₀ - r₂) * (r₀ - r₃) + (r₀ - r₁) * (r₀ - r₃) + (r₀ - r₁) * (r₀ - r₂))) r₀ := by
      have hfn : P = fun r => -(m₁ : ℝ) ^ 2 * (r - r₁) * (r - r₂) * (r - r₃) :=
        funext hP_factor
      rw [hfn]
      have d1 : HasDerivAt (fun r => r - r₁) 1 r₀ := (hasDerivAt_id r₀).sub_const r₁
      have d2 : HasDerivAt (fun r => r - r₂) 1 r₀ := (hasDerivAt_id r₀).sub_const r₂
      have d3 : HasDerivAt (fun r => r - r₃) 1 r₀ := (hasDerivAt_id r₀).sub_const r₃
      exact ((((d1.const_mul (-(m₁ : ℝ) ^ 2)).fun_mul d2).fun_mul d3)).congr_deriv (by ring)
    have hdDen : HasDerivAt (fun r => -R₁ ^ 2 * r ^ 2 * (r + 1))
        (-R₁ ^ 2 * (3 * r₀ ^ 2 + 2 * r₀)) r₀ := by
      have dr2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r₀) r₀ := by
        convert hasDerivAt_pow 2 r₀ using 1
        ring
      have dr1 : HasDerivAt (fun r : ℝ => r + 1) 1 r₀ := (hasDerivAt_id r₀).add_const 1
      exact ((dr2.const_mul (-R₁ ^ 2)).fun_mul dr1).congr_deriv (by ring)
    have hfn : boostedExtremalKerrStringNullPot ch sh R₁ (m₁ : ℝ) (m₂ : ℝ) =
        fun r => P r / (-R₁ ^ 2 * r ^ 2 * (r + 1)) := funext hV_eq
    rw [hfn, (hdP.fun_div hdDen hden0_ne).deriv, hPr₀]
    field_simp [hden0_ne]
    ring
  have hr₂_pos : 0 < r₂ := lt_trans hr_bar_pos hr₂_gt_bar
  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂₃
  refine ⟨m₁, m₂, r₁, r₂, r₃, r_bar, r_test,
    hm1_pos_z, hr₁_pos, hr₁_lt_bar, hr₂_gt_bar,
    lt_trans hr₂_lt_test hr_test_lt_eps, hr₂_lt_test, hr₃_gt_test,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV_eq, hPr₁, zero_div]
  · rw [hV_eq, hPr₂, zero_div]
  · rw [hV_eq, hPr₃, zero_div]
  · rw [hV_eq]
    exact div_pos_of_neg_of_neg hP_bar_neg (hden_neg r_bar hr_bar_pos)
  · rw [hV_eq]
    exact div_neg_of_pos_of_neg hP_test_pos (hden_neg r_test (lt_trans hr_bar_pos hr_bar_lt_test))
  · intro r hr
    rw [hV_eq, hP_factor]
    have h1 : 0 ≤ r - r₁ := by linarith [hr.1, hr₁₂]
    have h2 : 0 ≤ r - r₂ := by linarith [hr.1]
    have h3 : r - r₃ ≤ 0 := by linarith [hr.2]
    have hP_nonneg : 0 ≤ -(m₁ : ℝ) ^ 2 * (r - r₁) * (r - r₂) * (r - r₃) := by
      have hp12 : 0 ≤ (m₁ : ℝ) ^ 2 * (r - r₁) * (r - r₂) := by positivity
      have hneg3 : 0 ≤ -(r - r₃) := by linarith
      linarith [mul_nonneg hp12 hneg3]
    exact div_nonpos_of_nonneg_of_nonpos hP_nonneg (hden_neg r (lt_of_lt_of_le hr₂_pos hr.1)).le
  · rw [hderiv_at_root hr₂_pos hPr₂]
    have hnum_pos :
        0 < -(m₁ : ℝ) ^ 2 *
          ((r₂ - r₂) * (r₂ - r₃) + (r₂ - r₁) * (r₂ - r₃) + (r₂ - r₁) * (r₂ - r₂)) := by
      simp only [sub_self, zero_mul, mul_zero, zero_add, add_zero]
      have h1 : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
      have h2 : 0 < r₃ - r₂ := sub_pos.mpr hr₂₃
      have hm : 0 < (m₁ : ℝ) ^ 2 * (r₂ - r₁) * (r₃ - r₂) := by positivity
      linarith
    exact div_neg_of_pos_of_neg hnum_pos (hden_neg r₂ hr₂_pos)
  · rw [hderiv_at_root hr₃_pos hPr₃]
    have hnum_neg :
        -(m₁ : ℝ) ^ 2 *
          ((r₃ - r₂) * (r₃ - r₃) + (r₃ - r₁) * (r₃ - r₃) + (r₃ - r₁) * (r₃ - r₂)) < 0 := by
      simp only [sub_self, mul_zero, zero_add]
      have h1 : 0 < r₃ - r₁ := sub_pos.mpr hr₁₃
      have h2 : 0 < r₃ - r₂ := sub_pos.mpr hr₂₃
      have hm : 0 < (m₁ : ℝ) ^ 2 * (r₃ - r₁) * (r₃ - r₂) := by positivity
      linarith
    exact div_pos_of_neg_of_neg hnum_neg (hden_neg r₃ hr₃_pos)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
