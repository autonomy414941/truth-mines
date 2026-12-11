import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Four-Dimensional Asymptotic-Freedom Scaling Law and Continuum Mass-Gap Dichotomy

In four-dimensional pure Yang–Mills lattice gauge theory on a hypercubic lattice of spacing `a(β)`
with bare coupling `β = 2 N / g₀²` (or dual-Coxeter normalized coupling), two-loop renormalization-
group asymptotic freedom relates the physical lattice spacing to `β` by

`a(β) = Λ_L⁻¹ * β ^ (-γ) * exp (-β / (2 * b₀))`

where `b₀ = 11 * h∨ / (48 * π²)` is the one-loop coefficient, `b₁ = 34 * (h∨)² / (3 * (16 * π²)²)`
is the two-loop coefficient, and `γ = b₁ / (2 * b₀²) = 51 / 121` is universal across all compact
simple gauge groups.

This module proves:
1. Universal dual-Coxeter cancellation `ymTwoLoopExponent hDual = 51 / 121` for all `hDual ≠ 0`.
2. Non-weakening RG equivalence: `m_phys(β) = Δ_lat(β) / a(β) → m` as `β → +∞` if and only if
   `β ^ γ * exp (β / (2 * b₀)) * Δ_lat(β) → m / Λ_L`.
3. Sub-critical / polynomial / single-plaquette blow-up obstruction: whenever
   `Δ_lat(β) ≥ C * β ^ (-k) * exp (-α * β)` with `C > 0` and `α < 1 / (2 * b₀)` (covering
   spacing-uniform gaps `α = k = 0`, single-plaquette character/Bessel heat-kernel gaps
   `1 - I₁(2β)/I₀(2β) asymp 1/(4β)` with `α = 0, k = 1`, and mismatched exponential rates),
   `m_phys(β) → +∞` and every separated continuum connected two-point function bounded by the
   transfer-matrix decay envelope `M * exp (-m_phys(β) * r)` (`r > 0`) vanishes identically.
4. Super-critical gapless collapse: whenever `0 ≤ Δ_lat(β) ≤ C * β ^ k * exp (-α * β)` with
   `α > 1 / (2 * b₀)`, the continuum physical mass gap collapses to `0`.
-/

namespace TruthMines.YangMillsMassGapBarriers

/-- One-loop pure Yang–Mills beta-function coefficient `b₀(h∨) = 11 h∨ / (48 π²)` for a compact
simple gauge group with dual Coxeter number `hDual = h∨`. -/
noncomputable def ymOneLoopBeta0 (hDual : ℝ) : ℝ :=
  11 * hDual / (48 * Real.pi ^ 2)

/-- Two-loop pure Yang–Mills beta-function coefficient
`b₁(h∨) = (34 / 3) * (h∨ / (16 π²))² = 34 (h∨)² / (3 * (16 π²)²)`. -/
noncomputable def ymTwoLoopBeta1 (hDual : ℝ) : ℝ :=
  34 * hDual ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)

/-- Two-loop renormalization-group scaling exponent `γ(h∨) = b₁(h∨) / (2 * b₀(h∨)²)`. -/
noncomputable def ymTwoLoopExponent (hDual : ℝ) : ℝ :=
  ymTwoLoopBeta1 hDual / (2 * (ymOneLoopBeta0 hDual) ^ 2)

/-- Positivity of the pure Yang–Mills one-loop asymptotic-freedom coefficient for `h∨ > 0`. -/
theorem ymOneLoopBeta0_pos {hDual : ℝ} (hpos : 0 < hDual) :
    0 < ymOneLoopBeta0 hDual := by
  unfold ymOneLoopBeta0
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- The two-loop pure Yang–Mills asymptotic-freedom power-law exponent `γ = b₁ / (2 b₀²)` equals
`51 / 121` universally for every non-zero dual Coxeter number `h∨`, independent of the compact
simple gauge group `G`. -/
theorem ymTwoLoopExponent_eq_universal {hDual : ℝ} (hne : hDual ≠ 0) :
    ymTwoLoopExponent hDual = 51 / 121 := by
  unfold ymTwoLoopExponent ymTwoLoopBeta1 ymOneLoopBeta0
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hne, hpi]
  ring

/-- Two-loop asymptotic-freedom lattice spacing `a(β) = Λ_L⁻¹ * β^(-γ) * exp(-β / (2 b₀))`. -/
noncomputable def asymptoticFreedomSpacing (LambdaL b0 gamma beta : ℝ) : ℝ :=
  LambdaL⁻¹ * beta ^ (-gamma) * Real.exp (-beta / (2 * b0))

/-- Physical mass gap `m_phys(β) = Δ_lat(β) / a(β)` at bare lattice coupling `β` induced by a
dimensionless lattice spectral gap `DeltaLat(β)` in lattice units. -/
noncomputable def physicalMassAtCoupling (DeltaLat : ℝ → ℝ) (LambdaL b0 gamma beta : ℝ) : ℝ :=
  DeltaLat beta / asymptoticFreedomSpacing LambdaL b0 gamma beta

/-- Positivity of the asymptotic-freedom lattice spacing for `Λ_L > 0` and `β > 0`. -/
theorem asymptoticFreedomSpacing_pos {LambdaL b0 gamma beta : ℝ}
    (hL : 0 < LambdaL) (hb : 0 < beta) :
    0 < asymptoticFreedomSpacing LambdaL b0 gamma beta := by
  unfold asymptoticFreedomSpacing
  have h1 : 0 < LambdaL⁻¹ := inv_pos.mpr hL
  have h2 : 0 < beta ^ (-gamma) := Real.rpow_pos_of_pos hb (-gamma)
  have h3 : 0 < Real.exp (-beta / (2 * b0)) := Real.exp_pos _
  positivity

/-- Exact algebraic rewriting of the physical mass at coupling `β > 0` in terms of the
renormalization-group rescaled lattice gap `β^γ * exp(β / (2 b₀)) * Δ_lat(β)`. -/
theorem physicalMassAtCoupling_eq_rg_rescaled_gap (DeltaLat : ℝ → ℝ)
    {LambdaL b0 gamma beta : ℝ} (hL : 0 < LambdaL) (hb : 0 < beta) :
    physicalMassAtCoupling DeltaLat LambdaL b0 gamma beta =
      LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta) := by
  unfold physicalMassAtCoupling asymptoticFreedomSpacing
  have hLne : LambdaL ≠ 0 := ne_of_gt hL
  have hrpow : beta ^ (-gamma) = (beta ^ gamma)⁻¹ := Real.rpow_neg (le_of_lt hb) gamma
  have hexp : Real.exp (-beta / (2 * b0)) = (Real.exp (beta / (2 * b0)))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hbp : beta ^ gamma ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb gamma)
  have hep : Real.exp (beta / (2 * b0)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [hrpow, hexp]
  field_simp [hLne, hbp, hep]

/-- Non-weakening renormalization-group scaling equivalence: under two-loop asymptotic freedom,
`physicalMassAtCoupling` converges to `mPhys` as `β → +∞` if and only if the dimensionless lattice
gap obeys `β^γ * exp(β / (2 b₀)) * Δ_lat(β) → mPhys / Λ_L`. -/
theorem continuum_mass_gap_iff_rg_envelope_limit (DeltaLat : ℝ → ℝ)
    {LambdaL b0 gamma mPhys : ℝ} (hL : 0 < LambdaL) :
    Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL b0 gamma)
        Filter.atTop (nhds mPhys) ↔
      Filter.Tendsto (fun beta => beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta)
        Filter.atTop (nhds (mPhys / LambdaL)) := by
  have hLne : LambdaL ≠ 0 := ne_of_gt hL
  have hev : (physicalMassAtCoupling DeltaLat LambdaL b0 gamma) =ᶠ[Filter.atTop]
      (fun beta => LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with beta hb
    exact physicalMassAtCoupling_eq_rg_rescaled_gap DeltaLat hL hb
  constructor
  · intro h
    have h1 := h.congr' hev
    have hdiv : Filter.Tendsto
        (fun beta => LambdaL⁻¹ *
          (LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta)))
        Filter.atTop (nhds (LambdaL⁻¹ * mPhys)) :=
      Filter.Tendsto.const_mul LambdaL⁻¹ h1
    have hsimp : (fun beta : ℝ => LambdaL⁻¹ *
          (LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta))) =
        (fun beta => beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta) := by
      ext beta
      field_simp [hLne]
    rw [hsimp, inv_mul_eq_div] at hdiv
    exact hdiv
  · intro h
    have hmul : Filter.Tendsto
        (fun beta => LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta))
        Filter.atTop (nhds (LambdaL * (mPhys / LambdaL))) :=
      Filter.Tendsto.const_mul LambdaL h
    have hm : LambdaL * (mPhys / LambdaL) = mPhys := mul_div_cancel₀ mPhys hLne
    rw [hm] at hmul
    exact hmul.congr' hev.symm

/-- Elementary exponential dominance over any real power: for every `c > 0` and `p : ℝ`,
`x ^ p * exp (c * x) → +∞` as `x → +∞`, proved directly from the Taylor monomial lower bound
`(c * x)^(N + 1) / (N + 1)! ≤ exp (c * x)` without external asymptotic libraries. -/
theorem tendsto_rpow_mul_exp_atTop {c : ℝ} (hc : 0 < c) (p : ℝ) :
    Filter.Tendsto (fun x : ℝ => x ^ p * Real.exp (c * x)) Filter.atTop Filter.atTop := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-p)
  have hpN : 0 ≤ p + (N : ℝ) := by linarith
  have hconst_pos : 0 < c ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    have hf : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨max 1 (max B 0 / (c ^ (N + 1) / ((N + 1).factorial : ℝ))), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hcx0 : 0 ≤ c * x := by positivity
  have hexp_ge : (c * x) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) hcx0 (N + 1)
  have hrpow_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hmul_ge :
      x ^ p * ((c * x) ^ (N + 1) / ((N + 1).factorial : ℝ)) ≤ x ^ p * Real.exp (c * x) :=
    mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hrpow_pos)
  have hrewrite :
      x ^ p * ((c * x) ^ (N + 1) / ((N + 1).factorial : ℝ)) =
        (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * (x ^ (p + (N : ℝ)) * x) := by
    rw [mul_pow, pow_succ x N]
    have hxN : (x : ℝ) ^ N = x ^ (N : ℝ) := (Real.rpow_natCast x N).symm
    rw [hxN]
    have hcomb : x ^ p * x ^ (N : ℝ) = x ^ (p + (N : ℝ)) :=
      (Real.rpow_add hx0 p (N : ℝ)).symm
    calc
      x ^ p * (c ^ (N + 1) * (x ^ (N : ℝ) * x) / ((N + 1).factorial : ℝ))
          = (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * ((x ^ p * x ^ (N : ℝ)) * x) := by ring
      _ = (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * (x ^ (p + (N : ℝ)) * x) := by rw [hcomb]
  have hrpow_ge_one : 1 ≤ x ^ (p + (N : ℝ)) := Real.one_le_rpow hx1 hpN
  have hxx_ge : x ≤ x ^ (p + (N : ℝ)) * x := by
    nlinarith
  have hx_bound : max B 0 / (c ^ (N + 1) / ((N + 1).factorial : ℝ)) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hB : B ≤ (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * x := by
    have h1 : max B 0 ≤ (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * x := by
      rwa [div_le_iff₀' hconst_pos] at hx_bound
    exact le_trans (le_max_left B 0) h1
  calc
    B ≤ (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * x := hB
    _ ≤ (c ^ (N + 1) / ((N + 1).factorial : ℝ)) * (x ^ (p + (N : ℝ)) * x) :=
      mul_le_mul_of_nonneg_left hxx_ge (le_of_lt hconst_pos)
    _ = x ^ p * ((c * x) ^ (N + 1) / ((N + 1).factorial : ℝ)) := hrewrite.symm
    _ ≤ x ^ p * Real.exp (c * x) := hmul_ge

/-- Sub-critical / polynomial / single-plaquette blow-up theorem: if `Δ_lat(β)` is bounded below by
`C * β^(-k) * exp(-α * β)` with `C > 0` and `α < 1 / (2 * b₀)` (including `α = 0, k = 0` spacing-
uniform bounds and `α = 0, k = 1` single-plaquette Bessel heat-kernel gaps), then the physical
continuum mass `m_phys(β) = Δ_lat(β) / a(β)` diverges to `+∞` as `β → +∞`. -/
theorem subcritical_lattice_gap_forces_infinite_physical_mass
    (DeltaLat : ℝ → ℝ) {LambdaL b0 gamma C k alpha : ℝ}
    (hL : 0 < LambdaL) (hC : 0 < C) (halpha : alpha < 1 / (2 * b0))
    (hgap : ∀ᶠ beta in Filter.atTop, C * beta ^ (-k) * Real.exp (-alpha * beta) ≤ DeltaLat beta) :
    Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL b0 gamma)
      Filter.atTop Filter.atTop := by
  have hc : 0 < 1 / (2 * b0) - alpha := sub_pos.mpr halpha
  have hbase := tendsto_rpow_mul_exp_atTop hc (gamma - k)
  have hscaled : Filter.Tendsto
      (fun beta => (LambdaL * C) * (beta ^ (gamma - k) * Real.exp ((1 / (2 * b0) - alpha) * beta)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hL hC) hbase
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hgap] with beta hb hgb
  rw [physicalMassAtCoupling_eq_rg_rescaled_gap DeltaLat hL hb]
  have hstep :
      LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) *
          (C * beta ^ (-k) * Real.exp (-alpha * beta))) ≤
        LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta) := by
    have hinner :
        (beta ^ gamma * Real.exp (beta / (2 * b0))) *
            (C * beta ^ (-k) * Real.exp (-alpha * beta)) ≤
          (beta ^ gamma * Real.exp (beta / (2 * b0))) * DeltaLat beta :=
      mul_le_mul_of_nonneg_left hgb (by
        have h1 : 0 < beta ^ gamma := Real.rpow_pos_of_pos hb gamma
        have h2 : 0 < Real.exp (beta / (2 * b0)) := Real.exp_pos _
        positivity)
    calc
      LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) *
          (C * beta ^ (-k) * Real.exp (-alpha * beta)))
          = LambdaL * ((beta ^ gamma * Real.exp (beta / (2 * b0))) *
              (C * beta ^ (-k) * Real.exp (-alpha * beta))) := by ring
      _ ≤ LambdaL * ((beta ^ gamma * Real.exp (beta / (2 * b0))) * DeltaLat beta) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt hL)
      _ = LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta) := by ring
  have hid :
      (LambdaL * C) * (beta ^ (gamma - k) * Real.exp ((1 / (2 * b0) - alpha) * beta)) =
        LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) *
          (C * beta ^ (-k) * Real.exp (-alpha * beta))) := by
    have hrpow : beta ^ (gamma - k) = beta ^ gamma * beta ^ (-k) := by
      rw [sub_eq_add_neg, Real.rpow_add hb]
    have hexp : Real.exp ((1 / (2 * b0) - alpha) * beta) =
        Real.exp (beta / (2 * b0)) * Real.exp (-alpha * beta) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrpow, hexp]
    ring
  linarith

/-- Separated continuum correlation collapse under sub-critical / single-plaquette lattice gaps:
if `Δ_lat(β) ≥ C * β^(-k) * exp(-α * β)` with `C > 0` and `α < 1 / (2 * b₀)`, then for every
physical separation `r > 0`, any family of connected two-point correlators `S2c(β)` bounded by
`M * exp(-m_phys(β) * r)` converges to `0` as `β → +∞` (trivial ultralocal continuum limit). -/
theorem subcritical_lattice_gap_collapses_separated_correlator
    (DeltaLat S2c : ℝ → ℝ) {LambdaL b0 gamma C k alpha M r : ℝ}
    (hL : 0 < LambdaL) (hC : 0 < C) (halpha : alpha < 1 / (2 * b0)) (hr : 0 < r)
    (hgap : ∀ᶠ beta in Filter.atTop, C * beta ^ (-k) * Real.exp (-alpha * beta) ≤ DeltaLat beta)
    (hcorr : ∀ᶠ beta in Filter.atTop,
      |S2c beta| ≤ M * Real.exp (-physicalMassAtCoupling DeltaLat LambdaL b0 gamma beta * r)) :
    Filter.Tendsto S2c Filter.atTop (nhds 0) := by
  have hmass := subcritical_lattice_gap_forces_infinite_physical_mass
    DeltaLat (gamma := gamma) hL hC halpha hgap
  have hmr : Filter.Tendsto
      (fun beta => physicalMassAtCoupling DeltaLat LambdaL b0 gamma beta * r)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hr hmass
  have hexp0 : Filter.Tendsto
      (fun beta => Real.exp (-(physicalMassAtCoupling DeltaLat LambdaL b0 gamma beta * r)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hmr)
  have hupper : Filter.Tendsto
      (fun beta => M * Real.exp (-physicalMassAtCoupling DeltaLat LambdaL b0 gamma beta * r))
      Filter.atTop (nhds 0) := by
    have h1 := Filter.Tendsto.const_mul M hexp0
    simpa [mul_zero, neg_mul] using h1
  have habs : Filter.Tendsto (fun beta => |S2c beta|) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hcorr
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

/-- Super-critical exponential decay forces a gapless continuum limit (`m_phys(β) → 0`):
whenever `0 ≤ Δ_lat(β) ≤ C * β^k * exp(-α * β)` with `α > 1 / (2 * b₀)`, the rescaled physical
mass converges to `0` as `β → +∞`. -/
theorem supercritical_lattice_gap_forces_zero_physical_mass
    (DeltaLat : ℝ → ℝ) {LambdaL b0 gamma C k alpha : ℝ}
    (hL : 0 < LambdaL) (hC : 0 < C) (halpha : 1 / (2 * b0) < alpha)
    (hnonneg : ∀ᶠ beta in Filter.atTop, 0 ≤ DeltaLat beta)
    (hupper : ∀ᶠ beta in Filter.atTop, DeltaLat beta ≤ C * beta ^ k * Real.exp (-alpha * beta)) :
    Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL b0 gamma)
      Filter.atTop (nhds 0) := by
  have _ := hC
  have hc : 0 < alpha - 1 / (2 * b0) := sub_pos.mpr halpha
  have hdiv : Filter.Tendsto
      (fun beta : ℝ => beta ^ (-(gamma + k)) * Real.exp ((alpha - 1 / (2 * b0)) * beta))
      Filter.atTop Filter.atTop :=
    tendsto_rpow_mul_exp_atTop hc (-(gamma + k))
  have hinv : Filter.Tendsto
      (fun beta : ℝ => (beta ^ (-(gamma + k)) * Real.exp ((alpha - 1 / (2 * b0)) * beta))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdiv
  have hscaled : Filter.Tendsto
      (fun beta : ℝ => (LambdaL * C) *
        (beta ^ (-(gamma + k)) * Real.exp ((alpha - 1 / (2 * b0)) * beta))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using Filter.Tendsto.const_mul (LambdaL * C) hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hnonneg] with beta hb hnn
    exact div_nonneg hnn (le_of_lt (asymptoticFreedomSpacing_pos hL hb))
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hupper] with beta hb hup
    rw [physicalMassAtCoupling_eq_rg_rescaled_gap DeltaLat hL hb]
    have h1 :
        LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta) ≤
          LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) *
            (C * beta ^ k * Real.exp (-alpha * beta))) := by
      have hpref : 0 ≤ beta ^ gamma * Real.exp (beta / (2 * b0)) := by
        have hp1 : 0 < beta ^ gamma := Real.rpow_pos_of_pos hb gamma
        have hp2 : 0 < Real.exp (beta / (2 * b0)) := Real.exp_pos _
        positivity
      have hinner :
          (beta ^ gamma * Real.exp (beta / (2 * b0))) * DeltaLat beta ≤
            (beta ^ gamma * Real.exp (beta / (2 * b0))) *
              (C * beta ^ k * Real.exp (-alpha * beta)) :=
        mul_le_mul_of_nonneg_left hup hpref
      calc
        LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) * DeltaLat beta)
            = LambdaL * ((beta ^ gamma * Real.exp (beta / (2 * b0))) * DeltaLat beta) := by ring
        _ ≤ LambdaL * ((beta ^ gamma * Real.exp (beta / (2 * b0))) *
              (C * beta ^ k * Real.exp (-alpha * beta))) :=
            mul_le_mul_of_nonneg_left hinner (le_of_lt hL)
        _ = LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) *
              (C * beta ^ k * Real.exp (-alpha * beta))) := by ring
    have hid :
        LambdaL * (beta ^ gamma * Real.exp (beta / (2 * b0)) *
            (C * beta ^ k * Real.exp (-alpha * beta))) =
          (LambdaL * C) *
            (beta ^ (-(gamma + k)) * Real.exp ((alpha - 1 / (2 * b0)) * beta))⁻¹ := by
      rw [mul_inv, Real.rpow_neg (le_of_lt hb), inv_inv, Real.rpow_add hb, ← Real.exp_neg]
      have hexp : -((alpha - 1 / (2 * b0)) * beta) = beta / (2 * b0) + (-alpha * beta) := by ring
      rw [hexp, Real.exp_add]
      ring
    linarith

/-- Obstruction to coupling-independent dimensionless dual-Coxeter mass formulas
`Δ = 1 / (2 * h∨)`: treated as a coupling-independent lattice gap under 4D asymptotic freedom
(`h∨ > 0`), its physical mass `m_phys(β)` diverges to `+∞` and collapses all separated connected
two-point correlators to `0`. -/
theorem dualCoxeter_constant_lattice_gap_diverges {hDual LambdaL : ℝ}
    (hh : 0 < hDual) (hL : 0 < LambdaL) :
    Filter.Tendsto
      (physicalMassAtCoupling (fun _ => 1 / (2 * hDual))
        LambdaL (ymOneLoopBeta0 hDual) (ymTwoLoopExponent hDual))
      Filter.atTop Filter.atTop := by
  have hb0 : 0 < ymOneLoopBeta0 hDual := ymOneLoopBeta0_pos hh
  have hC : 0 < 1 / (2 * hDual) := by positivity
  have halpha : (0 : ℝ) < 1 / (2 * ymOneLoopBeta0 hDual) := by positivity
  refine subcritical_lattice_gap_forces_infinite_physical_mass
    (fun _ => 1 / (2 * hDual)) hL hC (k := 0) (alpha := 0) halpha ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with beta _
  simp

end TruthMines.YangMillsMassGapBarriers
