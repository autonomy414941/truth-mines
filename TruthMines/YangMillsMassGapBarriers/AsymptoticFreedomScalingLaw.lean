import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Four-Dimensional Asymptotic-Freedom Scaling Law and Continuum Mass-Gap Dichotomy

In four-dimensional pure `SU(N)` Wilson lattice gauge theory on a hypercubic lattice of spacing
`a(β)` with bare lattice coupling `β = 2 N / g₀²` (`N > 0`), two-loop renormalization-group
asymptotic freedom relates the physical lattice spacing to `β` by (Berg and Clarke, *Phys. Rev. D*
95 (2017), 094508, `arXiv:1612.07347`, Eq. (34)):

`a(β) = Λ_L⁻¹ * (2 * N * b₀ / β) ^ (-γ) * exp (-β / (4 * N * b₀))`
`     = Λ_L⁻¹ * (2 * N * b₀) ^ (-γ) * β ^ γ * exp (-β / (4 * N * b₀))`

where `b₀ = 11 * N / (48 * π²)` is the universal one-loop coefficient,
`b₁ = 34 * N² / (3 * (16 * π²)²)` is the universal two-loop coefficient, and
`γ = b₁ / (2 * b₀²) = 51 / 121` is independent of `N ≠ 0` (and more generally of the dual Coxeter
number `h∨ ≠ 0` under the Wilson normalization `β = 2 h∨ / g₀²`).

This module proves:
1. Universal cancellation `ymTwoLoopExponent N = 51 / 121` and Wilson exponential rate
   `1 / (4 * N * ymOneLoopBeta0 N) = 12 * π² / (11 * N²)` for all `N ≠ 0`.
2. Exact normalization sanity check: when `Δ_lat(β) = a(β)` equals the two-loop spacing itself,
   `physicalMassAtCoupling` is identically `1` for all `β > 0`.
3. Non-weakening RG equivalence: `m_phys(β) = Δ_lat(β) / a(β) → m` as `β → +∞` if and only if
   `β ^ (-γ) * exp (β / (4 * N * b₀)) * Δ_lat(β) → m / (Λ_L * (2 * N * b₀) ^ γ)`
   (equivalently `(2 * N * b₀ / β) ^ γ * exp (β / (4 * N * b₀)) * Δ_lat(β) → m / Λ_L`).
4. Sub-critical / polynomial / single-plaquette blow-up obstruction: whenever
   `Δ_lat(β) ≥ C * β ^ (-k) * exp (-α * β)` with `C > 0` and `α < 1 / (4 * N * b₀)` (covering
   spacing-uniform gaps `α = k = 0`, single-plaquette character/Bessel heat-kernel gaps
   `1 - I₁(2β)/I₀(2β) asymp 1/(4β)` with `α = 0, k = 1`, coupling-free constants `1 / (2 * N)`, and
   exponential rates slower than `1 / (4 * N * b₀)`), the rescaled physical mass diverges
   (`m_phys(β) → +∞`), and any separated connected two-point function additionally satisfying a
   `β`-uniform exponential clustering bound `|S2c(β)| ≤ M * exp (-m_phys(β) * r)` at fixed `r > 0`
   (with `M` independent of `β`) vanishes as `β → +∞`.
5. Super-critical gapless collapse: whenever `0 ≤ Δ_lat(β) ≤ C * β ^ k * exp (-α * β)` with
   `α > 1 / (4 * N * b₀)`, the continuum physical mass gap collapses to `0`.
-/

namespace TruthMines.YangMillsMassGapBarriers

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- One-loop pure `SU(N)` Yang–Mills beta-function coefficient `b₀(N) = 11 N / (48 π²)` (or for a
compact simple gauge group with dual Coxeter number `N = h∨` under `β = 2 h∨ / g₀²`). -/
noncomputable def ymOneLoopBeta0 (N : ℝ) : ℝ :=
  11 * N / (48 * Real.pi ^ 2)

/-- Two-loop pure `SU(N)` Yang–Mills beta-function coefficient
`b₁(N) = (34 / 3) * (N / (16 π²))² = 34 N² / (3 * (16 π²)²)`. -/
noncomputable def ymTwoLoopBeta1 (N : ℝ) : ℝ :=
  34 * N ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)

/-- Two-loop renormalization-group scaling exponent `γ(N) = b₁(N) / (2 * b₀(N)²)`. -/
noncomputable def ymTwoLoopExponent (N : ℝ) : ℝ :=
  ymTwoLoopBeta1 N / (2 * (ymOneLoopBeta0 N) ^ 2)

/-- Positivity of the pure Yang–Mills one-loop asymptotic-freedom coefficient for `N > 0`. -/
theorem ymOneLoopBeta0_pos {N : ℝ} (hpos : 0 < N) :
    0 < ymOneLoopBeta0 N := by
  unfold ymOneLoopBeta0
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- The two-loop pure Yang–Mills asymptotic-freedom power-law exponent `γ = b₁ / (2 b₀²)` equals
`51 / 121` universally for every non-zero `N` (or dual Coxeter number `h∨ ≠ 0`). -/
theorem ymTwoLoopExponent_eq_universal {N : ℝ} (hne : N ≠ 0) :
    ymTwoLoopExponent N = 51 / 121 := by
  unfold ymTwoLoopExponent ymTwoLoopBeta1 ymOneLoopBeta0
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hne, hpi]
  ring

/-- Exact evaluation of the Wilson critical exponential rate `1 / (4 N b₀(N)) = 12 π² / (11 N²)`
under `β = 2 N / g₀²`. -/
theorem ymWilsonExponentialRate_eq {N : ℝ} (hne : N ≠ 0) :
    1 / (4 * N * ymOneLoopBeta0 N) = 12 * Real.pi ^ 2 / (11 * N ^ 2) := by
  unfold ymOneLoopBeta0
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hne, hpi]
  ring

/-- Two-loop asymptotic-freedom lattice spacing in Wilson's coupling convention `β = 2 N / g₀²`
(Berg and Clarke, Eq. (34)):
`a(β) = Λ_L⁻¹ * (2 * N * b₀ / β) ^ (-γ) * exp(-β / (4 * N * b₀))`. -/
noncomputable def asymptoticFreedomSpacing (LambdaL N b0 gamma beta : ℝ) : ℝ :=
  LambdaL⁻¹ * (2 * N * b0 / beta) ^ (-gamma) * Real.exp (-beta / (4 * N * b0))

/-- Physical mass gap `m_phys(β) = Δ_lat(β) / a(β)` at Wilson lattice coupling `β = 2 N / g₀²`
induced by a dimensionless lattice spectral gap `DeltaLat(β)` in lattice units. -/
noncomputable def physicalMassAtCoupling (DeltaLat : ℝ → ℝ)
    (LambdaL N b0 gamma beta : ℝ) : ℝ :=
  DeltaLat beta / asymptoticFreedomSpacing LambdaL N b0 gamma beta

/-- Explicit proportionality of `asymptoticFreedomSpacing` to `β^(+γ) * exp(-β / (4 * N * b₀))`
for `N > 0`, `b₀ > 0`, and `β > 0`. -/
theorem asymptoticFreedomSpacing_eq_const_mul_beta_rpow
    {LambdaL N b0 gamma beta : ℝ}
    (hN : 0 < N) (hb0 : 0 < b0) (hb : 0 < beta) :
    asymptoticFreedomSpacing LambdaL N b0 gamma beta =
      (LambdaL⁻¹ * (2 * N * b0) ^ (-gamma)) *
        (beta ^ gamma * Real.exp (-beta / (4 * N * b0))) := by
  unfold asymptoticFreedomSpacing
  have h2Nb0 : 0 ≤ 2 * N * b0 := by positivity
  have hb_nn : 0 ≤ beta := le_of_lt hb
  rw [Real.div_rpow h2Nb0 hb_nn (-gamma), div_eq_mul_inv,
    Real.rpow_neg hb_nn gamma, inv_inv]
  ring

/-- Positivity of the asymptotic-freedom lattice spacing for `Λ_L > 0`, `N > 0`, `b₀ > 0`, and
`β > 0`. -/
theorem asymptoticFreedomSpacing_pos {LambdaL N b0 gamma beta : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) (hb : 0 < beta) :
    0 < asymptoticFreedomSpacing LambdaL N b0 gamma beta := by
  unfold asymptoticFreedomSpacing
  have h1 : 0 < LambdaL⁻¹ := inv_pos.mpr hL
  have hbase : 0 < 2 * N * b0 / beta := by positivity
  have h2 : 0 < (2 * N * b0 / beta) ^ (-gamma) := Real.rpow_pos_of_pos hbase (-gamma)
  have h3 : 0 < Real.exp (-beta / (4 * N * b0)) := Real.exp_pos _
  positivity

/-- When the dimensionless lattice gap equals the two-loop asymptotic-freedom spacing itself, its
rescaled physical mass is identically `1` for every `β > 0`. -/
theorem physicalMassAtCoupling_self_eq_one
    {LambdaL N b0 gamma beta : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) (hb : 0 < beta) :
    physicalMassAtCoupling (asymptoticFreedomSpacing LambdaL N b0 gamma)
      LambdaL N b0 gamma beta = 1 := by
  unfold physicalMassAtCoupling
  exact div_self (ne_of_gt (asymptoticFreedomSpacing_pos hL hN hb0 hb))

/-- Exact algebraic rewriting of `physicalMassAtCoupling` for `β > 0` in terms of the Wilson
renormalization-group rescaled lattice gap `β^(-γ) * exp(β / (4 * N * b₀)) * Δ_lat(β)`. -/
theorem physicalMassAtCoupling_eq_rg_rescaled_gap (DeltaLat : ℝ → ℝ)
    {LambdaL N b0 gamma beta : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) (hb : 0 < beta) :
    physicalMassAtCoupling DeltaLat LambdaL N b0 gamma beta =
      (LambdaL * (2 * N * b0) ^ gamma) *
        (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta) := by
  unfold physicalMassAtCoupling
  rw [asymptoticFreedomSpacing_eq_const_mul_beta_rpow hN hb0 hb]
  have hLne : LambdaL ≠ 0 := ne_of_gt hL
  have h2Nb0_pos : 0 < 2 * N * b0 := by positivity
  have hc_rpow : (2 * N * b0) ^ (-gamma) = ((2 * N * b0) ^ gamma)⁻¹ :=
    Real.rpow_neg (le_of_lt h2Nb0_pos) gamma
  have hb_rpow : beta ^ (-gamma) = (beta ^ gamma)⁻¹ :=
    Real.rpow_neg (le_of_lt hb) gamma
  have hexp : Real.exp (-beta / (4 * N * b0)) = (Real.exp (beta / (4 * N * b0)))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hc_ne : (2 * N * b0) ^ gamma ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h2Nb0_pos gamma)
  have hb_ne : beta ^ gamma ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb gamma)
  have he_ne : Real.exp (beta / (4 * N * b0)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [hc_rpow, hb_rpow, hexp]
  field_simp [hLne, hc_ne, hb_ne, he_ne]

/-- Non-weakening renormalization-group scaling equivalence in Wilson's convention `β = 2 N / g₀²`:
under two-loop asymptotic freedom, `physicalMassAtCoupling` converges to `mPhys` as `β → +∞` if and
only if the dimensionless lattice gap obeys
`β^(-γ) * exp(β / (4 * N * b₀)) * Δ_lat(β) → mPhys / (Λ_L * (2 * N * b₀) ^ γ)`. -/
theorem continuum_mass_gap_iff_rg_envelope_limit (DeltaLat : ℝ → ℝ)
    {LambdaL N b0 gamma mPhys : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) :
    Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL N b0 gamma)
        Filter.atTop (nhds mPhys) ↔
      Filter.Tendsto
        (fun beta => beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta)
        Filter.atTop (nhds (mPhys / (LambdaL * (2 * N * b0) ^ gamma))) := by
  set pref := LambdaL * (2 * N * b0) ^ gamma
  have h2Nb0_pos : 0 < 2 * N * b0 := by positivity
  have hpref_pos : 0 < pref := mul_pos hL (Real.rpow_pos_of_pos h2Nb0_pos gamma)
  have hpref_ne : pref ≠ 0 := ne_of_gt hpref_pos
  have hev : (physicalMassAtCoupling DeltaLat LambdaL N b0 gamma) =ᶠ[Filter.atTop]
      (fun beta => pref *
        (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with beta hb
    exact physicalMassAtCoupling_eq_rg_rescaled_gap DeltaLat hL hN hb0 hb
  constructor
  · intro h
    have h1 := h.congr' hev
    have hdiv : Filter.Tendsto
        (fun beta => pref⁻¹ *
          (pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta)))
        Filter.atTop (nhds (pref⁻¹ * mPhys)) :=
      Filter.Tendsto.const_mul pref⁻¹ h1
    have hsimp : (fun beta : ℝ => pref⁻¹ *
          (pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta))) =
        (fun beta => beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta) := by
      ext beta
      field_simp [hpref_ne]
    rw [hsimp, inv_mul_eq_div] at hdiv
    exact hdiv
  · intro h
    have hmul : Filter.Tendsto
        (fun beta => pref *
          (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta))
        Filter.atTop (nhds (pref * (mPhys / pref))) :=
      Filter.Tendsto.const_mul pref h
    have hm : pref * (mPhys / pref) = mPhys := mul_div_cancel₀ mPhys hpref_ne
    rw [hm] at hmul
    exact hmul.congr' hev.symm

/-- Elementary exponential dominance over any real power: for every `c > 0` and `p : ℝ`,
`x ^ p * exp (c * x) → +∞` as `x → +∞`, proved directly from the Taylor monomial lower bound
`(c * x)^(m + 1) / (m + 1)! ≤ exp (c * x)`. -/
theorem tendsto_rpow_mul_exp_atTop {c : ℝ} (hc : 0 < c) (p : ℝ) :
    Filter.Tendsto (fun x : ℝ => x ^ p * Real.exp (c * x)) Filter.atTop Filter.atTop := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-p)
  have hpm : 0 ≤ p + (m : ℝ) := by linarith
  have hconst_pos : 0 < c ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    have hf : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨max 1 (max B 0 / (c ^ (m + 1) / ((m + 1).factorial : ℝ))), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hcx0 : 0 ≤ c * x := by positivity
  have hexp_ge : (c * x) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) hcx0 (m + 1)
  have hrpow_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hmul_ge :
      x ^ p * ((c * x) ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤ x ^ p * Real.exp (c * x) :=
    mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hrpow_pos)
  have hrewrite :
      x ^ p * ((c * x) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * (x ^ (p + (m : ℝ)) * x) := by
    rw [mul_pow, pow_succ x m]
    have hxm : (x : ℝ) ^ m = x ^ (m : ℝ) := (Real.rpow_natCast x m).symm
    rw [hxm]
    have hcomb : x ^ p * x ^ (m : ℝ) = x ^ (p + (m : ℝ)) :=
      (Real.rpow_add hx0 p (m : ℝ)).symm
    calc
      x ^ p * (c ^ (m + 1) * (x ^ (m : ℝ) * x) / ((m + 1).factorial : ℝ))
          = (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((x ^ p * x ^ (m : ℝ)) * x) := by ring
      _ = (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * (x ^ (p + (m : ℝ)) * x) := by rw [hcomb]
  have hrpow_ge_one : 1 ≤ x ^ (p + (m : ℝ)) := Real.one_le_rpow hx1 hpm
  have hxx_ge : x ≤ x ^ (p + (m : ℝ)) * x := by
    nlinarith
  have hx_bound : max B 0 / (c ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hB : B ≤ (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * x := by
    have h1 : max B 0 ≤ (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * x := by
      rwa [div_le_iff₀' hconst_pos] at hx_bound
    exact le_trans (le_max_left B 0) h1
  calc
    B ≤ (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * x := hB
    _ ≤ (c ^ (m + 1) / ((m + 1).factorial : ℝ)) * (x ^ (p + (m : ℝ)) * x) :=
      mul_le_mul_of_nonneg_left hxx_ge (le_of_lt hconst_pos)
    _ = x ^ p * ((c * x) ^ (m + 1) / ((m + 1).factorial : ℝ)) := hrewrite.symm
    _ ≤ x ^ p * Real.exp (c * x) := hmul_ge

/-- Sub-critical / polynomial / single-plaquette blow-up theorem: in Wilson's convention
`β = 2 N / g₀²`, if `Δ_lat(β)` is bounded below by `C * β^(-k) * exp(-α * β)` with `C > 0` and
`α < 1 / (4 * N * b₀)` (including `α = 0, k = 0` spacing-uniform bounds and `α = 0, k = 1`
single-plaquette Bessel heat-kernel gaps), then the physical continuum mass
`m_phys(β) = Δ_lat(β) / a(β)` diverges to `+∞` as `β → +∞`. -/
theorem subcritical_lattice_gap_forces_infinite_physical_mass
    (DeltaLat : ℝ → ℝ) {LambdaL N b0 gamma C k alpha : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) (hC : 0 < C)
    (halpha : alpha < 1 / (4 * N * b0))
    (hgap : ∀ᶠ beta in Filter.atTop, C * beta ^ (-k) * Real.exp (-alpha * beta) ≤ DeltaLat beta) :
    Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL N b0 gamma)
      Filter.atTop Filter.atTop := by
  set pref := LambdaL * (2 * N * b0) ^ gamma
  have h2Nb0_pos : 0 < 2 * N * b0 := by positivity
  have hpref_pos : 0 < pref := mul_pos hL (Real.rpow_pos_of_pos h2Nb0_pos gamma)
  have hc : 0 < 1 / (4 * N * b0) - alpha := sub_pos.mpr halpha
  have hbase := tendsto_rpow_mul_exp_atTop hc (-gamma - k)
  have hscaled : Filter.Tendsto
      (fun beta => (pref * C) *
        (beta ^ (-gamma - k) * Real.exp ((1 / (4 * N * b0) - alpha) * beta)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hpref_pos hC) hbase
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hgap] with beta hb hgb
  rw [physicalMassAtCoupling_eq_rg_rescaled_gap DeltaLat hL hN hb0 hb]
  have hstep :
      pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) *
          (C * beta ^ (-k) * Real.exp (-alpha * beta))) ≤
        pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta) := by
    have hinner :
        (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) *
            (C * beta ^ (-k) * Real.exp (-alpha * beta)) ≤
          (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) * DeltaLat beta :=
      mul_le_mul_of_nonneg_left hgb (by
        have h1 : 0 < beta ^ (-gamma) := Real.rpow_pos_of_pos hb (-gamma)
        have h2 : 0 < Real.exp (beta / (4 * N * b0)) := Real.exp_pos _
        positivity)
    calc
      pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) *
          (C * beta ^ (-k) * Real.exp (-alpha * beta)))
          = pref * ((beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) *
              (C * beta ^ (-k) * Real.exp (-alpha * beta))) := by ring
      _ ≤ pref * ((beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) * DeltaLat beta) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt hpref_pos)
      _ = pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta) := by ring
  have hid :
      (pref * C) * (beta ^ (-gamma - k) * Real.exp ((1 / (4 * N * b0) - alpha) * beta)) =
        pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) *
          (C * beta ^ (-k) * Real.exp (-alpha * beta))) := by
    have hrpow : beta ^ (-gamma - k) = beta ^ (-gamma) * beta ^ (-k) := by
      rw [sub_eq_add_neg, Real.rpow_add hb]
    have hexp : Real.exp ((1 / (4 * N * b0) - alpha) * beta) =
        Real.exp (beta / (4 * N * b0)) * Real.exp (-alpha * beta) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrpow, hexp]
    ring
  linarith

/-- Separated continuum correlation collapse under sub-critical / single-plaquette lattice gaps and
a `β`-uniform exponential clustering prefactor: if `Δ_lat(β) ≥ C * β^(-k) * exp(-α * β)` with
`C > 0` and `α < 1 / (4 * N * b₀)`, then for every fixed physical separation `r > 0` and every
`β`-independent constant `M`, any family of connected two-point correlators `S2c(β)` satisfying
`|S2c(β)| ≤ M * exp(-m_phys(β) * r)` converges to `0` as `β → +∞`. -/
theorem subcritical_lattice_gap_collapses_separated_correlator
    (DeltaLat S2c : ℝ → ℝ) {LambdaL N b0 gamma C k alpha M r : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) (hC : 0 < C)
    (halpha : alpha < 1 / (4 * N * b0)) (hr : 0 < r)
    (hgap : ∀ᶠ beta in Filter.atTop, C * beta ^ (-k) * Real.exp (-alpha * beta) ≤ DeltaLat beta)
    (hcorr : ∀ᶠ beta in Filter.atTop,
      |S2c beta| ≤ M * Real.exp (-physicalMassAtCoupling DeltaLat LambdaL N b0 gamma beta * r)) :
    Filter.Tendsto S2c Filter.atTop (nhds 0) := by
  have hmass := subcritical_lattice_gap_forces_infinite_physical_mass
    DeltaLat (gamma := gamma) hL hN hb0 hC halpha hgap
  have hmr : Filter.Tendsto
      (fun beta => physicalMassAtCoupling DeltaLat LambdaL N b0 gamma beta * r)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hr hmass
  have hexp0 : Filter.Tendsto
      (fun beta => Real.exp (-(physicalMassAtCoupling DeltaLat LambdaL N b0 gamma beta * r)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hmr)
  have hupper : Filter.Tendsto
      (fun beta => M * Real.exp (-physicalMassAtCoupling DeltaLat LambdaL N b0 gamma beta * r))
      Filter.atTop (nhds 0) := by
    have h1 := Filter.Tendsto.const_mul M hexp0
    simpa [mul_zero, neg_mul] using h1
  have habs : Filter.Tendsto (fun beta => |S2c beta|) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hcorr
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

/-- Super-critical exponential decay forces a gapless continuum limit (`m_phys(β) → 0`):
whenever `0 ≤ Δ_lat(β) ≤ C * β^k * exp(-α * β)` with `α > 1 / (4 * N * b₀)`, the rescaled physical
mass converges to `0` as `β → +∞`. -/
theorem supercritical_lattice_gap_forces_zero_physical_mass
    (DeltaLat : ℝ → ℝ) {LambdaL N b0 gamma C k alpha : ℝ}
    (hL : 0 < LambdaL) (hN : 0 < N) (hb0 : 0 < b0) (hC : 0 < C)
    (halpha : 1 / (4 * N * b0) < alpha)
    (hnonneg : ∀ᶠ beta in Filter.atTop, 0 ≤ DeltaLat beta)
    (hupper : ∀ᶠ beta in Filter.atTop, DeltaLat beta ≤ C * beta ^ k * Real.exp (-alpha * beta)) :
    Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL N b0 gamma)
      Filter.atTop (nhds 0) := by
  have _ := hC
  set pref := LambdaL * (2 * N * b0) ^ gamma
  have h2Nb0_pos : 0 < 2 * N * b0 := by positivity
  have hpref_pos : 0 < pref := mul_pos hL (Real.rpow_pos_of_pos h2Nb0_pos gamma)
  have hc : 0 < alpha - 1 / (4 * N * b0) := sub_pos.mpr halpha
  have hdiv : Filter.Tendsto
      (fun beta : ℝ => beta ^ (gamma - k) * Real.exp ((alpha - 1 / (4 * N * b0)) * beta))
      Filter.atTop Filter.atTop :=
    tendsto_rpow_mul_exp_atTop hc (gamma - k)
  have hinv : Filter.Tendsto
      (fun beta : ℝ => (beta ^ (gamma - k) * Real.exp ((alpha - 1 / (4 * N * b0)) * beta))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdiv
  have hscaled : Filter.Tendsto
      (fun beta : ℝ => (pref * C) *
        (beta ^ (gamma - k) * Real.exp ((alpha - 1 / (4 * N * b0)) * beta))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using Filter.Tendsto.const_mul (pref * C) hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hnonneg] with beta hb hnn
    exact div_nonneg hnn (le_of_lt (asymptoticFreedomSpacing_pos hL hN hb0 hb))
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hupper] with beta hb hup
    rw [physicalMassAtCoupling_eq_rg_rescaled_gap DeltaLat hL hN hb0 hb]
    have h1 :
        pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta) ≤
          pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) *
            (C * beta ^ k * Real.exp (-alpha * beta))) := by
      have hp_pref : 0 ≤ beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) := by
        have hp1 : 0 < beta ^ (-gamma) := Real.rpow_pos_of_pos hb (-gamma)
        have hp2 : 0 < Real.exp (beta / (4 * N * b0)) := Real.exp_pos _
        positivity
      have hinner :
          (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) * DeltaLat beta ≤
            (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) *
              (C * beta ^ k * Real.exp (-alpha * beta)) :=
        mul_le_mul_of_nonneg_left hup hp_pref
      calc
        pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta)
            = pref * ((beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) * DeltaLat beta) := by
              ring
        _ ≤ pref * ((beta ^ (-gamma) * Real.exp (beta / (4 * N * b0))) *
              (C * beta ^ k * Real.exp (-alpha * beta))) :=
            mul_le_mul_of_nonneg_left hinner (le_of_lt hpref_pos)
        _ = pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) *
              (C * beta ^ k * Real.exp (-alpha * beta))) := by ring
    have hid :
        pref * (beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) *
            (C * beta ^ k * Real.exp (-alpha * beta))) =
          (pref * C) *
            (beta ^ (gamma - k) * Real.exp ((alpha - 1 / (4 * N * b0)) * beta))⁻¹ := by
      have hneg_sub : -(gamma - k) = -gamma + k := by ring
      rw [mul_inv, ← Real.rpow_neg (le_of_lt hb), hneg_sub, Real.rpow_add hb, ← Real.exp_neg]
      have hexp : -((alpha - 1 / (4 * N * b0)) * beta) =
          beta / (4 * N * b0) + (-alpha * beta) := by ring
      rw [hexp, Real.exp_add]
      ring
    linarith

/-- Divergence of rescaled physical mass for coupling-independent dimensionless dual-Coxeter gap
formulas `Δ = 1 / (2 * N)`: treated as a coupling-independent lattice gap under 4D asymptotic
freedom (`N > 0`), its rescaled physical mass `m_phys(β)` diverges to `+∞` as `β → +∞` (so any
separated correlator additionally obeying `|S2c(β)| ≤ M * exp(-m_phys(β) * r)` at fixed `r > 0`
with `β`-independent `M` converges to `0`). -/
theorem dualCoxeter_constant_lattice_gap_diverges {N LambdaL : ℝ}
    (hN : 0 < N) (hL : 0 < LambdaL) :
    Filter.Tendsto
      (physicalMassAtCoupling (fun _ => 1 / (2 * N))
        LambdaL N (ymOneLoopBeta0 N) (ymTwoLoopExponent N))
      Filter.atTop Filter.atTop := by
  have hb0 : 0 < ymOneLoopBeta0 N := ymOneLoopBeta0_pos hN
  have hC : 0 < 1 / (2 * N) := by positivity
  have halpha : (0 : ℝ) < 1 / (4 * N * ymOneLoopBeta0 N) := by positivity
  refine subcritical_lattice_gap_forces_infinite_physical_mass
    (fun _ => 1 / (2 * N)) hL hN hb0 hC (k := 0) (alpha := 0) halpha ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with beta _
  simp

end TruthMines.YangMillsMassGapBarriers
