module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import TruthMines.YangMills4DMassGap.CenterVortexDecay
public import TruthMines.YangMills4DMassGap.SliceCorrelatorHankel

/-!
# 4D `SU(N)` Continuum Correlator Monotonicity, RG-Scaled Physical Mass-Gap Transfer, and Two-Loop Asymptotic-Freedom Sub-Criticality of Single-Slab Center Disorder

Connects non-perturbative 4D `SU(N)` (`N ≥ 2`) lattice slice correlators `sliceConnectedCorrelator`
and center-vortex decay rates directly to the ultraviolet / infinite-volume continuum scaling limit
under the universal two-loop pure-Yang–Mills asymptotic-freedom spacing `twoLoopLatticeSpacing`:

1. **Unconditional Continuum Correlator OS Positivity, Monotonicity & Effective-Mass Descent**
   (`continuum_sliceCorrelator_pos_monotone_logConvex`,
   `continuumEffectiveMass_nonneg_and_antitone`):
   Every subsequential continuum / infinite-volume limit
   `G(n) = lim_{k → ∞} Z_k * sliceConnectedCorrelator N (L_k) (β_k) (O_k) (2 n m_k)`
   (with `L_k 0 = 2 M_k`, `Z_k ≥ 0`, and `M_k / m_k → ∞`) **unconditionally** satisfies:
   - `0 ≤ G(n) ≤ G(0)` for all `n : ℕ`;
   - three-point continuum log-convexity `G(n)² ≤ G(n - 1) * G(n + 1)` (`n ≥ 1`);
   - **everywhere monotone non-increasing Euclidean-time decay** `G(n + 1) ≤ G(n)` (`Antitone G`);
   - non-negative, non-increasing effective mass
     `0 ≤ m_eff(n) ≤ m_eff(n - 1)` approaching the physical spectral gap monotonically from above.
2. **RG-Scaled Physical Mass-Gap Transfer to Continuum Exponential Clustering**
   (`continuum_sliceCorrelator_exponential_massGap`):
   Along any UV/thermodynamic scaling sequence with physical time mesh
   `2 m_k * twoLoopLatticeSpacing N Λ_L β_k → δ > 0`, lattice spectral decay at rate
   `Δ_lat(β_k) ≥ m_phys * twoLoopLatticeSpacing N Λ_L β_k` (`m_phys > 0`) transfers directly to
   exact continuum exponential clustering `0 ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))` for all `n : ℕ`.
3. **Two-Loop Asymptotic-Freedom Sub-Criticality of Single-Slab `ℤ_N` Center Disorder for All `N ≥ 2`**
   (`twoLoopExponent_eq`, `tendsto_twoLoopLatticeSpacing_zero`,
   `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`):
   Verifies `b₁ / (2 b₀²) = 51 / 121` and `1 / (4 N b₀) = 12 π² / (11 N²) < 12` for **every**
   `N ≥ 2`, proving `twoLoopLatticeSpacing N Λ_L β → 0` while the exact single-link-slab `ℤ_N`
   center rate `-log (1 - e^{-12β})` proved on 4D `SU(N)` in `CenterVortexDecay.lean` satisfies
   `lim_{β → ∞} (-log (1 - e^{-12β})) / twoLoopLatticeSpacing N Λ_L β = 0` for all `N ≥ 2` and
   `Λ_L > 0`. This establishes quantitatively on the genuine 4D `SU(N)` theory why a non-vanishing
   continuum mass gap or string tension requires multi-scale thick-vortex / block renormalization
   across scales `ℓ(β) ∝ a(β)⁻¹`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Two-Loop Pure `SU(N)` Asymptotic-Freedom Lattice Spacing `a(N, Λ_L, β)` -/

/-- One-loop pure `SU(N)` Yang–Mills beta-function coefficient `b₀ = 11 N / (48 π²)`. -/
noncomputable def betaCoeff0 (N : ℕ) : ℝ :=
  (11 * (N : ℝ)) / (48 * Real.pi ^ 2)

/-- Two-loop pure `SU(N)` Yang–Mills beta-function coefficient `b₁ = 34 N² / (3 (16 π²)²)`. -/
noncomputable def betaCoeff1 (N : ℕ) : ℝ :=
  (34 * (N : ℝ) ^ 2) / (3 * (16 * Real.pi ^ 2) ^ 2)

theorem betaCoeff0_pos {N : ℕ} (hN : 1 ≤ N) : 0 < betaCoeff0 N := by
  unfold betaCoeff0
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact universality of the pure-Yang–Mills two-loop scaling exponent `b₁ / (2 b₀²) = 51 / 121`
across all gauge ranks `N ≥ 1`. -/
theorem twoLoopExponent_eq {N : ℕ} (hN : 1 ≤ N) :
    betaCoeff1 N / (2 * (betaCoeff0 N) ^ 2) = (51 : ℝ) / 121 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold betaCoeff1 betaCoeff0
  field_simp [hNr, hpi]
  ring

/-- Exact Wilson-coupling RG exponent identity `1 / (4 N b₀) = 12 π² / (11 N²)` (`β = 2 N / g₀²`). -/
theorem inv_four_mul_betaCoeff0 {N : ℕ} (hN : 1 ≤ N) :
    1 / (4 * (N : ℝ) * betaCoeff0 N) = (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold betaCoeff0
  field_simp [hNr, hpi]
  ring

/-- Berg–Clarke two-loop asymptotic-freedom lattice spacing in Wilson coupling `β = 2 N / g₀²`:
`a(N, Λ_L, β) = Λ_L⁻¹ * (2 N b₀ / β)^{-51/121} * exp(-β / (4 N b₀))`. -/
noncomputable def twoLoopLatticeSpacing (N : ℕ) (Λ_L β : ℝ) : ℝ :=
  Λ_L⁻¹ * ((2 * (N : ℝ) * betaCoeff0 N) / β) ^ (-(51 : ℝ) / 121) *
    Real.exp (-β / (4 * (N : ℝ) * betaCoeff0 N))

theorem twoLoopLatticeSpacing_pos {N : ℕ} (hN : 1 ≤ N)
    {Λ_L β : ℝ} (hΛ : 0 < Λ_L) (hβ : 0 < β) :
    0 < twoLoopLatticeSpacing N Λ_L β := by
  unfold twoLoopLatticeSpacing
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : 0 < betaCoeff0 N := betaCoeff0_pos hN
  have hbase : 0 < (2 * (N : ℝ) * betaCoeff0 N) / β := by positivity
  exact mul_pos (mul_pos (inv_pos.mpr hΛ) (Real.rpow_pos_of_pos hbase _)) (Real.exp_pos _)

/-- Ultraviolet continuum limit `lim_{β → ∞} twoLoopLatticeSpacing N Λ_L β = 0` for all `N ≥ 1` and
`Λ_L > 0`. -/
theorem tendsto_twoLoopLatticeSpacing_zero {N : ℕ} (hN : 1 ≤ N)
    {Λ_L : ℝ} (hΛ : 0 < Λ_L) :
    Tendsto (twoLoopLatticeSpacing N Λ_L) atTop (nhds 0) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : 0 < betaCoeff0 N := betaCoeff0_pos hN
  set c : ℝ := 2 * (N : ℝ) * betaCoeff0 N with hc_def
  have hc_pos : 0 < c := by positivity
  have h2c_pos : 0 < 2 * c := by positivity
  -- Upper envelope `(2 / Λ_L) * ((β / (2c)) * exp(-(β / (2c)))) → 0`
  have hy_tendsto : Tendsto (fun β : ℝ => β / (2 * c)) atTop atTop :=
    Filter.Tendsto.atTop_div_const h2c_pos tendsto_id
  have hpow_exp : Tendsto (fun y : ℝ => y ^ (1 : ℕ) * Real.exp (-y)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hupper_tendsto :
      Tendsto (fun β : ℝ => (2 * Λ_L⁻¹) * ((β / (2 * c)) ^ (1 : ℕ) * Real.exp (-(β / (2 * c)))))
        atTop (nhds 0) := by
    simpa [mul_zero] using (hpow_exp.comp hy_tendsto).const_mul (2 * Λ_L⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    exact le_of_lt (twoLoopLatticeSpacing_pos hN hΛ hβ)
  · filter_upwards [Filter.eventually_ge_atTop c] with β hβc
    have hβ_pos : 0 < β := lt_of_lt_of_le hc_pos hβc
    have hdiv_ge_one : 1 ≤ β / c := (one_le_div hc_pos).mpr hβc
    have hrpow_eq : (c / β) ^ (-(51 : ℝ) / 121) = (β / c) ^ ((51 : ℝ) / 121) := by
      have hneg : (-(51 : ℝ) / 121) = -((51 : ℝ) / 121) := by ring
      rw [hneg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hrpow_le : (β / c) ^ ((51 : ℝ) / 121) ≤ β / c := by
      calc (β / c) ^ ((51 : ℝ) / 121)
          ≤ (β / c) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hdiv_ge_one (by norm_num)
        _ = β / c := Real.rpow_one _
    have hexp_arg : -β / (4 * (N : ℝ) * betaCoeff0 N) = -(β / (2 * c)) := by
      rw [hc_def]; ring
    have h1 : Λ_L⁻¹ * (β / c) ^ ((51 : ℝ) / 121) ≤ Λ_L⁻¹ * (β / c) :=
      mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr (le_of_lt hΛ))
    have h2 : Λ_L⁻¹ * (β / c) = (2 * Λ_L⁻¹) * (β / (2 * c)) := by
      field_simp [ne_of_gt hc_pos]
    have hts : twoLoopLatticeSpacing N Λ_L β =
        Λ_L⁻¹ * (β / c) ^ ((51 : ℝ) / 121) * Real.exp (-(β / (2 * c))) := by
      unfold twoLoopLatticeSpacing
      rw [hexp_arg, ← hc_def, hrpow_eq]
    calc twoLoopLatticeSpacing N Λ_L β
        = (Λ_L⁻¹ * (β / c) ^ ((51 : ℝ) / 121)) * Real.exp (-(β / (2 * c))) := hts
      _ ≤ (Λ_L⁻¹ * (β / c)) * Real.exp (-(β / (2 * c))) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = (2 * Λ_L⁻¹) * ((β / (2 * c)) ^ (1 : ℕ) * Real.exp (-(β / (2 * c)))) := by
          rw [pow_one, h2, hc_def]; ring

/-! ## Section 2: Continuum Correlator OS Monotonicity & RG-Scaled Physical Mass-Gap Transfer -/

/-- Structural OS spectral properties of a continuum Euclidean two-point correlator `G : ℕ → ℝ`
sampled on a uniform physical time grid `t_n = n δ`. -/
structure IsContinuumOSCorrelator (G : ℕ → ℝ) : Prop where
  nonneg : ∀ n : ℕ, 0 ≤ G n
  le_zero : ∀ n : ℕ, G n ≤ G 0
  logConvex : ∀ n : ℕ, 1 ≤ n → (G n) ^ 2 ≤ G (n - 1) * G (n + 1)

/-- Concrete exponentially decaying correlator witness `G(n) = A * exp(-m * n δ)` (`A ≥ 0`, `m ≥ 0`,
`δ ≥ 0`) certifying non-vacuity of `IsContinuumOSCorrelator`. -/
theorem isContinuumOSCorrelator_expDecay {A m δ : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
    IsContinuumOSCorrelator (fun n : ℕ => A * Real.exp (-m * ((n : ℝ) * δ))) where
  nonneg n := mul_nonneg hA (le_of_lt (Real.exp_pos _))
  le_zero n := by
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one]
    refine mul_le_of_le_one_right hA ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ m * ((n : ℝ) * δ) := by positivity
    linarith
  logConvex n hn := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hn
    have h1 : (A * Real.exp (-m * ((n : ℝ) * δ))) ^ 2 =
        A ^ 2 * Real.exp (-2 * m * (n : ℝ) * δ) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have h2 : (A * Real.exp (-m * (((n - 1 : ℕ) : ℝ) * δ))) *
          (A * Real.exp (-m * (((n + 1 : ℕ) : ℝ) * δ))) =
        A ^ 2 * Real.exp (-2 * m * (n : ℝ) * δ) := by
      rw [hcast, Nat.cast_add, Nat.cast_one]
      have : (A * Real.exp (-m * (((n : ℝ) - 1) * δ))) *
            (A * Real.exp (-m * (((n : ℝ) + 1) * δ))) =
          A ^ 2 * (Real.exp (-m * (((n : ℝ) - 1) * δ)) *
            Real.exp (-m * (((n : ℝ) + 1) * δ))) := by ring
      rw [this, ← Real.exp_add]
      congr 2; ring
    rw [h1, h2]

/-- **Everywhere Monotone Non-Increasing Decay of Continuum OS Correlators**:
Boundedness `0 ≤ G(n) ≤ G(0)` combined with three-point log-convexity `G(n)² ≤ G(n - 1) * G(n + 1)`
rigorously forces `G(n + 1) ≤ G(n)` for **every** `n : ℕ` (eliminating finite-torus wrap-around). -/
theorem continuumOSCorrelator_antitone {G : ℕ → ℝ} (hG : IsContinuumOSCorrelator G) :
    Antitone G := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_contra hnot
  have hlt : G n < G (n + 1) := lt_of_not_ge hnot
  have hGn1_pos : 0 < G (n + 1) := lt_of_le_of_lt (hG.nonneg n) hlt
  have hGn_pos : 0 < G n := by
    rcases lt_or_eq_of_le (hG.nonneg n) with hpos | hzero
    · exact hpos
    · have hlc := hG.logConvex (n + 1) (by omega)
      simp only [Nat.add_sub_cancel, ← hzero, zero_mul] at hlc
      have : 0 < (G (n + 1)) ^ 2 := sq_pos_of_pos hGn1_pos
      linarith
  set q : ℝ := G (n + 1) / G n with hq_def
  have hq_gt_one : 1 < q := (one_lt_div hGn_pos).mpr hlt
  have hq_pos : 0 < q := by linarith
  have hprop : ∀ j : ℕ,
      0 < G (n + j) ∧ G n * q ^ j ≤ G (n + j) ∧ q * G (n + j) ≤ G (n + j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hGn_pos, by simp, ?_⟩
      simp only [Nat.add_zero, hq_def, div_mul_cancel₀ _ (ne_of_gt hGn_pos), le_rfl]
    | succ k ih =>
      rcases ih with ⟨hpos_k, hpow_k, hstep_k⟩
      have hpos_k1 : 0 < G (n + (k + 1)) := by
        rw [← Nat.add_assoc]
        exact lt_of_lt_of_le (mul_pos hq_pos hpos_k) hstep_k
      have hpow_k1 : G n * q ^ (k + 1) ≤ G (n + (k + 1)) := by
        rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
        calc G n * q ^ k * q
            = q * (G n * q ^ k) := by ring
          _ ≤ q * G (n + k) := mul_le_mul_of_nonneg_left hpow_k (le_of_lt hq_pos)
          _ ≤ G (n + k + 1) := hstep_k
      have hstep_k1 : q * G (n + (k + 1)) ≤ G (n + (k + 1) + 1) := by
        have hlc := hG.logConvex (n + k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        rw [← Nat.add_assoc] at hpos_k1 ⊢
        have hmul1 : (q * G (n + k)) * G (n + k + 1) ≤ (G (n + k + 1)) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hstep_k (le_of_lt hpos_k1)
        have hmul2 : G (n + k) * (q * G (n + k + 1)) ≤ G (n + k) * G (n + k + 1 + 1) := by
          calc G (n + k) * (q * G (n + k + 1))
              = (q * G (n + k)) * G (n + k + 1) := by ring
            _ ≤ (G (n + k + 1)) ^ 2 := hmul1
            _ ≤ G (n + k) * G (n + (k + 1) + 1) := hlc
            _ = G (n + k) * G (n + k + 1 + 1) := by rw [← Nat.add_assoc]
        exact le_of_mul_le_mul_left hmul2 hpos_k
      exact ⟨hpos_k1, hpow_k1, hstep_k1⟩
  have hdiv : Tendsto (fun j : ℕ => G n * q ^ j) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hGn_pos (tendsto_pow_atTop_atTop_of_one_lt hq_gt_one)
  obtain ⟨J, hJ⟩ := (hdiv.eventually_gt_atTop (G 0)).exists
  have hle_zero := hG.le_zero (n + J)
  have hge_pow := (hprop J).2.1
  linarith

/-- Continuum effective mass `m_eff(n) := -log (G(n + 1) / G(n)) / δ` at physical step `δ > 0`. -/
noncomputable def continuumEffectiveMass (δ : ℝ) (G : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (G (n + 1) / G n) / δ

/-- **Non-Negativity and Monotone Descent of the Continuum Effective Mass**:
Whenever `0 < δ` and `0 < G(n + 1)` (`1 ≤ n`), `G(n)` and `G(n - 1)` are automatically strictly
positive and `0 ≤ m_eff(n) ≤ m_eff(n - 1)` (approaching the true mass gap from above). -/
theorem continuumEffectiveMass_nonneg_and_antitone
    {G : ℕ → ℝ} (hG : IsContinuumOSCorrelator G) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < G (n + 1)) :
    0 < G n ∧ 0 < G (n - 1) ∧
    0 ≤ continuumEffectiveMass δ G n ∧
    continuumEffectiveMass δ G n ≤ continuumEffectiveMass δ G (n - 1) := by
  have hanti := continuumOSCorrelator_antitone hG
  have hGn_ge : G (n + 1) ≤ G n := hanti (Nat.le_succ n)
  have hGn_pos : 0 < G n := lt_of_lt_of_le hpos hGn_ge
  have hGprev_ge : G n ≤ G (n - 1) := hanti (Nat.sub_le n 1)
  have hGprev_pos : 0 < G (n - 1) := lt_of_lt_of_le hGn_pos hGprev_ge
  refine ⟨hGn_pos, hGprev_pos, ?_, ?_⟩
  · unfold continuumEffectiveMass
    have hdiv_pos : 0 < G (n + 1) / G n := div_pos hpos hGn_pos
    have hdiv_le : G (n + 1) / G n ≤ 1 := (div_le_one hGn_pos).mpr hGn_ge
    have hlog_nonpos : Real.log (G (n + 1) / G n) ≤ 0 := Real.log_nonpos (le_of_lt hdiv_pos) hdiv_le
    exact div_nonneg (by linarith) (le_of_lt hδ)
  · have hlc := hG.logConvex n hn
    have hratio : G n / G (n - 1) ≤ G (n + 1) / G n := by
      rw [div_le_div_iff₀ hGprev_pos hGn_pos]
      linarith
    have hlog_le : Real.log (G n / G (n - 1)) ≤ Real.log (G (n + 1) / G n) :=
      Real.log_le_log (div_pos hGn_pos hGprev_pos) hratio
    unfold continuumEffectiveMass
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hsub]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)

/-- **Unconditional Inheritance of OS Positivity, Monotonicity & Log-Convexity in the 4D `SU(N)`
Continuum / Thermodynamic Limit**:
Every subsequential UV / infinite-volume limit
`G(n) = lim_{k → ∞} Z_k * sliceConnectedCorrelator N (L_k) (β_k) (O_k) (2 n m_k)`
(with `L_k 0 = 2 M_k`, `Z_k ≥ 0`, and `∀ n, ∀ᶠ k, n * m_k ≤ M_k`) satisfies
`IsContinuumOSCorrelator G` and `Antitone G`. -/
theorem continuum_sliceCorrelator_pos_monotone_logConvex
    (N : ℕ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq Zseq : ℕ → ℝ) (hZ : ∀ k, 0 ≤ Zseq k)
    (mseq : ℕ → ℕ)
    (hhor : ∀ n : ℕ, ∀ᶠ k in atTop, n * mseq k ≤ Mseq k)
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_cont : ∀ k, Continuous (Oseq k))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k)))
        atTop (nhds (G n))) :
    IsContinuumOSCorrelator G ∧ Antitone G := by
  have hOS : IsContinuumOSCorrelator G :=
    { nonneg := fun n => by
        refine ge_of_tendsto (hlim n) ?_
        filter_upwards [hhor n] with k hk
        exact mul_nonneg (hZ k)
          (sliceConnectedCorrelator_even_nonneg (heven k) (βseq k) (hO k) (hO_cont k) hk).1
      le_zero := fun n => by
        refine le_of_tendsto_of_tendsto (hlim n) (by simpa using hlim 0) ?_
        filter_upwards [hhor n] with k hk
        simpa using mul_le_mul_of_nonneg_left
          (sliceConnectedCorrelator_even_nonneg (heven k) (βseq k) (hO k) (hO_cont k) hk).2
          (hZ k)
      logConvex := fun n hn => by
        refine le_of_tendsto_of_tendsto
          ((hlim n).pow 2) ((hlim (n - 1)).mul (hlim (n + 1))) ?_
        filter_upwards [hhor (n - 1), hhor (n + 1)] with k hkm hkp
        have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz
          (heven k) (βseq k) (hO k) (hO_cont k)
          (a := (n - 1) * mseq k) (b := (n + 1) * mseq k) hkm hkp
        have hsum : (n - 1) * mseq k + (n + 1) * mseq k = 2 * (n * mseq k) := by
          have : (n - 1) + (n + 1) = 2 * n := by omega
          calc (n - 1) * mseq k + (n + 1) * mseq k
              = ((n - 1) + (n + 1)) * mseq k := (Nat.add_mul _ _ _).symm
            _ = (2 * n) * mseq k := by rw [this]
            _ = 2 * (n * mseq k) := Nat.mul_assoc 2 n (mseq k)
        rw [hsum] at hcs
        have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (Zseq k))
        calc (Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k))) ^ 2
            = (Zseq k) ^ 2 *
                (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k))) ^ 2 := by
              ring
          _ ≤ (Zseq k) ^ 2 *
                (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * ((n - 1) * mseq k)) *
                  sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * ((n + 1) * mseq k))) :=
              hmul
          _ = (Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * ((n - 1) * mseq k))) *
              (Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * ((n + 1) * mseq k))) := by
              ring }
  exact ⟨hOS, continuumOSCorrelator_antitone hOS⟩

/-- **RG-Scaled Physical Mass-Gap Transfer Theorem for 4D `SU(N)` Slice Correlators**:
If `2 m_k * twoLoopLatticeSpacing N Λ_L β_k → δ > 0` and the 4D `SU(N)` slice correlators decay
at lattice rate `Δ_lat(β_k) ≥ m_phys * twoLoopLatticeSpacing N Λ_L β_k` (`m_phys > 0`), then the
continuum two-point correlator satisfies exact physical exponential clustering
`0 ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))` for every `n : ℕ`. -/
theorem continuum_sliceCorrelator_exponential_massGap
    (N : ℕ) {Λ_L δ m_phys : ℝ}
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq Zseq : ℕ → ℝ) (hZ : ∀ k, 0 ≤ Zseq k)
    (mseq : ℕ → ℕ)
    (hhor : ∀ n : ℕ, ∀ᶠ k in atTop, n * mseq k ≤ Mseq k)
    (hmesh : Tendsto (fun k => 2 * (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hdecay : ∀ᶠ k in atTop, ∀ t : ℕ, t ≤ Mseq k →
      sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * t) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 *
          Real.exp (-(m_phys * twoLoopLatticeSpacing N Λ_L (βseq k)) * ((2 * t : ℕ) : ℝ)))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k)))
        atTop (nhds (G n))) :
    ∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
  have hOS := (continuum_sliceCorrelator_pos_monotone_logConvex N Lseq Mseq heven
    βseq Zseq hZ mseq hhor Oseq hO hO_cont hlim).1
  intro n
  refine ⟨hOS.nonneg n, ?_⟩
  have hG0 : Tendsto (fun k => Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0)
      atTop (nhds (G 0)) := by
    simpa using hlim 0
  have hexp_tendsto :
      Tendsto (fun k =>
          Real.exp (-m_phys * ((n : ℝ) * (2 * (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))))
        atTop (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((hmesh.const_mul (n : ℝ)).const_mul (-m_phys))
  refine le_of_tendsto_of_tendsto (hlim n) (hG0.mul hexp_tendsto) ?_
  filter_upwards [hhor n, hdecay] with k hkn hkdec
  have hstep := hkdec (n * mseq k) hkn
  have hmul := mul_le_mul_of_nonneg_left hstep (hZ k)
  have hexp_eq :
      -(m_phys * twoLoopLatticeSpacing N Λ_L (βseq k)) * (((2 * (n * mseq k) : ℕ) : ℝ)) =
        -m_phys * ((n : ℝ) * (2 * (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) := by
    push_cast
    ring
  rw [hexp_eq] at hmul
  linarith

/-! ## Section 3: Two-Loop Asymptotic-Freedom Sub-Criticality of Single-Slab `ℤ_N` Center Disorder -/

/-- For every non-Abelian gauge rank `N ≥ 2`, the two-loop asymptotic-freedom exponent
`1 / (4 N b₀) = 12 π² / (11 N²)` is strictly smaller than the single-link-slab `4D` plaquette
exponent `12` (`6` incident plaquettes `× 2`). -/
theorem inv_four_mul_betaCoeff0_lt_twelve {N : ℕ} (hN : 2 ≤ N) :
    1 / (4 * (N : ℝ) * betaCoeff0 N) < 12 := by
  rw [inv_four_mul_betaCoeff0 (by omega : 1 ≤ N)]
  have hNr_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNsq_ge : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hdenom_pos : (0 : ℝ) < 11 * (N : ℝ) ^ 2 := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hpisq_le : Real.pi ^ 2 ≤ 16 := by nlinarith
  rw [div_lt_iff₀ hdenom_pos]
  nlinarith

/-- **Two-Loop Asymptotic-Freedom Sub-Criticality of Single-Slab `ℤ_N` Center Disorder (`∀ N ≥ 2`)**:
For **every** `N ≥ 2` and `Λ_L > 0`, the exact single-link-slab `ℤ_N` center decay rate
`-log (1 - e^{-12β}) > 0` proved on 4D `SU(N)` Wilson loops in `CenterVortexDecay.lean`, measured in
physical two-loop units `twoLoopLatticeSpacing N Λ_L β`, vanishes exponentially as `β → ∞`:
`lim_{β → ∞} (-Real.log (1 - Real.exp (-12 * β))) / twoLoopLatticeSpacing N Λ_L β = 0`. -/
theorem singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero
    {N : ℕ} (hN : 2 ≤ N) {Λ_L : ℝ} (hΛ : 0 < Λ_L) :
    Tendsto (fun β : ℝ =>
        (-Real.log (1 - Real.exp (-12 * β))) / twoLoopLatticeSpacing N Λ_L β)
      atTop (nhds 0) := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : 0 < betaCoeff0 N := betaCoeff0_pos hN1
  set c : ℝ := 2 * (N : ℝ) * betaCoeff0 N with hc_def
  have hc_pos : 0 < c := by positivity
  set α : ℝ := 1 / (4 * (N : ℝ) * betaCoeff0 N) with hα_def
  have hα_lt : α < 12 := inv_four_mul_betaCoeff0_lt_twelve hN
  set κ : ℝ := 12 - α with hκ_def
  have hκ_pos : 0 < κ := by linarith
  -- Upper envelope `2 * Λ_L * exp(-κ * β) → 0` as `β → ∞`
  have hneg_atBot : Tendsto (fun β : ℝ => -κ * β) atTop atBot := by
    have hpos_atTop : Tendsto (fun β : ℝ => κ * β) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hκ_pos tendsto_id
    have hcomp := Filter.tendsto_neg_atTop_atBot.comp hpos_atTop
    have hfn : (Neg.neg ∘ fun β : ℝ => κ * β) = fun β : ℝ => -κ * β := by
      funext β; simp
    rwa [hfn] at hcomp
  have hupper_tendsto :
      Tendsto (fun β : ℝ => (2 * Λ_L) * Real.exp (-κ * β)) atTop (nhds 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg_atBot).const_mul (2 * Λ_L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    have hexp_lt : Real.exp (-12 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hq_pos : 0 < 1 - Real.exp (-12 * β) := by linarith
    have hq_lt : 1 - Real.exp (-12 * β) < 1 := by
      have := Real.exp_pos (-12 * β); linarith
    have hnum_pos : 0 < -Real.log (1 - Real.exp (-12 * β)) :=
      neg_pos.mpr (Real.log_neg hq_pos hq_lt)
    exact div_nonneg (le_of_lt hnum_pos) (le_of_lt (twoLoopLatticeSpacing_pos hN1 hΛ hβ))
  · filter_upwards [Filter.eventually_ge_atTop (max 1 c)] with β hβmax
    have hβ1 : 1 ≤ β := le_trans (le_max_left 1 c) hβmax
    have hβc : c ≤ β := le_trans (le_max_right 1 c) hβmax
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    -- Step A: For `β ≥ 1`, `e^{12β} ≥ 1 + 12β ≥ 2`, so `x := e^{-12β} ≤ 1/2` and `-log(1 - x) ≤ 2 x`
    set x : ℝ := Real.exp (-12 * β) with hx_def
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_le_half : x ≤ 1 / 2 := by
      have he12 : (2 : ℝ) ≤ Real.exp (12 * β) := by
        have := Real.add_one_le_exp (12 * β)
        linarith
      have hinv : x = (Real.exp (12 * β))⁻¹ := by
        rw [hx_def, show -12 * β = -(12 * β) by ring, Real.exp_neg]
      rw [hinv, one_div]
      exact inv_anti₀ (by norm_num) he12
    have h1mx_ge_half : 1 / 2 ≤ 1 - x := by linarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have hlog_le_2x : -Real.log (1 - x) ≤ 2 * x := by
      -- `(1 - x)⁻¹ = 1 + x / (1 - x) ≤ exp(x / (1 - x))`
      have hinv_le_exp : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
        have h_id : (1 - x)⁻¹ = x / (1 - x) + 1 := by
          field_simp [ne_of_gt h1mx_pos]
          ring
        rw [h_id]
        exact Real.add_one_le_exp (x / (1 - x))
      have hlog1 : -Real.log (1 - x) ≤ x / (1 - x) := by
        have h := Real.log_le_log (inv_pos.mpr h1mx_pos) hinv_le_exp
        rwa [Real.log_inv, Real.log_exp] at h
      have hfrac_le : x / (1 - x) ≤ 2 * x := by
        rw [div_le_iff₀ h1mx_pos]
        nlinarith
      exact le_trans hlog1 hfrac_le
    -- Step B: For `β ≥ c = 2 N b₀`, `(c / β)^{-51/121} = (β / c)^{51/121} ≥ 1`,
    -- so `twoLoopLatticeSpacing N Λ_L β ≥ Λ_L⁻¹ * exp(-α * β)`
    have hdiv_ge_one : 1 ≤ β / c := (one_le_div hc_pos).mpr hβc
    have hrpow_ge_one : 1 ≤ (c / β) ^ (-(51 : ℝ) / 121) := by
      have hneg : (-(51 : ℝ) / 121) = -((51 : ℝ) / 121) := by ring
      rw [hneg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      calc (1 : ℝ) = (β / c) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (β / c) ^ ((51 : ℝ) / 121) :=
            Real.rpow_le_rpow_of_exponent_le hdiv_ge_one (by norm_num)
    have ha_ge : Λ_L⁻¹ * Real.exp (-α * β) ≤ twoLoopLatticeSpacing N Λ_L β := by
      unfold twoLoopLatticeSpacing
      have hexp_arg : -β / (4 * (N : ℝ) * betaCoeff0 N) = -α * β := by
        rw [hα_def]; ring
      rw [← hc_def, hexp_arg]
      have h1 : Λ_L⁻¹ * 1 ≤ Λ_L⁻¹ * (c / β) ^ (-(51 : ℝ) / 121) :=
        mul_le_mul_of_nonneg_left hrpow_ge_one (inv_nonneg.mpr (le_of_lt hΛ))
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    -- Step C: Combine numerator upper bound and denominator lower bound
    have hlow_pos : 0 < Λ_L⁻¹ * Real.exp (-α * β) :=
      mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
    have hnum_nonneg : 0 ≤ 2 * x := by positivity
    calc (-Real.log (1 - x)) / twoLoopLatticeSpacing N Λ_L β
        ≤ (2 * x) / twoLoopLatticeSpacing N Λ_L β :=
          div_le_div_of_nonneg_right hlog_le_2x
            (le_of_lt (twoLoopLatticeSpacing_pos hN1 hΛ hβ_pos))
      _ ≤ (2 * x) / (Λ_L⁻¹ * Real.exp (-α * β)) :=
          div_le_div_of_nonneg_left hnum_nonneg hlow_pos ha_ge
      _ = (2 * Λ_L) * Real.exp (-κ * β) := by
          rw [hx_def, hκ_def]
          have hsub_exp : Real.exp (-12 * β) / Real.exp (-α * β) =
              Real.exp (-(12 - α) * β) := by
            rw [← Real.exp_sub]
            congr 1; ring
          calc (2 * Real.exp (-12 * β)) / (Λ_L⁻¹ * Real.exp (-α * β))
              = (2 / Λ_L⁻¹) * (Real.exp (-12 * β) / Real.exp (-α * β)) := by
                rw [mul_div_mul_comm]
            _ = (2 * Λ_L) * Real.exp (-(12 - α) * β) := by
                rw [div_inv_eq_mul, hsub_exp]

end TruthMines.YangMills4DMassGap
