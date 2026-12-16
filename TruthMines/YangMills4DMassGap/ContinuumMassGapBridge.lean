module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.CenterNeutralClusterGap
public import TruthMines.YangMills4DMassGap.LinkReflectionPositivity
public import TruthMines.YangMills4DMassGap.CenterVortexDecay

/-!
# 4D `SU(N)` Continuum Correlator All-Order Hankel Reflection Positivity, True Block-Transfer Mass-Gap Scaling, Non-Collapsing Effective-Mass Convergence, and Two-Loop Asymptotic-Freedom Sub-Criticality

Connects non-perturbative 4D `SU(N)` (`N ≥ 2`) lattice slice correlators `sliceConnectedCorrelator`
and center-vortex / folded-slice block-transfer rates directly to the ultraviolet / infinite-volume
continuum scaling limit under the universal two-loop pure-Yang–Mills asymptotic-freedom spacing
`twoLoopLatticeSpacing`:

1. **Unconditional Continuum All-Order Hankel Reflection Positivity, Monotonicity & Effective-Mass Descent**
   (`IsHankelPositiveCorrelator`, `isHankelPositiveCorrelator_expDecay`,
   `continuum_sliceCorrelator_hankelPositive`,
   `continuum_sliceCorrelator_pos_monotone_logConvex`,
   `continuumEffectiveMass_nonneg_and_antitone`):
   Every subsequential continuum / infinite-volume limit
   `G(n) = lim_{k → ∞} Z_k * sliceConnectedCorrelator N (L_k) (β_k) (O_k) (2 n m_k)`
   (with `L_k 0 = 2 M_k`, `Z_k ≥ 0`, and `M_k / m_k → ∞`) **unconditionally** satisfies:
   - **full all-order OS Hankel reflection positivity** `IsHankelPositiveCorrelator G` across every
     matrix order `K : ℕ` and complex weight vector `c : Fin (K + 1) → ℂ` (strictly stronger than
     three-point log-convexity `IsContinuumOSCorrelator G`);
   - `0 ≤ G(n) ≤ G(0)` and three-point log-convexity `G(n)² ≤ G(n - 1) * G(n + 1)` (`n ≥ 1`);
   - **everywhere monotone non-increasing Euclidean-time decay** `G(n + 1) ≤ G(n)` (`Antitone G`);
   - non-negative, non-increasing effective mass `0 ≤ m_eff(n) ≤ m_eff(n - 1)`.
2. **True Block-Transfer Continuum Mass-Gap Scaling & Non-Collapsing Positive-Time Effective-Mass Limit**
   (`continuum_sliceCorrelator_exponential_massGap`,
   `continuumOSCorrelator_pos_and_twoSided_of_pos_one`,
   `continuum_massGap_of_blockTransferContraction`):
   Starting directly from **actual `L²` variance contraction**
   `HasBlockTransferContraction N (L_k) (M_k) (2 * b_k) (β_k) (q_k)` of the 4D `SU(N)` block
   conditional-transfer operator `blockFoldedTransfer` (eliminating incomplete-block remainder loss
   via 4D `SU(N)` OS reflection log-convexity `sliceConnectedCorrelator_even_le_of_blockTransferContraction`
   rather than assuming fractional `q_k^{(2t)/ℓ_k}`), physical block rate
   `(-ln q_k) / ((2 b_k) * a(β_k)) ≥ m_phys > 0` transfers to continuum exponential clustering
   `0 ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))`. Furthermore, whenever the renormalized unit-step
   positive-time correlation is non-vanishing (`0 < G(1)`), **all** positive-time correlations are
   strictly non-collapsing (`∀ n : ℕ, 0 < G(n)`), satisfy the two-sided exponential bracket
   `G(0) * exp(-m_eff(0) * (n * δ)) ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))`, and have monotone
   effective masses `continuumEffectiveMass δ G n` converging to an exact asymptotic physical gap
   `m_gap ∈ [m_phys, m_eff(0)]`.
3. **Two-Loop Asymptotic-Freedom Sub-Criticality of Single-Slab Center Disorder & Global-Slice Doeblin Rates**
   (`twoLoopExponent_eq`, `tendsto_twoLoopLatticeSpacing_zero`,
   `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`,
   `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`):
   Verifies `b₁ / (2 b₀²) = 51 / 121` and `1 / (4 N b₀) = 12 π² / (11 N²) < 12` for **every**
   `N ≥ 2`, proving `twoLoopLatticeSpacing N Λ_L β → 0` while both `-log (1 - e^{-12β})` and
   `cylinderMassGap L β` vanish in physical two-loop units as `β → ∞`.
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

/-! ## Section 2: All-Order OS Hankel Reflection Positivity, Three-Point Log-Convexity & Non-Collapsing Continuum Mass-Gap Transfer -/

/-- **Full All-Order Osterwalder–Schrader Hankel Reflection Positivity**:
Every finite `(K + 1) × (K + 1)` Hankel matrix `(G (i + j))_{0 ≤ i, j ≤ K}` of a real Euclidean
two-point correlator `G : ℕ → ℝ` has real, non-negative Hermitian quadratic forms across all
`K : ℕ` and complex weight vectors `c : Fin (K + 1) → ℂ`. -/
def IsHankelPositiveCorrelator (G : ℕ → ℝ) : Prop :=
  ∀ (K : ℕ) (c : Fin (K + 1) → ℂ),
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (G (i.1 + j.1) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (G (i.1 + j.1) : ℂ)).re

/-- Concrete exponentially decaying correlator witness `G(n) = A * exp(-m * n δ)` (`A ≥ 0`)
certifying non-vacuity of `IsHankelPositiveCorrelator` via `A * |∑_j c_j exp(-m j δ)|² ≥ 0`. -/
theorem isHankelPositiveCorrelator_expDecay {A : ℝ} (hA : 0 ≤ A) (m δ : ℝ) :
    IsHankelPositiveCorrelator (fun n : ℕ => A * Real.exp (-m * ((n : ℝ) * δ))) := by
  intro K c
  let S : ℂ := ∑ j : Fin (K + 1), c j * (Real.exp (-m * ((j.1 : ℝ) * δ)) : ℂ)
  have hfac :
      (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j *
            ((A * Real.exp (-m * (((i.1 + j.1 : ℕ) : ℝ) * δ)) : ℝ) : ℂ)) =
        ((A * Complex.normSq S : ℝ) : ℂ) := by
    have hS : (A : ℂ) * (star S * S) = ((A * Complex.normSq S : ℝ) : ℂ) := by
      rw [mul_comm (star S) S, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq]
    rw [← hS]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp :
        Real.exp (-m * (((i.1 + j.1 : ℕ) : ℝ) * δ)) =
          Real.exp (-m * ((i.1 : ℝ) * δ)) * Real.exp (-m * ((j.1 : ℝ) * δ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    push_cast
    ring
  rw [hfac, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg hA (Complex.normSq_nonneg S)⟩

/-- Three-point discrete log-convexity and zero-time variance ceiling of a non-negative Euclidean
two-point correlator `G : ℕ → ℝ` sampled on a uniform grid `t_n = n δ` (implied on even steps by OS
reflection positivity, though strictly weaker than full all-order `IsHankelPositiveCorrelator`). -/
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

/-- **Unconditional All-Order OS Hankel Reflection Positivity in Thermodynamic / Continuum Limits**:
Along any sequence of even-time 4D `SU(N)` periodic tori `L_k 0 = 2 M_k` with `Z_k ≥ 0` and integer
time-sampling step `τ_step k` (`∀ K : ℕ, ∀ᶠ k in atTop, K * τ_step k ≤ M_k`), every pointwise limit
`G(n) = lim_{k → ∞} Z_k * sliceConnectedCorrelator N (L_k) (β_k) (O_k) (n * τ_step k)` satisfies
full all-order Hankel reflection positivity `IsHankelPositiveCorrelator G`. -/
theorem continuum_sliceCorrelator_hankelPositive
    (N : ℕ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq Zseq : ℕ → ℝ) (hZ : ∀ k, 0 ≤ Zseq k)
    (τ_step : ℕ → ℕ)
    (hhor_step : ∀ K : ℕ, ∀ᶠ k in atTop, K * τ_step k ≤ Mseq k)
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_cont : ∀ k, Continuous (Oseq k))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (n * τ_step k))
        atTop (nhds (G n))) :
    IsHankelPositiveCorrelator G := by
  intro K c
  have hsum_lim :
      Tendsto
        (fun k : ℕ =>
          ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1) * τ_step k) : ℝ) : ℂ))
        atTop
        (nhds (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (G (i.1 + j.1) : ℂ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim (i.1 + j.1)))
  have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
  have hev : ∀ᶠ k in atTop,
      (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j *
            ((Zseq k *
              sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                ((i.1 + j.1) * τ_step k) : ℝ) : ℂ)).im = 0 ∧
        0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j *
            ((Zseq k *
              sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                ((i.1 + j.1) * τ_step k) : ℝ) : ℂ)).re := by
    filter_upwards [hhor_step K] with k hkM
    let τk : Fin (K + 1) → ℕ := fun j => j.1 * τ_step k
    have hτk : ∀ j : Fin (K + 1), τk j ≤ Mseq k := fun j =>
      le_trans (Nat.mul_le_mul_right (τ_step k) (Nat.le_of_lt_succ j.2)) hkM
    have hhk := sliceConnectedCorrelator_hankel_sampled_complex_nonneg
      (heven k) (βseq k) (hO k) (hO_cont k) τk hτk c
    have hfactor :
        (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1) * τ_step k) : ℝ) : ℂ)) =
          (Zseq k : ℂ) *
            (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
              star (c i) * c j *
                (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  (τk i + τk j) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hadd : (i.1 + j.1) * τ_step k = τk i + τk j := Nat.add_mul i.1 j.1 (τ_step k)
      rw [hadd]
      push_cast
      ring
    rw [hfactor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1, mul_zero, zero_mul,
      add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact ⟨rfl, mul_nonneg (hZ k) hhk.2⟩
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique him_lim
      (tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.1.symm))
  · exact ge_of_tendsto hre_lim (hev.mono fun _ hk => hk.2)

/-- **Unconditional Inheritance of All-Order Hankel Reflection Positivity, Monotonicity &
Log-Convexity in the 4D `SU(N)` Continuum / Thermodynamic Limit**:
Every subsequential UV / infinite-volume limit
`G(n) = lim_{k → ∞} Z_k * sliceConnectedCorrelator N (L_k) (β_k) (O_k) (2 n m_k)`
(with `L_k 0 = 2 M_k`, `Z_k ≥ 0`, and `∀ n, ∀ᶠ k, n * m_k ≤ M_k`) satisfies
`IsHankelPositiveCorrelator G`, `IsContinuumOSCorrelator G`, and `Antitone G`. -/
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
    IsHankelPositiveCorrelator G ∧ IsContinuumOSCorrelator G ∧ Antitone G := by
  have hhankel : IsHankelPositiveCorrelator G :=
    continuum_sliceCorrelator_hankelPositive N Lseq Mseq heven βseq Zseq hZ
      (fun k => 2 * mseq k)
      (fun K => by
        filter_upwards [hhor (2 * K)] with k hk
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hk)
      Oseq hO hO_cont
      (fun n => by
        have hfn : (fun k =>
            Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (n * (2 * mseq k))) =
          fun k =>
            Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k)) := by
          funext k
          congr 2
          ring
        rw [hfn]
        exact hlim n)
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
  exact ⟨hhankel, hOS, continuumOSCorrelator_antitone hOS⟩

/-- **Half-Torus RG-Scaled Physical Mass-Gap Transfer Theorem for 4D `SU(N)` Slice Correlators**:
If `2 m_k * twoLoopLatticeSpacing N Λ_L β_k → δ > 0` and the 4D `SU(N)` slice correlators decay
on the non-wrap-around half-torus `2 * t ≤ M_k` (`L_k 0 = 2 M_k`) at lattice rate
`Δ_lat(β_k) ≥ m_phys * twoLoopLatticeSpacing N Λ_L β_k` (`m_phys > 0`), then the continuum
two-point correlator satisfies exact physical exponential clustering
`0 ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))` for every `n : ℕ` (with strict decay `G(n) < G(0)` for
`n ≥ 1` whenever `0 < G(0)`). Note that on every finite 4D periodic `SU(N)` torus (`N ≥ 2`,
`∀ μ, 2 ≤ L μ`, `β > 0`), `zeroSliceSpatialPlaquette_centerNeutral_pos_and_expDecay` concretely
satisfies `0 < C_{P_{12}}(0)` together with half-torus `2 * t ≤ M` exponential decay. -/
theorem continuum_sliceCorrelator_exponential_massGap
    (N : ℕ) {Λ_L δ m_phys : ℝ} (hδ : 0 < δ) (hm : 0 < m_phys)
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
    (hdecay : ∀ᶠ k in atTop, ∀ t : ℕ, 2 * t ≤ Mseq k →
      sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * t) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 *
          Real.exp (-(m_phys * twoLoopLatticeSpacing N Λ_L (βseq k)) * ((2 * t : ℕ) : ℝ)))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k)))
        atTop (nhds (G n))) :
    (∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (0 < G 0 → ∀ n : ℕ, 1 ≤ n → G n < G 0) := by
  have hOS := (continuum_sliceCorrelator_pos_monotone_logConvex N Lseq Mseq heven
    βseq Zseq hZ mseq hhor Oseq hO hO_cont hlim).2.1
  have hmain : ∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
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
    filter_upwards [hhor (2 * n), hdecay] with k hkn hkdec
    have h2t : 2 * (n * mseq k) ≤ Mseq k := by
      simpa [Nat.mul_assoc] using hkn
    have hstep := hkdec (n * mseq k) h2t
    have hmul := mul_le_mul_of_nonneg_left hstep (hZ k)
    have hexp_eq :
        -(m_phys * twoLoopLatticeSpacing N Λ_L (βseq k)) * (((2 * (n * mseq k) : ℕ) : ℝ)) =
          -m_phys * ((n : ℝ) * (2 * (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) := by
      push_cast
      ring
    rw [hexp_eq] at hmul
    linarith
  refine ⟨hmain, fun hG0_pos n hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprod : 0 < m_phys * ((n : ℝ) * δ) := by positivity
  have harg_neg : -m_phys * ((n : ℝ) * δ) < 0 := by linarith
  have hexp_lt1 : Real.exp (-m_phys * ((n : ℝ) * δ)) < 1 := Real.exp_lt_one_iff.mpr harg_neg
  calc
    G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := (hmain n).2
    _ < G 0 * 1 := mul_lt_mul_of_pos_left hexp_lt1 hG0_pos
    _ = G 0 := mul_one _

/-- **Non-Collapsing Positive-Time Continuum Correlators (`0 < G(1)`): Two-Sided Exponential
Clustering & Asymptotic Physical Effective-Mass Convergence**:
If a continuum OS correlator `G` (`IsContinuumOSCorrelator G`) satisfies the physical exponential
upper bound `G(n) ≤ G(0) * exp(-m_phys * (n * δ))` (`δ > 0`, `m_phys > 0`) and has **non-vanishing
unit-step positive-time correlation** `0 < G(1)`, then:
1. Every positive-time correlator is strictly non-collapsing: `∀ n : ℕ, 0 < G(n)`;
2. `G` obeys the two-sided physical exponential bracket
   `G(0) * exp(-m_eff(0) * (n * δ)) ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))` for all `n : ℕ`;
3. Every effective mass is bracketed by `m_phys ≤ m_eff(n) ≤ m_eff(0)`;
4. `continuumEffectiveMass δ G` converges monotonically as `n → ∞` to an asymptotic physical gap
   `m_gap ∈ [m_phys, m_eff(0)]`. -/
theorem continuumOSCorrelator_pos_and_twoSided_of_pos_one
    {G : ℕ → ℝ} (hG : IsContinuumOSCorrelator G) {δ m_phys : ℝ} (hδ : 0 < δ)
    (hupper : ∀ n : ℕ, G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)))
    (hG1_pos : 0 < G 1) :
    (∀ n : ℕ, 0 < G n) ∧
      (∀ n : ℕ,
        G 0 * Real.exp (-continuumEffectiveMass δ G 0 * ((n : ℝ) * δ)) ≤ G n ∧
          G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (∀ n : ℕ,
        m_phys ≤ continuumEffectiveMass δ G n ∧
          continuumEffectiveMass δ G n ≤ continuumEffectiveMass δ G 0) ∧
      (∃ m_gap : ℝ,
        m_phys ≤ m_gap ∧
          m_gap ≤ continuumEffectiveMass δ G 0 ∧
          Tendsto (continuumEffectiveMass δ G) atTop (nhds m_gap)) := by
  have hanti : Antitone G := continuumOSCorrelator_antitone hG
  have hG0_pos : 0 < G 0 := lt_of_lt_of_le hG1_pos (hanti (Nat.zero_le 1))
  set r₀ : ℝ := G 1 / G 0
  have hr₀_pos : 0 < r₀ := div_pos hG1_pos hG0_pos
  have hprop : ∀ n : ℕ, 0 < G n ∧ G 0 * r₀ ^ n ≤ G n ∧ r₀ * G n ≤ G (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hG0_pos, by simp, ?_⟩
      dsimp only [r₀]
      rw [div_mul_cancel₀ _ (ne_of_gt hG0_pos)]
    | succ k ih =>
      rcases ih with ⟨hpos_k, hpow_k, hstep_k⟩
      have hpos_k1 : 0 < G (k + 1) := lt_of_lt_of_le (mul_pos hr₀_pos hpos_k) hstep_k
      have hpow_k1 : G 0 * r₀ ^ (k + 1) ≤ G (k + 1) := by
        rw [pow_succ, ← mul_assoc]
        calc G 0 * r₀ ^ k * r₀
            = r₀ * (G 0 * r₀ ^ k) := by ring
          _ ≤ r₀ * G k := mul_le_mul_of_nonneg_left hpow_k (le_of_lt hr₀_pos)
          _ ≤ G (k + 1) := hstep_k
      have hstep_k1 : r₀ * G (k + 1) ≤ G (k + 1 + 1) := by
        have hlc := hG.logConvex (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        have hmul1 : (r₀ * G k) * G (k + 1) ≤ (G (k + 1)) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hstep_k (le_of_lt hpos_k1)
        have hmul2 : G k * (r₀ * G (k + 1)) ≤ G k * G (k + 1 + 1) := by
          calc G k * (r₀ * G (k + 1))
              = (r₀ * G k) * G (k + 1) := by ring
            _ ≤ (G (k + 1)) ^ 2 := hmul1
            _ ≤ G k * G (k + 1 + 1) := hlc
        exact le_of_mul_le_mul_left hmul2 hpos_k
      exact ⟨hpos_k1, hpow_k1, hstep_k1⟩
  have hpos_all : ∀ n : ℕ, 0 < G n := fun n => (hprop n).1
  have htwo_sided : ∀ n : ℕ,
      G 0 * Real.exp (-continuumEffectiveMass δ G 0 * ((n : ℝ) * δ)) ≤ G n ∧
        G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    refine ⟨?_, hupper n⟩
    have hexp_eq : Real.exp (-continuumEffectiveMass δ G 0 * ((n : ℝ) * δ)) = r₀ ^ n := by
      unfold continuumEffectiveMass
      have harg2 : -(-Real.log (G (0 + 1) / G 0) / δ) * ((n : ℝ) * δ) =
          (n : ℝ) * Real.log r₀ := by
        dsimp only [r₀]; simp only [Nat.zero_add]; field_simp [ne_of_gt hδ]
      rw [harg2, Real.exp_nat_mul, Real.exp_log hr₀_pos]
    rw [hexp_eq]
    exact (hprop n).2.1
  have hm_anti : Antitone (continuumEffectiveMass δ G) :=
    antitone_nat_of_succ_le fun n =>
      (continuumEffectiveMass_nonneg_and_antitone hG hδ (n := n + 1) (by omega)
        (hpos_all (n + 2))).2.2.2
  have hm_ge : ∀ n : ℕ, m_phys ≤ continuumEffectiveMass δ G n := by
    intro n
    by_contra hnot
    have hlt : continuumEffectiveMass δ G n < m_phys := lt_of_not_ge hnot
    set rn : ℝ := G (n + 1) / G n
    have hrn_pos : 0 < rn := div_pos (hpos_all (n + 1)) (hpos_all n)
    have htail : ∀ m : ℕ, G n * rn ^ m ≤ G (n + m) ∧ rn * G (n + m) ≤ G (n + m + 1) := by
      intro m
      induction m with
      | zero =>
        refine ⟨by simp, ?_⟩
        dsimp only [rn]
        simp only [Nat.add_zero]
        rw [div_mul_cancel₀ _ (ne_of_gt (hpos_all n))]
      | succ k ih =>
        rcases ih with ⟨hpow_k, hstep_k⟩
        have hpow_k1 : G n * rn ^ (k + 1) ≤ G (n + (k + 1)) := by
          rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
          calc G n * rn ^ k * rn
              = rn * (G n * rn ^ k) := by ring
            _ ≤ rn * G (n + k) := mul_le_mul_of_nonneg_left hpow_k (le_of_lt hrn_pos)
            _ ≤ G (n + k + 1) := hstep_k
        have hstep_k1 : rn * G (n + (k + 1)) ≤ G (n + (k + 1) + 1) := by
          have hlc := hG.logConvex (n + k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlc
          rw [← Nat.add_assoc]
          have hmul1 : (rn * G (n + k)) * G (n + k + 1) ≤ (G (n + k + 1)) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hstep_k (le_of_lt (hpos_all (n + k + 1)))
          have hmul2 : G (n + k) * (rn * G (n + k + 1)) ≤ G (n + k) * G (n + k + 1 + 1) := by
            calc G (n + k) * (rn * G (n + k + 1))
                = (rn * G (n + k)) * G (n + k + 1) := by ring
              _ ≤ (G (n + k + 1)) ^ 2 := hmul1
              _ ≤ G (n + k) * G (n + (k + 1) + 1) := hlc
              _ = G (n + k) * G (n + k + 1 + 1) := by rw [← Nat.add_assoc]
          exact le_of_mul_le_mul_left hmul2 (hpos_all (n + k))
        exact ⟨hpow_k1, hstep_k1⟩
    set ε : ℝ := m_phys * δ + Real.log rn
    have hε_pos : 0 < ε := by
      unfold continuumEffectiveMass at hlt
      have h1 : -Real.log rn < m_phys * δ := (div_lt_iff₀ hδ).mp hlt
      dsimp only [ε]
      linarith
    set C : ℝ := Real.log (G 0) - Real.log (G n) - m_phys * ((n : ℝ) * δ)
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (C / ε)
    have hC_lt : C < (m : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hm_gt
    have hbd_m : G n * rn ^ m ≤ G 0 * Real.exp (-m_phys * (((n + m : ℕ) : ℝ) * δ)) :=
      le_trans (htail m).1 (hupper (n + m))
    have hlog_le := Real.log_le_log (mul_pos (hpos_all n) (pow_pos hrn_pos m)) hbd_m
    rw [Real.log_mul (ne_of_gt (hpos_all n)) (ne_of_gt (pow_pos hrn_pos m)),
      Real.log_pow,
      Real.log_mul (ne_of_gt hG0_pos) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog_le
    push_cast at hlog_le
    have hC_ge : (m : ℝ) * ε ≤ C := by
      dsimp only [ε, C]
      linarith
    linarith
  have hm_bracket : ∀ n : ℕ,
      m_phys ≤ continuumEffectiveMass δ G n ∧
        continuumEffectiveMass δ G n ≤ continuumEffectiveMass δ G 0 :=
    fun n => ⟨hm_ge n, hm_anti (Nat.zero_le n)⟩
  have hbdd : BddBelow (Set.range (continuumEffectiveMass δ G)) :=
    ⟨m_phys, by rintro _ ⟨n, rfl⟩; exact hm_ge n⟩
  refine ⟨hpos_all, htwo_sided, hm_bracket,
    ⟨⨅ n : ℕ, continuumEffectiveMass δ G n,
      le_ciInf hm_ge,
      ciInf_le hbdd 0,
      tendsto_atTop_ciInf hm_anti hbdd⟩⟩

/-- **Conditional Single-Channel Block-Transfer Continuum Mass-Gap Scaling & Effective-Mass Limit
(`HasBlockTransferContraction` Across Even Blocks `ℓ_k = 2 b_k` at Fixed Physical Step `δ`)**:
Conditional single-correlator scaling bridge at fixed physical sampling step `δ > 0` (assuming
`hblk`, `hrate`, and pointwise convergence `hlim`; see
`continuum_infinitePhysicalVolume_unit_massGap_of_blockTransferContraction` for the parity-free
infinite-physical-4-volume `a_k L_k(μ) → ∞` formulation).
Along an asymptotically free weak-coupling sequence (`β_k → ∞`, `0 < Λ_L`,
`2 m_k * a(N, Λ_L, β_k) → δ > 0`), if even-thickness `2 * b_k` (`1 ≤ b_k`) folded block transfer
operators satisfy **actual `L²` variance contraction**
`HasBlockTransferContraction N (L_k) (M_k) (2 * b_k) (β_k) (q_k)` (`0 < q_k`) on the 4D `SU(N)`
Wilson measure with physical block rate
`m_phys ≤ (-ln q_k) / ((2 b_k) * a(N, Λ_L, β_k))` (`m_phys > 0`) and half-torus horizon
`∀ n, ∀ᶠ k, 2 * (n * m_k) + 2 * b_k ≤ M_k`, then:
1. `a(N, Λ_L, β_k) → 0` and `∀ᶠ k, q_k < 1`;
2. `G` satisfies **full all-order OS Hankel reflection positivity** `IsHankelPositiveCorrelator G`,
   `IsContinuumOSCorrelator G`, and `Antitone G`;
3. `0 ≤ G(n) ≤ G(0) * exp(-m_phys * (n * δ))` for every `n : ℕ` (with `G(n) < G(0)` for `n ≥ 1`
   whenever `0 < G(0)`);
4. Whenever the renormalized positive-time correlator is non-vanishing at one step (`0 < G(1)`),
   `G(n) > 0` for **all** `n : ℕ`, obeys the two-sided physical exponential bracket, and has
   monotone effective masses converging to an asymptotic gap `m_gap ∈ [m_phys, m_eff(0)]`. -/
theorem continuum_massGap_of_blockTransferContraction
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ m_phys : ℝ} (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hm : 0 < m_phys)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq Zseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop) (hZ : ∀ k, 0 ≤ Zseq k)
    (mseq bseq : ℕ → ℕ) (hb : ∀ k, 1 ≤ bseq k)
    (qseq : ℕ → ℝ) (hq_pos : ∀ k, 0 < qseq k)
    (hhor_blk : ∀ n : ℕ, ∀ᶠ k in atTop, 2 * (n * mseq k) + 2 * bseq k ≤ Mseq k)
    (hmesh : Tendsto (fun k => 2 * (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hblk : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (2 * bseq k) (βseq k) (qseq k))
    (hrate : ∀ᶠ k in atTop,
      m_phys ≤ (-Real.log (qseq k)) /
        (((2 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (2 * (n * mseq k)))
        atTop (nhds (G n))) :
    Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) ∧
      (∀ᶠ k in atTop, qseq k < 1) ∧
      IsHankelPositiveCorrelator G ∧
      IsContinuumOSCorrelator G ∧
      Antitone G ∧
      (∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (0 < G 0 → ∀ n : ℕ, 1 ≤ n → G n < G 0) ∧
      (0 < G 1 →
        (∀ n : ℕ, 0 < G n) ∧
        (∀ n : ℕ,
          G 0 * Real.exp (-continuumEffectiveMass δ G 0 * ((n : ℝ) * δ)) ≤ G n ∧
            G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          m_phys ≤ m_gap ∧
            m_gap ≤ continuumEffectiveMass δ G 0 ∧
            Tendsto (continuumEffectiveMass δ G) atTop (nhds m_gap))) := by
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hhor : ∀ n : ℕ, ∀ᶠ k in atTop, n * mseq k ≤ Mseq k := fun n =>
    (hhor_blk n).mono fun k hk => by omega
  have hq_lt1 : ∀ᶠ k in atTop, qseq k < 1 := by
    filter_upwards [hβ_top.eventually_gt_atTop 0, hrate] with k hβk hratek
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hℓ_pos : (0 : ℝ) < ((2 * bseq k : ℕ) : ℝ) := by
      have : 0 < 2 * bseq k := by have := hb k; omega
      exact Nat.cast_pos.mpr this
    have hden_pos : 0 < ((2 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      mul_pos hℓ_pos ha_pos
    have hlog_neg : Real.log (qseq k) < 0 := by
      have := (le_div_iff₀ hden_pos).mp hratek
      have : 0 < m_phys * (((2 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) :=
        mul_pos hm hden_pos
      linarith
    rw [← Real.exp_log (hq_pos k)]
    exact Real.exp_lt_one_iff.mpr hlog_neg
  obtain ⟨hhankel, hOS, hanti⟩ :=
    continuum_sliceCorrelator_pos_monotone_logConvex N Lseq Mseq heven
      βseq Zseq hZ mseq hhor Oseq hO hO_cont hlim
  have hmain : ∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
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
    filter_upwards [hβ_top.eventually_gt_atTop 0, hhor_blk n, hblk, hrate] with
      k hβk hkn hblkk hratek
    have ht_div : n * mseq k ≤ (Mseq k / (2 * bseq k)) * bseq k := by
      have hdiv_mod := Nat.div_add_mod (Mseq k) (2 * bseq k)
      have hmod_lt : Mseq k % (2 * bseq k) < 2 * bseq k :=
        Nat.mod_lt (Mseq k) (by have := hb k; omega)
      have hmul_comm : (2 * bseq k) * (Mseq k / (2 * bseq k)) =
          2 * ((Mseq k / (2 * bseq k)) * bseq k) := by ring
      omega
    have hstep_blk := (sliceConnectedCorrelator_even_le_of_blockTransferContraction
      (heven k) (hb k) (hq_pos k) hblkk (hO k) (hO_cont k) ht_div).2
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hℓ_pos : (0 : ℝ) < ((2 * bseq k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := hb k; omega)
    have hden_pos : 0 < ((2 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      mul_pos hℓ_pos ha_pos
    have hmul_rate : m_phys * (((2 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) ≤
        -Real.log (qseq k) := (le_div_iff₀ hden_pos).mp hratek
    have hdiv_rate : m_phys * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
        (-Real.log (qseq k)) / ((2 * bseq k : ℕ) : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]; linarith
    have hC0_nn : 0 ≤ sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 :=
      le_trans (abs_nonneg _) (abs_sliceConnectedCorrelator_le_zero (βseq k) (hO_cont k) 0)
    have hexp_le :
        Real.exp (-((-Real.log (qseq k)) / ((2 * bseq k : ℕ) : ℝ)) *
            ((2 * (n * mseq k) : ℕ) : ℝ)) ≤
          Real.exp (-(m_phys * twoLoopLatticeSpacing N Λ_L (βseq k)) *
            ((2 * (n * mseq k) : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have ht_nn : (0 : ℝ) ≤ ((2 * (n * mseq k) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hstep := le_trans hstep_blk (mul_le_mul_of_nonneg_left hexp_le hC0_nn)
    have hmul := mul_le_mul_of_nonneg_left hstep (hZ k)
    have hexp_eq :
        -(m_phys * twoLoopLatticeSpacing N Λ_L (βseq k)) * (((2 * (n * mseq k) : ℕ) : ℝ)) =
          -m_phys * ((n : ℝ) * (2 * (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) := by
      push_cast; ring
    rw [hexp_eq] at hmul
    linarith
  have hstrict : 0 < G 0 → ∀ n : ℕ, 1 ≤ n → G n < G 0 := by
    intro hG0_pos n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hprod : 0 < m_phys * ((n : ℝ) * δ) := by positivity
    have hexp_lt1 : Real.exp (-m_phys * ((n : ℝ) * δ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    calc
      G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := (hmain n).2
      _ < G 0 * 1 := mul_lt_mul_of_pos_left hexp_lt1 hG0_pos
      _ = G 0 := mul_one _
  refine ⟨ha_zero, hq_lt1, hhankel, hOS, hanti, hmain, hstrict, fun hG1_pos => ?_⟩
  obtain ⟨hpos_all, htwo_sided, _, hgap⟩ :=
    continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS hδ (fun n => (hmain n).2) hG1_pos
  exact ⟨hpos_all, htwo_sided, hgap⟩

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

/-- **Two-Loop Asymptotic-Freedom Sub-Criticality of the Global-Slice Doeblin Cylinder Mass Gap**:
For every `N ≥ 2`, non-degenerate 4D periodic torus `L`, and `Λ_L > 0`, the center-neutral
global-slice Doeblin decay rate `cylinderMassGap L β` proved in `CenterNeutralClusterGap` satisfies
`lim_{β → ∞} cylinderMassGap L β / twoLoopLatticeSpacing N Λ_L β = 0`, showing quantitatively why
the continuum mass gap requires spatially localized multi-scale block renormalization across scales
`ℓ(β) ∝ a(β)⁻¹` rather than uniform single-slice Doeblin minorization. -/
theorem cylinderMassGap_div_twoLoopSpacing_tendsto_zero
    {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {Λ_L : ℝ} (hΛ : 0 < Λ_L) :
    Tendsto (fun β : ℝ => cylinderMassGap L β / twoLoopLatticeSpacing N Λ_L β)
      atTop (nhds 0) := by
  have h1 : (1 : ℝ) ≤ ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt
      (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (L 1)))
        (Nat.pos_of_ne_zero (NeZero.ne (L 2)))) (Nat.pos_of_ne_zero (NeZero.ne (L 3))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero hN hΛ) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    exact div_nonneg (le_of_lt (cylinderMassGap_pos hβ))
      (le_of_lt (twoLoopLatticeSpacing_pos (by omega) hΛ hβ))
  · filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    have hexp_le : Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) ≤ Real.exp (-12 * β) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1m_pos : 0 < 1 - Real.exp (-12 * β) := by
      have : Real.exp (-12 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hlog_le : Real.log (1 - Real.exp (-12 * β)) ≤
        Real.log (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) :=
      Real.log_le_log h1m_pos (by linarith)
    have hlogV_neg : Real.log (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) < 0 := by
      have hpos : 0 < 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) := by linarith
      have hlt1 : 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) < 1 := by
        linarith [Real.exp_pos (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))]
      exact Real.log_neg hpos hlt1
    have hgap_le : cylinderMassGap L β ≤ -Real.log (1 - Real.exp (-12 * β)) := by
      unfold cylinderMassGap
      linarith
    exact div_le_div_of_nonneg_right hgap_le
      (le_of_lt (twoLoopLatticeSpacing_pos (by omega) hΛ hβ))

/-! ## Section 4: Full All-Order Stieltjes Double-Hankel Positivity, Log-Convex Prefactor Self-Improvement, and Infinite-Physical-4-Volume Parity-Free Continuum Bridge -/

/-- **Full All-Order Stieltjes Moment / Double-Hankel Reflection Positivity**:
Both the unshifted Hankel matrices `(G (i + j))_{0 ≤ i, j ≤ K}` and the unit-shifted Hankel matrices
`(G (i + j + 1))_{0 ≤ i, j ≤ K}` are positive-semidefinite across all orders `K : ℕ` and complex
weight vectors `c : Fin (K + 1) → ℂ` (characterizing Stieltjes moment sequences on `[0, ∞)` with a
positive-semidefinite transfer operator `T ≥ 0` and excluding alternating `(-1)^n` modes). -/
def IsStieltjesHankelPositiveCorrelator (G : ℕ → ℝ) : Prop :=
  IsHankelPositiveCorrelator G ∧ IsHankelPositiveCorrelator (fun n => G (n + 1))

/-- Concrete exponentially decaying witness `G(n) = A * exp(-m * (n * δ))` (`A ≥ 0`) certifying
non-vacuity of `IsStieltjesHankelPositiveCorrelator`. -/
theorem isStieltjesHankelPositiveCorrelator_expDecay {A : ℝ} (hA : 0 ≤ A) (m δ : ℝ) :
    IsStieltjesHankelPositiveCorrelator (fun n : ℕ => A * Real.exp (-m * ((n : ℝ) * δ))) := by
  refine ⟨isHankelPositiveCorrelator_expDecay hA m δ, ?_⟩
  have hshift : (fun n : ℕ => A * Real.exp (-m * (((n + 1 : ℕ) : ℝ) * δ))) =
      fun n : ℕ => (A * Real.exp (-m * δ)) * Real.exp (-m * ((n : ℝ) * δ)) := by
    funext n
    have hexp : Real.exp (-m * (((n + 1 : ℕ) : ℝ) * δ)) =
        Real.exp (-m * δ) * Real.exp (-m * ((n : ℝ) * δ)) := by
      rw [← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hshift]
  exact isHankelPositiveCorrelator_expDecay (mul_nonneg hA (le_of_lt (Real.exp_pos _))) m δ

private theorem hankelPositive_diag_nonneg {H : ℕ → ℝ} (hH : IsHankelPositiveCorrelator H)
    (m : ℕ) : 0 ≤ H (2 * m) := by
  let idx : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let c : Fin (m + 1) → ℂ := fun i => if i = idx then 1 else 0
  have hre := (hH m c).2
  have hsum :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
        (H (2 * m) : ℂ) := by
    rw [Finset.sum_eq_single idx, Finset.sum_eq_single idx]
    · simp [c, idx, Nat.two_mul]
    · intro j _ hj; simp [c, hj]
    · intro h; exact absurd (Finset.mem_univ idx) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [c, hi]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hsum, Complex.ofReal_re] at hre
  exact hre

private theorem hankelPositive_two_by_two_cs {H : ℕ → ℝ} (hH : IsHankelPositiveCorrelator H)
    (m : ℕ) : (H (2 * m + 1)) ^ 2 ≤ H (2 * m) * H (2 * m + 2) := by
  have ha_nn : 0 ≤ H (2 * m) := hankelPositive_diag_nonneg hH m
  have hb_nn : 0 ≤ H (2 * m + 2) := by
    simpa [Nat.mul_add] using hankelPositive_diag_nonneg hH (m + 1)
  let i0 : Fin (m + 2) := ⟨m, by omega⟩
  let i1 : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hi_ne : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hquad : ∀ x y : ℝ,
      0 ≤ x ^ 2 * H (2 * m) + 2 * x * y * H (2 * m + 1) + y ^ 2 * H (2 * m + 2) := by
    intro x y
    let c : Fin (m + 2) → ℂ := fun i =>
      if i = i0 then (x : ℂ) else if i = i1 then (y : ℂ) else 0
    have hre := (hH (m + 1) c).2
    have hpair : ({i0, i1} : Finset (Fin (m + 2))).sum
        (fun i => ({i0, i1} : Finset (Fin (m + 2))).sum
          (fun j => star (c i) * c j * (H (i.1 + j.1) : ℂ))) =
        ((x ^ 2 * H (2 * m) + 2 * x * y * H (2 * m + 1) + y ^ 2 * H (2 * m + 2) : ℝ) : ℂ) := by
      rw [Finset.sum_pair hi_ne, Finset.sum_pair hi_ne, Finset.sum_pair hi_ne]
      simp only [c, ↓reduceIte, hi_ne.symm, Complex.star_def, Complex.conj_ofReal]
      have h00 : i0.1 + i0.1 = 2 * m := by dsimp [i0]; omega
      have h01 : i0.1 + i1.1 = 2 * m + 1 := by dsimp [i0, i1]; omega
      have h10 : i1.1 + i0.1 = 2 * m + 1 := by dsimp [i0, i1]; omega
      have h11 : i1.1 + i1.1 = 2 * m + 2 := by dsimp [i1]; omega
      rw [h00, h01, h10, h11]
      push_cast; ring
    have huniv2 :
        ({i0, i1} : Finset (Fin (m + 2))).sum
          (fun i => ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
        ({i0, i1} : Finset (Fin (m + 2))).sum
          (fun i => ({i0, i1} : Finset (Fin (m + 2))).sum
            (fun j => star (c i) * c j * (H (i.1 + j.1) : ℂ))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (m + 2)))) fun j _ hj => ?_).symm
      have hj0 : j ≠ i0 := fun h => hj (by simp [h])
      have hj1 : j ≠ i1 := fun h => hj (by simp [h])
      simp [c, hj0, hj1]
    have htot :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
          ((x ^ 2 * H (2 * m) + 2 * x * y * H (2 * m + 1) + y ^ 2 * H (2 * m + 2) : ℝ) : ℂ) := by
      have h1 :
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
            ({i0, i1} : Finset (Fin (m + 2))).sum
              (fun i => ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) := by
        refine (Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (m + 2)))) fun i _ hi => ?_).symm
        have hi0 : i ≠ i0 := fun h => hi (by simp [h])
        have hi1 : i ≠ i1 := fun h => hi (by simp [h])
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [c, hi0, hi1]
      rw [h1, huniv2, hpair]
    rw [htot, Complex.ofReal_re] at hre
    exact hre
  by_cases ha0 : H (2 * m) = 0
  · have hq := hquad (-H (2 * m + 1)) 1
    rw [ha0] at hq ⊢
    by_cases hc0 : H (2 * m + 1) = 0
    · simp [hc0]
    · have hq2 := hquad (-((H (2 * m + 2) + 1) / (2 * H (2 * m + 1)))) 1
      rw [ha0] at hq2
      have hlin : 2 * (-((H (2 * m + 2) + 1) / (2 * H (2 * m + 1)))) * 1 * H (2 * m + 1) =
          -(H (2 * m + 2) + 1) := by
        field_simp [hc0]
      linarith
  · have ha_pos : 0 < H (2 * m) := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hq := hquad (-H (2 * m + 1)) (H (2 * m))
    have hfac : (-H (2 * m + 1)) ^ 2 * H (2 * m) +
        2 * (-H (2 * m + 1)) * H (2 * m) * H (2 * m + 1) +
        (H (2 * m)) ^ 2 * H (2 * m + 2) =
        H (2 * m) * (H (2 * m) * H (2 * m + 2) - (H (2 * m + 1)) ^ 2) := by ring
    rw [hfac] at hq
    have hsub : 0 ≤ H (2 * m) * H (2 * m + 2) - (H (2 * m + 1)) ^ 2 :=
      nonneg_of_mul_nonneg_right hq ha_pos
    linarith

/-- **Algebraic Derivation of Unit-Step OS Log-Convexity and Monotonicity from Stieltjes Double-Hankel Positivity**:
Every real sequence `G : ℕ → ℝ` bounded above by `G 0` that satisfies `IsStieltjesHankelPositiveCorrelator G`
automatically satisfies `IsContinuumOSCorrelator G` (`0 ≤ G n` and `(G n)² ≤ G (n - 1) * G (n + 1)`
at **every** odd and even `n ≥ 1`) and `Antitone G`. -/
theorem IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator
    {G : ℕ → ℝ} (hG : IsStieltjesHankelPositiveCorrelator G) (hle0 : ∀ n : ℕ, G n ≤ G 0) :
    IsContinuumOSCorrelator G ∧ Antitone G := by
  have hOS : IsContinuumOSCorrelator G :=
    { nonneg := fun n => by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · exact hankelPositive_diag_nonneg hG.1 m
        · exact hankelPositive_diag_nonneg hG.2 m
      le_zero := hle0
      logConvex := fun n hn => by
        rcases Nat.even_or_odd' (n - 1) with ⟨m, hm | hm⟩
        · have hn_eq : n = 2 * m + 1 := by omega
          subst hn_eq
          simpa using hankelPositive_two_by_two_cs hG.1 m
        · have hn_eq : n = 2 * m + 2 := by omega
          subst hn_eq
          have hcs := hankelPositive_two_by_two_cs hG.2 m
          simpa [Nat.add_assoc] using hcs }
  exact ⟨hOS, continuumOSCorrelator_antitone hOS⟩

/-- **Log-Convex Self-Improvement (Complete Prefactor Elimination)**:
If a non-negative unit-step log-convex OS correlator `G` (`IsContinuumOSCorrelator G`) obeys an
exponential upper bound `G K ≤ C * exp(-γ * K)` for all sufficiently large `K` (with an **arbitrary**
prefactor `C : ℝ`, however large!), then endpoint log-convexity interpolation
`G(n)^K ≤ G(0)^{K - n} G(K)^n` as `K → ∞` completely eliminates `C`, proving
`G n ≤ G 0 * exp(-γ * n)` for **every** `n : ℕ`. -/
theorem IsContinuumOSCorrelator.le_mul_exp_of_eventually_le
    {G : ℕ → ℝ} (hG : IsContinuumOSCorrelator G) {C γ : ℝ}
    (hbd : ∀ᶠ K : ℕ in atTop, G K ≤ C * Real.exp (-γ * (K : ℝ))) (n : ℕ) :
    G n ≤ G 0 * Real.exp (-γ * (n : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rcases eq_or_lt_of_le (hG.nonneg n) with hGn0 | hGn_pos
  · rw [← hGn0]
    exact mul_nonneg (hG.nonneg 0) (le_of_lt (Real.exp_pos _))
  have hG0_pos : 0 < G 0 := lt_of_lt_of_le hGn_pos (hG.le_zero n)
  let C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog_lim :
      Tendsto
        (fun K : ℕ =>
          Real.log (G 0) - γ * (n : ℝ) +
            ((n : ℝ) * (Real.log C₁ - Real.log (G 0))) / (K : ℝ))
        atTop
        (nhds (Real.log (G 0) - γ * (n : ℝ))) := by
    have hdiv0 :
        Tendsto (fun K : ℕ => ((n : ℝ) * (Real.log C₁ - Real.log (G 0))) / (K : ℝ))
          atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using
      (tendsto_const_nhds (x := Real.log (G 0) - γ * (n : ℝ))).add hdiv0
  have hlog_le : Real.log (G n) ≤ Real.log (G 0) - γ * (n : ℝ) := by
    refine ge_of_tendsto hlog_lim ?_
    filter_upwards [Filter.eventually_ge_atTop n, hbd] with K hKn hbdK
    have hK1 : 1 ≤ K := le_trans hn1 hKn
    have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hend : (G n) ^ K ≤ (G 0) ^ (K - n) * (G K) ^ n :=
      logConvex_pow_le_endpoints hK1
        (fun j _ => hG.nonneg j)
        (fun j hj1 _ => hG.logConvex j hj1)
        hKn
    have hGK_le : G K ≤ C₁ * Real.exp (-γ * (K : ℝ)) :=
      le_trans hbdK (mul_le_mul_of_nonneg_right (le_max_left C 1) (le_of_lt (Real.exp_pos _)))
    have hpow_le : (G n) ^ K ≤ (G 0) ^ (K - n) * (C₁ * Real.exp (-γ * (K : ℝ))) ^ n :=
      le_trans hend (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hG.nonneg K) hGK_le n)
        (pow_nonneg (le_of_lt hG0_pos) _))
    have hrhs_pos : 0 < (G 0) ^ (K - n) * (C₁ * Real.exp (-γ * (K : ℝ))) ^ n :=
      mul_pos (pow_pos hG0_pos _) (pow_pos (mul_pos hC₁_pos (Real.exp_pos _)) _)
    have hlog := Real.log_le_log (pow_pos hGn_pos K) hpow_le
    rw [Real.log_pow,
      Real.log_mul (ne_of_gt (pow_pos hG0_pos _))
        (ne_of_gt (pow_pos (mul_pos hC₁_pos (Real.exp_pos _)) _)),
      Real.log_pow, Real.log_pow,
      Real.log_mul (ne_of_gt hC₁_pos) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp, Nat.cast_sub hKn] at hlog
    rw [← le_div_iff₀' hKr_pos] at hlog
    refine le_trans hlog (le_of_eq ?_)
    field_simp [ne_of_gt hKr_pos]
    ring
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hGn_pos, sub_eq_add_neg, Real.exp_add, Real.exp_log hG0_pos] at hexp
  simpa only [neg_mul] using hexp

/-- **Sharp Rate & Unit-Prefactor Self-Improvement Across an Open Interval of Exponential Rates**:
If `IsContinuumOSCorrelator G`, `0 < q < 1`, and for every `0 < γ < -ln q` there exists some
(possibly `γ`-blowing-up!) constant `C_γ` with `∀ᶠ K, G K ≤ C_γ * exp(-γ * K)`, then sending `K → ∞`
first and `γ ↑ -ln q` second yields the sharp prefactor-free bound `G n ≤ G 0 * q ^ n` for all `n : ℕ`. -/
theorem IsContinuumOSCorrelator.le_mul_pow_of_forall_lt
    {G : ℕ → ℝ} (hG : IsContinuumOSCorrelator G) {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1)
    (hbd : ∀ γ : ℝ, 0 < γ → γ < -Real.log q →
      ∃ C : ℝ, ∀ᶠ K : ℕ in atTop, G K ≤ C * Real.exp (-γ * (K : ℝ))) (n : ℕ) :
    G n ≤ G 0 * q ^ n := by
  have hm_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq_lt)
  let γseq : ℕ → ℝ := fun j => (-Real.log q) * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
  have hγ_lim : Tendsto γseq atTop (nhds (-Real.log q)) := by
    have hrat : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h1 : ∀ j : ℕ,
          ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) = 1 - 1 / (((j + 2 : ℕ) : ℝ)) := by
        intro j
        have hne : (((j + 2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]; push_cast; ring
      simp_rw [h1]
      have hinv : Tendsto (fun j : ℕ => (1 : ℝ) / (((j + 2 : ℕ) : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa using tendsto_const_nhds.sub hinv
    simpa only [mul_one] using (tendsto_const_nhds (x := -Real.log q)).mul hrat
  have hrhs_lim :
      Tendsto (fun j : ℕ => G 0 * Real.exp (-γseq j * (n : ℝ)))
        atTop (nhds (G 0 * q ^ n)) := by
    have htarget : G 0 * Real.exp (-(-Real.log q) * (n : ℝ)) = G 0 * q ^ n := by
      congr 1
      rw [neg_neg, mul_comm (Real.log q) (n : ℝ), Real.exp_nat_mul, Real.exp_log hq_pos]
    rw [← htarget]
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.tendsto _ |>.comp ((hγ_lim.neg).mul_const (n : ℝ)))
  refine ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall fun j => ?_)
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrat_pos : 0 < ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) := div_pos hj1 hj2
  have hrat_lt1 : ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hj2]; exact_mod_cast (by omega : j + 1 < j + 2)
  have hγ_pos : 0 < γseq j := mul_pos hm_pos hrat_pos
  have hγ_lt : γseq j < -Real.log q := by
    dsimp only [γseq]
    nlinarith
  obtain ⟨C, hC⟩ := hbd (γseq j) hγ_pos hγ_lt
  exact hG.le_mul_exp_of_eventually_le hC n

/-- **Parity-Free Continuum / Thermodynamic Inheritance of Full Stieltjes Double-Hankel Reflection Positivity**:
Combining 4D `SU(N)` site-hyperplane (`OSReflectionPositivity`) and link-hyperplane
(`LinkReflectionPositivity`) reflection positivity proves that for **any** lattice step sequence
`τ_step : ℕ → ℕ` (whether `τ_step k` is odd or even at each `k`!), any limit
`G(n) = lim_{k → ∞} Z_k * sliceConnectedCorrelator N (L_k) (β_k) (O_k) (n * τ_step k)`
(`L_k 0 = 2 M_k`, `M_k ≥ 2`, `β_k ≥ 0`, `Z_k ≥ 0`, gauge-invariant continuous zero-slice `O_k`)
satisfies `IsStieltjesHankelPositiveCorrelator G`, `IsContinuumOSCorrelator G`, and `Antitone G`. -/
theorem continuum_sliceCorrelator_stieltjesHankelPositive
    (N : ℕ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k)
    (βseq Zseq : ℕ → ℝ) (hβ : ∀ᶠ k in atTop, 0 ≤ βseq k) (hZ : ∀ k, 0 ≤ Zseq k)
    (τ_step : ℕ → ℕ)
    (hhor_step : ∀ K : ℕ, ∀ᶠ k in atTop, (K + 1) * τ_step k ≤ Mseq k)
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (n * τ_step k))
        atTop (nhds (G n))) :
    IsStieltjesHankelPositiveCorrelator G ∧ IsContinuumOSCorrelator G ∧ Antitone G := by
  have hh0 : IsHankelPositiveCorrelator G :=
    continuum_sliceCorrelator_hankelPositive N Lseq Mseq heven βseq Zseq hZ τ_step
      (fun K => (hhor_step K).mono fun k hk =>
        le_trans (Nat.mul_le_mul_right (τ_step k) (Nat.le_succ K)) hk)
      Oseq hO hO_cont hlim
  have hh1 : IsHankelPositiveCorrelator (fun n => G (n + 1)) := by
    intro K c
    have hsum_lim :
        Tendsto
          (fun k =>
            ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
              star (c i) * c j *
                ((Zseq k *
                  sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                    ((i.1 + j.1 + 1) * τ_step k) : ℝ) : ℂ))
          atTop
          (nhds (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j * (G (i.1 + j.1 + 1) : ℂ))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp (hlim _))
    have him_lim := (Complex.continuous_im.tendsto _).comp hsum_lim
    have hre_lim := (Complex.continuous_re.tendsto _).comp hsum_lim
    have hev : ∀ᶠ k in atTop,
        (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1 + 1) * τ_step k) : ℝ) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1 + 1) * τ_step k) : ℝ) : ℂ)).re := by
      filter_upwards [hM2, hβ, hhor_step K] with k hkM2 hβk hkM
      let r : ℕ := τ_step k / 2
      let τk : Fin (K + 1) → ℕ := fun j => j.1 * τ_step k + r
      rcases Nat.mod_two_eq_zero_or_one (τ_step k) with hmod0 | hmod1
      · have hstep_even : τ_step k = 2 * r := by dsimp [r]; omega
        have hτk : ∀ j : Fin (K + 1), τk j ≤ Mseq k := fun j => by
          have hj : j.1 ≤ K := Nat.le_of_lt_succ j.2
          have hmul : j.1 * τ_step k + r ≤ (K + 1) * τ_step k := by
            calc j.1 * τ_step k + r ≤ K * τ_step k + τ_step k :=
                Nat.add_le_add (Nat.mul_le_mul_right _ hj) (by omega)
              _ = (K + 1) * τ_step k := by ring
          exact le_trans hmul hkM
        have hhk := sliceConnectedCorrelator_hankel_sampled_complex_nonneg
          (heven k) (βseq k) (hO k) (hO_cont k) τk hτk c
        have hfactor :
            (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                star (c i) * c j *
                  ((Zseq k *
                    sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      ((i.1 + j.1 + 1) * τ_step k) : ℝ) : ℂ)) =
              (Zseq k : ℂ) *
                (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                  star (c i) * c j *
                    (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      (τk i + τk j) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : (i.1 + j.1 + 1) * τ_step k = τk i + τk j := by
            dsimp [τk]; rw [hstep_even]; ring
          rw [hadd]; push_cast; ring
        rw [hfactor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg (hZ k) hhk.2⟩
      · have hstep_odd : τ_step k = 2 * r + 1 := by dsimp [r]; omega
        have hτk : ∀ j : Fin (K + 1), τk j + 1 ≤ Mseq k := fun j => by
          have hj : j.1 ≤ K := Nat.le_of_lt_succ j.2
          have hmul : j.1 * τ_step k + r + 1 ≤ (K + 1) * τ_step k := by
            calc j.1 * τ_step k + r + 1 ≤ K * τ_step k + (r + 1) :=
                by have := Nat.mul_le_mul_right (τ_step k) hj; omega
              _ ≤ K * τ_step k + τ_step k := by omega
              _ = (K + 1) * τ_step k := by ring
          exact le_trans hmul hkM
        have hhk := sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
          (heven k) hkM2 hβk (hO k) (hO_gauge k) (hO_cont k) τk hτk c
        have hfactor :
            (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                star (c i) * c j *
                  ((Zseq k *
                    sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      ((i.1 + j.1 + 1) * τ_step k) : ℝ) : ℂ)) =
              (Zseq k : ℂ) *
                (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                  star (c i) * c j *
                    (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      (τk i + τk j + 1) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : (i.1 + j.1 + 1) * τ_step k = τk i + τk j + 1 := by
            dsimp [τk]; rw [hstep_odd]; ring
          rw [hadd]; push_cast; ring
        rw [hfactor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg (hZ k) hhk.2⟩
    refine ⟨?_, ?_⟩
    · exact tendsto_nhds_unique him_lim
        (tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.1.symm))
    · exact ge_of_tendsto hre_lim (hev.mono fun _ hk => hk.2)
  have hst : IsStieltjesHankelPositiveCorrelator G := ⟨hh0, hh1⟩
  have hle0 : ∀ n : ℕ, G n ≤ G 0 := fun n => by
    refine le_of_tendsto_of_tendsto (hlim n) (by simpa using hlim 0) ?_
    refine Filter.Eventually.of_forall fun k => ?_
    exact mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _)
        (abs_sliceConnectedCorrelator_le_zero (βseq k) (hO_cont k) (n * τ_step k)))
      (hZ k)
  rcases hst.isContinuumOSCorrelator hle0 with ⟨hOS, hanti⟩
  exact ⟨hst, hOS, hanti⟩

/-- **Infinite-Physical-4-Volume Parity-Free Block-Transfer Continuum Mass-Gap Bridge**:
Conditional single-channel continuum scaling theorem requiring **diverging physical 4-volume along
all four Euclidean axes** (`∀ μ : Fin 4, L_k(μ) * a(N, Λ_L, β_k) → ∞` as `β_k → ∞`, ruling out
shrinking spatial boxes `a_k L_k → 0`), parity-free block thickness `1 ≤ ℓ_k`, and parity-free
physical step `m_k * a(N, Λ_L, β_k) → δ > 0`. Proves lattice divergence `L_k(μ) → ∞` in all four
directions, full Stieltjes double-Hankel positivity `IsStieltjesHankelPositiveCorrelator G`,
exponential clustering `0 ≤ G(n) ≤ G(0) * exp(-m_phys * n δ)`, and two-sided effective-mass
convergence whenever `0 < G(1)`. -/
theorem continuum_infinitePhysicalVolume_unit_massGap_of_blockTransferContraction
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ m_phys : ℝ} (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hm : 0 < m_phys)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq Zseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop) (hZ : ∀ k, 0 ≤ Zseq k)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq ℓseq : ℕ → ℕ) (hℓ : ∀ k, 1 ≤ ℓseq k)
    (qseq : ℕ → ℝ) (hq_pos : ∀ k, 0 < qseq k)
    (hhor_blk : ∀ n : ℕ, ∀ᶠ k in atTop, n * mseq k + ℓseq k ≤ Mseq k)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hblk : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) (qseq k))
    (hrate : ∀ᶠ k in atTop,
      m_phys ≤ (-Real.log (qseq k)) /
        ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
    {G : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (n * mseq k))
        atTop (nhds (G n))) :
    Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) ∧
      (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) ∧
      (∀ᶠ k in atTop, qseq k < 1) ∧
      IsStieltjesHankelPositiveCorrelator G ∧
      IsContinuumOSCorrelator G ∧
      Antitone G ∧
      (∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (0 < G 1 →
        (∀ n : ℕ, 0 < G n) ∧
        (∀ n : ℕ,
          G 0 * Real.exp (-continuumEffectiveMass δ G 0 * ((n : ℝ) * δ)) ≤ G n ∧
            G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          m_phys ≤ m_gap ∧
            m_gap ≤ continuumEffectiveMass δ G 0 ∧
            Tendsto (continuumEffectiveMass δ G) atTop (nhds m_gap))) := by
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have ha_lt1 : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < 1 :=
      (Metric.tendsto_nhds.mp ha_zero 1 zero_lt_one).mono fun k hk => by
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    have hev := (hphys_vol μ).eventually_ge_atTop (B : ℝ)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((hβ_top.eventually_gt_atTop 0).and (ha_lt1.and hev))
    refine ⟨K₀, fun k hk => ?_⟩
    rcases hK₀ k hk with ⟨hβk, ha1, hvol⟩
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hLr : (B : ℝ) ≤ (Lseq k μ : ℝ) := by
      calc (B : ℝ) ≤ (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := hvol
        _ ≤ (Lseq k μ : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (Nat.cast_nonneg _)
        _ = (Lseq k μ : ℝ) := mul_one _
    exact_mod_cast hLr
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    rw [heven k] at hk; omega
  have hβ_nn : ∀ᶠ k in atTop, 0 ≤ βseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun _ h => le_of_lt h
  have hq_lt1 : ∀ᶠ k in atTop, qseq k < 1 := by
    filter_upwards [hβ_top.eventually_gt_atTop 0, hrate] with k hβk hratek
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hℓ_pos : (0 : ℝ) < (ℓseq k : ℝ) := Nat.cast_pos.mpr (by have := hℓ k; omega)
    have hden_pos : 0 < (ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      mul_pos hℓ_pos ha_pos
    have hlog_neg : Real.log (qseq k) < 0 := by
      have hmul := (le_div_iff₀ hden_pos).mp hratek
      have : 0 < m_phys * ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) :=
        mul_pos hm hden_pos
      linarith
    calc qseq k = Real.exp (Real.log (qseq k)) := (Real.exp_log (hq_pos k)).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog_neg
      _ = 1 := Real.exp_zero
  rcases continuum_sliceCorrelator_stieltjesHankelPositive N Lseq Mseq heven hM2
    βseq Zseq hβ_nn hZ mseq
    (fun K => (hhor_blk (K + 1)).mono fun k hk => by have := hℓ k; omega)
    Oseq hO hO_gauge hO_cont hlim with ⟨hst, hOS, hanti⟩
  have hexp_bd : ∀ n : ℕ, 0 ≤ G n ∧ G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    refine ⟨hOS.nonneg n, ?_⟩
    have hrhs_lim :
        Tendsto
          (fun k =>
            (Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0) *
              Real.exp (-m_phys * ((n : ℝ) * ((mseq k : ℝ) *
                twoLoopLatticeSpacing N Λ_L (βseq k)))))
          atTop
          (nhds (G 0 * Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have h0 : Tendsto
          (fun k => Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0)
          atTop (nhds (G 0)) := by
        simpa using hlim 0
      have hexp : Tendsto
          (fun k => Real.exp (-m_phys * ((n : ℝ) * ((mseq k : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq k)))))
          atTop (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) :=
        (Real.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.mul (tendsto_const_nhds.mul hmesh))
      exact h0.mul hexp
    refine le_of_tendsto_of_tendsto (hlim n) hrhs_lim ?_
    filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hhor_blk n, hblk, hrate]
      with k hkM2 hβk hnk hblkk hratek
    have hτ_div : n * mseq k ≤ (Mseq k / ℓseq k) * ℓseq k := by
      have hmod_lt : Mseq k % ℓseq k < ℓseq k :=
        Nat.mod_lt (Mseq k) (by have := hℓ k; omega)
      have hdiv_eq : ℓseq k * (Mseq k / ℓseq k) + Mseq k % ℓseq k = Mseq k :=
        Nat.div_add_mod (Mseq k) (ℓseq k)
      rw [Nat.mul_comm (Mseq k / ℓseq k) (ℓseq k)]
      omega
    have hunit := sliceConnectedCorrelator_unit_le_of_blockTransferContraction
      (heven k) hkM2 (hℓ k) (le_of_lt hβk) (hq_pos k) hblkk
      (hO k) (hO_gauge k) (hO_cont k) hτ_div
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hma_le :
        m_phys * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          (-Real.log (qseq k)) / (ℓseq k : ℝ) := by
      have h1 := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by have := hℓ k; omega)) ha_pos)).mp hratek
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by have := hℓ k; omega))]
      linarith
    have hexp_le :
        Real.exp (-((-Real.log (qseq k)) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ)) ≤
          Real.exp (-m_phys * ((n : ℝ) * ((mseq k : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq k)))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      have hnm_nn : (0 : ℝ) ≤ (n : ℝ) * (mseq k : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hma_le hnm_nn
      linarith
    have hC0_nn : 0 ≤ sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 :=
      sliceConnectedCorrelator_nonneg_all_times (heven k) hkM2 (le_of_lt hβk)
        (hO k) (hO_gauge k) (hO_cont k) 0
    calc
      Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (n * mseq k)
          ≤ Zseq k * (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 *
              Real.exp (-((-Real.log (qseq k)) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hunit.2 (hZ k)
      _ ≤ Zseq k * (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 *
            Real.exp (-m_phys * ((n : ℝ) * ((mseq k : ℝ) *
              twoLoopLatticeSpacing N Λ_L (βseq k))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le hC0_nn)
              (hZ k)
      _ = (Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0) *
            Real.exp (-m_phys * ((n : ℝ) * ((mseq k : ℝ) *
              twoLoopLatticeSpacing N Λ_L (βseq k)))) := by ring
  refine ⟨ha_zero, hL_top, hq_lt1, hst, hOS, hanti, hexp_bd, fun hG1 => ?_⟩
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS hδ
    (fun n => (hexp_bd n).2) hG1 with ⟨hpos_all, htwo, _, hgap⟩
  exact ⟨hpos_all, htwo, hgap⟩

/-! ## Section 8: UV-Safe Positive-Time-Origin Continuum Bridge (`H(n) = lim C_k((n + 1) m_k) / C_k(m_k)`) -/

/-- **UV-Safe Finite-Torus Positive-Time-Origin OS Log-Convex Exponential Decay**:
On any even-time 4D `SU(N)` periodic torus `L 0 = 2 * M` (`2 ≤ M`), combining
`HasBlockTransferContraction N L M ℓ β q` (`1 ≤ ℓ`, `0 < q ≤ 1`, `0 ≤ β`) with unit-step OS
reflection log-convexity on the shifted positive-time interval `[m, (M / ℓ) * ℓ]` (`1 ≤ m`) bounds
the positive-time ratio `C_O((n + 1) * m) / C_O(m)` directly without evaluating `C_O(0) / C_O(m)` as
a multiplicative prefactor—compressing the zero-time UV contact ratio into the sub-horizon exponent
`(m * ln(C_O(0) / C_O(m))) / ((M / ℓ) * ℓ - m)`. -/
theorem sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ m : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hℓ : 1 ≤ ℓ) (_hm1 : 1 ≤ m)
    {β q : ℝ} (hβ : 0 ≤ β) (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    (hblock : HasBlockTransferContraction N L M ℓ β q)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hCm_pos : 0 < sliceConnectedCorrelator N L β O m)
    {n : ℕ} (hnm : (n + 1) * m ≤ (M / ℓ) * ℓ) (hmK : m < (M / ℓ) * ℓ) :
    0 ≤ sliceConnectedCorrelator N L β O ((n + 1) * m) /
        sliceConnectedCorrelator N L β O m ∧
      sliceConnectedCorrelator N L β O ((n + 1) * m) /
          sliceConnectedCorrelator N L β O m ≤
        Real.exp
          ((-((-Real.log q) / (ℓ : ℝ)) * (m : ℝ) +
              ((m : ℝ) * Real.log (sliceConnectedCorrelator N L β O 0 /
                sliceConnectedCorrelator N L β O m)) /
                (((M / ℓ) * ℓ - m : ℕ) : ℝ)) * (n : ℝ)) := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  set K : ℕ := (M / ℓ) * ℓ
  have hKM : K ≤ M := Nat.div_mul_le_self M ℓ
  set D : ℕ := K - m
  have hD_pos : 1 ≤ D := by omega
  have hD_ne : D ≠ 0 := by omega
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hC_nn : ∀ t : ℕ, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  refine ⟨div_nonneg (hC_nn ((n + 1) * m)) (le_of_lt hCm_pos), ?_⟩
  have hC0_ge : C m ≤ C 0 :=
    sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
      (Nat.zero_le m) (by omega)
  have hC0_pos : 0 < C 0 := lt_of_lt_of_le hCm_pos hC0_ge
  have hratio_pos : 0 < C 0 / C m := div_pos hC0_pos hCm_pos
  let f : ℕ → ℝ := fun j => C (m + j)
  have hf_nn : ∀ j, j ≤ D → 0 ≤ f j := fun j _ => hC_nn (m + j)
  have hf_lc : ∀ j, 1 ≤ j → j + 1 ≤ D → (f j) ^ 2 ≤ f (j - 1) * f (j + 1) := by
    intro j hj1 hjD
    dsimp only [f]
    rw [show m + (j - 1) = (m + j) - 1 by omega, show m + (j + 1) = (m + j) + 1 by omega]
    exact sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
      (by omega) (by omega)
  have hnm_le_D : n * m ≤ D := by
    have : (n + 1) * m = n * m + m := Nat.succ_mul n m
    omega
  have hinterp := logConvex_pow_le_endpoints hD_pos hf_nn hf_lc hnm_le_D
  have hf_nm : f (n * m) = C ((n + 1) * m) := by
    dsimp only [f]; congr 1; ring
  have hf_0 : f 0 = C m := by dsimp only [f]; simp
  have hf_D : f D = C K := by
    dsimp only [f, D]; rw [Nat.add_sub_of_le (le_of_lt hmK)]
  rw [hf_nm, hf_0, hf_D] at hinterp
  set γ : ℝ := (-Real.log q) / (ℓ : ℝ)
  have hCK : C K ≤ C 0 * Real.exp (-γ * (K : ℝ)) :=
    (sliceConnectedCorrelator_unit_le_of_blockTransferContraction
      heven hM2 hℓ hβ hq_pos hblock hO hO_gauge hO_cont le_rfl).2
  set R : ℝ := (C 0 / C m) * Real.exp (-γ * (K : ℝ))
  have hCK_R : C K ≤ C m * R := by
    have hrew : C m * R = C 0 * Real.exp (-γ * (K : ℝ)) := by
      dsimp only [R]
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hCm_pos)]
    linarith
  have hpow_comb : (C ((n + 1) * m)) ^ D ≤ (C m) ^ D * R ^ (n * m) := by
    calc
      (C ((n + 1) * m)) ^ D ≤ (C m) ^ (D - n * m) * (C K) ^ (n * m) := hinterp
      _ ≤ (C m) ^ (D - n * m) * (C m * R) ^ (n * m) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hC_nn K) hCK_R (n * m))
              (pow_nonneg (le_of_lt hCm_pos) _)
      _ = ((C m) ^ (D - n * m) * (C m) ^ (n * m)) * R ^ (n * m) := by rw [mul_pow]; ring
      _ = (C m) ^ D * R ^ (n * m) := by rw [← pow_add, Nat.sub_add_cancel hnm_le_D]
  have hdiv_pow : (C ((n + 1) * m) / C m) ^ D ≤ R ^ (n * m) := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hCm_pos D)).mpr (by linarith)
  set E : ℝ :=
    (((n * m : ℕ) : ℝ) * (Real.log (C 0 / C m) - γ * (K : ℝ))) / (D : ℝ)
  have hR_pow_eq : R ^ (n * m) = (Real.exp E) ^ D := by
    have hR_exp : R = Real.exp (Real.log (C 0 / C m) - γ * (K : ℝ)) := by
      dsimp only [R]
      conv_lhs => rw [← Real.exp_log hratio_pos]
      rw [← Real.exp_add]
      congr 1; ring
    rw [hR_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    dsimp only [E]
    field_simp [ne_of_gt hDr_pos]
  rw [hR_pow_eq] at hdiv_pow
  have hroot : C ((n + 1) * m) / C m ≤ Real.exp E :=
    le_of_pow_le_pow_left₀ hD_ne (le_of_lt (Real.exp_pos E)) hdiv_pow
  refine le_trans hroot (Real.exp_le_exp.mpr ?_)
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]
    have hlog_le : Real.log q ≤ 0 := Real.log_nonpos (le_of_lt hq_pos) hq_le1
    exact div_nonneg (by linarith) (Nat.cast_nonneg ℓ)
  have hKD_ge1 : (1 : ℝ) ≤ (K : ℝ) / (D : ℝ) := by
    rw [one_le_div hDr_pos]
    exact_mod_cast (show D ≤ K by dsimp [D]; omega)
  have hE_eq :
      E = (-γ * ((K : ℝ) / (D : ℝ)) * (m : ℝ) +
          ((m : ℝ) * Real.log (C 0 / C m)) / (D : ℝ)) * (n : ℝ) := by
    dsimp only [E]
    push_cast
    field_simp [ne_of_gt hDr_pos]
    ring
  rw [hE_eq]
  have hmn_nn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
  have hmul : γ * ((m : ℝ) * (n : ℝ)) ≤ γ * ((K : ℝ) / (D : ℝ)) * ((m : ℝ) * (n : ℝ)) := by
    have h1 : γ * 1 ≤ γ * ((K : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_left hKD_ge1 hγ_nn
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 hmn_nn
  dsimp only [C, D, K, γ] at hmul ⊢
  linarith

/-- **Parity-Free Shifted-Origin Stieltjes Double-Hankel Positivity Inheritance**:
Whenever `H n = lim_{k → ∞} Z_k * C_k((n + 1) * m_k)` converges at positive physical times
(`1 ≤ m_k`, avoiding `t = 0` completely!), `H` inherits full all-order Stieltjes double-Hankel
positivity (`IsStieltjesHankelPositiveCorrelator H`) with **zero** parity restriction on `m_k`. -/
theorem continuum_positiveTimeOrigin_stieltjesHankelPositive {N : ℕ}
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq Zseq : ℕ → ℝ) (hβ : ∀ᶠ k in atTop, 0 ≤ βseq k) (hZ : ∀ k, 0 ≤ Zseq k)
    (mseq : ℕ → ℕ) (hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k)
    (hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k)
    (hhor : ∀ B : ℕ, ∀ᶠ k in atTop, B * mseq k ≤ Mseq k)
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    {H : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto (fun k =>
        Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) ((n + 1) * mseq k))
        atTop (nhds (H n))) :
    IsStieltjesHankelPositiveCorrelator H := by
  have hh0 : ∀ (K : ℕ) (c : Fin (K + 1) → ℂ),
      (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (H (i.1 + j.1) : ℂ)).im = 0 ∧
        0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (H (i.1 + j.1) : ℂ)).re := by
    intro K c
    have hsum_lim :
        Tendsto
          (fun k =>
            ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
              star (c i) * c j *
                ((Zseq k *
                  sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                    ((i.1 + j.1 + 1) * mseq k) : ℝ) : ℂ))
          atTop
          (nhds (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j * (H (i.1 + j.1) : ℂ))) :=
      tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ =>
          tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (by simpa [Nat.add_assoc] using hlim (i.1 + j.1)))
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have hev : ∀ᶠ k in atTop,
        (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1 + 1) * mseq k) : ℝ) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1 + 1) * mseq k) : ℝ) : ℂ)).re := by
      filter_upwards [hβ, hm1, hM2, hhor (K + 1)] with k hβk hm1k hkM2 hkM
      let r : ℕ := mseq k / 2
      let τk : Fin (K + 1) → ℕ := fun j => j.1 * mseq k + r
      by_cases hpar : mseq k % 2 = 0
      · have hstep_even : mseq k = 2 * r := by dsimp [r]; omega
        have hτk : ∀ j : Fin (K + 1), τk j ≤ Mseq k := fun j => by
          have hj : j.1 ≤ K := Nat.le_of_lt_succ j.2
          have hmul : j.1 * mseq k + r ≤ (K + 1) * mseq k := by
            calc j.1 * mseq k + r ≤ K * mseq k + r :=
                by have := Nat.mul_le_mul_right (mseq k) hj; omega
              _ ≤ K * mseq k + mseq k := by omega
              _ = (K + 1) * mseq k := by ring
          exact le_trans hmul hkM
        have hhk := sliceConnectedCorrelator_hankel_sampled_complex_nonneg
          (heven k) (βseq k) (hO k) (hO_cont k) τk hτk c
        have hfactor :
            (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                star (c i) * c j *
                  ((Zseq k *
                    sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      ((i.1 + j.1 + 1) * mseq k) : ℝ) : ℂ)) =
              (Zseq k : ℂ) *
                (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                  star (c i) * c j *
                    (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      (τk i + τk j) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : (i.1 + j.1 + 1) * mseq k = τk i + τk j := by
            dsimp [τk]; rw [hstep_even]; ring
          rw [hadd]; push_cast; ring
        rw [hfactor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg (hZ k) hhk.2⟩
      · have hstep_odd : mseq k = 2 * r + 1 := by dsimp [r]; omega
        have hτk : ∀ j : Fin (K + 1), τk j + 1 ≤ Mseq k := fun j => by
          have hj : j.1 ≤ K := Nat.le_of_lt_succ j.2
          have hmul : j.1 * mseq k + r + 1 ≤ (K + 1) * mseq k := by
            calc j.1 * mseq k + r + 1 ≤ K * mseq k + (r + 1) :=
                by have := Nat.mul_le_mul_right (mseq k) hj; omega
              _ ≤ K * mseq k + mseq k := by omega
              _ = (K + 1) * mseq k := by ring
          exact le_trans hmul hkM
        have hhk := sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
          (heven k) hkM2 hβk (hO k) (hO_gauge k) (hO_cont k) τk hτk c
        have hfactor :
            (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                star (c i) * c j *
                  ((Zseq k *
                    sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      ((i.1 + j.1 + 1) * mseq k) : ℝ) : ℂ)) =
              (Zseq k : ℂ) *
                (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                  star (c i) * c j *
                    (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                      (τk i + τk j + 1) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : (i.1 + j.1 + 1) * mseq k = τk i + τk j + 1 := by
            dsimp [τk]; rw [hstep_odd]; ring
          rw [hadd]; push_cast; ring
        rw [hfactor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg (hZ k) hhk.2⟩
    exact ⟨tendsto_nhds_unique him_lim
      (tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.1.symm)),
      ge_of_tendsto hre_lim (hev.mono fun _ hk => hk.2)⟩
  have hh1 : ∀ (K : ℕ) (c : Fin (K + 1) → ℂ),
      (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (H (i.1 + j.1 + 1) : ℂ)).im = 0 ∧
        0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (H (i.1 + j.1 + 1) : ℂ)).re := by
    intro K c
    have hsum_lim :
        Tendsto
          (fun k =>
            ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
              star (c i) * c j *
                ((Zseq k *
                  sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                    ((i.1 + j.1 + 2) * mseq k) : ℝ) : ℂ))
          atTop
          (nhds (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j * (H (i.1 + j.1 + 1) : ℂ))) :=
      tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ =>
          tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (by simpa [show i.1 + j.1 + 1 + 1 = i.1 + j.1 + 2 by omega] using
              hlim (i.1 + j.1 + 1)))
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have hev : ∀ᶠ k in atTop,
        (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1 + 2) * mseq k) : ℝ) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            star (c i) * c j *
              ((Zseq k *
                sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                  ((i.1 + j.1 + 2) * mseq k) : ℝ) : ℂ)).re := by
      filter_upwards [hhor (K + 1)] with k hkM
      let τk : Fin (K + 1) → ℕ := fun j => (j.1 + 1) * mseq k
      have hτk : ∀ j : Fin (K + 1), τk j ≤ Mseq k := fun j =>
        le_trans (Nat.mul_le_mul_right (mseq k) (Nat.succ_le_succ (Nat.le_of_lt_succ j.2))) hkM
      have hhk := sliceConnectedCorrelator_hankel_sampled_complex_nonneg
        (heven k) (βseq k) (hO k) (hO_cont k) τk hτk c
      have hfactor :
          (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
              star (c i) * c j *
                ((Zseq k *
                  sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                    ((i.1 + j.1 + 2) * mseq k) : ℝ) : ℂ)) =
            (Zseq k : ℂ) *
              (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
                star (c i) * c j *
                  (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k)
                    (τk i + τk j) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : (i.1 + j.1 + 2) * mseq k = τk i + τk j := by dsimp [τk]; ring
        rw [hadd]; push_cast; ring
      rw [hfactor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
        mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact ⟨rfl, mul_nonneg (hZ k) hhk.2⟩
    exact ⟨tendsto_nhds_unique him_lim
      (tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.1.symm)),
      ge_of_tendsto hre_lim (hev.mono fun _ hk => hk.2)⟩
  exact ⟨hh0, hh1⟩

/-- **UV-Safe Positive-Time-Origin Continuum Mass-Gap Bridge (`H(n) = lim C_k((n + 1) m_k) / C_k(m_k)`)**:
Avoids the 4D `t = 0` UV contact-term singularity (`C_k(0) / C_k(m_k) → +∞`) completely by starting
the renormalized continuum correlator at positive physical time `δ > 0`:
`H(n) := lim_{k → ∞} C_k((n + 1) * m_k) / C_k(m_k)` (`n ≥ 0`, never requiring `C_k(0) / C_k(m_k)` to
converge finitely). Whenever `C_k(0) / C_k(m_k)` grows sub-exponentially relative to the half-torus
time horizon (`(m_k * ln(C_k(0) / C_k(m_k))) / M_k → 0`, satisfied e.g. for any polynomial UV
divergence `C_k(0) / C_k(m_k) ≲ a_k^{-Δ}` once `M_k a_k / ln(1 / a_k) → ∞`), `H` satisfies `H 0 = 1`,
full Stieltjes double-Hankel reflection positivity, `Antitone H`, unit-prefactor exponential decay
`0 ≤ H n ≤ exp(-m_phys * n δ)`, and (whenever `0 < H 1`) strict positivity `0 < H n` for all `n`
together with two-sided effective-mass convergence to `m_gap ≥ m_phys > 0`. -/
theorem continuum_positiveTimeOrigin_massGap_of_blockTransferContraction
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ m_phys : ℝ} (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hm : 0 < m_phys)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq ℓseq : ℕ → ℕ) (hℓ : ∀ k, 1 ≤ ℓseq k)
    (qseq : ℕ → ℝ) (hq_pos : ∀ k, 0 < qseq k)
    (hhor_blk : ∀ B : ℕ, ∀ᶠ k in atTop, B * (mseq k + ℓseq k) ≤ Mseq k)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hden_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hblk : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) (qseq k))
    (hrate : ∀ᶠ k in atTop,
      m_phys ≤ (-Real.log (qseq k)) /
        ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
    {H : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto
        (fun k =>
          sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) ((n + 1) * mseq k) /
          sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))
        atTop (nhds (H n))) :
    H 0 = 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ, 0 ≤ H n ∧ H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (0 < H 1 →
        (∀ n : ℕ, 0 < H n) ∧
        (∀ n : ℕ,
          Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n ∧
            H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          m_phys ≤ m_gap ∧
            m_gap ≤ continuumEffectiveMass δ H 0 ∧
            Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap))) := by
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have ha_lt1 : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < 1 :=
      (Metric.tendsto_nhds.mp ha_zero 1 zero_lt_one).mono fun k hk => by
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    have hev := (hphys_vol μ).eventually_ge_atTop (B : ℝ)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((hβ_top.eventually_gt_atTop 0).and (ha_lt1.and hev))
    refine ⟨K₀, fun k hk => ?_⟩
    rcases hK₀ k hk with ⟨_, ha1, hvol⟩
    have hLr : (B : ℝ) ≤ (Lseq k μ : ℝ) := by
      calc (B : ℝ) ≤ (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := hvol
        _ ≤ (Lseq k μ : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (Nat.cast_nonneg _)
        _ = (Lseq k μ : ℝ) := mul_one _
    exact_mod_cast hLr
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    rw [heven k] at hk; omega
  have hβ_nn : ∀ᶠ k in atTop, 0 ≤ βseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun _ h => le_of_lt h
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [Metric.tendsto_nhds.mp hmesh (δ / 2) (half_pos hδ)] with k hk
    rw [Real.dist_eq] at hk
    have hgt : 0 < (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have := abs_lt.mp hk; linarith
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    simp [hm0] at hgt
  have hq_lt1 : ∀ᶠ k in atTop, qseq k < 1 := by
    filter_upwards [hβ_top.eventually_gt_atTop 0, hrate] with k hβk hratek
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hℓ_pos : (0 : ℝ) < (ℓseq k : ℝ) := Nat.cast_pos.mpr (by have := hℓ k; omega)
    have hlog_pos : 0 < -Real.log (qseq k) := by
      have h1 := (le_div_iff₀ (mul_pos hℓ_pos ha_pos)).mp hratek
      nlinarith [mul_pos hℓ_pos ha_pos]
    by_contra hge1
    have h1 : 1 ≤ qseq k := le_of_not_gt hge1
    have : 0 ≤ Real.log (qseq k) := Real.log_nonneg h1
    linarith
  have hH0_eq : H 0 = 1 := by
    have hev0 : ∀ᶠ k in atTop,
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) ((0 + 1) * mseq k) /
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k) = 1 :=
      hden_pos.mono fun k hk => by rw [Nat.zero_add, Nat.one_mul, div_self (ne_of_gt hk)]
    exact tendsto_nhds_unique (hlim 0) (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  let Zseq : ℕ → ℝ := fun k =>
    max 0 (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))⁻¹
  have hZ_nn : ∀ k, 0 ≤ Zseq k := fun _ => le_max_left _ _
  have hlimZ : ∀ n : ℕ,
      Tendsto
        (fun k =>
          Zseq k * sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) ((n + 1) * mseq k))
        atTop (nhds (H n)) := by
    intro n
    refine (hlim n).congr' ?_
    filter_upwards [hden_pos] with k hk
    dsimp only [Zseq]
    rw [max_eq_right (inv_nonneg.mpr (le_of_lt hk)), inv_mul_eq_div]
  have hhor_m : ∀ B : ℕ, ∀ᶠ k in atTop, B * mseq k ≤ Mseq k := fun B =>
    (hhor_blk B).mono fun k hk => le_trans (Nat.mul_le_mul_left B (Nat.le_add_right _ _)) hk
  have hst : IsStieltjesHankelPositiveCorrelator H :=
    continuum_positiveTimeOrigin_stieltjesHankelPositive
      Lseq Mseq heven βseq Zseq hβ_nn hZ_nn mseq hm1 hM2 hhor_m Oseq hO hO_gauge hO_cont hlimZ
  have hle_H0 : ∀ n : ℕ, H n ≤ H 0 := fun n => by
    rw [hH0_eq]
    refine le_of_tendsto (hlim n) ?_
    filter_upwards [hM2, hβ_nn, hden_pos, hhor_m (n + 1)] with k hkM2 hβk hdenk hkM
    have hanti_k := sliceConnectedCorrelator_unit_antitone
      (heven k) hkM2 hβk (hO k) (hO_gauge k) (hO_cont k)
      (show mseq k ≤ (n + 1) * mseq k by exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) hkM
    exact (div_le_one hdenk).mpr hanti_k
  rcases hst.isContinuumOSCorrelator hle_H0 with ⟨hOS, hanti⟩
  -- Squeeze the sub-horizon UV contact term `(m_k * ln(C_k(0) / C_k(m_k))) / ((M_k / ℓ_k) * ℓ_k - m_k) → 0`
  let uvRem : ℕ → ℝ := fun k =>
    ((mseq k : ℝ) * Real.log
      (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))) /
      (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ)
  have huv_rem_zero : Tendsto uvRem atTop (nhds 0) := by
    have h2zero : Tendsto
        (fun k => 2 * (((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))) /
          (Mseq k : ℝ)))
        atTop (nhds 0) := by
      simpa using huv_log.const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2zero ?_ ?_
    · filter_upwards [hM2, hβ_nn, hden_pos, hhor_blk 2] with k hkM2 hβk hdenk hk2
      have h0_ge := sliceConnectedCorrelator_unit_antitone
        (heven k) hkM2 hβk (hO k) (hO_gauge k) (hO_cont k)
        (Nat.zero_le (mseq k)) (by omega)
      have hlog_nn : 0 ≤ Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k)) :=
        Real.log_nonneg ((one_le_div hdenk).mpr h0_ge)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn) (Nat.cast_nonneg _)
    · filter_upwards [hM2, hβ_nn, hden_pos, hhor_blk 2] with k hkM2 hβk hdenk hk2
      have hℓ1 := hℓ k
      have hmod_lt : Mseq k % ℓseq k < ℓseq k := Nat.mod_lt (Mseq k) (by omega)
      have hdiv_eq : (Mseq k / ℓseq k) * ℓseq k + Mseq k % ℓseq k = Mseq k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (Mseq k) (ℓseq k)
      have hD_bound : Mseq k ≤ 2 * ((Mseq k / ℓseq k) * ℓseq k - mseq k) := by omega
      have hD_pos : 1 ≤ (Mseq k / ℓseq k) * ℓseq k - mseq k := by omega
      have h0_ge := sliceConnectedCorrelator_unit_antitone
        (heven k) hkM2 hβk (hO k) (hO_gauge k) (hO_cont k)
        (Nat.zero_le (mseq k)) (by omega)
      have hnum_nn : 0 ≤ (mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k)) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hdenk).mpr h0_ge))
      have hMr_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hDr_pos : (0 : ℝ) < (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr hD_pos
      have hDr_ge : (Mseq k : ℝ) / 2 ≤ (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ) := by
        have hcast : (Mseq k : ℝ) ≤ 2 * (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ) := by
          exact_mod_cast hD_bound
        linarith
      dsimp only [uvRem]
      have hdiv_le :
          ((mseq k : ℝ) * Real.log
            (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
              sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))) /
            (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ) ≤
          ((mseq k : ℝ) * Real.log
            (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
              sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))) /
            ((Mseq k : ℝ) / 2) :=
        div_le_div_of_nonneg_left hnum_nn (half_pos hMr_pos) hDr_ge
      refine le_trans hdiv_le (le_of_eq ?_)
      ring
  have hexp_bd : ∀ n : ℕ, 0 ≤ H n ∧ H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    have hnn_n : 0 ≤ H n := by
      refine ge_of_tendsto (hlim n) ?_
      filter_upwards [hM2, hβ_nn, hden_pos] with k hkM2 hβk hdenk
      exact div_nonneg
        (sliceConnectedCorrelator_nonneg_all_times (heven k) hkM2 hβk
          (hO k) (hO_gauge k) (hO_cont k) ((n + 1) * mseq k))
        (le_of_lt hdenk)
    refine ⟨hnn_n, ?_⟩
    have hrhs_lim :
        Tendsto
          (fun k =>
            Real.exp
              ((-m_phys * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
                  uvRem k) * (n : ℝ)))
          atTop
          (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have hexp_arg :
          Tendsto
            (fun k =>
              (-m_phys * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
                  uvRem k) * (n : ℝ))
            atTop
            (nhds ((-m_phys * δ + 0) * (n : ℝ))) :=
        (((tendsto_const_nhds.mul hmesh).add huv_rem_zero).mul tendsto_const_nhds)
      have harg_eq : (-m_phys * δ + 0) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by ring
      rw [harg_eq] at hexp_arg
      exact Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
    refine le_of_tendsto_of_tendsto (hlim n) hrhs_lim ?_
    filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hm1, hden_pos, hq_lt1,
      hblk, hrate, hhor_blk (n + 2)] with k hkM2 hβk hm1k hdenk hqk1 hblkk hratek hhor_n
    have hℓ1 := hℓ k
    have hmod_lt : Mseq k % ℓseq k < ℓseq k := Nat.mod_lt (Mseq k) (by omega)
    have hdiv_eq : (Mseq k / ℓseq k) * ℓseq k + Mseq k % ℓseq k = Mseq k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (Mseq k) (ℓseq k)
    have hnm_K : (n + 1) * mseq k ≤ (Mseq k / ℓseq k) * ℓseq k := by
      have : (n + 1) * mseq k + ℓseq k ≤ (n + 2) * (mseq k + ℓseq k) := by
        calc (n + 1) * mseq k + ℓseq k
            ≤ (n + 1) * (mseq k + ℓseq k) + (mseq k + ℓseq k) := by
              have := Nat.mul_le_mul_left (n + 1) (Nat.le_add_right (mseq k) (ℓseq k))
              omega
          _ = (n + 2) * (mseq k + ℓseq k) := by ring
      omega
    have hm_lt_K : mseq k < (Mseq k / ℓseq k) * ℓseq k := by
      have : 2 * mseq k + ℓseq k ≤ (n + 2) * (mseq k + ℓseq k) := by
        have h2 : 2 ≤ n + 2 := by omega
        calc 2 * mseq k + ℓseq k ≤ 2 * (mseq k + ℓseq k) := by omega
          _ ≤ (n + 2) * (mseq k + ℓseq k) := Nat.mul_le_mul_right _ h2
      omega
    have hpt := (sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction
      (heven k) hkM2 hℓ1 hm1k (le_of_lt hβk) (hq_pos k) (le_of_lt hqk1) hblkk
      (hO k) (hO_gauge k) (hO_cont k) hdenk hnm_K hm_lt_K).2
    refine le_trans hpt (Real.exp_le_exp.mpr ?_)
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hℓr_pos : (0 : ℝ) < (ℓseq k : ℝ) := Nat.cast_pos.mpr hℓ1
    have hma_le :
        m_phys * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          (-Real.log (qseq k)) / (ℓseq k : ℝ) := by
      have h1 := (le_div_iff₀ (mul_pos hℓr_pos ha_pos)).mp hratek
      rw [le_div_iff₀ hℓr_pos]
      linarith
    have hmn_nn : 0 ≤ (mseq k : ℝ) * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hma_le hmn_nn
    dsimp only [uvRem]
    linarith
  refine ⟨hH0_eq, hst, hOS, hanti, hexp_bd, fun hH1_pos => ?_⟩
  have hexp_H0 : ∀ n : ℕ, H n ≤ H 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n; rw [hH0_eq, one_mul]; exact (hexp_bd n).2
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS hδ hexp_H0 hH1_pos with
    ⟨hpos_all, htwo, _, hgap⟩
  have htwo1 : ∀ n : ℕ,
      Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n ∧
        H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    rcases htwo n with ⟨hl, hu⟩
    rw [hH0_eq, one_mul] at hl hu
    exact ⟨hl, hu⟩
  exact ⟨hpos_all, htwo1, hgap⟩

/-- **UV-Safe Positive-Time-Origin `S₃`-Symmetric Spatial Plaquette Continuum Bridge
(Unconditional Finite-Torus Denominator Positivity)**:
Instantiates `continuum_positiveTimeOrigin_massGap_of_blockTransferContraction` on the `S₃`-symmetric
spatial plaquette `zeroSliceCubicScalarPlaquette`, discharging `0 < C_{P_cubic, k}(m_k)`
unconditionally via `zeroSliceCubicScalarPlaquette_correlator_pos` (`LinkReflectionPositivity`)
while avoiding any `n = 0` (`C_k(0) / C_k(m_k)`) convergence hypothesis. -/
theorem continuum_positiveTimeOrigin_cubicPlaquette_massGap
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ m_phys : ℝ} (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hm : 0 < m_phys)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq ℓseq : ℕ → ℕ) (hℓ : ∀ k, 1 ≤ ℓseq k)
    (qseq : ℕ → ℝ) (hq_pos : ∀ k, 0 < qseq k)
    (hhor_blk : ∀ B : ℕ, ∀ᶠ k in atTop, B * (mseq k + ℓseq k) ≤ Mseq k)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hblk : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) (qseq k))
    (hrate : ∀ᶠ k in atTop,
      m_phys ≤ (-Real.log (qseq k)) /
        ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
    {H : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto
        (fun k =>
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) ((n + 1) * mseq k) /
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))
        atTop (nhds (H n))) :
    (∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)) ∧
      H 0 = 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ, 0 ≤ H n ∧ H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (0 < H 1 →
        (∀ n : ℕ, 0 < H n) ∧
        (∀ n : ℕ,
          Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n ∧
            H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          m_phys ≤ m_gap ∧
            m_gap ≤ continuumEffectiveMass δ H 0 ∧
            Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap))) := by
  have hN1 : 1 ≤ N := by omega
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have ha_lt1 : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < 1 :=
      (Metric.tendsto_nhds.mp ha_zero 1 zero_lt_one).mono fun k hk => by
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    have hev := (hphys_vol μ).eventually_ge_atTop (B : ℝ)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((hβ_top.eventually_gt_atTop 0).and (ha_lt1.and hev))
    refine ⟨K₀, fun k hk => ?_⟩
    rcases hK₀ k hk with ⟨_, ha1, hvol⟩
    have hLr : (B : ℝ) ≤ (Lseq k μ : ℝ) := by
      calc (B : ℝ) ≤ (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := hvol
        _ ≤ (Lseq k μ : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (Nat.cast_nonneg _)
        _ = (Lseq k μ : ℝ) := mul_one _
    exact_mod_cast hLr
  have hden_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
    have hL2 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ :=
      Filter.eventually_all.mpr fun μ => (hL_top μ).eventually_ge_atTop 2
    have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
      filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
      rw [heven k] at hk; omega
    filter_upwards [hM2, hL2, hβ_top.eventually_gt_atTop 0] with k hkM2 hkL2 hβk
    exact zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) (mseq k)
  exact ⟨hden_pos,
    continuum_positiveTimeOrigin_massGap_of_blockTransferContraction
      hN1 hΛ hδ hm Lseq Mseq heven βseq hβ_top hphys_vol mseq ℓseq hℓ qseq hq_pos hhor_blk hmesh
      (fun k => zeroSliceCubicScalarPlaquette (xseq k))
      (fun k => isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
      (fun k g U => zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k) g U)
      (fun k => continuous_zeroSliceCubicScalarPlaquette (xseq k))
      hden_pos huv_log hblk hrate hlim⟩

/-- **UV-Safe Positive-Time-Origin Continuum Mass-Gap Bridge from Two-Region Gauge-Invariant Slab
Covariance Decay (`2 ≤ ℓ_k`)**:
Combines the direct multiscale slab collapse and Elitzur pure-gauge zero-mode annihilation
(`hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance`, `CenterNeutralClusterGap`) with
`continuum_positiveTimeOrigin_cubicPlaquette_massGap`: for any physical block thickness `2 ≤ ℓ_k`,
the continuum mass-gap bridge requires **only** two-region `L²` covariance decay of globally `SU(N)`
gauge-invariant observables across a buffer slab of thickness `ℓ_k - 1`—free of both single-slice
iteration and pure-gauge flat directions, and immune to `t = 0` UV contact divergences. -/
theorem continuum_positiveTimeOrigin_cubicPlaquette_massGap_of_gaugeInvariantSlabCovariance
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ m_phys : ℝ} (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hm : 0 < m_phys)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq ℓseq : ℕ → ℕ) (hℓ2 : ∀ k, 2 ≤ ℓseq k)
    (qseq : ℕ → ℝ) (hq_pos : ∀ k, 0 < qseq k)
    (hhor_blk : ∀ B : ℕ, ∀ᶠ k in atTop, B * (mseq k + ℓseq k) ≤ Mseq k)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hslab : ∀ᶠ k in atTop,
      HasGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k) (ℓseq k) (βseq k) (qseq k))
    (hrate : ∀ᶠ k in atTop,
      m_phys ≤ (-Real.log (qseq k)) /
        ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
    {H : ℕ → ℝ}
    (hlim : ∀ n : ℕ,
      Tendsto
        (fun k =>
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) ((n + 1) * mseq k) /
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))
        atTop (nhds (H n))) :
    (∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)) ∧
      H 0 = 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ, 0 ≤ H n ∧ H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
      (0 < H 1 →
        (∀ n : ℕ, 0 < H n) ∧
        (∀ n : ℕ,
          Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n ∧
            H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          m_phys ≤ m_gap ∧
            m_gap ≤ continuumEffectiveMass δ H 0 ∧
            Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap))) := by
  have hblk : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) (qseq k) :=
    hslab.mono fun k hk =>
      (hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance
        (heven k) (hℓ2 k) (βseq k) (qseq k)).mpr hk
  exact continuum_positiveTimeOrigin_cubicPlaquette_massGap
    hN hΛ hδ hm Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq ℓseq
    (fun k => le_trans (by decide : 1 ≤ 2) (hℓ2 k))
    qseq hq_pos hhor_blk hmesh huv_log hblk hrate hlim

/-! ## Section 9: Unconditional Subsequential Positive-Time Continuum Existence & Spatial-Volume-Uniform Fixed-Physical-Thickness (`ℓ = ⌈d_blk / a⌉`) Non-Collapsing Two-Sided Mass-Gap Bridge -/

/-- **Physical-Block-Thickness Asymptotic Scaling (`ℓ_k = ⌈d_blk / a(N, Λ_L, β_k)⌉`)**:
For every fixed physical block thickness `0 < d_blk` along any weak-coupling sequence `β_k → ∞`
(`N ≥ 1`, `0 < Λ_L`), `ℓ_k := Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (β_k))` eventually
satisfies `2 ≤ ℓ_k` and converges in physical units to `d_blk`:
`(ℓ_k : ℝ) * twoLoopLatticeSpacing N Λ_L (β_k) → d_blk`. -/
theorem tendsto_ceil_div_twoLoopLatticeSpacing_mul
    {N : ℕ} (hN : 1 ≤ N) {Λ_L d_blk : ℝ} (hΛ : 0 < Λ_L) (hd : 0 < d_blk)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop) :
    (∀ᶠ k in atTop, 2 ≤ Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) ∧
      Tendsto
        (fun k =>
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop (nhds d_blk) := by
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hℓ2 : ∀ᶠ k in atTop, 2 ≤ Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) := by
    have hev_lt : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < d_blk / 2 :=
      (Metric.tendsto_nhds.mp ha_zero (d_blk / 2) (half_pos hd)).mono fun k hk => by
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    filter_upwards [hβ_top.eventually_gt_atTop 0, hev_lt] with k hβk halt
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have h2_le_div : (2 : ℝ) ≤ d_blk / twoLoopLatticeSpacing N Λ_L (βseq k) := by
      rw [le_div_iff₀ ha_pos]; linarith
    have h2_le_ceil : (2 : ℝ) ≤ (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) : ℝ) :=
      le_trans h2_le_div (Nat.le_ceil _)
    exact_mod_cast h2_le_ceil
  have hupper : Tendsto (fun k => d_blk + twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds d_blk) := by
    simpa using tendsto_const_nhds.add ha_zero
  refine ⟨hℓ2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_⟩
  · filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hle := mul_le_mul_of_nonneg_right
      (Nat.le_ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (le_of_lt ha_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt ha_pos)] at hle
  · filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hdiv_nn : 0 ≤ d_blk / twoLoopLatticeSpacing N Λ_L (βseq k) :=
      div_nonneg (le_of_lt hd) (le_of_lt ha_pos)
    have hlt := le_of_lt (Nat.ceil_lt_add_one hdiv_nn)
    have hmul := mul_le_mul_of_nonneg_right hlt (le_of_lt ha_pos)
    rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt ha_pos), one_mul] at hmul

private theorem eventually_mul_le_Mseq_of_tendsto
    {N : ℕ} (hN : 1 ≤ N) {Λ_L : ℝ} (hΛ : 0 < Λ_L)
    (Lseq : ℕ → Fin 4 → ℕ) (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time :
      Tendsto (fun k => (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    {seq : ℕ → ℕ} {c : ℝ}
    (hseq : Tendsto (fun k => (seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds c))
    (B : ℕ) :
    ∀ᶠ k in atTop, B * seq k ≤ Mseq k := by
  have hseq_lt : ∀ᶠ k in atTop,
      (seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) < |c| + 1 :=
    (Metric.tendsto_nhds.mp hseq 1 zero_lt_one).mono fun k hk => by
      rw [Real.dist_eq] at hk
      have := abs_lt.mp hk
      have := le_abs_self c
      linarith
  have htime_ge : ∀ᶠ k in atTop,
      2 * ((B : ℝ) * (|c| + 1)) ≤
        (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
    hphys_time.eventually_ge_atTop (2 * ((B : ℝ) * (|c| + 1)))
  filter_upwards [hβ_top.eventually_gt_atTop 0, hseq_lt, htime_ge] with k hβk hslt htge
  have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
    twoLoopLatticeSpacing_pos hN hΛ hβk
  have hM_mul : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
      2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
    rw [heven k]; push_cast; ring
  rw [hM_mul] at htge
  have hB_mul : ((B : ℝ) * (seq k : ℝ)) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
      (B : ℝ) * (|c| + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_lt hslt) (Nat.cast_nonneg B)
  have hcmp : ((B * seq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
      (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    push_cast
    linarith
  have hle_r : ((B * seq k : ℕ) : ℝ) ≤ (Mseq k : ℝ) :=
    le_of_mul_le_mul_right hcmp ha_pos
  exact_mod_cast hle_r

/-- **Unconditional Subsequential Positive-Time Continuum Limit Existence for the `S₃`-Symmetric
Spatial Plaquette (`0 ≤ C_k((n + 1) m_k) / C_k(m_k) ≤ 1`)**:
Requires **zero `hlim` convergence assumption** and **zero block-contraction assumption**: along any
infinite-physical-4-volume weak-coupling lattice sequence (`β_k → ∞`, `L_k(μ) * a_k → ∞`,
`m_k * a_k → δ > 0`), 4D `SU(N)` link- and site-hyperplane OS reflection positivity forces
`0 < C_{P_cubic, k}(m_k)` and `0 ≤ C_{P_cubic, k}((n + 1) m_k) / C_{P_cubic, k}(m_k) ≤ 1`
eventually for every `n : ℕ`, so Tychonoff compactness of `[0, 1]^ℕ` extracts a strictly increasing
subsequence `φ : ℕ → ℕ` along which `H(n) = lim_{j → ∞} C_{φ(j)}((n + 1) m_{φ(j)}) / C_{φ(j)}(m_{φ(j)})`
exists simultaneously for all `n : ℕ` and satisfies `H 0 = 1`, `IsStieltjesHankelPositiveCorrelator H`,
`IsContinuumOSCorrelator H`, and `Antitone H`. -/
theorem exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ : ℝ} (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      (∀ n : ℕ, 0 ≤ H n ∧ H n ≤ 1) ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H := by
  have hN1 : 1 ≤ N := by omega
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have ha_lt1 : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < 1 :=
      (Metric.tendsto_nhds.mp ha_zero 1 zero_lt_one).mono fun k hk => by
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    have hev := (hphys_vol μ).eventually_ge_atTop (B : ℝ)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((hβ_top.eventually_gt_atTop 0).and (ha_lt1.and hev))
    refine ⟨K₀, fun k hk => ?_⟩
    rcases hK₀ k hk with ⟨_, ha1, hvol⟩
    have hLr : (B : ℝ) ≤ (Lseq k μ : ℝ) := by
      calc (B : ℝ) ≤ (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := hvol
        _ ≤ (Lseq k μ : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (Nat.cast_nonneg _)
        _ = (Lseq k μ : ℝ) := mul_one _
    exact_mod_cast hLr
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    rw [heven k] at hk; omega
  have hden_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
    have hL2 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ :=
      Filter.eventually_all.mpr fun μ => (hL_top μ).eventually_ge_atTop 2
    filter_upwards [hM2, hL2, hβ_top.eventually_gt_atTop 0] with k hkM2 hkL2 hβk
    exact zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) (mseq k)
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [Metric.tendsto_nhds.mp hmesh (δ / 2) (half_pos hδ)] with k hk
    rw [Real.dist_eq] at hk
    have hgt : 0 < (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have := abs_lt.mp hk; linarith
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    simp [hm0] at hgt
  have hhor_m : ∀ B : ℕ, ∀ᶠ k in atTop, B * mseq k ≤ Mseq k :=
    eventually_mul_le_Mseq_of_tendsto hN1 hΛ Lseq Mseq heven βseq hβ_top (hphys_vol 0) hmesh
  let raw : ℕ → ℕ → ℝ := fun k n =>
    sliceConnectedCorrelator N (Lseq k) (βseq k)
      (zeroSliceCubicScalarPlaquette (xseq k)) ((n + 1) * mseq k) /
    sliceConnectedCorrelator N (Lseq k) (βseq k)
      (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)
  let clampSeq : ℕ → (ℕ → ℝ) := fun k n => max 0 (min 1 (raw k n))
  let Kset : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ => Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hclamp_mem : ∀ k : ℕ, clampSeq k ∈ Kset := by
    intro k n _
    dsimp only [clampSeq]
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  obtain ⟨H, hH_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hclamp_mem
  have hclamp_pt : ∀ n : ℕ, Tendsto (fun j => clampSeq (φ j) n) atTop (nhds (H n)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hraw_in_01 : ∀ n : ℕ, ∀ᶠ k in atTop, 0 ≤ raw k n ∧ raw k n ≤ 1 := by
    intro n
    filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hden_pos, hhor_m (n + 1)]
      with k hkM2 hβk hdenk hkM
    dsimp only [raw]
    have hnn := sliceConnectedCorrelator_nonneg_all_times (N := N)
      (heven k) hkM2 (le_of_lt hβk)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
      (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
      (continuous_zeroSliceCubicScalarPlaquette (xseq k))
      ((n + 1) * mseq k)
    have hle := sliceConnectedCorrelator_unit_antitone (N := N)
      (heven k) hkM2 (le_of_lt hβk)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
      (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
      (continuous_zeroSliceCubicScalarPlaquette (xseq k))
      (Nat.le_mul_of_pos_left (mseq k) (Nat.succ_pos n)) hkM
    exact ⟨div_nonneg hnn (le_of_lt hdenk), (div_le_one hdenk).mpr hle⟩
  have hlim_raw : ∀ n : ℕ, Tendsto (fun j => raw (φ j) n) atTop (nhds (H n)) := by
    intro n
    refine (hclamp_pt n).congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually (hraw_in_01 n)] with j ⟨h0, h1⟩
    dsimp only [clampSeq]
    rw [min_eq_right h1, max_eq_right h0]
  have hH_01 : ∀ n : ℕ, 0 ≤ H n ∧ H n ≤ 1 := fun n => hH_mem n (Set.mem_univ n)
  have hH0_eq : H 0 = 1 := by
    have hev0 : ∀ᶠ j in atTop, raw (φ j) 0 = 1 :=
      (hφ_mono.tendsto_atTop.eventually hden_pos).mono fun j hj => by
        dsimp only [raw]; rw [Nat.zero_add, Nat.one_mul, div_self (ne_of_gt hj)]
    exact tendsto_nhds_unique (hlim_raw 0)
      (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  let Zsub : ℕ → ℝ := fun j =>
    max 0 (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
      (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))⁻¹
  have hlimZ : ∀ n : ℕ,
      Tendsto
        (fun j =>
          Zsub j * sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)))
        atTop (nhds (H n)) := by
    intro n
    refine (hlim_raw n).congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hden_pos] with j hj
    dsimp only [Zsub, raw]
    rw [max_eq_right (inv_nonneg.mpr (le_of_lt hj)), inv_mul_eq_div]
  have hst : IsStieltjesHankelPositiveCorrelator H :=
    continuum_positiveTimeOrigin_stieltjesHankelPositive
      (fun j => Lseq (φ j)) (fun j => Mseq (φ j)) (fun j => heven (φ j))
      (fun j => βseq (φ j)) Zsub
      (hφ_mono.tendsto_atTop.eventually ((hβ_top.eventually_gt_atTop 0).mono fun _ h => le_of_lt h))
      (fun _ => le_max_left _ _)
      (fun j => mseq (φ j))
      (hφ_mono.tendsto_atTop.eventually hm1)
      (hφ_mono.tendsto_atTop.eventually hM2)
      (fun B => hφ_mono.tendsto_atTop.eventually (hhor_m B))
      (fun j => zeroSliceCubicScalarPlaquette (xseq (φ j)))
      (fun j => isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq (φ j)))
      (fun j g U => zeroSliceCubicScalarPlaquette_gaugeTransform (xseq (φ j)) g U)
      (fun j => continuous_zeroSliceCubicScalarPlaquette (xseq (φ j)))
      hlimZ
  have hle_H0 : ∀ n : ℕ, H n ≤ H 0 := fun n => by rw [hH0_eq]; exact (hH_01 n).2
  rcases hst.isContinuumOSCorrelator hle_H0 with ⟨hOS, hanti⟩
  exact ⟨φ, H, hφ_mono, hlim_raw, hH0_eq, hH_01, hst, hOS, hanti⟩

/-- **Subsequential Positive-Time Continuum Mass-Gap Construction from Spatial-Volume-Uniform
Fixed-Physical-Thickness (`ℓ = ⌈d_blk / a⌉`) Centered Gauge-Invariant Slab Covariance Contraction
and Uniform Positive-Time Doubling (`c₀ * C_k(m_k) ≤ C_k(2 m_k)`)**:
Requires **zero `hlim` convergence assumption** and **zero ad hoc sequence rate assumption**:
1. Spatial-volume-uniform fixed-physical-thickness centered slab covariance contraction: at physical
   thickness `d_blk > 0` (`ℓ(β) = ⌈d_blk / a(N, Λ_L, β)⌉`), a single contraction constant
   `q₀ ∈ (0, 1)` holds uniformly across **all** 4D periodic tori `L'` (`L' 0 = 2 * M'`) with
   sufficiently large spatial sides `L_min ≤ L' 1, L' 2, L' 3`;
2. Sub-horizon UV log growth `(m_k * ln(C_k(0) / C_k(m_k))) / M_k → 0`;
3. Uniform positive-time doubling floor `c₀ * C_k(m_k) ≤ C_k(2 * m_k)` (`0 < c₀ ≤ 1`), ruling out
   infinite-mass collapse `H = 1_{n = 0}`.
Then there exists a strictly increasing subsequence `φ : ℕ → ℕ` and a non-collapsing positive-time
continuum correlator `H : ℕ → ℝ` satisfying `H 0 = 1`, `c₀ ≤ H 1`, full Stieltjes double-Hankel
reflection positivity, `0 < c₀ ^ n ≤ H n ≤ exp(-((-ln q₀) / d_blk) * (n * δ))` for all `n : ℕ`,
and a **two-sided finite positive continuum mass-gap sandwich**:
`0 < (-ln q₀) / d_blk ≤ m_gap ≤ (-ln c₀) / δ < +∞`. -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlab_and_doubling
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀) (_hc_le1 : c₀ ≤ 1)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hunif_slab : ∃ L_min : ℕ, ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, L_min ≤ L' i.succ) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, _, hst, hOS, hanti⟩ :=
    exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes
      hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have ha_lt1 : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < 1 :=
      (Metric.tendsto_nhds.mp ha_zero 1 zero_lt_one).mono fun k hk => by
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    have hev := (hphys_vol μ).eventually_ge_atTop (B : ℝ)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((hβ_top.eventually_gt_atTop 0).and (ha_lt1.and hev))
    refine ⟨K₀, fun k hk => ?_⟩
    rcases hK₀ k hk with ⟨_, ha1, hvol⟩
    have hLr : (B : ℝ) ≤ (Lseq k μ : ℝ) := by
      calc (B : ℝ) ≤ (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := hvol
        _ ≤ (Lseq k μ : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (Nat.cast_nonneg _)
        _ = (Lseq k μ : ℝ) := mul_one _
    exact_mod_cast hLr
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    rw [heven k] at hk; omega
  have hden_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
    have hL2 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ :=
      Filter.eventually_all.mpr fun μ => (hL_top μ).eventually_ge_atTop 2
    filter_upwards [hM2, hL2, hβ_top.eventually_gt_atTop 0] with k hkM2 hkL2 hβk
    exact zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) (mseq k)
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [Metric.tendsto_nhds.mp hmesh (δ / 2) (half_pos hδ)] with k hk
    rw [Real.dist_eq] at hk
    have hgt : 0 < (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have := abs_lt.mp hk; linarith
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    simp [hm0] at hgt
  -- Instantiate spatial-volume-uniform slab contraction on `Lseq k` once `L_min ≤ Lseq k i.succ`
  rcases hunif_slab with ⟨L_min, hslab_ev⟩
  have hblk_ev : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) q₀ := by
    have hL_min : ∀ᶠ k in atTop, ∀ i : Fin 3, L_min ≤ Lseq k i.succ :=
      Filter.eventually_all.mpr fun i => (hL_top i.succ).eventually_ge_atTop L_min
    filter_upwards [hslab_ev, hL_min, hℓ2_ev] with k hk_unif hk_Lmin hk_ℓ2
    have hcent := hk_unif (Lseq k) (Mseq k) (heven k) hk_Lmin
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      (heven k) hk_ℓ2 (βseq k) q₀).mpr hcent
  -- Automatic horizon divergence `B * (mseq k + ℓseq k) ≤ Mseq k` from `L_k(0) * a_k → ∞`
  have hhor_blk : ∀ B : ℕ, ∀ᶠ k in atTop, B * (mseq k + ℓseq k) ≤ Mseq k := by
    have hsum_phys : Tendsto
        (fun k => ((mseq k + ℓseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop (nhds (δ + d_blk)) := by
      have hrew : (fun k => ((mseq k + ℓseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) =
          fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) +
            (ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
        funext k; push_cast; ring
      rw [hrew]
      exact hmesh.add hℓ_phys
    exact eventually_mul_le_Mseq_of_tendsto hN1 hΛ Lseq Mseq heven βseq hβ_top (hphys_vol 0) hsum_phys
  -- Positive-time doubling lower bound `c₀ ≤ H 1`
  have hc0_le_H1 : c₀ ≤ H 1 := by
    refine ge_of_tendsto (hlim_sub 1) ?_
    have hev_c0 : ∀ᶠ k in atTop,
        c₀ ≤ sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) ((1 + 1) * mseq k) /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
      filter_upwards [hden_pos, hdoubling] with k hdenk hdoubk
      rw [show (1 + 1) * mseq k = 2 * mseq k by ring, le_div_iff₀ hdenk]
      exact hdoubk
    exact hφ_mono.tendsto_atTop.eventually hev_c0
  -- Sub-horizon UV contact remainder vanishes
  let uvRem : ℕ → ℝ := fun k =>
    ((mseq k : ℝ) * Real.log
      (sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
      (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ)
  have huv_rem_zero : Tendsto uvRem atTop (nhds 0) := by
    have h2zero : Tendsto
        (fun k => 2 * (((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ)))
        atTop (nhds 0) := by
      simpa using huv_log.const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2zero ?_ ?_
    · filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hden_pos, hhor_blk 2]
        with k hkM2 hβk hdenk hk2
      have h0_ge := sliceConnectedCorrelator_unit_antitone (N := N)
        (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        (Nat.zero_le (mseq k)) (by omega)
      exact div_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hdenk).mpr h0_ge)))
        (Nat.cast_nonneg _)
    · filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hden_pos, hℓ2_ev, hhor_blk 2]
        with k hkM2 hβk hdenk hkℓ2 hk2
      have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
      have hmod_lt : Mseq k % ℓseq k < ℓseq k := Nat.mod_lt (Mseq k) (by omega)
      have hdiv_eq : (Mseq k / ℓseq k) * ℓseq k + Mseq k % ℓseq k = Mseq k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (Mseq k) (ℓseq k)
      have hD_bound : Mseq k ≤ 2 * ((Mseq k / ℓseq k) * ℓseq k - mseq k) := by omega
      have hD_pos : 1 ≤ (Mseq k / ℓseq k) * ℓseq k - mseq k := by omega
      have h0_ge := sliceConnectedCorrelator_unit_antitone (N := N)
        (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        (Nat.zero_le (mseq k)) (by omega)
      have hnum_nn : 0 ≤ (mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hdenk).mpr h0_ge))
      have hMr_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hDr_ge : (Mseq k : ℝ) / 2 ≤ (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ) := by
        have hcast : (Mseq k : ℝ) ≤ 2 * (((Mseq k / ℓseq k) * ℓseq k - mseq k : ℕ) : ℝ) := by
          exact_mod_cast hD_bound
        linarith
      dsimp only [uvRem]
      have hdiv_le := div_le_div_of_nonneg_left hnum_nn (half_pos hMr_pos) hDr_ge
      refine le_trans hdiv_le (le_of_eq ?_)
      ring
  -- Sharp exponential upper bound `H n ≤ exp(-((-ln q₀) / d_blk) * (n * δ))`
  set m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_phys_pos : 0 < m_phys := by
    dsimp only [m_phys]
    have hlog_neg : Real.log q₀ < 0 := Real.log_neg hq_pos hq_lt1
    exact div_pos (by linarith) hd
  have hupper_H : ∀ n : ℕ, H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    have hratio_lim :
        Tendsto
          (fun k =>
            (-((-Real.log q₀) / (ℓseq k : ℝ)) * (mseq k : ℝ) + uvRem k) * (n : ℝ))
          atTop
          (nhds (-m_phys * ((n : ℝ) * δ))) := by
      have h1 :
          Tendsto
            (fun k =>
              (-(-Real.log q₀) *
                  (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                    ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) +
                uvRem k) * (n : ℝ))
            atTop
            (nhds ((-(-Real.log q₀) * (δ / d_blk) + 0) * (n : ℝ))) :=
        (((tendsto_const_nhds.mul (hmesh.div hℓ_phys (ne_of_gt hd))).add huv_rem_zero).mul
          tendsto_const_nhds)
      have harg_eq :
          (-(-Real.log q₀) * (δ / d_blk) + 0) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by
        dsimp only [m_phys]; ring
      rw [harg_eq] at h1
      refine h1.congr' ?_
      filter_upwards [hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hβk hkℓ2
      have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
      have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
        ne_of_gt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
      have hℓ_ne : (ℓseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ha_ne, hℓ_ne]
    have hexp_sub :
        Tendsto
          (fun j =>
            Real.exp
              ((-((-Real.log q₀) / (ℓseq (φ j) : ℝ)) * (mseq (φ j) : ℝ) +
                  uvRem (φ j)) * (n : ℝ)))
          atTop
          (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hratio_lim).comp hφ_mono.tendsto_atTop
    refine le_of_tendsto_of_tendsto (hlim_sub n) hexp_sub ?_
    have hev_pt : ∀ᶠ k in atTop,
        sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) ((n + 1) * mseq k) /
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        Real.exp
          ((-((-Real.log q₀) / (ℓseq k : ℝ)) * (mseq k : ℝ) + uvRem k) * (n : ℝ)) := by
      filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hm1, hden_pos,
        hℓ2_ev, hblk_ev, hhor_blk (n + 2)]
        with k hkM2 hβk hm1k hdenk hkℓ2 hblkk hhor_n
      have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
      have hmod_lt : Mseq k % ℓseq k < ℓseq k := Nat.mod_lt (Mseq k) (by omega)
      have hdiv_eq : (Mseq k / ℓseq k) * ℓseq k + Mseq k % ℓseq k = Mseq k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (Mseq k) (ℓseq k)
      have hnm_K : (n + 1) * mseq k ≤ (Mseq k / ℓseq k) * ℓseq k := by
        have : (n + 1) * mseq k + ℓseq k ≤ (n + 2) * (mseq k + ℓseq k) := by
          calc (n + 1) * mseq k + ℓseq k
              ≤ (n + 1) * (mseq k + ℓseq k) + (mseq k + ℓseq k) := by
                have := Nat.mul_le_mul_left (n + 1) (Nat.le_add_right (mseq k) (ℓseq k))
                omega
            _ = (n + 2) * (mseq k + ℓseq k) := by ring
        omega
      have hm_lt_K : mseq k < (Mseq k / ℓseq k) * ℓseq k := by
        have : 2 * mseq k + ℓseq k ≤ (n + 2) * (mseq k + ℓseq k) := by
          have h2 : 2 ≤ n + 2 := by omega
          calc 2 * mseq k + ℓseq k ≤ 2 * (mseq k + ℓseq k) := by omega
            _ ≤ (n + 2) * (mseq k + ℓseq k) := Nat.mul_le_mul_right _ h2
        omega
      exact (sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction
        (heven k) hkM2 (by omega : 1 ≤ ℓseq k) hm1k (le_of_lt hβk) hq_pos (le_of_lt hq_lt1) hblkk
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        hdenk hnm_K hm_lt_K).2
    exact hφ_mono.tendsto_atTop.eventually hev_pt
  -- Combine `c₀ ≤ H 1` with `continuumOSCorrelator_pos_and_twoSided_of_pos_one`
  have hH1_pos : 0 < H 1 := lt_of_lt_of_le hc_pos hc0_le_H1
  have hupper_H0 : ∀ n : ℕ, H n ≤ H 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n; rw [hH0_eq, one_mul]; exact hupper_H n
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS hδ hupper_H0 hH1_pos with
    ⟨_, htwo, _, ⟨m_gap, hm_gap_lb, hm_gap_ub0, hm_gap_lim⟩⟩
  have hmeff0_le : continuumEffectiveMass δ H 0 ≤ (-Real.log c₀) / δ := by
    unfold continuumEffectiveMass
    rw [Nat.zero_add, hH0_eq, div_one]
    have hlog_le : Real.log c₀ ≤ Real.log (H 1) := Real.log_le_log hc_pos hc0_le_H1
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)
  have hbounds_all : ∀ n : ℕ,
      0 < c₀ ^ n ∧
        c₀ ^ n ≤ H n ∧
        H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    have hc_pow_pos : 0 < c₀ ^ n := pow_pos hc_pos n
    have hlow_eff : Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n := by
      have h := (htwo n).1
      rwa [hH0_eq, one_mul] at h
    have hc_pow_eq : c₀ ^ n = Real.exp (-(((-Real.log c₀) / δ)) * ((n : ℝ) * δ)) := by
      conv_lhs => rw [← Real.exp_log hc_pos]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [ne_of_gt hδ]
    have hc_le_eff : c₀ ^ n ≤ Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) := by
      rw [hc_pow_eq]
      apply Real.exp_le_exp.mpr
      have hnδ_nn : 0 ≤ (n : ℝ) * δ := by positivity
      have hm := mul_le_mul_of_nonneg_right hmeff0_le hnδ_nn
      linarith
    exact ⟨hc_pow_pos, le_trans hc_le_eff hlow_eff, hupper_H n⟩
  exact ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, hc0_le_H1, hst, hOS, hanti, hbounds_all,
    ⟨m_gap, hm_phys_pos, hm_gap_lb, le_trans hm_gap_ub0 hmeff0_le, hm_gap_lim⟩⟩

/-- **Subsequential Positive-Time Continuum Mass-Gap Construction from Spatial-Volume-Uniform
Fixed-Physical-Thickness (`ℓ = ⌈d_blk / a⌉`) Interior-Slab Gauge-Invariant Conditional-Variance
Poincaré Floor (`(1 - q₀²) Var_β(h) ≤ 𝔼_β[(h - T_m h)²]`) and Uniform Positive-Time Doubling**: -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlabConditionalVarianceFloor_and_doubling
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀) (hc_le1 : c₀ ≤ 1)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hunif_floor : ∃ L_min : ℕ, ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, L_min ≤ L' i.succ) →
        HasGaugeInvariantSlabConditionalVarianceFloor N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  rcases (tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top) with ⟨hℓ2_ev, _⟩
  rcases hunif_floor with ⟨L_min, hfl_ev⟩
  have hunif_slab : ∃ L_min' : ℕ, ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, L_min' ≤ L' i.succ) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    refine ⟨L_min, ?_⟩
    filter_upwards [hfl_ev, hℓ2_ev] with k hk_fl hk_ℓ2
    intro L' _ M' heven' hLmin'
    have hblk := (hasBlockTransferContraction_iff_slabConditionalVarianceFloor
      heven' hk_ℓ2 (βseq k) q₀).mpr (hk_fl L' M' heven' hLmin')
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      heven' hk_ℓ2 (βseq k) q₀).mp hblk
  exact exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlab_and_doubling
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos hc_le1 Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq
    hmesh huv_log hunif_slab hdoubling

/-! ## Section 10: UV Contact-Term Horizon Discharge from Localized Mid-Plane Bounds and Macroscopic Physical-Volume (`a_k L'_i ≥ D_phys > 0`) Continuum Bridge -/

/-- **Quantitative UV Contact-Term Horizon Vanishing from Localized Mid-Plane Unit-Step Bounds**:
Combining `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one` (`(C_k(0))² ≤ e^{36β_k}
(2 + 768 N⁶ / β_k⁴) C_k(1)`) and unit-step OS log-convexity (`sliceConnectedCorrelator_ge_pow_unit_ratio`,
`C_k(0) / C_k(m_k) ≤ (C_k(0) / C_k(1))^{m_k}`) with any volume-uniform zero-time variance bound
`c_var * e^{-12 β_k} ≤ C_k(0)` (`c_var > 0`, supplied unconditionally in
`VolumeUniformClusterGap.zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform` with
`c_var = (1/9) haarTraceVariance N > 0`) proves that the purely geometric temporal-extent growth
schedule `((m_k : ℝ)² * β_k) / (M_k : ℝ) → 0` implies
`((m_k : ℝ) * log(C_k(0) / C_k(m_k))) / (M_k : ℝ) → 0`. -/
theorem tendsto_uvContactHorizon_zero_of_correlator_zero_ge
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ c_var : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hc_var : 0 < c_var)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hvar_lb : ∀ᶠ k in atTop,
      c_var * Real.exp (-12 * βseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) 0)
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0)) :
    Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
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
        (ha0.eventually (gt_mem_nhds zero_lt_one))] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hL2_all : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ := by
    have h0 := (hL_top 0).eventually_ge_atTop 2
    have h1 := (hL_top 1).eventually_ge_atTop 2
    have h2 := (hL_top 2).eventually_ge_atTop 2
    have h3 := (hL_top 3).eventually_ge_atTop 2
    filter_upwards [h0, h1, h2, h3] with k hk0 hk1 hk2 hk3 μ
    fin_cases μ
    · exact hk0
    · exact hk1
    · exact hk2
    · exact hk3
  have hM_top : Tendsto Mseq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(hL_top 0).eventually_ge_atTop (2 * B)] with k hk
    have he := heven k
    omega
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds hδ)] with k hkm
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    exact lt_irrefl 0 hkm
  have hm_le_M : ∀ᶠ k in atTop, mseq k ≤ Mseq k := by
    have h1 : Tendsto (fun k => (2 : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
        atTop (nhds (2 * δ)) := hmesh.const_mul 2
    filter_upwards [h1.eventually (gt_mem_nhds (by linarith : 2 * δ < 2 * δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * δ + 1),
      hβ_top.eventually_gt_atTop 0] with k hkm hkL hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0_eq : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    rw [hL0_eq] at hkL
    have hlt : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
        (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by linarith
    have hlt_r : (mseq k : ℝ) < (Mseq k : ℝ) :=
      lt_of_mul_lt_mul_right hlt (le_of_lt ha_pos)
    exact le_of_lt (Nat.cast_lt.mp hlt_r)
  let K_const : ℝ := max 1 ((2 + 768 * (N : ℝ) ^ 6) / c_var)
  have hK_ge1 : 1 ≤ K_const := le_max_left _ _
  have hK_pos : 0 < K_const := lt_of_lt_of_le zero_lt_one hK_ge1
  have hlogK_nn : 0 ≤ Real.log K_const := Real.log_nonneg hK_ge1
  let C_slope : ℝ := Real.log K_const + 48
  have hupper_tendsto :
      Tendsto (fun k => C_slope * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)))
        atTop (nhds 0) := by
    simpa only [mul_zero] using htemp_sched.const_mul C_slope
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [hM_top.eventually_ge_atTop 2, hL2_all,
      hβ_top.eventually_ge_atTop 1, hm1, hm_le_M]
      with k hkM2 hkL2 hβ1 hm1k hmMk
    have hβk : 0 < βseq k := lt_of_lt_of_le zero_lt_one hβ1
    let Ck : ℕ → ℝ :=
      sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceCubicScalarPlaquette (xseq k))
    have hCm_pos : 0 < Ck (mseq k) :=
      zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) (mseq k)
    have hCm_le_C0 : Ck (mseq k) ≤ Ck 0 :=
      sliceConnectedCorrelator_unit_antitone (N := N) (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        (Nat.zero_le _) hmMk
    have hrat_ge1 : 1 ≤ Ck 0 / Ck (mseq k) := (one_le_div hCm_pos).mpr hCm_le_C0
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hrat_ge1))
      (Nat.cast_nonneg _)
  · filter_upwards [hM_top.eventually_ge_atTop 2, hL2_all,
      hβ_top.eventually_ge_atTop 1, hm1, hm_le_M, hvar_lb]
      with k hkM2 hkL2 hβ1 hm1k hmMk hvar_k
    have hβk : 0 < βseq k := lt_of_lt_of_le zero_lt_one hβ1
    let Ck : ℕ → ℝ :=
      sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceCubicScalarPlaquette (xseq k))
    have hC0_pos : 0 < Ck 0 :=
      zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) 0
    have hC1_pos : 0 < Ck 1 :=
      zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) 1
    have hCm_pos : 0 < Ck (mseq k) :=
      zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) (mseq k)
    -- Step 1: `Ck 0 / Ck (mseq k) ≤ (Ck 0 / Ck 1) ^ (mseq k)` from unit-step OS log-convexity
    have hpow_lb : Ck 0 * (Ck 1 / Ck 0) ^ (mseq k) ≤ Ck (mseq k) :=
      sliceConnectedCorrelator_ge_pow_unit_ratio (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k)) hmMk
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
    -- Step 2: `Ck 0 / Ck 1 ≤ K_const * exp(48 * βseq k)` from localized mid-plane reflection series
    have hsq_1 : (Ck 0) ^ 2 ≤
        Real.exp (36 * βseq k) * (2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4) * Ck 1 :=
      zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one hN1 (heven k) hkM2 hβk (xseq k)
    have hβ4_ge1 : 1 ≤ (βseq k) ^ 4 := one_le_pow₀ hβ1
    have hpoly_le : 2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 ≤ 2 + 768 * (N : ℝ) ^ 6 := by
      have hd : 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 ≤ 768 * (N : ℝ) ^ 6 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hβ4_ge1
      linarith
    have hsq_2 : (Ck 0) ^ 2 ≤ Real.exp (36 * βseq k) * (2 + 768 * (N : ℝ) ^ 6) * Ck 1 :=
      le_trans hsq_1
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly_le (le_of_lt (Real.exp_pos _)))
          (le_of_lt hC1_pos))
    have hrat_1 : Ck 0 / Ck 1 ≤ (Real.exp (36 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) / Ck 0 := by
      rw [div_le_div_iff₀ hC1_pos hC0_pos]
      linarith [sq (Ck 0)]
    have hvar_pos : 0 < c_var * Real.exp (-12 * βseq k) := by positivity
    have hrat_2 : Ck 0 / Ck 1 ≤
        (Real.exp (36 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) /
          (c_var * Real.exp (-12 * βseq k)) :=
      le_trans hrat_1
        (div_le_div_of_nonneg_left (by positivity) hvar_pos hvar_k)
    have hrat_eq :
        (Real.exp (36 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) /
          (c_var * Real.exp (-12 * βseq k)) =
        ((2 + 768 * (N : ℝ) ^ 6) / c_var) * Real.exp (48 * βseq k) := by
      have hexp48 : Real.exp (48 * βseq k) =
          Real.exp (36 * βseq k) * Real.exp (12 * βseq k) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_inv : (Real.exp (-12 * βseq k))⁻¹ = Real.exp (12 * βseq k) := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [div_eq_mul_inv, mul_inv, hexp_inv, hexp48]
      ring
    rw [hrat_eq] at hrat_2
    have hrat_K : Ck 0 / Ck 1 ≤ K_const * Real.exp (48 * βseq k) :=
      le_trans hrat_2
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _)))
    have hlog_1 : Real.log (Ck 0 / Ck 1) ≤ C_slope * βseq k := by
      have h := Real.log_le_log (div_pos hC0_pos hC1_pos) hrat_K
      rw [Real.log_mul (ne_of_gt hK_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
      dsimp only [C_slope]
      nlinarith
    have hlog_total :
        (mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k)) ≤
          C_slope * ((mseq k : ℝ) ^ 2 * βseq k) := by
      have hm_nn : (0 : ℝ) ≤ (mseq k : ℝ) := Nat.cast_nonneg _
      have h1 : (mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k)) ≤
          (mseq k : ℝ) * ((mseq k : ℝ) * Real.log (Ck 0 / Ck 1)) :=
        mul_le_mul_of_nonneg_left hlog_m hm_nn
      have h2 : (mseq k : ℝ) * ((mseq k : ℝ) * Real.log (Ck 0 / Ck 1)) ≤
          (mseq k : ℝ) * ((mseq k : ℝ) * (C_slope * βseq k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_1 hm_nn) hm_nn
      linarith [show (mseq k : ℝ) * ((mseq k : ℝ) * (C_slope * βseq k)) =
        C_slope * ((mseq k : ℝ) ^ 2 * βseq k) by ring]
    calc
      ((mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k))) / (Mseq k : ℝ)
          ≤ (C_slope * ((mseq k : ℝ) ^ 2 * βseq k)) / (Mseq k : ℝ) :=
            div_le_div_of_nonneg_right hlog_total (Nat.cast_nonneg _)
      _ = C_slope * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)) :=
            mul_div_assoc _ _ _

/-- **Subsequential Positive-Time Continuum Mass-Gap Construction from 4D Macroscopic Physical-Spacetime
(`D_time ≤ M' a(β_k)`, `D_phys ≤ L'_i a(β_k)`) Fixed-Physical-Thickness (`ℓ_k = ⌈d_blk / a_k⌉`)
Centered Slab Covariance Contraction and Uniform Positive-Time Doubling**:
Requires uniform slab covariance contraction `q₀ ∈ (0, 1)` **only** across 4D periodic tori `L'`
with **both** macroscopic physical temporal half-period `D_time ≤ (M' : ℝ) * a(N, Λ_L, β_k)`
(`D_time > 0`, excluding short thermal tori `M' ≈ ℓ_k` of physical temporal circumference `≈ 2 d_blk`)
and macroscopic physical spatial width `D_phys ≤ (L' i.succ : ℝ) * a(N, Λ_L, β_k)` (`D_phys > 0`),
while covering every infinite-physical-4-volume scaling sequence `(L_k μ : ℝ) * a_k → +∞`. Note that
`m_gap` here is the fixed-step (`δ > 0`) continuum effective-mass limit in the single
`zeroSliceCubicScalarPlaquette` channel, distinct from the full all-sector Hamiltonian spectral gap
on `Ω^⊥` over `ℝ⁴`. -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_4d_slab : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  rcases (tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top) with
    ⟨hℓ2_raw, hℓa_lim⟩
  have hℓ2_ev : ∀ᶠ k in atTop, 2 ≤ ℓseq k := hℓ2_raw
  -- Unconditional subsequential compactness extraction
  rcases exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes
      hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh with
    ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, _, hst, hOS, hanti⟩
  -- Apply `hmacro_4d_slab` along the target sequence `Lseq k` (`M_k a_k ≥ D_time`, `L_k(i+1) a_k ≥ D_phys`)
  rcases hmacro_4d_slab with ⟨D_phys, D_time, _, _, hmacro_ev⟩
  have hDt_ev : ∀ᶠ k in atTop,
      D_time ≤ (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * D_time)] with k hk0
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    linarith
  have hD_ev : ∀ᶠ k in atTop,
      ∀ i : Fin 3, D_phys ≤ (Lseq k i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    have h1 := (hphys_vol 1).eventually_ge_atTop D_phys
    have h2 := (hphys_vol 2).eventually_ge_atTop D_phys
    have h3 := (hphys_vol 3).eventually_ge_atTop D_phys
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3 i
    fin_cases i
    · exact hk1
    · exact hk2
    · exact hk3
  have hblk_ev : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) q₀ := by
    filter_upwards [hmacro_ev, hDt_ev, hD_ev, hℓ2_ev] with k hk_macro hk_Dt hk_D hk_ℓ2
    have hcent := hk_macro (Lseq k) (Mseq k) (heven k) hk_Dt hk_D
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      (heven k) hk_ℓ2 (βseq k) q₀).mpr hcent
  have hhor_blk : ∀ B : ℕ, ∀ᶠ k in atTop, B * (mseq k + ℓseq k) ≤ Mseq k := by
    intro B
    have hsum_lim :
        Tendsto (fun k => (B : ℝ) * (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))))
          atTop (nhds ((B : ℝ) * (δ + d_blk))) :=
      (hmesh.add hℓa_lim).const_mul (B : ℝ)
    have h2_lim :
        Tendsto (fun k => (2 : ℝ) * ((B : ℝ) *
          (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))))
          atTop (nhds (2 * ((B : ℝ) * (δ + d_blk)))) :=
      hsum_lim.const_mul 2
    filter_upwards [
      h2_lim.eventually (gt_mem_nhds (by linarith :
        2 * ((B : ℝ) * (δ + d_blk)) < 2 * ((B : ℝ) * (δ + d_blk)) + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * ((B : ℝ) * (δ + d_blk)) + 1),
      hβ_top.eventually_gt_atTop 0] with k hk_lt hk_L0 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0_eq : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    rw [hL0_eq] at hk_L0
    have hprod_lt :
        ((B * (mseq k + ℓseq k) : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((B * (mseq k + ℓseq k) : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          (B : ℝ) * (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) := by
        push_cast; ring
      rw [hrew]; linarith
    have hlt_r : ((B * (mseq k + ℓseq k) : ℕ) : ℝ) < (Mseq k : ℝ) :=
      lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)
    exact le_of_lt (Nat.cast_lt.mp hlt_r)
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        (ha0.eventually (gt_mem_nhds zero_lt_one))] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hL2_all : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ := by
    have h0 := (hL_top 0).eventually_ge_atTop 2
    have h1 := (hL_top 1).eventually_ge_atTop 2
    have h2 := (hL_top 2).eventually_ge_atTop 2
    have h3 := (hL_top 3).eventually_ge_atTop 2
    filter_upwards [h0, h1, h2, h3] with k hk0 hk1 hk2 hk3 μ
    fin_cases μ
    · exact hk0
    · exact hk1
    · exact hk2
    · exact hk3
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    have he := heven k
    omega
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds hδ)] with k hkm
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    exact lt_irrefl 0 hkm
  have hden_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
    filter_upwards [hM2, hL2_all, hβ_top.eventually_gt_atTop 0] with k hkM2 hkL2 hβk
    exact zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk
      (xseq k) (mseq k)
  set m_phys : ℝ := (-Real.log q₀) / d_blk
  have hq_log_pos : 0 < -Real.log q₀ := by
    have : Real.log q₀ < 0 := Real.log_neg hq_pos hq_lt1
    linarith
  have hm_phys_pos : 0 < m_phys := div_pos hq_log_pos hd
  -- Derive `H n ≤ exp(-m_phys * (n * δ))` directly along `φ`
  have hupper_H : ∀ n : ℕ, H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    let uvRem : ℕ → ℝ := fun k =>
      ((mseq k : ℝ) * Real.log
        (sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
        ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ)
    have huvRem_zero : Tendsto uvRem atTop (nhds 0) := by
      have hden_ratio :
          Tendsto
            (fun k => (Mseq k : ℝ) / ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ))
            atTop (nhds 1) := by
        have hinv_ratio :
            Tendsto
              (fun k => ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ) / (Mseq k : ℝ))
              atTop (nhds 1) := by
          have hsub0 :
              Tendsto (fun k => ((ℓseq k + mseq k : ℕ) : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
            have hnum_a :
                Tendsto
                  (fun k => ((ℓseq k + mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
                  atTop (nhds (d_blk + δ)) := by
              have h := hℓa_lim.add hmesh
              refine h.congr fun k => ?_
              push_cast; ring
            have hden_a :
                Tendsto (fun k => (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
                  atTop atTop := by
              have h2 := hphys_vol 0
              rw [Filter.tendsto_atTop] at h2 ⊢
              intro B
              filter_upwards [h2 (2 * B)] with k hk
              have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
                  2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
                rw [heven k]; push_cast; ring
              linarith
            have hquot0 :
                Tendsto
                  (fun k =>
                    (((ℓseq k + mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                      ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
                  atTop (nhds 0) :=
              hnum_a.div_atTop hden_a
            refine hquot0.congr' ?_
            filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
            have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
              ne_of_gt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
            exact mul_div_mul_right _ _ ha_ne
          have h1_sub :
              Tendsto (fun k => 1 - ((ℓseq k + mseq k : ℕ) : ℝ) / (Mseq k : ℝ))
                atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub hsub0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
          · filter_upwards [hM2, hℓ2_ev, hhor_blk 2] with k hkM2 hkℓ2 hhor2
            have hM_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hmod_lt : Mseq k % ℓseq k < ℓseq k := Nat.mod_lt (Mseq k) (by omega)
            have hdiv_eq : (Mseq k / ℓseq k) * ℓseq k + Mseq k % ℓseq k = Mseq k := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod (Mseq k) (ℓseq k)
            have hm_le_K : mseq k ≤ (Mseq k / ℓseq k) * ℓseq k := by omega
            have hge : Mseq k ≤ (((Mseq k / ℓseq k) * ℓseq k - mseq k) + (ℓseq k + mseq k)) := by
              omega
            have hge_r : (Mseq k : ℝ) - ((ℓseq k + mseq k : ℕ) : ℝ) ≤
                ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ) := by
              have hcast : (Mseq k : ℝ) ≤
                  ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ) +
                    ((ℓseq k + mseq k : ℕ) : ℝ) := by exact_mod_cast hge
              linarith
            calc
              1 - ((ℓseq k + mseq k : ℕ) : ℝ) / (Mseq k : ℝ)
                  = ((Mseq k : ℝ) - ((ℓseq k + mseq k : ℕ) : ℝ)) / (Mseq k : ℝ) := by
                    field_simp [ne_of_gt hM_pos]
              _ ≤ ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ) / (Mseq k : ℝ) :=
                    div_le_div_of_nonneg_right hge_r (le_of_lt hM_pos)
          · filter_upwards [hM2] with k hkM2
            have hM_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hle_nat : (Mseq k / ℓseq k) * ℓseq k - mseq k ≤ Mseq k :=
              le_trans (Nat.sub_le _ _) (Nat.div_mul_le_self _ _)
            have hle_r : ((((Mseq k / ℓseq k) * ℓseq k) - mseq k : ℕ) : ℝ) ≤ (Mseq k : ℝ) := by
              exact_mod_cast hle_nat
            exact (div_le_one hM_pos).mpr hle_r
        have hinv := hinv_ratio.inv₀ one_ne_zero
        simpa [inv_div, inv_one] using hinv
      have hprod := huv_log.mul hden_ratio
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hM2] with k hkM2
      have hM_ne : (Mseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [uvRem]
      field_simp [hM_ne]
    have hratio_lim :
        Tendsto
          (fun k =>
            ((-((-Real.log q₀) / (ℓseq k : ℝ)) * (mseq k : ℝ) + uvRem k) * (n : ℝ)))
          atTop
          (nhds (-m_phys * ((n : ℝ) * δ))) := by
      have hquot :
          Tendsto
            (fun k =>
              ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
            atTop (nhds (δ / d_blk)) :=
        hmesh.div hℓa_lim (ne_of_gt hd)
      have h1 :
          Tendsto
            (fun k =>
              ((-(-Real.log q₀) *
                (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                  ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))) + uvRem k) * (n : ℝ))
            atTop (nhds (((-(-Real.log q₀) * (δ / d_blk)) + 0) * (n : ℝ))) :=
        ((hquot.const_mul (-(-Real.log q₀))).add huvRem_zero).mul_const (n : ℝ)
      have harg_eq :
          ((-(-Real.log q₀) * (δ / d_blk)) + 0) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by
        dsimp only [m_phys]; ring
      rw [harg_eq] at h1
      refine h1.congr' ?_
      filter_upwards [hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hβk hkℓ2
      have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
        ne_of_gt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
      have hℓ_ne : (ℓseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ha_ne, hℓ_ne]
    have hexp_sub :
        Tendsto
          (fun j =>
            Real.exp
              ((-((-Real.log q₀) / (ℓseq (φ j) : ℝ)) * (mseq (φ j) : ℝ) +
                  uvRem (φ j)) * (n : ℝ)))
          atTop
          (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hratio_lim).comp hφ_mono.tendsto_atTop
    refine le_of_tendsto_of_tendsto (hlim_sub n) hexp_sub ?_
    have hev_pt : ∀ᶠ k in atTop,
        sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) ((n + 1) * mseq k) /
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        Real.exp
          ((-((-Real.log q₀) / (ℓseq k : ℝ)) * (mseq k : ℝ) + uvRem k) * (n : ℝ)) := by
      filter_upwards [hM2, hβ_top.eventually_gt_atTop 0, hm1, hden_pos,
        hℓ2_ev, hblk_ev, hhor_blk (n + 2)]
        with k hkM2 hβk hm1k hdenk hkℓ2 hblkk hhor_n
      have hmod_lt : Mseq k % ℓseq k < ℓseq k := Nat.mod_lt (Mseq k) (by omega)
      have hdiv_eq : (Mseq k / ℓseq k) * ℓseq k + Mseq k % ℓseq k = Mseq k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (Mseq k) (ℓseq k)
      have hnm_K : (n + 1) * mseq k ≤ (Mseq k / ℓseq k) * ℓseq k := by
        have : (n + 1) * mseq k + ℓseq k ≤ (n + 2) * (mseq k + ℓseq k) := by
          calc (n + 1) * mseq k + ℓseq k
              ≤ (n + 1) * (mseq k + ℓseq k) + (mseq k + ℓseq k) := by
                have := Nat.mul_le_mul_left (n + 1) (Nat.le_add_right (mseq k) (ℓseq k))
                omega
            _ = (n + 2) * (mseq k + ℓseq k) := by ring
        omega
      have hm_lt_K : mseq k < (Mseq k / ℓseq k) * ℓseq k := by
        have : 2 * mseq k + ℓseq k ≤ (n + 2) * (mseq k + ℓseq k) := by
          have h2 : 2 ≤ n + 2 := by omega
          calc 2 * mseq k + ℓseq k ≤ 2 * (mseq k + ℓseq k) := by omega
            _ ≤ (n + 2) * (mseq k + ℓseq k) := Nat.mul_le_mul_right _ h2
        omega
      exact (sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction
        (heven k) hkM2 (by omega : 1 ≤ ℓseq k) hm1k (le_of_lt hβk) hq_pos (le_of_lt hq_lt1) hblkk
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        hdenk hnm_K hm_lt_K).2
    exact hφ_mono.tendsto_atTop.eventually hev_pt
  -- Positive-time doubling `c₀ ≤ H 1`
  have hc0_le_H1 : c₀ ≤ H 1 := by
    refine ge_of_tendsto (hlim_sub 1) ?_
    have hev : ∀ᶠ k in atTop,
        c₀ ≤
          sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) ((1 + 1) * mseq k) /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
      filter_upwards [hdoubling, hden_pos] with k hdk hdenk
      rw [show (1 + 1) * mseq k = 2 * mseq k by ring, le_div_iff₀ hdenk]
      exact hdk
    exact hφ_mono.tendsto_atTop.eventually hev
  have hH1_pos : 0 < H 1 := lt_of_lt_of_le hc_pos hc0_le_H1
  have hupper_H0 : ∀ n : ℕ, H n ≤ H 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n; rw [hH0_eq, one_mul]; exact hupper_H n
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS hδ hupper_H0 hH1_pos with
    ⟨_, htwo, _, ⟨m_gap, hm_gap_lb, hm_gap_ub0, hm_gap_lim⟩⟩
  have hmeff0_le : continuumEffectiveMass δ H 0 ≤ (-Real.log c₀) / δ := by
    unfold continuumEffectiveMass
    rw [Nat.zero_add, hH0_eq, div_one]
    have hlog_le : Real.log c₀ ≤ Real.log (H 1) := Real.log_le_log hc_pos hc0_le_H1
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)
  have hbounds_all : ∀ n : ℕ,
      0 < c₀ ^ n ∧
        c₀ ^ n ≤ H n ∧
        H n ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    have hc_pow_pos : 0 < c₀ ^ n := pow_pos hc_pos n
    have hlow_eff : Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n := by
      have h := (htwo n).1
      rwa [hH0_eq, one_mul] at h
    have hc_pow_eq : c₀ ^ n = Real.exp (-(((-Real.log c₀) / δ)) * ((n : ℝ) * δ)) := by
      conv_lhs => rw [← Real.exp_log hc_pos]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [ne_of_gt hδ]
    have hc_le_eff : c₀ ^ n ≤ Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) := by
      rw [hc_pow_eq]
      apply Real.exp_le_exp.mpr
      have hnδ_nn : 0 ≤ (n : ℝ) * δ := by positivity
      have hm := mul_le_mul_of_nonneg_right hmeff0_le hnδ_nn
      linarith
    exact ⟨hc_pow_pos, le_trans hc_le_eff hlow_eff, hupper_H n⟩
  exact ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, hc0_le_H1, hst, hOS, hanti, hbounds_all,
    ⟨m_gap, hm_phys_pos, hm_gap_lb, le_trans hm_gap_ub0 hmeff0_le, hm_gap_lim⟩⟩

/-- **Spatial-Only Macroscopic Physical-Volume Specialization (`D_phys ≤ L'_i a(β_k)` for all `M'`)**:
Follows immediately from `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling`
by taking `D_time = 1`. -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_slab : ∃ D_phys : ℝ, 0 < D_phys ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  rcases hmacro_slab with ⟨D_phys, hD_pos, hmacro_ev⟩
  exact exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh huv_log
    ⟨D_phys, 1, hD_pos, zero_lt_one,
      hmacro_ev.mono fun _ hk L' _ M' hev _ hD => hk L' M' hev hD⟩
    hdoubling

/-- **Macroscopic Physical-Volume (`D_phys ≤ L'_i a(β_k)`) Fixed-Physical-Thickness Continuum
Mass-Gap Construction from Interior-Slab Conditional-Variance Poincaré Floor and Doubling**: -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_floor : ∃ D_phys : ℝ, 0 < D_phys ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasGaugeInvariantSlabConditionalVarianceFloor N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  rcases (tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top) with ⟨hℓ2_ev, _⟩
  rcases hmacro_floor with ⟨D_phys, hD_pos, hfl_ev⟩
  have hmacro_slab : ∃ D_phys' : ℝ, 0 < D_phys' ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, D_phys' ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    refine ⟨D_phys, hD_pos, ?_⟩
    filter_upwards [hfl_ev, hℓ2_ev] with k hk_fl hk_ℓ2
    intro L' _ M' heven' hD'
    have hblk := (hasBlockTransferContraction_iff_slabConditionalVarianceFloor
      heven' hk_ℓ2 (βseq k) q₀).mpr (hk_fl L' M' heven' hD')
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      heven' hk_ℓ2 (βseq k) q₀).mp hblk
  exact exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq
    hmesh huv_log hmacro_slab hdoubling

end TruthMines.YangMills4DMassGap
