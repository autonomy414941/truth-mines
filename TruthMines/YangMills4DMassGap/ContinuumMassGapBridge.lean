module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.CenterNeutralClusterGap
public import TruthMines.YangMills4DMassGap.LinkReflectionPositivity

/-!
# Two-Loop `SU(N)` Asymptotic-Freedom Lattice Spacing and All-Order Stieltjes–Hankel Continuum Correlator Calculus

Foundational continuum-scaling definitions and Stieltjes–Hankel positivity lemmas connecting 4D
`SU(N)` lattice correlators to physical Euclidean time steps under the two-loop asymptotic-freedom
spacing `twoLoopLatticeSpacing`:
1. Two-loop pure `SU(N)` lattice spacing `twoLoopLatticeSpacing N Λ_L β`, positivity, ultraviolet
   vanishing `a(β) → 0`, and macroscopic block-thickness scaling
   `tendsto_ceil_div_twoLoopLatticeSpacing_mul`;
2. All-order Hankel (`IsHankelPositiveCorrelator`) and Stieltjes double-Hankel
   (`IsStieltjesHankelPositiveCorrelator`) positivity, three-point log-convexity
   (`IsContinuumOSCorrelator`), monotone non-increasing effective mass `continuumEffectiveMass`,
   and the two-sided positive-time exponential mass-gap bracket
   `continuumOSCorrelator_pos_and_twoSided_of_pos_one`.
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


end TruthMines.YangMills4DMassGap
