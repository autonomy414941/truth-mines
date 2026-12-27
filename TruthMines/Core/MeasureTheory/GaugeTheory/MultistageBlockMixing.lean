module

public import Mathlib.Analysis.MeanInequalities
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath
public import TruthMines.Core.MeasureTheory.GaugeTheory.PerturbedWilsonBlockMixing
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer

/-!
# Multistage Finite-Volume Block-Mixing Quasi-Factorization, Two-Rim Obstruction, and Interval-Mesh Doubling Bridge

This module establishes three complementary foundational pillars for finite-volume block mixing
and compact-interval partition-doubling certificates in 4D `SU(N)` lattice gauge theory:

1. **Friedrichs Two-Projection Variance Quasi-Factorization & Shifted-Overlap Multistage Bootstrap**
   (cf. Cesi 2001, *Comm. Math. Phys.* 222, Lemma 2.1 & Theorem 2.3; Martinelli 1999,
   *Lectures on Glauber Dynamics for Discrete Spin Models*, Prop. 3.6):
   - `two_projection_sum_sq_le` and `two_projection_variance_quasifactorization`: for any
     `L²(μ)`-symmetric idempotent conditional projections `P_A, P_B` satisfying overlap correlation
     `|∫ (P_A f) (P_B f) ∂μ| ≤ ε √(∫ (P_A f)² ∂μ) √(∫ (P_B f)² ∂μ)` (`0 ≤ ε < 1`),
     `∫ f² ∂μ ≤ (1 / (1 - ε)) (∫ (f - P_A f)² ∂μ + ∫ (f - P_B f)² ∂μ)`.
   - `wilson_two_block_variance_quasifactorization`: concrete specialization to 4D `SU(N)`
     `wilsonMeasure N L β` and `blockHeatBath N β A`, `blockHeatBath N β B`.
   - `shifted_overlap_poincare_step` and `multistage_poincare_bootstrap`: averaging `m` shifted
     overlapping two-box decompositions with overlap multiplicity `r` propagates elementary-cell
     Poincaré constants with factor `((r / m) / (1 - ε))` per stage (`∏_{k < K} (1 + 1/m_k)/(1 - ε_k)`).

2. **Converse Two-Rim Symmetry-Breaking Lower Bound (Overlap-Independent Worst-Exterior Obstruction)**:
   - `projection_residual_le_of_fixed_target` and `two_projection_L2_lower_bound_of_separated_rims`:
     for any `φ_L` fixed by `P_B` (supported on left rim `A \ B`) and `φ_R` fixed by `P_A`
     (supported on right rim `B \ A`),
     `‖φ_L + φ_R‖₂ - 2 ‖φ_L - φ_R‖₂ ≤ ‖P_A (P_B (φ_L + φ_R))‖₂`, regardless of overlap width.
   - `measurePreserving_mean_zero_of_antisymm`, `blockHeatBath_two_rim_lower_bound`,
     `two_rim_ratio_ge_of_ordered_event`, and `boltzmann_disordered_prob_le`: when a
     measure-preserving symmetry `R` satisfies `φ_R = -φ_L ∘ R`, `∫ (φ_L + φ_R) ∂μ = 0` holds
     automatically, every uniform block-mixing contraction factor `θ` must satisfy
     `1 - 2 ‖φ_L - φ_R‖₂ / ‖φ_L + φ_R‖₂ ≤ θ`, and a domain-wall action barrier `Δ_wall > ε₀`
     suppresses disordered states exponentially (`≤ v₀⁻¹ exp(-β (Δ_wall - ε₀))`), forcing `θ → 1`
     analytically at large `β` regardless of overlap width.

3. **Closed-Interval `[β_lo, β_hi]` Monotonicity, Log-Convex Secant-Chord Cancellation & Adaptive Mesh Bridge**:
   - `plaquetteDefect_le_two`, `partitionFunction_antitone`, `partitionFunction_le_exp_mul_of_le`,
     and `partitionFunction_log_convex`: exact two-sided interval monotonicity and Hölder
     log-convexity of `Z_{N,L}(β)`.
   - `doublingDefect_le_cross_endpoints`, `doublingDefect_le_left_endpoint_exp`,
     `doublingDefect_le_secant_chord`, `adaptive_mesh_wilsonThermal_defect_le`, and
     `secant_chord_mesh_wilsonThermal_defect_le`: rigorous finite-mesh compact-interval certificates
     (including first-order bulk-volume cancellation via three-point log-convex secant-chord bounds)
     bridging adaptive-scale finite-torus checks across `[β_lo, β_hi]` into
     `(WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators
open WilsonTransfer

/-! ## Section 1: Two-Projection Variance Quasi-Factorization & Multistage Bootstrap -/

/-- **Friedrichs Two-Projection Sum-of-Squares Bound**:
If `P_A, P_B` satisfy `∫ f (P_A f) ∂μ = ∫ (P_A f)² ∂μ`, `∫ f (P_B f) ∂μ = ∫ (P_B f)² ∂μ`, and
`|∫ (P_A f) (P_B f) ∂μ| ≤ ε * √(∫ (P_A f)² ∂μ) * √(∫ (P_B f)² ∂μ)` with `0 ≤ ε`, then
`∫ (P_A f)² ∂μ + ∫ (P_B f)² ∂μ ≤ (1 + ε) * ∫ f² ∂μ`. -/
theorem two_projection_sum_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f u v : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (hu2 : Integrable (fun ω => u ω ^ 2) μ)
    (hv2 : Integrable (fun ω => v ω ^ 2) μ)
    (hfu_int : Integrable (fun ω => f ω * u ω) μ)
    (hfv_int : Integrable (fun ω => f ω * v ω) μ)
    (huv_int : Integrable (fun ω => u ω * v ω) μ)
    (hfu : ∫ ω, f ω * u ω ∂μ = ∫ ω, u ω ^ 2 ∂μ)
    (hfv : ∫ ω, f ω * v ω ∂μ = ∫ ω, v ω ^ 2 ∂μ)
    (hangle : |∫ ω, u ω * v ω ∂μ| ≤
      ε * Real.sqrt (∫ ω, u ω ^ 2 ∂μ) * Real.sqrt (∫ ω, v ω ^ 2 ∂μ)) :
    ∫ ω, u ω ^ 2 ∂μ + ∫ ω, v ω ^ 2 ∂μ ≤ (1 + ε) * ∫ ω, f ω ^ 2 ∂μ := by
  set F := ∫ ω, f ω ^ 2 ∂μ
  set U := ∫ ω, u ω ^ 2 ∂μ
  set V := ∫ ω, v ω ^ 2 ∂μ
  have hU_nn : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hV_nn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have h2uv : 2 * (∫ ω, u ω * v ω ∂μ) ≤ ε * (U + V) := by
    have h1 : ∫ ω, u ω * v ω ∂μ ≤ ε * Real.sqrt U * Real.sqrt V :=
      (le_abs_self _).trans hangle
    have hamgm : 2 * (Real.sqrt U * Real.sqrt V) ≤ U + V := by
      have hsq : 0 ≤ (Real.sqrt U - Real.sqrt V) ^ 2 := sq_nonneg _
      have hsu : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU_nn
      have hsv : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_nn
      linarith
    calc
      2 * (∫ ω, u ω * v ω ∂μ) ≤ 2 * (ε * Real.sqrt U * Real.sqrt V) := by linarith
      _ = ε * (2 * (Real.sqrt U * Real.sqrt V)) := by ring
      _ ≤ ε * (U + V) := mul_le_mul_of_nonneg_left hamgm hε
  have hcomb_int : Integrable (fun ω => ((1 + ε) * f ω - (u ω + v ω)) ^ 2) μ := by
    have hexp : (fun ω => ((1 + ε) * f ω - (u ω + v ω)) ^ 2) =
        fun ω => (1 + ε) ^ 2 * f ω ^ 2 - 2 * (1 + ε) * (f ω * u ω) -
          2 * (1 + ε) * (f ω * v ω) + u ω ^ 2 + v ω ^ 2 + 2 * (u ω * v ω) := by
      funext ω; ring
    rw [hexp]
    exact (((((hf2.const_mul _).sub (hfu_int.const_mul _)).sub
      (hfv_int.const_mul _)).add hu2).add hv2).add (huv_int.const_mul _)
  have hnn : 0 ≤ ∫ ω, ((1 + ε) * f ω - (u ω + v ω)) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp_int : ∫ ω, ((1 + ε) * f ω - (u ω + v ω)) ^ 2 ∂μ =
      (1 + ε) ^ 2 * F - 2 * (1 + ε) * U - 2 * (1 + ε) * V +
        U + V + 2 * (∫ ω, u ω * v ω ∂μ) := by
    have i1 : Integrable (fun ω => (1 + ε) ^ 2 * f ω ^ 2) μ := hf2.const_mul _
    have i2 : Integrable (fun ω => 2 * (1 + ε) * (f ω * u ω)) μ := hfu_int.const_mul _
    have i3 : Integrable (fun ω => 2 * (1 + ε) * (f ω * v ω)) μ := hfv_int.const_mul _
    have i6 : Integrable (fun ω => 2 * (u ω * v ω)) μ := huv_int.const_mul _
    have i12 : Integrable (fun ω => (1 + ε) ^ 2 * f ω ^ 2 - 2 * (1 + ε) * (f ω * u ω)) μ :=
      i1.sub i2
    have i123 : Integrable (fun ω =>
        (1 + ε) ^ 2 * f ω ^ 2 - 2 * (1 + ε) * (f ω * u ω) - 2 * (1 + ε) * (f ω * v ω)) μ :=
      i12.sub i3
    have i1234 : Integrable (fun ω =>
        (1 + ε) ^ 2 * f ω ^ 2 - 2 * (1 + ε) * (f ω * u ω) - 2 * (1 + ε) * (f ω * v ω) +
          u ω ^ 2) μ := i123.add hu2
    have i12345 : Integrable (fun ω =>
        (1 + ε) ^ 2 * f ω ^ 2 - 2 * (1 + ε) * (f ω * u ω) - 2 * (1 + ε) * (f ω * v ω) +
          u ω ^ 2 + v ω ^ 2) μ := i1234.add hv2
    have hfun : (fun ω => ((1 + ε) * f ω - (u ω + v ω)) ^ 2) =
        fun ω => ((1 + ε) ^ 2 * f ω ^ 2 - 2 * (1 + ε) * (f ω * u ω) -
          2 * (1 + ε) * (f ω * v ω) + u ω ^ 2 + v ω ^ 2) + 2 * (u ω * v ω) := by
      funext ω; ring
    rw [hfun, integral_add i12345 i6, integral_add i1234 hv2, integral_add i123 hu2,
      integral_sub i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hfu, hfv]
  rw [hexp_int] at hnn
  have h1e_pos : 0 < 1 + ε := by linarith
  have hmul : (1 + ε) * (U + V) ≤ (1 + ε) * ((1 + ε) * F) := by nlinarith
  exact le_of_mul_le_mul_left hmul h1e_pos

/-- **Two-Projection Variance Quasi-Factorization** (Cesi 2001, Lemma 2.1):
Under the hypotheses of `two_projection_sum_sq_le` with `0 ≤ ε < 1`,
`∫ f² ∂μ ≤ (1 / (1 - ε)) * (∫ (f - u)² ∂μ + ∫ (f - v)² ∂μ)`. -/
theorem two_projection_variance_quasifactorization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f u v : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (hu2 : Integrable (fun ω => u ω ^ 2) μ)
    (hv2 : Integrable (fun ω => v ω ^ 2) μ)
    (hfu_int : Integrable (fun ω => f ω * u ω) μ)
    (hfv_int : Integrable (fun ω => f ω * v ω) μ)
    (huv_int : Integrable (fun ω => u ω * v ω) μ)
    (hfu : ∫ ω, f ω * u ω ∂μ = ∫ ω, u ω ^ 2 ∂μ)
    (hfv : ∫ ω, f ω * v ω ∂μ = ∫ ω, v ω ^ 2 ∂μ)
    (hangle : |∫ ω, u ω * v ω ∂μ| ≤
      ε * Real.sqrt (∫ ω, u ω ^ 2 ∂μ) * Real.sqrt (∫ ω, v ω ^ 2 ∂μ)) :
    ∫ ω, f ω ^ 2 ∂μ ≤
      (1 / (1 - ε)) * (∫ ω, (f ω - u ω) ^ 2 ∂μ + ∫ ω, (f ω - v ω) ^ 2 ∂μ) := by
  have hsum := two_projection_sum_sq_le μ hε hf2 hu2 hv2 hfu_int hfv_int huv_int hfu hfv hangle
  have hpyth_u : ∫ ω, (f ω - u ω) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - ∫ ω, u ω ^ 2 ∂μ := by
    have i2 : Integrable (fun ω => 2 * (f ω * u ω)) μ := hfu_int.const_mul 2
    have i12 : Integrable (fun ω => f ω ^ 2 - 2 * (f ω * u ω)) μ := hf2.sub i2
    have hfun : (fun ω => (f ω - u ω) ^ 2) = fun ω => (f ω ^ 2 - 2 * (f ω * u ω)) + u ω ^ 2 := by
      funext ω; ring
    rw [hfun, integral_add i12 hu2, integral_sub hf2 i2, integral_const_mul, hfu]
    ring
  have hpyth_v : ∫ ω, (f ω - v ω) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - ∫ ω, v ω ^ 2 ∂μ := by
    have i2 : Integrable (fun ω => 2 * (f ω * v ω)) μ := hfv_int.const_mul 2
    have i12 : Integrable (fun ω => f ω ^ 2 - 2 * (f ω * v ω)) μ := hf2.sub i2
    have hfun : (fun ω => (f ω - v ω) ^ 2) = fun ω => (f ω ^ 2 - 2 * (f ω * v ω)) + v ω ^ 2 := by
      funext ω; ring
    rw [hfun, integral_add i12 hv2, integral_sub hf2 i2, integral_const_mul, hfv]
    ring
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
  rw [hpyth_u, hpyth_v, one_div_mul_eq_div, le_div_iff₀ h1m_pos]
  linarith

/-- **4D `SU(N)` Wilson Two-Block Variance Quasi-Factorization**:
For any two link blocks `A, B ⊆ E(Λ)` on `wilsonMeasure N L β`, if the composed block heat-bath
satisfies `∫ (Π_A (Π_B g))² ∂μ ≤ ε² ∫ g² ∂μ` (`0 ≤ ε < 1`) on all continuous gauge-invariant
mean-zero functions `g`, then every continuous gauge-invariant mean-zero observable `f` obeys
`∫ f² ∂μ ≤ (1 / (1 - ε)) * (∫ (f - Π_A f)² ∂μ + ∫ (f - Π_B f)² ∂μ)`. -/
theorem wilson_two_block_variance_quasifactorization
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (A B : Finset (Link4D L)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hmix : ∀ g : GaugeConfig N L → ℝ, Continuous g → IsGaugeInvariant g →
      ∫ U, g U ∂(wilsonMeasure N L β) = 0 →
      ∫ U, (blockHeatBath N β A (blockHeatBath N β B g) U) ^ 2 ∂(wilsonMeasure N L β) ≤
        ε ^ 2 * ∫ U, g U ^ 2 ∂(wilsonMeasure N L β))
    {f : GaugeConfig N L → ℝ} (hf_cont : Continuous f) (hf_gi : IsGaugeInvariant f)
    (hf_mean : ∫ U, f U ∂(wilsonMeasure N L β) = 0) :
    let μ := wilsonMeasure N L β
    ∫ U, f U ^ 2 ∂μ ≤
      (1 / (1 - ε)) *
        (∫ U, (f U - blockHeatBath N β A f U) ^ 2 ∂μ +
          ∫ U, (f U - blockHeatBath N β B f U) ^ 2 ∂μ) := by
  intro μ
  set u := blockHeatBath N β A f
  set v := blockHeatBath N β B f
  have hu_cont : Continuous u := continuous_blockHeatBath N β A hf_cont
  have hv_cont : Continuous v := continuous_blockHeatBath N β B hf_cont
  have hv_gi : IsGaugeInvariant v := hf_gi.blockHeatBath β B
  have hv_mean : ∫ U, v U ∂μ = 0 := by
    rw [integral_wilsonMeasure_blockHeatBath N β B hf_cont, hf_mean]
  have hint : ∀ h : GaugeConfig N L → ℝ, Continuous h → Integrable h μ := fun _ hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfu : ∫ U, f U * u U ∂μ = ∫ U, u U ^ 2 ∂μ := by
    have hsym := integral_wilsonMeasure_blockHeatBath_mul N β A hu_cont hf_cont
    have hidem : (fun U => blockHeatBath N β A u U * f U) = fun U => u U * f U := by
      funext U; rw [blockHeatBath_idem]
    rw [hidem] at hsym
    calc
      ∫ U, f U * u U ∂μ = ∫ U, u U * f U ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
      _ = ∫ U, u U * u U ∂μ := hsym
      _ = ∫ U, u U ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hfv : ∫ U, f U * v U ∂μ = ∫ U, v U ^ 2 ∂μ := by
    have hsym := integral_wilsonMeasure_blockHeatBath_mul N β B hv_cont hf_cont
    have hidem : (fun U => blockHeatBath N β B v U * f U) = fun U => v U * f U := by
      funext U; rw [blockHeatBath_idem]
    rw [hidem] at hsym
    calc
      ∫ U, f U * v U ∂μ = ∫ U, v U * f U ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
      _ = ∫ U, v U * v U ∂μ := hsym
      _ = ∫ U, v U ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hangle : |∫ U, u U * v U ∂μ| ≤
      ε * Real.sqrt (∫ U, u U ^ 2 ∂μ) * Real.sqrt (∫ U, v U ^ 2 ∂μ) := by
    have hidem_u : ∫ U, u U * v U ∂μ = ∫ U, u U * blockHeatBath N β A v U ∂μ := by
      have hs := integral_wilsonMeasure_blockHeatBath_mul N β A hu_cont hv_cont
      have hi : (fun U => blockHeatBath N β A u U * v U) = fun U => u U * v U := by
        funext U; rw [blockHeatBath_idem]
      rwa [hi] at hs
    rw [hidem_u]
    have hAv_cont : Continuous (blockHeatBath N β A v) := continuous_blockHeatBath N β A hv_cont
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ (hint _ (hu_cont.pow 2))
      (hint _ (hAv_cont.pow 2)) (hint _ (hu_cont.mul hAv_cont))
    have hAv_le : ∫ U, (blockHeatBath N β A v U) ^ 2 ∂μ ≤ ε ^ 2 * ∫ U, v U ^ 2 ∂μ := by
      have hraw := hmix v hv_cont hv_gi hv_mean
      have hidemB : blockHeatBath N β B v = v := funext (blockHeatBath_idem N β B f)
      rwa [hidemB] at hraw
    have hsqrt_le : Real.sqrt (∫ U, (blockHeatBath N β A v U) ^ 2 ∂μ) ≤
        ε * Real.sqrt (∫ U, v U ^ 2 ∂μ) := by
      calc
        Real.sqrt (∫ U, (blockHeatBath N β A v U) ^ 2 ∂μ)
            ≤ Real.sqrt (ε ^ 2 * ∫ U, v U ^ 2 ∂μ) := Real.sqrt_le_sqrt hAv_le
        _ = Real.sqrt (ε ^ 2) * Real.sqrt (∫ U, v U ^ 2 ∂μ) :=
            Real.sqrt_mul (sq_nonneg ε) _
        _ = ε * Real.sqrt (∫ U, v U ^ 2 ∂μ) := by rw [Real.sqrt_sq hε]
    calc
      |∫ U, u U * blockHeatBath N β A v U ∂μ|
          ≤ Real.sqrt (∫ U, u U ^ 2 ∂μ) *
              Real.sqrt (∫ U, (blockHeatBath N β A v U) ^ 2 ∂μ) := hcs
      _ ≤ Real.sqrt (∫ U, u U ^ 2 ∂μ) * (ε * Real.sqrt (∫ U, v U ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = ε * Real.sqrt (∫ U, u U ^ 2 ∂μ) * Real.sqrt (∫ U, v U ^ 2 ∂μ) := by ring
  exact two_projection_variance_quasifactorization μ hε hε1
    (hint _ (hf_cont.pow 2)) (hint _ (hu_cont.pow 2)) (hint _ (hv_cont.pow 2))
    (hint _ (hf_cont.mul hu_cont)) (hint _ (hf_cont.mul hv_cont)) (hint _ (hu_cont.mul hv_cont))
    hfu hfv hangle

/-- **Shifted-Overlap Poincaré Averaging Step** (Cesi 2001, Theorem 2.3 / Lu–Yau 1993):
Suppose a global variance quantity `V ≥ 0` satisfies `V ≤ (1 / (1 - ε)) * (VA j + VB j)` across
a nonempty finite family `J` of shifted overlapping two-box cuts (`0 ≤ ε < 1`), where each cut's
sub-box variances satisfy stage-`k` Poincaré inequalities
`VA j ≤ C_k * ∑ c ∈ CA j, E c` and `VB j ≤ C_k * ∑ c ∈ CB j, E c` (`C_k ≥ 0`, `E c ≥ 0`), and
every elementary cell `c ∈ C_all` is covered across `{CA j, CB j}_{j ∈ J}` with total multiplicity
at most `r` (e.g., `r = J.card + 1` when the `J.card` overlap strips are pairwise disjoint). Then
`V ≤ (((r : ℝ) / J.card) / (1 - ε)) * C_k * ∑ c ∈ C_all, E c`. -/
theorem shifted_overlap_poincare_step
    {ι κ : Type*} [DecidableEq κ] {J : Finset ι} (hJ : J.Nonempty)
    {C_all : Finset κ} {CA CB : ι → Finset κ}
    {V C_k ε : ℝ} {VA VB : ι → ℝ} {E : κ → ℝ}
    (hCk : 0 ≤ C_k) (hε1 : ε < 1) (hE : ∀ c ∈ C_all, 0 ≤ E c)
    (hCA_sub : ∀ j ∈ J, CA j ⊆ C_all) (hCB_sub : ∀ j ∈ J, CB j ⊆ C_all)
    (hqf : ∀ j ∈ J, V ≤ (1 / (1 - ε)) * (VA j + VB j))
    (hpoinA : ∀ j ∈ J, VA j ≤ C_k * ∑ c ∈ CA j, E c)
    (hpoinB : ∀ j ∈ J, VB j ≤ C_k * ∑ c ∈ CB j, E c)
    {r : ℕ}
    (hmult : ∀ c ∈ C_all,
      (J.filter fun j => c ∈ CA j).card + (J.filter fun j => c ∈ CB j).card ≤ r) :
    V ≤ (((r : ℝ) / (J.card : ℝ)) / (1 - ε)) * C_k * ∑ c ∈ C_all, E c := by
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hsum_V : (J.card : ℝ) * V ≤
      (1 / (1 - ε)) * C_k * ∑ j ∈ J, (∑ c ∈ CA j, E c + ∑ c ∈ CB j, E c) := by
    have hcard_mul : (J.card : ℝ) * V = ∑ _j ∈ J, V := by simp
    rw [hcard_mul]
    calc
      ∑ j ∈ J, V ≤ ∑ j ∈ J, (1 / (1 - ε)) * (VA j + VB j) :=
          Finset.sum_le_sum fun j hj => hqf j hj
      _ ≤ ∑ j ∈ J, (1 / (1 - ε)) * (C_k * ∑ c ∈ CA j, E c + C_k * ∑ c ∈ CB j, E c) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left
            (add_le_add (hpoinA j hj) (hpoinB j hj)) (one_div_nonneg.mpr h1m_pos.le)
      _ = (1 / (1 - ε)) * C_k * ∑ j ∈ J, (∑ c ∈ CA j, E c + ∑ c ∈ CB j, E c) := by
          rw [← Finset.mul_sum]
          have hpull : ∀ j ∈ J, C_k * ∑ c ∈ CA j, E c + C_k * ∑ c ∈ CB j, E c =
              C_k * (∑ c ∈ CA j, E c + ∑ c ∈ CB j, E c) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, mul_assoc]
  have hswapA : ∑ j ∈ J, ∑ c ∈ CA j, E c =
      ∑ c ∈ C_all, ((J.filter fun j => c ∈ CA j).card : ℝ) * E c := by
    have h1 : ∀ j ∈ J, ∑ c ∈ CA j, E c =
        ∑ c ∈ C_all, if c ∈ CA j then E c else 0 := by
      intro j hj
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hCA_sub j hj)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter]
    simp
  have hswapB : ∑ j ∈ J, ∑ c ∈ CB j, E c =
      ∑ c ∈ C_all, ((J.filter fun j => c ∈ CB j).card : ℝ) * E c := by
    have h1 : ∀ j ∈ J, ∑ c ∈ CB j, E c =
        ∑ c ∈ C_all, if c ∈ CB j then E c else 0 := by
      intro j hj
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hCB_sub j hj)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter]
    simp
  have hdouble_le : ∑ j ∈ J, (∑ c ∈ CA j, E c + ∑ c ∈ CB j, E c) ≤
      (r : ℝ) * ∑ c ∈ C_all, E c := by
    rw [Finset.sum_add_distrib, hswapA, hswapB, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← add_mul]
    have hcnt : ((J.filter fun j => c ∈ CA j).card : ℝ) +
        ((J.filter fun j => c ∈ CB j).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hmult c hc
    exact mul_le_mul_of_nonneg_right hcnt (hE c hc)
  have htot : (J.card : ℝ) * V ≤
      (1 / (1 - ε)) * C_k * ((r : ℝ) * ∑ c ∈ C_all, E c) :=
    hsum_V.trans (mul_le_mul_of_nonneg_left hdouble_le
      (mul_nonneg (one_div_nonneg.mpr h1m_pos.le) hCk))
  apply le_of_mul_le_mul_left _ hJ_pos
  calc
    (J.card : ℝ) * V ≤ (1 / (1 - ε)) * C_k * ((r : ℝ) * ∑ c ∈ C_all, E c) := htot
    _ = (J.card : ℝ) * ((((r : ℝ) / (J.card : ℝ)) / (1 - ε)) * C_k * ∑ c ∈ C_all, E c) := by
        field_simp [hJ_pos.ne', h1m_pos.ne']

/-- **Multistage Poincaré Constant Bootstrap Recursion**:
If a sequence of stage-`k` Poincaré constants `C : ℕ → ℝ` (`C k ≥ 0`) satisfies
`C (k + 1) ≤ ((1 + 1 / (m k : ℝ)) / (1 - ε k)) * C k` with `1 ≤ m k` and `ε k < 1` for all `k < K`,
then `C K ≤ C 0 * ∏ k ∈ Finset.range K, ((1 + 1 / (m k : ℝ)) / (1 - ε k))`. -/
theorem multistage_poincare_bootstrap
    {C ε : ℕ → ℝ} {m : ℕ → ℕ} {K : ℕ}
    (hC_nn : ∀ k ≤ K, 0 ≤ C k)
    (hm : ∀ k < K, 1 ≤ m k)
    (hε1 : ∀ k < K, ε k < 1)
    (hstep : ∀ k < K, C (k + 1) ≤ ((1 + 1 / (m k : ℝ)) / (1 - ε k)) * C k) :
    C K ≤ C 0 * ∏ k ∈ Finset.range K, ((1 + 1 / (m k : ℝ)) / (1 - ε k)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have ih' := ih (fun k hk => hC_nn k (Nat.le_succ_of_le hk))
      (fun k hk => hm k (Nat.lt_succ_of_lt hk))
      (fun k hk => hε1 k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hfac_nn : 0 ≤ (1 + 1 / (m K : ℝ)) / (1 - ε K) :=
      div_nonneg (by positivity) (sub_pos.mpr (hε1 K (Nat.lt_succ_self K))).le
    rw [Finset.prod_range_succ]
    calc
      C (K + 1) ≤ ((1 + 1 / (m K : ℝ)) / (1 - ε K)) * C K :=
          hstep K (Nat.lt_succ_self K)
      _ ≤ ((1 + 1 / (m K : ℝ)) / (1 - ε K)) *
            (C 0 * ∏ k ∈ Finset.range K, ((1 + 1 / (m k : ℝ)) / (1 - ε k))) :=
          mul_le_mul_of_nonneg_left ih' hfac_nn
      _ = C 0 * ((∏ k ∈ Finset.range K, ((1 + 1 / (m k : ℝ)) / (1 - ε k))) *
            ((1 + 1 / (m K : ℝ)) / (1 - ε K))) := by ring

/-! ## Section 2: Converse Two-Rim Symmetry-Breaking Lower Bound (Worst-Exterior Obstruction) -/

/-- **Orthogonal Projection Residual Minimization**:
If `P u` satisfies `∫ u * (P u) ∂μ = ∫ (P u)² ∂μ` and `∫ w * (P u) ∂μ = ∫ (P u) * w ∂μ`? More
directly, for an `L²(μ)`-orthogonal projection residual `u - p` satisfying
`∫ (u - p) * (p - w) ∂μ = 0` (which holds whenever `p = P u`, `P w = w`, and `P` is `L²(μ)`-symmetric
idempotent), `∫ (u - p)² ∂μ ≤ ∫ (u - w)² ∂μ`. -/
theorem projection_residual_le_of_orthog
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u p w : Ω → ℝ}
    (hup2 : Integrable (fun ω => (u ω - p ω) ^ 2) μ)
    (hpw2 : Integrable (fun ω => (p ω - w ω) ^ 2) μ)
    (hcross_int : Integrable (fun ω => (u ω - p ω) * (p ω - w ω)) μ)
    (horth : ∫ ω, (u ω - p ω) * (p ω - w ω) ∂μ = 0) :
    ∫ ω, (u ω - p ω) ^ 2 ∂μ ≤ ∫ ω, (u ω - w ω) ^ 2 ∂μ := by
  have ic2 : Integrable (fun ω => 2 * ((u ω - p ω) * (p ω - w ω))) μ := hcross_int.const_mul 2
  have i12 : Integrable (fun ω => (u ω - p ω) ^ 2 + 2 * ((u ω - p ω) * (p ω - w ω))) μ :=
    hup2.add ic2
  have hfun : (fun ω => (u ω - w ω) ^ 2) =
      fun ω => ((u ω - p ω) ^ 2 + 2 * ((u ω - p ω) * (p ω - w ω))) + (p ω - w ω) ^ 2 := by
    funext ω; ring
  rw [hfun, integral_add i12 hpw2, integral_add hup2 ic2, integral_const_mul, horth]
  have hpw_nn : 0 ≤ ∫ ω, (p ω - w ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- **Triangle Inequality in `L²(μ)` (`‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`)**: -/
theorem sqrt_integral_add_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (hg2 : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  set sf := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  set sg := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hsf_nn : 0 ≤ sf := Real.sqrt_nonneg _
  have hsg_nn : 0 ≤ sg := Real.sqrt_nonneg _
  have hf_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hg_nn : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hcs : ∫ ω, f ω * g ω ∂μ ≤ sf * sg :=
    (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt μ hf2 hg2 hfg)
  have hexp : ∫ ω, (f ω + g ω) ^ 2 ∂μ =
      ∫ ω, f ω ^ 2 ∂μ + 2 * (∫ ω, f ω * g ω ∂μ) + ∫ ω, g ω ^ 2 ∂μ := by
    have i2 : Integrable (fun ω => 2 * (f ω * g ω)) μ := hfg.const_mul 2
    have i12 : Integrable (fun ω => f ω ^ 2 + 2 * (f ω * g ω)) μ := hf2.add i2
    have hfun : (fun ω => (f ω + g ω) ^ 2) =
        fun ω => (f ω ^ 2 + 2 * (f ω * g ω)) + g ω ^ 2 := by
      funext ω; ring
    rw [hfun, integral_add i12 hg2, integral_add hf2 i2, integral_const_mul]
  have hsq_le : ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ (sf + sg) ^ 2 := by
    rw [hexp]
    have hsf2 : sf ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt hf_nn
    have hsg2 : sg ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt hg_nn
    linarith
  calc
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤ Real.sqrt ((sf + sg) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = sf + sg := Real.sqrt_sq (add_nonneg hsf_nn hsg_nn)

/-- **Measure-Preserving Antisymmetry Automatically Enforces Zero Mean**:
If `R : Ω → Ω` preserves `μ` and `φ_R ω = -φ_L (R ω)`, then `∫ (φ_L + φ_R) ∂μ = 0`. -/
theorem measurePreserving_mean_zero_of_antisymm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → Ω} (hR : MeasurePreserving R μ μ)
    {φ_L φ_R : Ω → ℝ} (hL_int : Integrable φ_L μ)
    (hanti : ∀ ω, φ_R ω = -φ_L (R ω)) :
    ∫ ω, (φ_L ω + φ_R ω) ∂μ = 0 := by
  have hR_eq : φ_R = fun ω => -φ_L (R ω) := funext hanti
  have hL_map : AEStronglyMeasurable φ_L (Measure.map R μ) := by
    rw [hR.map_eq]; exact hL_int.aestronglyMeasurable
  have hcomp_eq : ∫ ω, φ_L (R ω) ∂μ = ∫ ω, φ_L ω ∂μ := by
    calc
      ∫ ω, φ_L (R ω) ∂μ = ∫ y, φ_L y ∂(Measure.map R μ) :=
          (integral_map hR.aemeasurable hL_map).symm
      _ = ∫ y, φ_L y ∂μ := by rw [hR.map_eq]
  have hcomp_int : Integrable (fun ω => φ_L (R ω)) μ :=
    hR.integrable_comp_of_integrable hL_int
  have hR_int : Integrable φ_R μ := by
    rw [hR_eq]; exact hcomp_int.neg
  rw [integral_add hL_int hR_int, hR_eq, integral_neg, hcomp_eq]
  ring

/-- **Overlap-Independent Two-Rim `L²` Lower Bound for `blockHeatBath`**:
Let `A, B ⊆ E(Λ)` be arbitrary (possibly heavily overlapping) link blocks on `GaugeConfig N L`.
Suppose `φ_L` is independent of `B` (`∀ W U, φ_L (spliceConfig B W U) = φ_L U`, i.e., supported on
the left rim outside `B`) and `φ_R` is independent of `A` (`∀ W U, φ_R (spliceConfig A W U) = φ_R U`,
supported on the right rim outside `A`). Then for `h := φ_L + φ_R` and `μ := wilsonMeasure N L β`:
`√(∫ (φ_L + φ_R)² ∂μ) - 2 * √(∫ (φ_L - φ_R)² ∂μ) ≤ √(∫ (Π_A (Π_B h))² ∂μ)`.
Consequently, if `‖φ_L + φ_R‖₂ > 0` and `∫ (Π_A (Π_B h))² ∂μ ≤ θ² ∫ h² ∂μ` (`0 ≤ θ`), then
`1 - 2 * ‖φ_L - φ_R‖₂ / ‖φ_L + φ_R‖₂ ≤ θ`. -/
theorem blockHeatBath_two_rim_lower_bound
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (A B : Finset (Link4D L))
    {φ_L φ_R : GaugeConfig N L → ℝ}
    (hL_cont : Continuous φ_L) (hR_cont : Continuous φ_R)
    (hL_indepB : ∀ W U, φ_L (spliceConfig B W U) = φ_L U)
    (hR_indepA : ∀ W U, φ_R (spliceConfig A W U) = φ_R U) :
    let μ := wilsonMeasure N L β
    let h := fun U => φ_L U + φ_R U
    Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) -
        2 * Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) ≤
      Real.sqrt (∫ U, (blockHeatBath N β A (blockHeatBath N β B h) U) ^ 2 ∂μ) := by
  intro μ h
  have hint : ∀ g : GaugeConfig N L → ℝ, Continuous g → Integrable g μ := fun _ hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set pL := blockHeatBath N β A φ_L
  set pR := blockHeatBath N β B φ_R
  have hpL_cont : Continuous pL := continuous_blockHeatBath N β A hL_cont
  have hpR_cont : Continuous pR := continuous_blockHeatBath N β B hR_cont
  have hBL : blockHeatBath N β B φ_L = φ_L := funext (blockHeatBath_of_indep N β B hL_indepB)
  have hAR : blockHeatBath N β A φ_R = φ_R := funext (blockHeatBath_of_indep N β A hR_indepA)
  -- Step 1: residual bound `‖φ_L - Π_A φ_L‖₂ ≤ ‖φ_L - φ_R‖₂` since `Π_A φ_R = φ_R`
  have hres_L : Real.sqrt (∫ U, (φ_L U - pL U) ^ 2 ∂μ) ≤
      Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) := by
    refine Real.sqrt_le_sqrt (projection_residual_le_of_orthog μ
      (hint _ ((hL_cont.sub hpL_cont).pow 2))
      (hint _ ((hpL_cont.sub hR_cont).pow 2))
      (hint _ ((hL_cont.sub hpL_cont).mul (hpL_cont.sub hR_cont))) ?_)
    have hdiff_cont : Continuous (fun U => pL U - φ_R U) := hpL_cont.sub hR_cont
    have hfixed : blockHeatBath N β A (fun U => pL U - φ_R U) = fun U => pL U - φ_R U := by
      funext U
      rw [blockHeatBath_sub N β A hpL_cont hR_cont U, blockHeatBath_idem,
        congrFun hAR U]
    have hsym := integral_wilsonMeasure_blockHeatBath_mul N β A hL_cont hdiff_cont
    have hsym2 := integral_wilsonMeasure_blockHeatBath_mul N β A hpL_cont hdiff_cont
    rw [hfixed] at hsym hsym2
    have hidemL : (fun U => blockHeatBath N β A pL U * (pL U - φ_R U)) =
        fun U => pL U * (pL U - φ_R U) := by
      funext U; rw [blockHeatBath_idem]
    rw [hidemL] at hsym2
    have iL1 : Integrable (fun U => φ_L U * (pL U - φ_R U)) μ := hint _ (hL_cont.mul hdiff_cont)
    have iL2 : Integrable (fun U => pL U * (pL U - φ_R U)) μ := hint _ (hpL_cont.mul hdiff_cont)
    have hsub_eq : (fun U => (φ_L U - pL U) * (pL U - φ_R U)) =
        fun U => φ_L U * (pL U - φ_R U) - pL U * (pL U - φ_R U) := by
      funext U; ring
    rw [hsub_eq, integral_sub iL1 iL2, ← hsym, hsym2, sub_self]
  -- Step 2: residual bound `‖φ_R - Π_B φ_R‖₂ ≤ ‖φ_R - φ_L‖₂ = ‖φ_L - φ_R‖₂` since `Π_B φ_L = φ_L`
  have hres_R : Real.sqrt (∫ U, (φ_R U - pR U) ^ 2 ∂μ) ≤
      Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) := by
    have hsym_sq : ∫ U, (φ_R U - φ_L U) ^ 2 ∂μ = ∫ U, (φ_L U - φ_R U) ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    rw [← hsym_sq]
    refine Real.sqrt_le_sqrt (projection_residual_le_of_orthog μ
      (hint _ ((hR_cont.sub hpR_cont).pow 2))
      (hint _ ((hpR_cont.sub hL_cont).pow 2))
      (hint _ ((hR_cont.sub hpR_cont).mul (hpR_cont.sub hL_cont))) ?_)
    have hdiff_cont : Continuous (fun U => pR U - φ_L U) := hpR_cont.sub hL_cont
    have hfixed : blockHeatBath N β B (fun U => pR U - φ_L U) = fun U => pR U - φ_L U := by
      funext U
      rw [blockHeatBath_sub N β B hpR_cont hL_cont U, blockHeatBath_idem,
        congrFun hBL U]
    have hsym := integral_wilsonMeasure_blockHeatBath_mul N β B hR_cont hdiff_cont
    have hsym2 := integral_wilsonMeasure_blockHeatBath_mul N β B hpR_cont hdiff_cont
    rw [hfixed] at hsym hsym2
    have hidemR : (fun U => blockHeatBath N β B pR U * (pR U - φ_L U)) =
        fun U => pR U * (pR U - φ_L U) := by
      funext U; rw [blockHeatBath_idem]
    rw [hidemR] at hsym2
    have iR1 : Integrable (fun U => φ_R U * (pR U - φ_L U)) μ := hint _ (hR_cont.mul hdiff_cont)
    have iR2 : Integrable (fun U => pR U * (pR U - φ_L U)) μ := hint _ (hpR_cont.mul hdiff_cont)
    have hsub_eq : (fun U => (φ_R U - pR U) * (pR U - φ_L U)) =
        fun U => φ_R U * (pR U - φ_L U) - pR U * (pR U - φ_L U) := by
      funext U; ring
    rw [hsub_eq, integral_sub iR1 iR2, ← hsym, hsym2, sub_self]
  -- Step 3: decompose `h = Π_A (Π_B h) + (φ_L - Π_A φ_L) + Π_A (φ_R - Π_B φ_R)`
  set q := blockHeatBath N β A (blockHeatBath N β B h)
  set r₁ := fun U => φ_L U - pL U
  set r₂ := blockHeatBath N β A (fun U => φ_R U - pR U)
  have hq_cont : Continuous q :=
    continuous_blockHeatBath N β A (continuous_blockHeatBath N β B (hL_cont.add hR_cont))
  have hr₁_cont : Continuous r₁ := hL_cont.sub hpL_cont
  have hr₂_cont : Continuous r₂ := continuous_blockHeatBath N β A (hR_cont.sub hpR_cont)
  have hqr₁_cont : Continuous (fun U => q U + r₁ U) := hq_cont.add hr₁_cont
  have hdecomp : h = fun U => (q U + r₁ U) + r₂ U := by
    funext U
    have hBh : blockHeatBath N β B h = fun X => φ_L X + pR X := by
      funext X
      rw [blockHeatBath_add N β B hL_cont hR_cont X, congrFun hBL X]
    have hqU : q U = pL U + blockHeatBath N β A pR U := by
      dsimp only [q]
      rw [hBh, blockHeatBath_add N β A hL_cont hpR_cont U]
    have hr₂U : r₂ U = φ_R U - blockHeatBath N β A pR U := by
      dsimp only [r₂]
      rw [blockHeatBath_sub N β A hR_cont hpR_cont U, congrFun hAR U]
    dsimp only [h, r₁]
    rw [hqU, hr₂U]
    ring
  have hr₂_le : Real.sqrt (∫ U, r₂ U ^ 2 ∂μ) ≤ Real.sqrt (∫ U, (φ_R U - pR U) ^ 2 ∂μ) :=
    Real.sqrt_le_sqrt (integral_wilsonMeasure_sq_blockHeatBath_le N β A (hR_cont.sub hpR_cont))
  have htri1 := sqrt_integral_add_sq_le μ
    (hint _ (hqr₁_cont.pow 2)) (hint _ (hr₂_cont.pow 2))
    (hint _ (hqr₁_cont.mul hr₂_cont))
  have htri2 := sqrt_integral_add_sq_le μ
    (hint _ (hq_cont.pow 2)) (hint _ (hr₁_cont.pow 2)) (hint _ (hq_cont.mul hr₁_cont))
  have hh_le : Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) ≤
      Real.sqrt (∫ U, q U ^ 2 ∂μ) + Real.sqrt (∫ U, r₁ U ^ 2 ∂μ) +
        Real.sqrt (∫ U, r₂ U ^ 2 ∂μ) := by
    have heq : (fun U => (φ_L U + φ_R U) ^ 2) = fun U => ((q U + r₁ U) + r₂ U) ^ 2 := by
      funext U; exact congrArg (· ^ 2) (congrFun hdecomp U)
    rw [heq]
    linarith [htri1, htri2]
  linarith [hh_le, hres_L, hres_R, hr₂_le]

/-- Normalized ratio corollary of `blockHeatBath_two_rim_lower_bound`. -/
theorem blockHeatBath_contraction_ge_of_two_rim
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (A B : Finset (Link4D L))
    {φ_L φ_R : GaugeConfig N L → ℝ}
    (hL_cont : Continuous φ_L) (hR_cont : Continuous φ_R)
    (hL_indepB : ∀ W U, φ_L (spliceConfig B W U) = φ_L U)
    (hR_indepA : ∀ W U, φ_R (spliceConfig A W U) = φ_R U)
    (hpos : 0 < ∫ U, (φ_L U + φ_R U) ^ 2 ∂(wilsonMeasure N L β))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcontr : ∫ U,
        (blockHeatBath N β A (blockHeatBath N β B (fun X => φ_L X + φ_R X)) U) ^ 2
          ∂(wilsonMeasure N L β) ≤
      θ ^ 2 * ∫ U, (φ_L U + φ_R U) ^ 2 ∂(wilsonMeasure N L β)) :
    let μ := wilsonMeasure N L β
    1 - 2 * Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) /
          Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) ≤ θ := by
  intro μ
  have hlb := blockHeatBath_two_rim_lower_bound N β A B hL_cont hR_cont hL_indepB hR_indepA
  have hnorm_pos : 0 < Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) := Real.sqrt_pos.mpr hpos
  have hub : Real.sqrt (∫ U,
      (blockHeatBath N β A (blockHeatBath N β B (fun X => φ_L X + φ_R X)) U) ^ 2 ∂μ) ≤
      θ * Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) := by
    calc
      Real.sqrt (∫ U,
          (blockHeatBath N β A (blockHeatBath N β B (fun X => φ_L X + φ_R X)) U) ^ 2 ∂μ)
          ≤ Real.sqrt (θ ^ 2 * ∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) := Real.sqrt_le_sqrt hcontr
      _ = Real.sqrt (θ ^ 2) * Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) :=
          Real.sqrt_mul (sq_nonneg θ) _
      _ = θ * Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) := by rw [Real.sqrt_sq hθ]
  have hcomb : Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) -
      2 * Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) ≤
      θ * Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) := hlb.trans hub
  apply le_of_mul_le_mul_right _ hnorm_pos
  have hmul : (1 - 2 * Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) /
        Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ)) *
      Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) =
      Real.sqrt (∫ U, (φ_L U + φ_R U) ^ 2 ∂μ) -
        2 * Real.sqrt (∫ U, (φ_L U - φ_R U) ^ 2 ∂μ) := by
    field_simp [hnorm_pos.ne']
  linarith

/-! ### Section 2b: Analytic Two-Well / Peierls Barrier Lower Bound on Arbitrary Gibbs Measures -/

/-- **Analytic Two-Rim Ratio Lower Bound from an Ordered Two-Well Event**:
On any probability space `(Ω, μ)` (including conditional Dirichlet-exterior 4D `SU(N)` link laws
and `(SSB)` perturbed laws), let `φ_L, φ_R : Ω → ℝ` satisfy `|φ_L ω| ≤ 1` and `|φ_R ω| ≤ 1`.
Suppose on a measurable ordered two-well event `G ⊆ Ω`, the two rim observables agree up to `δ`
(`|φ_L ω - φ_R ω| ≤ δ`) with total magnitude `m₀ ≤ |φ_L ω + φ_R ω|` (`0 < m₀`), while the
disordered / domain-wall complement `Gᶜ` satisfies `(μ Gᶜ).toReal ≤ p_bad < 1`. Then:
1. `∫ (φ_L - φ_R)² ∂μ ≤ δ² + 4 * p_bad`,
2. `m₀² * (1 - p_bad) ≤ ∫ (φ_L + φ_R)² ∂μ` (in particular `0 < ∫ (φ_L + φ_R)² ∂μ`), and
3. `1 - 2 * √(δ² + 4 * p_bad) / (m₀ * √(1 - p_bad)) ≤
    1 - 2 * √(∫ (φ_L - φ_R)² ∂μ) / √(∫ (φ_L + φ_R)² ∂μ)`. -/
theorem two_rim_ratio_ge_of_ordered_event
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ_L φ_R : Ω → ℝ} {G : Set Ω} (hG : MeasurableSet G)
    {δ m₀ p_bad : ℝ} (hm₀ : 0 < m₀) (hp_lt : p_bad < 1)
    (hdiff_int : Integrable (fun ω => (φ_L ω - φ_R ω) ^ 2) μ)
    (hsum_int : Integrable (fun ω => (φ_L ω + φ_R ω) ^ 2) μ)
    (hL_bdd : ∀ ω, |φ_L ω| ≤ 1) (hR_bdd : ∀ ω, |φ_R ω| ≤ 1)
    (hord_diff : ∀ ω ∈ G, |φ_L ω - φ_R ω| ≤ δ)
    (hord_sum : ∀ ω ∈ G, m₀ ≤ |φ_L ω + φ_R ω|)
    (hbad_prob : (μ Gᶜ).toReal ≤ p_bad) :
    ∫ ω, (φ_L ω - φ_R ω) ^ 2 ∂μ ≤ δ ^ 2 + 4 * p_bad ∧
      m₀ ^ 2 * (1 - p_bad) ≤ ∫ ω, (φ_L ω + φ_R ω) ^ 2 ∂μ ∧
      1 - 2 * Real.sqrt (δ ^ 2 + 4 * p_bad) / (m₀ * Real.sqrt (1 - p_bad)) ≤
        1 - 2 * Real.sqrt (∫ ω, (φ_L ω - φ_R ω) ^ 2 ∂μ) /
              Real.sqrt (∫ ω, (φ_L ω + φ_R ω) ^ 2 ∂μ) := by
  have hind_bad_int : Integrable (Gᶜ.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hG.compl
  have hind_good_int : Integrable (G.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hG
  have hmaj_int : Integrable (fun ω => δ ^ 2 + 4 * Gᶜ.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const (δ ^ 2)).add (hind_bad_int.const_mul 4)
  have hdiff_pt : ∀ ω, (φ_L ω - φ_R ω) ^ 2 ≤
      δ ^ 2 + 4 * Gᶜ.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · have hnot : ω ∉ Gᶜ := fun hc => hc hω
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      have hab : |φ_L ω - φ_R ω| ≤ δ := hord_diff ω hω
      calc
        (φ_L ω - φ_R ω) ^ 2 = |φ_L ω - φ_R ω| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
    · rw [Set.indicator_of_mem hω, mul_one]
      have hab : |φ_L ω - φ_R ω| ≤ 2 := by
        calc
          |φ_L ω - φ_R ω| ≤ |φ_L ω| + |φ_R ω| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hL_bdd ω) (hR_bdd ω)
          _ = 2 := by norm_num
      have hsq4 : (φ_L ω - φ_R ω) ^ 2 ≤ 4 := by
        calc
          (φ_L ω - φ_R ω) ^ 2 = |φ_L ω - φ_R ω| ^ 2 := (sq_abs _).symm
          _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = 4 := by norm_num
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      linarith
  have hdiff_le : ∫ ω, (φ_L ω - φ_R ω) ^ 2 ∂μ ≤ δ ^ 2 + 4 * p_bad := by
    have h1 := integral_mono hdiff_int hmaj_int hdiff_pt
    have i4 : Integrable (fun ω => 4 * Gᶜ.indicator (fun _ => (1 : ℝ)) ω) μ :=
      hind_bad_int.const_mul 4
    rw [integral_add (integrable_const (δ ^ 2)) i4, integral_const, integral_const_mul,
      integral_indicator_const _ hG.compl] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at h1
    linarith
  have hsum_pt : ∀ ω, m₀ ^ 2 * G.indicator (fun _ => (1 : ℝ)) ω ≤ (φ_L ω + φ_R ω) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, mul_one]
      have hab : m₀ ≤ |φ_L ω + φ_R ω| := hord_sum ω hω
      calc
        m₀ ^ 2 ≤ |φ_L ω + φ_R ω| ^ 2 := pow_le_pow_left₀ hm₀.le hab 2
        _ = (φ_L ω + φ_R ω) ^ 2 := sq_abs _
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact sq_nonneg _
  have hprobG : 1 - p_bad ≤ (μ G).toReal := by
    have hcompl : (μ Gᶜ).toReal = 1 - (μ G).toReal := by
      rw [prob_compl_eq_one_sub hG, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    linarith
  have hsum_ge : m₀ ^ 2 * (1 - p_bad) ≤ ∫ ω, (φ_L ω + φ_R ω) ^ 2 ∂μ := by
    have h1 := integral_mono (hind_good_int.const_mul (m₀ ^ 2)) hsum_int hsum_pt
    rw [integral_const_mul, integral_indicator_const _ hG] at h1
    simp only [Measure.real, smul_eq_mul, mul_one] at h1
    exact (mul_le_mul_of_nonneg_left hprobG (sq_nonneg m₀)).trans h1
  have h1mp_pos : 0 < 1 - p_bad := sub_pos.mpr hp_lt
  have hden_lb_pos : 0 < m₀ * Real.sqrt (1 - p_bad) :=
    mul_pos hm₀ (Real.sqrt_pos.mpr h1mp_pos)
  have hden_ge : m₀ * Real.sqrt (1 - p_bad) ≤
      Real.sqrt (∫ ω, (φ_L ω + φ_R ω) ^ 2 ∂μ) := by
    calc
      m₀ * Real.sqrt (1 - p_bad)
          = Real.sqrt (m₀ ^ 2) * Real.sqrt (1 - p_bad) := by rw [Real.sqrt_sq hm₀.le]
      _ = Real.sqrt (m₀ ^ 2 * (1 - p_bad)) := (Real.sqrt_mul (sq_nonneg m₀) _).symm
      _ ≤ Real.sqrt (∫ ω, (φ_L ω + φ_R ω) ^ 2 ∂μ) := Real.sqrt_le_sqrt hsum_ge
  have hnum_le : Real.sqrt (∫ ω, (φ_L ω - φ_R ω) ^ 2 ∂μ) ≤
      Real.sqrt (δ ^ 2 + 4 * p_bad) := Real.sqrt_le_sqrt hdiff_le
  have hfrac_le : Real.sqrt (∫ ω, (φ_L ω - φ_R ω) ^ 2 ∂μ) /
        Real.sqrt (∫ ω, (φ_L ω + φ_R ω) ^ 2 ∂μ) ≤
      Real.sqrt (δ ^ 2 + 4 * p_bad) / (m₀ * Real.sqrt (1 - p_bad)) :=
    div_le_div₀ (Real.sqrt_nonneg _) hnum_le hden_lb_pos hden_ge
  refine ⟨hdiff_le, hsum_ge, ?_⟩
  rw [mul_div_assoc, mul_div_assoc]
  linarith

/-- **Boltzmann Disordered / Domain-Wall Probability Exponential Suppression**:
On any compact/probability reference space `(Ω, ν)` (e.g., product Haar measure on the interior
links of a 4D `SU(N)` Dirichlet box with fixed exterior links `η_*`), let `S : Ω → ℝ` be an action
such that `exp (-β * S)` is `ν`-integrable (`β ≥ 0`). Suppose a measurable well-core ball `B₀`
with `0 < v₀ ≤ (ν B₀).toReal` satisfies `S ω ≤ S_star + ε₀` on `B₀`, while a measurable disordered
set `D` (e.g., `D = Gᶜ`) satisfies `S_star + Δ_wall ≤ S ω` on `D`. Then the normalized Boltzmann
probability of `D` satisfies:
`(∫ ω ∈ D, exp (-β * S ω) ∂ν) / (∫ ω, exp (-β * S ω) ∂ν) ≤
  (1 / v₀) * exp (-β * (Δ_wall - ε₀))`. -/
theorem boltzmann_disordered_prob_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {S : Ω → ℝ} {B₀ D : Set Ω} (hB₀ : MeasurableSet B₀) (hD : MeasurableSet D)
    {S_star ε₀ Δ_wall v₀ β : ℝ} (hβ : 0 ≤ β) (hv₀ : 0 < v₀)
    (hvol : v₀ ≤ (ν B₀).toReal)
    (hint : Integrable (fun ω => Real.exp (-β * S ω)) ν)
    (hgood : ∀ ω ∈ B₀, S ω ≤ S_star + ε₀)
    (hbad : ∀ ω ∈ D, S_star + Δ_wall ≤ S ω) :
    (∫ ω, D.indicator (fun x => Real.exp (-β * S x)) ω ∂ν) /
        (∫ ω, Real.exp (-β * S ω) ∂ν) ≤
      (1 / v₀) * Real.exp (-β * (Δ_wall - ε₀)) := by
  have hc_good_int : Integrable (B₀.indicator (fun _ : Ω => Real.exp (-β * (S_star + ε₀)))) ν :=
    (integrable_const _).indicator hB₀
  have hZ_pt : ∀ ω, B₀.indicator (fun _ => Real.exp (-β * (S_star + ε₀))) ω ≤
      Real.exp (-β * S ω) := by
    intro ω
    by_cases hω : ω ∈ B₀
    · rw [Set.indicator_of_mem hω]
      have hS := hgood ω hω
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hZ_ge : v₀ * Real.exp (-β * (S_star + ε₀)) ≤ ∫ ω, Real.exp (-β * S ω) ∂ν := by
    have h1 := integral_mono hc_good_int hint hZ_pt
    rw [integral_indicator_const _ hB₀] at h1
    simp only [Measure.real, smul_eq_mul] at h1
    exact (mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le).trans h1
  have hD_int : Integrable (D.indicator (fun x => Real.exp (-β * S x))) ν :=
    hint.indicator hD
  have hc_bad_int : Integrable (D.indicator (fun _ : Ω => Real.exp (-β * (S_star + Δ_wall)))) ν :=
    (integrable_const _).indicator hD
  have hD_pt : ∀ ω, D.indicator (fun x => Real.exp (-β * S x)) ω ≤
      D.indicator (fun _ => Real.exp (-β * (S_star + Δ_wall))) ω := by
    intro ω
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hS := hbad ω hω
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hD_le : ∫ ω, D.indicator (fun x => Real.exp (-β * S x)) ω ∂ν ≤
      Real.exp (-β * (S_star + Δ_wall)) := by
    have h1 := integral_mono hD_int hc_bad_int hD_pt
    rw [integral_indicator_const _ hD] at h1
    simp only [Measure.real, smul_eq_mul] at h1
    have hprobD : (ν D).toReal ≤ 1 := by
      have hle : ν D ≤ ν Set.univ := measure_mono (Set.subset_univ D)
      have htr := ENNReal.toReal_mono (measure_ne_top ν Set.univ) hle
      simpa using htr
    calc
      ∫ ω, D.indicator (fun x => Real.exp (-β * S x)) ω ∂ν
          ≤ (ν D).toReal * Real.exp (-β * (S_star + Δ_wall)) := h1
      _ ≤ 1 * Real.exp (-β * (S_star + Δ_wall)) :=
          mul_le_mul_of_nonneg_right hprobD (Real.exp_pos _).le
      _ = Real.exp (-β * (S_star + Δ_wall)) := one_mul _
  have hZ_lb_pos : 0 < v₀ * Real.exp (-β * (S_star + ε₀)) := mul_pos hv₀ (Real.exp_pos _)
  calc
    (∫ ω, D.indicator (fun x => Real.exp (-β * S x)) ω ∂ν) /
        (∫ ω, Real.exp (-β * S ω) ∂ν)
        ≤ Real.exp (-β * (S_star + Δ_wall)) / (v₀ * Real.exp (-β * (S_star + ε₀))) :=
          div_le_div₀ (Real.exp_pos _).le hD_le hZ_lb_pos hZ_ge
    _ = (1 / v₀) * (Real.exp (-β * (S_star + Δ_wall)) / Real.exp (-β * (S_star + ε₀))) := by
          ring
    _ = (1 / v₀) * Real.exp (-β * (Δ_wall - ε₀)) := by
          rw [← Real.exp_sub]
          congr 2
          ring

/-! ## Section 3: Closed-Interval `[β_lo, β_hi]` Monotonicity, Log-Lipschitz Enclosure & Adaptive Mesh Gluing -/

/-- Exact pointwise upper bound `plaquetteDefect U p ≤ 2` on `SU(N)` (`N ≥ 1`). -/
theorem plaquetteDefect_le_two {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteDefect U p ≤ 2 := by
  unfold plaquetteDefect
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |(plaquetteHolonomy U p).1.trace.re / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
  have hlow := (abs_le.mp habs).1
  linarith

/-- Nonnegativity of `plaquetteDefect U p` on `SU(N)` (`N ≥ 1`). -/
theorem plaquetteDefect_nonneg' {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    0 ≤ plaquetteDefect U p :=
  plaquetteDefect_nonneg hN U p

/-- Exact pointwise action difference bounds for `β₁ ≤ β₂` (`N ≥ 1`):
`0 ≤ wilsonAction β₂ U - wilsonAction β₁ U ≤ 2 * |Plaquette4D L| * (β₂ - β₁)`. -/
theorem wilsonAction_sub_bounds {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (U : GaugeConfig N L) :
    0 ≤ wilsonAction β₂ U - wilsonAction β₁ U ∧
      wilsonAction β₂ U - wilsonAction β₁ U ≤
        2 * (Fintype.card (Plaquette4D L) : ℝ) * (β₂ - β₁) := by
  rw [wilsonAction_eq_sum_plaquetteDefect β₂ U, wilsonAction_eq_sum_plaquetteDefect β₁ U]
  have hdiff : β₂ * (∑ p : Plaquette4D L, plaquetteDefect U p) -
      β₁ * (∑ p : Plaquette4D L, plaquetteDefect U p) =
      (β₂ - β₁) * ∑ p : Plaquette4D L, plaquetteDefect U p := by ring
  rw [hdiff]
  have hβ_nn : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ
  have hsum_nn : 0 ≤ ∑ p : Plaquette4D L, plaquetteDefect U p :=
    Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg' hN U p
  have hsum_le : ∑ p : Plaquette4D L, plaquetteDefect U p ≤
      2 * (Fintype.card (Plaquette4D L) : ℝ) := by
    calc
      ∑ p : Plaquette4D L, plaquetteDefect U p
          ≤ ∑ _p : Plaquette4D L, (2 : ℝ) :=
            Finset.sum_le_sum fun p _ => plaquetteDefect_le_two hN U p
      _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]
  refine ⟨mul_nonneg hβ_nn hsum_nn, ?_⟩
  calc
    (β₂ - β₁) * ∑ p : Plaquette4D L, plaquetteDefect U p
        ≤ (β₂ - β₁) * (2 * (Fintype.card (Plaquette4D L) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hβ_nn
    _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) * (β₂ - β₁) := by ring

/-- **Partition Function Antitonicity**:
For `N ≥ 1`, `Z_{N, L}(β)` is monotonically nonincreasing in `β ∈ ℝ` (`β₁ ≤ β₂ → Z(β₂) ≤ Z(β₁)`). -/
theorem partitionFunction_antitone {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Antitone (partitionFunction N L) := by
  intro β₁ β₂ hβ
  unfold partitionFunction
  have hi₁ : Integrable (boltzmannWeight β₁) (configHaar N L) :=
    (continuous_boltzmannWeight β₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (boltzmannWeight β₂) (configHaar N L) :=
    (continuous_boltzmannWeight β₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hi₂ hi₁ fun U => ?_
  unfold boltzmannWeight
  have h0 := (wilsonAction_sub_bounds hN hβ U).1
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Partition Function Exponential Lower-Lipschitz Bound**:
For `N ≥ 1` and `β₁ ≤ β₂`,
`Z_{N, L}(β₁) ≤ exp (2 * |Plaquette4D L| * (β₂ - β₁)) * Z_{N, L}(β₂)`. -/
theorem partitionFunction_le_exp_mul_of_le {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    partitionFunction N L β₁ ≤
      Real.exp (2 * (Fintype.card (Plaquette4D L) : ℝ) * (β₂ - β₁)) *
        partitionFunction N L β₂ := by
  unfold partitionFunction
  rw [← integral_const_mul]
  have hi₁ : Integrable (boltzmannWeight β₁) (configHaar N L) :=
    (continuous_boltzmannWeight β₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (boltzmannWeight β₂) (configHaar N L) :=
    (continuous_boltzmannWeight β₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hi₁ (hi₂.const_mul _) fun U => ?_
  dsimp only
  unfold boltzmannWeight
  rw [← Real.exp_add]
  have hub := (wilsonAction_sub_bounds hN hβ U).2
  exact Real.exp_le_exp.mpr (by linarith)

private instance instNeZeroTwoMul (t : ℕ) [NeZero t] : NeZero (2 * t) :=
  ⟨mul_ne_zero two_ne_zero (NeZero.ne t)⟩

/-- **Cross-Endpoint Interval Enclosure for `(WilsonThermal.transfer N S hβ).defect t`**:
For `1 ≤ N`, any spatial dimensions `S : Fin 3 → ℕ`, any positive time period `t`, and any
`0 ≤ β₁ ≤ β ≤ β₂`, the periodic doubling defect satisfies
`(WilsonThermal.transfer N S hβ).defect t ≤ Z(t, S; β₁)² / Z(2t, S; β₂) - 1`,
requiring zero exponential Lipschitz over-approximation when numerator and denominator are bounded
at the left and right cell endpoints respectively. -/
theorem doublingDefect_le_cross_endpoints
    {N : ℕ} (hN : 1 ≤ N) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (t : ℕ) [NeZero t] {β₁ β β₂ : ℝ} (hβ : 0 ≤ β)
    (h1 : β₁ ≤ β) (h2 : β ≤ β₂) :
    (WilsonThermal.transfer N S hβ).defect t ≤
      partitionFunction N (Fin.cons t S) β₁ ^ 2 /
        partitionFunction N (Fin.cons (2 * t) S) β₂ - 1 := by
  rw [WilsonThermal.defect_eq]
  have hnum_le : partitionFunction N (Fin.cons t S) β ≤
      partitionFunction N (Fin.cons t S) β₁ :=
    partitionFunction_antitone hN (Fin.cons t S) h1
  have hden_ge : partitionFunction N (Fin.cons (2 * t) S) β₂ ≤
      partitionFunction N (Fin.cons (2 * t) S) β :=
    partitionFunction_antitone hN (Fin.cons (2 * t) S) h2
  have hnum_pos : 0 ≤ partitionFunction N (Fin.cons t S) β :=
    (partitionFunction_pos N (Fin.cons t S) β).le
  have hden2_pos : 0 < partitionFunction N (Fin.cons (2 * t) S) β₂ :=
    partitionFunction_pos N (Fin.cons (2 * t) S) β₂
  have hsq_le : partitionFunction N (Fin.cons t S) β ^ 2 ≤
      partitionFunction N (Fin.cons t S) β₁ ^ 2 :=
    pow_le_pow_left₀ hnum_pos hnum_le 2
  have hdiv : partitionFunction N (Fin.cons t S) β ^ 2 /
        partitionFunction N (Fin.cons (2 * t) S) β ≤
      partitionFunction N (Fin.cons t S) β₁ ^ 2 /
        partitionFunction N (Fin.cons (2 * t) S) β₂ :=
    div_le_div₀ (sq_nonneg _) hsq_le hden2_pos hden_ge
  linarith

/-- **Single-Endpoint Log-Lipschitz Interval Bound for `(WilsonThermal.transfer N S hβ).defect t`**:
For `1 ≤ N` and `0 ≤ β₁ ≤ β ≤ β₂`,
`(WilsonThermal.transfer N S hβ).defect t ≤
  exp (2 * |Plaquette4D (Fin.cons (2 * t) S)| * (β₂ - β₁)) *
    (Z(t, S; β₁)² / Z(2t, S; β₁)) - 1`. -/
theorem doublingDefect_le_left_endpoint_exp
    {N : ℕ} (hN : 1 ≤ N) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (t : ℕ) [NeZero t] {β₁ β β₂ : ℝ} (hβ : 0 ≤ β)
    (h1 : β₁ ≤ β) (h2 : β ≤ β₂) :
    (WilsonThermal.transfer N S hβ).defect t ≤
      Real.exp (2 * (Fintype.card (Plaquette4D (Fin.cons (2 * t) S)) : ℝ) * (β₂ - β₁)) *
        (partitionFunction N (Fin.cons t S) β₁ ^ 2 /
          partitionFunction N (Fin.cons (2 * t) S) β₁) - 1 := by
  have hcross := doublingDefect_le_cross_endpoints hN S t hβ h1 h2
  have h12 : β₁ ≤ β₂ := h1.trans h2
  have hden_lip := partitionFunction_le_exp_mul_of_le hN (Fin.cons (2 * t) S) h12
  have hZ1_pos : 0 < partitionFunction N (Fin.cons (2 * t) S) β₁ :=
    partitionFunction_pos N (Fin.cons (2 * t) S) β₁
  have hZ2_pos : 0 < partitionFunction N (Fin.cons (2 * t) S) β₂ :=
    partitionFunction_pos N (Fin.cons (2 * t) S) β₂
  have hfrac : partitionFunction N (Fin.cons t S) β₁ ^ 2 /
        partitionFunction N (Fin.cons (2 * t) S) β₂ ≤
      Real.exp (2 * (Fintype.card (Plaquette4D (Fin.cons (2 * t) S)) : ℝ) * (β₂ - β₁)) *
        (partitionFunction N (Fin.cons t S) β₁ ^ 2 /
          partitionFunction N (Fin.cons (2 * t) S) β₁) := by
    rw [mul_div_assoc', div_le_div_iff₀ hZ2_pos hZ1_pos]
    calc
      partitionFunction N (Fin.cons t S) β₁ ^ 2 *
          partitionFunction N (Fin.cons (2 * t) S) β₁
        ≤ partitionFunction N (Fin.cons t S) β₁ ^ 2 *
            (Real.exp (2 * (Fintype.card (Plaquette4D (Fin.cons (2 * t) S)) : ℝ) * (β₂ - β₁)) *
              partitionFunction N (Fin.cons (2 * t) S) β₂) :=
          mul_le_mul_of_nonneg_left hden_lip (sq_nonneg _)
      _ = Real.exp (2 * (Fintype.card (Plaquette4D (Fin.cons (2 * t) S)) : ℝ) * (β₂ - β₁)) *
            partitionFunction N (Fin.cons t S) β₁ ^ 2 *
            partitionFunction N (Fin.cons (2 * t) S) β₂ := by ring
  linarith

private theorem exists_mesh_cell {b : ℕ → ℝ} {K : ℕ} (hK : 0 < K)
    (hmono : ∀ k < K, b k ≤ b (k + 1)) {β : ℝ}
    (hlo : b 0 ≤ β) (hhi : β ≤ b K) :
    ∃ k < K, b k ≤ β ∧ β ≤ b (k + 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨0, Nat.zero_lt_one, hlo, hhi⟩
    · by_cases hmid : β ≤ b m
      · obtain ⟨k, hk, h1, h2⟩ := ih (Nat.pos_of_ne_zero hm0)
          (fun k hk => hmono k (Nat.lt_succ_of_lt hk)) hmid
        exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, le_of_not_ge hmid, hhi⟩

/-- **Adaptive-Scale Closed-Interval Mesh Gluing Certificate**:
Given a finite coupling mesh `b : ℕ → ℝ` (`K > 0`, `b 0 ≤ β_lo`, `b k ≤ b (k + 1)`, `β_hi ≤ b K`)
and an adaptive finite-box schedule `(t k, S k)` (`t k > 0`, `S k j > 0`) such that each mesh cell
`[b k, b (k + 1)]` satisfies the cross-endpoint certificate
`Z(t k, S k; b k)² / Z(2 * t k, S k; b (k + 1)) - 1 ≤ δ`,
every coupling `β ∈ [β_lo, β_hi]` (`0 ≤ β_lo`) admits an index `k < K` at which
`(WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ`. -/
theorem adaptive_mesh_wilsonThermal_defect_le
    {N : ℕ} (hN : 1 ≤ N)
    {K : ℕ} (hK : 0 < K)
    (b : ℕ → ℝ) (t : ℕ → ℕ) (S : ℕ → Fin 3 → ℕ)
    [∀ k, NeZero (t k)] [∀ k j, NeZero (S k j)]
    {β_lo β_hi δ : ℝ} (hβ_lo : 0 ≤ β_lo)
    (h_start : b 0 ≤ β_lo) (h_end : β_hi ≤ b K)
    (h_mono : ∀ k < K, b k ≤ b (k + 1))
    (h_cert : ∀ k < K,
      partitionFunction N (Fin.cons (t k) (S k)) (b k) ^ 2 /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b (k + 1)) - 1 ≤ δ) :
    ∀ β : ℝ, β_lo ≤ β → β ≤ β_hi →
      ∃ (k : ℕ) (_ : k < K) (hβ : 0 ≤ β),
        (WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ := by
  intro β h1 h2
  have hβ : 0 ≤ β := hβ_lo.trans h1
  obtain ⟨k, hk, hbk1, hbk2⟩ := exists_mesh_cell hK h_mono (h_start.trans h1) (h2.trans h_end)
  refine ⟨k, hk, hβ, ?_⟩
  exact (doublingDefect_le_cross_endpoints hN (S k) (t k) hβ hbk1 hbk2).trans (h_cert k hk)

/-- **Hölder Log-Convexity of `partitionFunction N L`**:
For any `N : ℕ`, positive torus `L`, couplings `β₁, β₂ ∈ ℝ`, and convex weights `w₁, w₂ ≥ 0`
with `w₁ + w₂ = 1`,
`Z_{N, L}(w₁ * β₁ + w₂ * β₂) ≤ Z_{N, L}(β₁) ^ w₁ * Z_{N, L}(β₂) ^ w₂`. -/
theorem partitionFunction_log_convex
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β₁ β₂ w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    partitionFunction N L (w₁ * β₁ + w₂ * β₂) ≤
      partitionFunction N L β₁ ^ w₁ * partitionFunction N L β₂ ^ w₂ := by
  set Z₁ := partitionFunction N L β₁
  set Z₂ := partitionFunction N L β₂
  have hZ₁_pos : 0 < Z₁ := partitionFunction_pos N L β₁
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N L β₂
  have hZprod_pos : 0 < Z₁ ^ w₁ * Z₂ ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hZ₁_pos w₁) (Real.rpow_pos_of_pos hZ₂_pos w₂)
  have hi_comb : Integrable (boltzmannWeight (w₁ * β₁ + w₂ * β₂)) (configHaar N L) :=
    (continuous_boltzmannWeight (w₁ * β₁ + w₂ * β₂)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₁ : Integrable (boltzmannWeight β₁) (configHaar N L) :=
    (continuous_boltzmannWeight β₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (boltzmannWeight β₂) (configHaar N L) :=
    (continuous_boltzmannWeight β₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_t₁ : Integrable (fun U => (w₁ / Z₁) * boltzmannWeight β₁ U) (configHaar N L) :=
    hi₁.const_mul (w₁ / Z₁)
  have hi_t₂ : Integrable (fun U => (w₂ / Z₂) * boltzmannWeight β₂ U) (configHaar N L) :=
    hi₂.const_mul (w₂ / Z₂)
  have hi_rhs : Integrable (fun U => (Z₁ ^ w₁ * Z₂ ^ w₂) *
      ((w₁ / Z₁) * boltzmannWeight β₁ U + (w₂ / Z₂) * boltzmannWeight β₂ U)) (configHaar N L) :=
    (hi_t₁.add hi_t₂).const_mul (Z₁ ^ w₁ * Z₂ ^ w₂)
  have hpt : ∀ U : GaugeConfig N L, boltzmannWeight (w₁ * β₁ + w₂ * β₂) U ≤
      (Z₁ ^ w₁ * Z₂ ^ w₂) *
        ((w₁ / Z₁) * boltzmannWeight β₁ U + (w₂ / Z₂) * boltzmannWeight β₂ U) := by
    intro U
    have hb_eq : boltzmannWeight (w₁ * β₁ + w₂ * β₂) U =
        boltzmannWeight β₁ U ^ w₁ * boltzmannWeight β₂ U ^ w₂ := by
      unfold boltzmannWeight
      rw [wilsonAction_eq_sum_plaquetteDefect (w₁ * β₁ + w₂ * β₂) U,
        wilsonAction_eq_sum_plaquetteDefect β₁ U,
        wilsonAction_eq_sum_plaquetteDefect β₂ U]
      have hlin : -((w₁ * β₁ + w₂ * β₂) * ∑ p : Plaquette4D L, plaquetteDefect U p) =
          -(β₁ * ∑ p : Plaquette4D L, plaquetteDefect U p) * w₁ +
            -(β₂ * ∑ p : Plaquette4D L, plaquetteDefect U p) * w₂ := by ring
      rw [hlin, Real.exp_add, Real.exp_mul, Real.exp_mul]
    have hb₁_nn : 0 ≤ boltzmannWeight β₁ U := (Real.exp_pos _).le
    have hb₂_nn : 0 ≤ boltzmannWeight β₂ U := (Real.exp_pos _).le
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg hb₁_nn hZ₁_pos.le) (div_nonneg hb₂_nn hZ₂_pos.le) hw
    rw [Real.div_rpow hb₁_nn hZ₁_pos.le w₁, Real.div_rpow hb₂_nn hZ₂_pos.le w₂] at hgm
    have hmul_gm := mul_le_mul_of_nonneg_left hgm hZprod_pos.le
    have h_lhs : (Z₁ ^ w₁ * Z₂ ^ w₂) *
        (boltzmannWeight β₁ U ^ w₁ / Z₁ ^ w₁ * (boltzmannWeight β₂ U ^ w₂ / Z₂ ^ w₂)) =
        boltzmannWeight (w₁ * β₁ + w₂ * β₂) U := by
      rw [hb_eq]
      have h1 : Z₁ ^ w₁ ≠ 0 := (Real.rpow_pos_of_pos hZ₁_pos w₁).ne'
      have h2 : Z₂ ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hZ₂_pos w₂).ne'
      field_simp [h1, h2]
    have h_rhs : (Z₁ ^ w₁ * Z₂ ^ w₂) *
        (w₁ * (boltzmannWeight β₁ U / Z₁) + w₂ * (boltzmannWeight β₂ U / Z₂)) =
        (Z₁ ^ w₁ * Z₂ ^ w₂) *
          ((w₁ / Z₁) * boltzmannWeight β₁ U + (w₂ / Z₂) * boltzmannWeight β₂ U) := by ring
    linarith
  have hint_le := integral_mono hi_comb hi_rhs hpt
  rw [integral_const_mul, integral_add hi_t₁ hi_t₂, integral_const_mul, integral_const_mul]
    at hint_le
  have hunit : w₁ / Z₁ * (∫ a, boltzmannWeight β₁ a ∂configHaar N L) +
      w₂ / Z₂ * (∫ a, boltzmannWeight β₂ a ∂configHaar N L) = 1 := by
    change w₁ / Z₁ * Z₁ + w₂ / Z₂ * Z₂ = 1
    rw [div_mul_cancel₀ w₁ hZ₁_pos.ne', div_mul_cancel₀ w₂ hZ₂_pos.ne', hw]
  rw [hunit, mul_one] at hint_le
  exact hint_le

/-- **Three-Point Log-Convex Secant-Chord Enclosure for `(WilsonThermal.transfer N S hβ).defect t`**
(Cancels First-Order Bulk Volume Term `O(h · |P|)` to Second-Order Specific-Heat Curvature `O(h² · |P|)`):
For any `N : ℕ`, spatial torus `S`, positive time extent `t`, step `h > 0`, and `β ∈ [β₁, β₁ + h]`
(`0 ≤ β`), log-convexity of `Z(t, S; ·)` on `[β₁, β₁ + h]` combined with the supporting secant lower
bound of `Z(2t, S; ·)` across `[β₁ - h, β]` yields:
`(WilsonThermal.transfer N S hβ).defect t ≤
  max (Z(t, S; β₁)² / Z(2t, S; β₁))
      (Z(t, S; β₁ + h)² * Z(2t, S; β₁ - h) / Z(2t, S; β₁)²) - 1`. -/
theorem doublingDefect_le_secant_chord
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (t : ℕ) [NeZero t] {β₁ β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (h1 : β₁ ≤ β) (h2 : β ≤ β₁ + h) :
    (WilsonThermal.transfer N S hβ).defect t ≤
      max (partitionFunction N (Fin.cons t S) β₁ ^ 2 /
            partitionFunction N (Fin.cons (2 * t) S) β₁)
          (partitionFunction N (Fin.cons t S) (β₁ + h) ^ 2 *
            partitionFunction N (Fin.cons (2 * t) S) (β₁ - h) /
            partitionFunction N (Fin.cons (2 * t) S) β₁ ^ 2) - 1 := by
  rw [WilsonThermal.defect_eq]
  set L₁ : Fin 4 → ℕ := Fin.cons t S
  set L₂ : Fin 4 → ℕ := Fin.cons (2 * t) S
  set lam := (β - β₁) / h
  have hlam_nn : 0 ≤ lam := div_nonneg (sub_nonneg.mpr h1) hh.le
  have hlam_le : lam ≤ 1 := by
    rw [div_le_one hh]; linarith
  have h1mlam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
  -- Step 1: Chord upper bound on Z(L₁; β)²
  have hβ_eq : (1 - lam) * β₁ + lam * (β₁ + h) = β := by
    dsimp only [lam]; field_simp [hh.ne']; ring
  have hZ1_pos_1 : 0 < partitionFunction N L₁ β₁ := partitionFunction_pos N L₁ β₁
  have hZ1_pos_2 : 0 < partitionFunction N L₁ (β₁ + h) := partitionFunction_pos N L₁ (β₁ + h)
  have hZ1_pos_β : 0 < partitionFunction N L₁ β := partitionFunction_pos N L₁ β
  have hchord : partitionFunction N L₁ β ≤
      partitionFunction N L₁ β₁ ^ (1 - lam) * partitionFunction N L₁ (β₁ + h) ^ lam := by
    have hc := partitionFunction_log_convex N L₁ h1mlam_nn hlam_nn (by ring)
      (β₁ := β₁) (β₂ := β₁ + h)
    rwa [hβ_eq] at hc
  have hsq_rpow : ∀ (a w : ℝ), 0 < a → (a ^ w) ^ 2 = (a ^ 2) ^ w := by
    intro a w ha
    rw [← Real.rpow_natCast (a ^ w) 2, ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, mul_comm]
  have hchord_sq : partitionFunction N L₁ β ^ 2 ≤
      (partitionFunction N L₁ β₁ ^ 2) ^ (1 - lam) *
        (partitionFunction N L₁ (β₁ + h) ^ 2) ^ lam := by
    calc
      partitionFunction N L₁ β ^ 2
          ≤ (partitionFunction N L₁ β₁ ^ (1 - lam) *
              partitionFunction N L₁ (β₁ + h) ^ lam) ^ 2 :=
            pow_le_pow_left₀ hZ1_pos_β.le hchord 2
      _ = (partitionFunction N L₁ β₁ ^ (1 - lam)) ^ 2 *
            (partitionFunction N L₁ (β₁ + h) ^ lam) ^ 2 := mul_pow _ _ 2
      _ = (partitionFunction N L₁ β₁ ^ 2) ^ (1 - lam) *
            (partitionFunction N L₁ (β₁ + h) ^ 2) ^ lam := by
          rw [hsq_rpow _ _ hZ1_pos_1, hsq_rpow _ _ hZ1_pos_2]
  -- Step 2: Secant lower bound on Z(L₂; β) via β₁ = (lam/(1+lam)) (β₁ - h) + (1/(1+lam)) β
  have h1plam_pos : 0 < 1 + lam := by linarith
  set α := lam / (1 + lam)
  set γ := 1 / (1 + lam)
  have hα_nn : 0 ≤ α := div_nonneg hlam_nn h1plam_pos.le
  have hγ_nn : 0 ≤ γ := div_nonneg zero_le_one h1plam_pos.le
  have hαγ_sum : α + γ = 1 := by
    dsimp only [α, γ]; field_simp [h1plam_pos.ne']; ring
  have hβ₁_eq : α * (β₁ - h) + γ * β = β₁ := by
    dsimp only [α, γ, lam]
    have h1p : (1 : ℝ) + (β - β₁) / h ≠ 0 := h1plam_pos.ne'
    field_simp [hh.ne', h1p]; ring
  have hZ2_pos_0 : 0 < partitionFunction N L₂ (β₁ - h) := partitionFunction_pos N L₂ (β₁ - h)
  have hZ2_pos_1 : 0 < partitionFunction N L₂ β₁ := partitionFunction_pos N L₂ β₁
  have hZ2_pos_β : 0 < partitionFunction N L₂ β := partitionFunction_pos N L₂ β
  have hsec_raw : partitionFunction N L₂ β₁ ≤
      partitionFunction N L₂ (β₁ - h) ^ α * partitionFunction N L₂ β ^ γ := by
    have hc := partitionFunction_log_convex N L₂ hα_nn hγ_nn hαγ_sum
      (β₁ := β₁ - h) (β₂ := β)
    rwa [hβ₁_eq] at hc
  have hsec_pow : partitionFunction N L₂ β₁ ^ (1 + lam) ≤
      partitionFunction N L₂ (β₁ - h) ^ lam * partitionFunction N L₂ β := by
    have hr := Real.rpow_le_rpow hZ2_pos_1.le hsec_raw h1plam_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hZ2_pos_0.le α) (Real.rpow_nonneg hZ2_pos_β.le γ),
      ← Real.rpow_mul hZ2_pos_0.le, ← Real.rpow_mul hZ2_pos_β.le] at hr
    have hα_mul : α * (1 + lam) = lam := div_mul_cancel₀ lam h1plam_pos.ne'
    have hγ_mul : γ * (1 + lam) = 1 := div_mul_cancel₀ 1 h1plam_pos.ne'
    rwa [hα_mul, hγ_mul, Real.rpow_one] at hr
  -- Step 3: Combine into weighted geometric mean of endpoint ratios R₁ and R₂
  set R₁ := partitionFunction N L₁ β₁ ^ 2 / partitionFunction N L₂ β₁
  set R₂ := partitionFunction N L₁ (β₁ + h) ^ 2 * partitionFunction N L₂ (β₁ - h) /
      partitionFunction N L₂ β₁ ^ 2
  set M := max R₁ R₂
  have hR₁_pos : 0 < R₁ := div_pos (sq_pos_of_pos hZ1_pos_1) hZ2_pos_1
  have hR₂_pos : 0 < R₂ :=
    div_pos (mul_pos (sq_pos_of_pos hZ1_pos_2) hZ2_pos_0) (sq_pos_of_pos hZ2_pos_1)
  have hM_pos : 0 < M := lt_max_of_lt_left hR₁_pos
  have hZ2_lb : partitionFunction N L₂ β₁ ^ (1 + lam) /
      partitionFunction N L₂ (β₁ - h) ^ lam ≤ partitionFunction N L₂ β := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hZ2_pos_0 lam)]
    linarith
  have hZ2_lb_pos : 0 < partitionFunction N L₂ β₁ ^ (1 + lam) /
      partitionFunction N L₂ (β₁ - h) ^ lam :=
    div_pos (Real.rpow_pos_of_pos hZ2_pos_1 _) (Real.rpow_pos_of_pos hZ2_pos_0 _)
  have hratio_le : partitionFunction N L₁ β ^ 2 / partitionFunction N L₂ β ≤
      R₁ ^ (1 - lam) * R₂ ^ lam := by
    have hdiv1 : partitionFunction N L₁ β ^ 2 / partitionFunction N L₂ β ≤
        ((partitionFunction N L₁ β₁ ^ 2) ^ (1 - lam) *
          (partitionFunction N L₁ (β₁ + h) ^ 2) ^ lam) /
        (partitionFunction N L₂ β₁ ^ (1 + lam) /
          partitionFunction N L₂ (β₁ - h) ^ lam) :=
      div_le_div₀ (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (sq_nonneg _) _)) hchord_sq hZ2_lb_pos hZ2_lb
    have halg : ((partitionFunction N L₁ β₁ ^ 2) ^ (1 - lam) *
          (partitionFunction N L₁ (β₁ + h) ^ 2) ^ lam) /
        (partitionFunction N L₂ β₁ ^ (1 + lam) /
          partitionFunction N L₂ (β₁ - h) ^ lam) =
        R₁ ^ (1 - lam) * R₂ ^ lam := by
      dsimp only [R₁, R₂]
      rw [Real.div_rpow (sq_nonneg _) hZ2_pos_1.le (1 - lam),
        Real.div_rpow (mul_nonneg (sq_nonneg _) hZ2_pos_0.le) (sq_nonneg _) lam,
        Real.mul_rpow (sq_nonneg _) hZ2_pos_0.le,
        ← hsq_rpow _ lam hZ2_pos_1]
      have hsplit : partitionFunction N L₂ β₁ ^ (1 + lam) =
          partitionFunction N L₂ β₁ ^ (1 - lam) *
            (partitionFunction N L₂ β₁ ^ lam) ^ 2 := by
        have hsum_exp : (1 : ℝ) + lam = (1 - lam) + (lam + lam) := by ring
        rw [hsum_exp, Real.rpow_add hZ2_pos_1, Real.rpow_add hZ2_pos_1, sq]
      rw [hsplit]
      have hne1 : partitionFunction N L₂ β₁ ^ (1 - lam) ≠ 0 :=
        (Real.rpow_pos_of_pos hZ2_pos_1 _).ne'
      have hne2 : partitionFunction N L₂ β₁ ^ lam ≠ 0 :=
        (Real.rpow_pos_of_pos hZ2_pos_1 _).ne'
      have hne0 : partitionFunction N L₂ (β₁ - h) ^ lam ≠ 0 :=
        (Real.rpow_pos_of_pos hZ2_pos_0 _).ne'
      field_simp [hne1, hne2, hne0]
    exact hdiv1.trans_eq halg
  have hM_bound : R₁ ^ (1 - lam) * R₂ ^ lam ≤ M := by
    calc
      R₁ ^ (1 - lam) * R₂ ^ lam
          ≤ M ^ (1 - lam) * M ^ lam :=
            mul_le_mul
              (Real.rpow_le_rpow hR₁_pos.le (le_max_left R₁ R₂) h1mlam_nn)
              (Real.rpow_le_rpow hR₂_pos.le (le_max_right R₁ R₂) hlam_nn)
              (Real.rpow_nonneg hR₂_pos.le _)
              (Real.rpow_nonneg hM_pos.le _)
      _ = M ^ ((1 - lam) + lam) := (Real.rpow_add hM_pos _ _).symm
      _ = M ^ (1 : ℝ) := by ring_nf
      _ = M := Real.rpow_one M
  linarith [hratio_le.trans hM_bound]

/-- **Uniform-Step Secant-Chord Adaptive Mesh Gluing Certificate**:
On a uniform coupling grid `b_k = b₀ + k * h` (`h > 0`, `K > 0`, `b₀ ≤ β_lo`, `β_hi ≤ b₀ + K * h`),
if an adaptive torus schedule `(t k, S k)` satisfies at every cell `k < K` both:
1. `Z(t k, S k; b_k)² / Z(2 * t k, S k; b_k) - 1 ≤ δ`, and
2. `Z(t k, S k; b_k + h)² * Z(2 * t k, S k; b_k - h) / Z(2 * t k, S k; b_k)² - 1 ≤ δ`,
then every `β ∈ [β_lo, β_hi]` (`0 ≤ β_lo`) admits `k < K` and `hβ : 0 ≤ β` such that
`(WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ`. -/
theorem secant_chord_mesh_wilsonThermal_defect_le
    (N : ℕ) {K : ℕ} (hK : 0 < K)
    (b₀ h : ℝ) (hh : 0 < h)
    (t : ℕ → ℕ) (S : ℕ → Fin 3 → ℕ)
    [∀ k, NeZero (t k)] [∀ k j, NeZero (S k j)]
    {β_lo β_hi δ : ℝ} (hβ_lo : 0 ≤ β_lo)
    (h_start : b₀ ≤ β_lo) (h_end : β_hi ≤ b₀ + (K : ℝ) * h)
    (h_cert_left : ∀ k < K,
      partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2 /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h) - 1 ≤ δ)
    (h_cert_sec : ∀ k < K,
      partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h + h) ^ 2 *
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h - h) /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2 - 1 ≤ δ) :
    ∀ β : ℝ, β_lo ≤ β → β ≤ β_hi →
      ∃ (k : ℕ) (_ : k < K) (hβ : 0 ≤ β),
        (WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ := by
  intro β h1 h2
  have hβ : 0 ≤ β := hβ_lo.trans h1
  let b : ℕ → ℝ := fun k => b₀ + (k : ℝ) * h
  have hmono : ∀ k < K, b k ≤ b (k + 1) := by
    intro k _
    dsimp only [b]
    push_cast
    linarith
  have h0 : b 0 ≤ β := by
    dsimp only [b]; simp only [Nat.cast_zero, zero_mul, add_zero]; exact h_start.trans h1
  have hK_le : β ≤ b K := h2.trans h_end
  obtain ⟨k, hk, hbk1, hbk2⟩ := exists_mesh_cell hK hmono h0 hK_le
  have hbk2' : β ≤ (b₀ + (k : ℝ) * h) + h := by
    dsimp only [b] at hbk2
    push_cast at hbk2
    linarith
  refine ⟨k, hk, hβ, ?_⟩
  have hsc := doublingDefect_le_secant_chord N (S k) (t k) hβ hh hbk1 hbk2'
  have hmax : max
      (partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2 /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h))
      (partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h + h) ^ 2 *
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h - h) /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2) - 1 ≤ δ := by
    have c1 := h_cert_left k hk
    have c2 := h_cert_sec k hk
    rw [sub_le_iff_le_add] at c1 c2 ⊢
    exact max_le c1 c2
  exact hsc.trans hmax

end TruthMines.Core.MeasureTheory.GaugeTheory
