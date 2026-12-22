module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Rational
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRectBlockChessboard

/-!
# Term-I Bad-Pocket Non-Percolation KP Closure (`β ≥ 2.0521`), `M = 8` Quaternion-Barycenter Fat-Tube Balancing, and Frustrated-Pocket Conditioning Decomposition (`Theorem 3.7C`)

Route-independent, `0 sorry` formalization of the three Term-I pillars for four-dimensional pure
`SU(2)` Wilson lattice gauge theory across `β ≥ 20521 / 10000` (`2.0521`):

1. **Exact `SU(2)` Bessel `I₂ / I₁` Log-Partition Calculus, Trapezoidal Closed-`2⁴`-Block Multiplicity-`1`
   Chessboard Tiling, and All Term-I Bad-Pocket KP `< 1` Thresholds (`β ≥ 20521 / 10000`)**:
   - Proves the exact Fundamental Theorem of Calculus log-partition identity
     `∫ s in s₀..β, (1 - normalizedRatio 1 s) = log (su2SinglePlaquettePartition s₀ / su2SinglePlaquettePartition β)`
     where `normalizedRatio 1 s = modifiedBesselI 2 s / modifiedBesselI 1 s` (`s > 0`) and
     `su2SinglePlaquettePartition s = exp (-s) * (2 * modifiedBesselI 1 s / s)` (`s ≠ 0`).
   - Uses fixed-shift monotonicity of `normalizedRatio 1` (`Δ = 44 / 25`) together with a
     16-subinterval depth-4 rational continued-fraction step sum at `β₀ = 20521 / 10000`
     (`284933 / 625000 ≤ ∫ s in (β - 44 / 25)..β, normalizedRatio 1 s`) to certify unconditionally
     for **all** `β ≥ 20521 / 10000`:
     * Fixed single-plane `q ≥ 47 / 50` (`0.94`): `80 * e * exp (-E₁) < 1`;
     * 1-plane localized 4-tube pocket across all `6` coordinate planes `q ≥ 61 / 50` (`1.22`) and
       `q ≥ 5 / 4` (`1.25`): `6 * 80 * e * exp (-E₁) < 1`;
     * 2-plane non-Abelian commutator pair across all `15` plane-pairs `q ≥ 47 / 50` (`0.94`):
       `15 * 80 * e * exp (-E₂) < 1`;
     * 96-plaquette isotropic `2⁴`-cell average `q₉₆ ≥ 47 / 50` (`0.94`): `80 * e * exp (-E₆) < 1`.
   - Constructs the reflection-symmetric trapezoidal `(1 / 2, 1, 1 / 2)` closed-`2⁴`-block plane
     defect averages `trapezoidalPlaneBlockDefect` inside `IsWilsonClosedBlockLink (fun _ => 2)`,
     proves simultaneous multiplicity-`1` torus partition-of-unity across all `6` coordinate planes
     (eliminating orthogonal `x_ρ = 0` site-reflection doubling), proves the 1-parameter
     free-energy differential deduction `anisoPlanePartitionFunction_le_of_singlePlaquetteAlignment`
     directly from single-plaquette `Theorem A` (`⟨u_p⟩ ≥ I₂(s) / I₁(s)`), and wires
     `wilson_rectBlock_chessboard` to obtain volume-independent bad-pocket contour and KP `< 1`
     bounds (`su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_theoremA` and
     `su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_singlePlaquetteAlignment`) on
     `wilsonMeasure 2 L β` for all `β ≥ 20521 / 10000`.

2. **`M = 8` (`Fin 8` / General Finite `ι`) `SU(2)` Quaternion-Barycenter Fat-Tube Balancing &
   Unit-Haar-Jacobian Product Equivalence**:
   - Proves the exact `M`-tube (`Fin 8`) quaternion spread identity
     `∑ r, ∑ s, (1 - (T r * (T s)⁻¹).1.trace.re / 2) = (Fintype.card α : ℝ) ^ 2 - quatMatrixNormSq (∑ r, (T r).1)`.
   - Defines the cutoff-free `SU(2)` quaternion-barycenter balancing map `su2BarycenterBalance`
     (`su2EightTubeBarycenter` for `1 + 7 = 8` parallel tubes), proving Borel measurability, global
     `SU(2)` conjugation equivariance (including on the zero-barycenter singular locus), exact
     coarse barycenter alignment, and unit-Haar-Jacobian product measure preservation via
     `BalancedTubeBlockSpin.measurePreserving_indexedBalancedTubeEquiv`.

3. **`Theorem 3.7C` — Law-of-Total-Covariance Frustrated-Pocket Conditioning Decomposition &
   Kramers-Free Bounded-Oscillation Excision**:
   - Proves the exact Law of Total Covariance
     `covTotal μ F G = (∫ ω, condCov μ m F G ω ∂μ) + covTotal μ (μ[F | m]) (μ[G | m])`
     with respect to any pocket sub-`σ`-algebra `m ≤ m₀` (including `MeasurableSpace.comap U_B`),
     sharp `1 / 4` Popoviciu oscillation bounds on both conditional and conditioned-mean covariances
     free of `exp (+c β)` Kramers tunneling factors, and good-pocket / bad-pocket excision bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology
open _root_.TruthMines.Core.MeasureTheory.GaugeTheory
open _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

/-! ## Section 1A: Exact `SU(2)` Bessel `I₂ / I₁` Log-Partition Calculus & `β ≥ 2.0521` KP Certificates -/

/-- Exact single-plaquette `SU(2)` Wilson partition factor
`Z₁(s) = ∫_{SU(2)} exp (-s (1 - Re Tr U / 2)) dU = (2 / π) exp (-s) ∫₀^π exp (s cos θ) sin² θ dθ`,
defined smoothly for all `s : ℝ` (including `s = 0`, where `Z₁(0) = 1`). -/
noncomputable def su2SinglePlaquettePartition (s : ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp (-s) * angularMoment 1 0 s

theorem su2SinglePlaquettePartition_pos (s : ℝ) :
    0 < su2SinglePlaquettePartition s := by
  unfold su2SinglePlaquettePartition
  have hpi : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  exact mul_pos (mul_pos hpi (Real.exp_pos _)) (angularMoment_zero_pos 1 s)

/-- Identification with the modified-Bessel formula `Z₁(s) = exp (-s) * (2 I₁(s) / s)` for `s ≠ 0`. -/
theorem su2SinglePlaquettePartition_eq_bessel {s : ℝ} (hs : s ≠ 0) :
    su2SinglePlaquettePartition s = Real.exp (-s) * (2 * modifiedBesselI 1 s / s) := by
  unfold su2SinglePlaquettePartition
  rw [modifiedBesselI_one_eq_moment]
  have hrec := angularMoment_first_recurrence 0 s
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at hrec
  rw [hrec]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hs, hpi]

/-- Identification of `normalizedRatio 1 s` (`= adjacentRatio 1 s`) with `I₂(s) / I₁(s)` (`s > 0`). -/
theorem normalizedRatio_one_eq_bessel_quotient {s : ℝ} (hs : 0 < s) :
    normalizedRatio 1 s = modifiedBesselI 2 s / modifiedBesselI 1 s :=
  normalizedRatio_eq_I 1 hs

@[simp]
theorem normalizedRatio_one_eq_adjacentRatio_one (s : ℝ) :
    normalizedRatio 1 s = adjacentRatio 1 s := by
  simp [normalizedRatio]

theorem continuous_normalizedRatio_one : Continuous (normalizedRatio 1) := by
  have hfn : normalizedRatio 1 = fun s => angularMoment 1 1 s / angularMoment 1 0 s := by
    funext s
    rw [normalizedRatio_one_eq_adjacentRatio_one, adjacentRatio]
  rw [hfn]
  have hc1 : Continuous (angularMoment 1 1) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_angularMoment 1 1 s).continuousAt
  have hc0 : Continuous (angularMoment 1 0) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_angularMoment 1 0 s).continuousAt
  exact hc1.div hc0 fun s => (angularMoment_zero_pos 1 s).ne'

/-- **Exact Fundamental Theorem of Calculus Identity for `1 - I₂(s) / I₁(s)`**:
For all `s₀, β : ℝ`,
`∫ s in s₀..β, (1 - normalizedRatio 1 s) = log (su2SinglePlaquettePartition s₀ / su2SinglePlaquettePartition β)`. -/
theorem integral_one_sub_normalizedRatio_one_eq_log_partition_ratio (s₀ β : ℝ) :
    (∫ s in s₀..β, (1 - normalizedRatio 1 s)) =
      Real.log (su2SinglePlaquettePartition s₀ / su2SinglePlaquettePartition β) := by
  let F : ℝ → ℝ := fun s => -Real.log (su2SinglePlaquettePartition s)
  have hderiv : ∀ s ∈ Set.uIcc s₀ β, HasDerivAt F (1 - normalizedRatio 1 s) s := by
    intro s _
    have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (HasDerivAt.neg (hasDerivAt_id s)).exp
    have hZ : HasDerivAt su2SinglePlaquettePartition
        (-(su2SinglePlaquettePartition s) * (1 - normalizedRatio 1 s)) s := by
      unfold su2SinglePlaquettePartition
      have h1 : HasDerivAt (fun x => (2 / Real.pi) * Real.exp (-x))
          ((2 / Real.pi) * (-Real.exp (-s))) s := hexp.const_mul (2 / Real.pi)
      have h2 := h1.mul (hasDerivAt_angularMoment 1 0 s)
      refine h2.congr_deriv ?_
      rw [normalizedRatio_one_eq_adjacentRatio_one, adjacentRatio]
      have h0ne : angularMoment 1 0 s ≠ 0 := (angularMoment_zero_pos 1 s).ne'
      field_simp [h0ne]
      ring
    have hlog := (hZ.log (su2SinglePlaquettePartition_pos s).ne').neg
    refine hlog.congr_deriv ?_
    have hZne : su2SinglePlaquettePartition s ≠ 0 := (su2SinglePlaquettePartition_pos s).ne'
    field_simp [hZne]
  have hint : IntervalIntegrable (fun s => 1 - normalizedRatio 1 s) volume s₀ β :=
    (continuous_const.sub continuous_normalizedRatio_one).intervalIntegrable s₀ β
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.log_div (su2SinglePlaquettePartition_pos s₀).ne'
    (su2SinglePlaquettePartition_pos β).ne']
  ring

/-- Explicit log-ratio decomposition separating `(β - s₀)` from `log (angularMoment 1 0 s₀ / angularMoment 1 0 β)`. -/
theorem log_su2SinglePlaquettePartition_ratio_eq (s₀ β : ℝ) :
    Real.log (su2SinglePlaquettePartition s₀ / su2SinglePlaquettePartition β) =
      (β - s₀) + Real.log (angularMoment 1 0 s₀ / angularMoment 1 0 β) := by
  have hratio : su2SinglePlaquettePartition s₀ / su2SinglePlaquettePartition β =
      Real.exp (β - s₀) * (angularMoment 1 0 s₀ / angularMoment 1 0 β) := by
    unfold su2SinglePlaquettePartition
    have hpi : (2 : ℝ) / Real.pi ≠ 0 := div_ne_zero two_ne_zero Real.pi_ne_zero
    have hexp : Real.exp (β - s₀) = Real.exp (-s₀) / Real.exp (-β) := by
      rw [← Real.exp_sub]
      congr 1; ring
    rw [hexp]
    have heβ : Real.exp (-β) ≠ 0 := (Real.exp_pos _).ne'
    have hmβ : angularMoment 1 0 β ≠ 0 := (angularMoment_zero_pos 1 β).ne'
    field_simp [hpi, heβ, hmβ]
  rw [hratio, Real.log_mul (Real.exp_pos _).ne'
    (div_pos (angularMoment_zero_pos 1 s₀) (angularMoment_zero_pos 1 β)).ne',
    Real.log_exp]

/-- Fixed-shift monotonicity of `∫ s in (β - Δ)..β, normalizedRatio 1 s` for all `Δ ≤ β₀ ≤ β`. -/
theorem integral_normalizedRatio_one_shift_mono {Δ β₀ β : ℝ}
    (hΔ : 0 ≤ Δ) (hΔβ₀ : Δ ≤ β₀) (hβ : β₀ ≤ β) :
    (∫ s in (β₀ - Δ)..β₀, normalizedRatio 1 s) ≤
      (∫ s in (β - Δ)..β, normalizedRatio 1 s) := by
  have h1 : (∫ u in (0 : ℝ)..Δ, normalizedRatio 1 (u + (β₀ - Δ))) =
      (∫ s in (β₀ - Δ)..β₀, normalizedRatio 1 s) := by
    have h := intervalIntegral.integral_comp_add_right (fun s => normalizedRatio 1 s) (β₀ - Δ)
      (a := (0 : ℝ)) (b := Δ)
    rwa [zero_add, add_sub_cancel] at h
  have h2 : (∫ u in (0 : ℝ)..Δ, normalizedRatio 1 (u + (β - Δ))) =
      (∫ s in (β - Δ)..β, normalizedRatio 1 s) := by
    have h := intervalIntegral.integral_comp_add_right (fun s => normalizedRatio 1 s) (β - Δ)
      (a := (0 : ℝ)) (b := Δ)
    rwa [zero_add, add_sub_cancel] at h
  rw [← h1, ← h2]
  refine intervalIntegral.integral_mono_on hΔ
    ((continuous_normalizedRatio_one.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    ((continuous_normalizedRatio_one.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    fun u hu => ?_
  refine normalizedRatio_monoOn_nonneg 1 ?_ ?_ (by linarith)
  · change 0 ≤ u + (β₀ - Δ); linarith [hu.1]
  · change 0 ≤ u + (β - Δ); linarith [hu.1]

/-- Canonical rational coupling floor `β₀ = 2.0521` and fixed shift `Δ = 1.76` (`44 / 25`). -/
noncomputable def termIKPBetaFloor : ℝ := 20521 / 10000
noncomputable def termIKPShift : ℝ := 44 / 25

private def termIGridPoint (j : ℕ) : ℚ :=
  2921 / 10000 + (j : ℚ) * (11 / 100)

private def termIGridLB : Fin 16 → ℚ :=
  ![1819 / 25000, 1997 / 20000, 1583 / 12500, 15307 / 100000,
    8953 / 50000, 2557 / 12500, 22951 / 100000, 12693 / 50000,
    27757 / 100000, 1503 / 5000, 32293 / 100000, 17227 / 50000,
    18271 / 50000, 9639 / 25000, 8099 / 20000, 1059 / 2500]

private theorem termIGridPoint_nonneg (j : ℕ) : 0 ≤ termIGridPoint j := by
  unfold termIGridPoint
  positivity

private theorem termIGridLB_le_rationalBounds (j : Fin 16) :
    termIGridLB j ≤ (normalizedRationalBounds (termIGridPoint j.val) 4 1).1 := by
  fin_cases j <;>
    norm_num [termIGridLB, termIGridPoint, normalizedRationalBounds,
      adjacentRationalBounds, adjacentRationalStep]

private theorem sum_termIGridLB_mul_step :
    ((11 / 100 : ℚ) * ∑ j : Fin 16, termIGridLB j : ℚ) = 284933 / 625000 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [termIGridLB]

/-- Certified 16-subinterval Riemann-sum rational lower bound
`284933 / 625000 ≤ ∫ s in (β - 44 / 25)..β, normalizedRatio 1 s`
valid uniformly for **all** `β ≥ 20521 / 10000`. -/
theorem integral_normalizedRatio_one_shift_ge_of_beta_ge {β : ℝ}
    (hβ : termIKPBetaFloor ≤ β) :
    (284933 / 625000 : ℝ) ≤ ∫ s in (β - termIKPShift)..β, normalizedRatio 1 s := by
  have hmono := integral_normalizedRatio_one_shift_mono
    (Δ := termIKPShift) (β₀ := termIKPBetaFloor) (β := β)
    (by unfold termIKPShift; norm_num)
    (by unfold termIKPShift termIKPBetaFloor; norm_num) hβ
  refine le_trans ?_ hmono
  let x : ℕ → ℝ := fun k => ((termIGridPoint k : ℚ) : ℝ)
  have hx0 : x 0 = termIKPBetaFloor - termIKPShift := by
    dsimp only [x, termIGridPoint, termIKPBetaFloor, termIKPShift]
    norm_num
  have hx16 : x 16 = termIKPBetaFloor := by
    dsimp only [x, termIGridPoint, termIKPBetaFloor]
    norm_num
  rw [← hx0, ← hx16,
    ← intervalIntegral.sum_integral_adjacent_intervals
      (a := x) (n := 16) (fun k _ => continuous_normalizedRatio_one.intervalIntegrable _ _)]
  have hstep : ∀ j : Fin 16,
      (11 / 100 : ℝ) * ((termIGridLB j : ℚ) : ℝ) ≤
        ∫ s in x j.val..x (j.val + 1), normalizedRatio 1 s := by
    intro j
    have hxj_nn : (0 : ℝ) ≤ x j.val :=
      Rat.cast_nonneg.mpr (termIGridPoint_nonneg j.val)
    have hdiff : x (j.val + 1) - x j.val = (11 / 100 : ℝ) := by
      dsimp only [x, termIGridPoint]
      push_cast
      ring
    have hle : x j.val ≤ x (j.val + 1) := by linarith
    have hconst : (∫ _s in x j.val..x (j.val + 1), ((termIGridLB j : ℚ) : ℝ)) =
        (11 / 100 : ℝ) * ((termIGridLB j : ℚ) : ℝ) := by
      simp [intervalIntegral.integral_const, hdiff]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const)
      (continuous_normalizedRatio_one.intervalIntegrable _ _)
      fun s hs => ?_
    have hrat_lb : ((termIGridLB j : ℚ) : ℝ) ≤
        ((normalizedRationalBounds (termIGridPoint j.val) 4 1).1 : ℝ) :=
      Rat.cast_le.mpr (termIGridLB_le_rationalBounds j)
    have hmem := (normalizedRatio_mem_rationalBounds (termIGridPoint_nonneg j.val) 4 1).1
    have hpt : ((termIGridLB j : ℚ) : ℝ) ≤ normalizedRatio 1 (x j.val) :=
      hrat_lb.trans hmem
    exact hpt.trans (normalizedRatio_monoOn_nonneg 1 hxj_nn (hxj_nn.trans hs.1) hs.1)
  have hsum_fin : (∑ k ∈ Finset.range 16, ∫ s in x k..x (k + 1), normalizedRatio 1 s) =
      ∑ j : Fin 16, ∫ s in x j.val..x (j.val + 1), normalizedRatio 1 s :=
    (Fin.sum_univ_eq_sum_range (fun k => ∫ s in x k..x (k + 1), normalizedRatio 1 s) 16).symm
  rw [hsum_fin]
  have hrat_sum : (284933 / 625000 : ℝ) =
      ∑ j : Fin 16, (11 / 100 : ℝ) * ((termIGridLB j : ℚ) : ℝ) := by
    rw [← Finset.mul_sum]
    have hq := congrArg (fun q : ℚ => (q : ℝ)) sum_termIGridLB_mul_step
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat] using hq.symm
  rw [hrat_sum]
  exact Finset.sum_le_sum fun j _ => hstep j

/-- `k`-plane `2⁴`-cell (`16` plaquettes per plane) tilted rate exponent
`E_k(q, s₀, β) = 16 * k * ((β - s₀) * q - ∫ s in s₀..β, (1 - normalizedRatio 1 s))`. -/
noncomputable def termIPocketRate (k : ℕ) (q s₀ β : ℝ) : ℝ :=
  16 * (k : ℝ) * ((β - s₀) * q - ∫ s in s₀..β, (1 - normalizedRatio 1 s))

/-- Equivalent log-partition presentation of `termIPocketRate` matching `Theorem A`'s corollary
`16 * k * ((β - s₀) * q - log (Z₁(s₀) / Z₁(β)))`. -/
theorem termIPocketRate_eq_log_partition (k : ℕ) (q s₀ β : ℝ) :
    termIPocketRate k q s₀ β =
      16 * (k : ℝ) * ((β - s₀) * q -
        Real.log (su2SinglePlaquettePartition s₀ / su2SinglePlaquettePartition β)) := by
  unfold termIPocketRate
  rw [integral_one_sub_normalizedRatio_one_eq_log_partition_ratio]

/-- Algebraic simplification cancelling `∫ 1 ds = β - s₀` inside `termIPocketRate`:
`termIPocketRate k q s₀ β = 16 * k * ((β - s₀) * (q - 1) + ∫ s in s₀..β, normalizedRatio 1 s)`. -/
theorem termIPocketRate_eq_shift_integral (k : ℕ) (q s₀ β : ℝ) :
    termIPocketRate k q s₀ β =
      16 * (k : ℝ) * ((β - s₀) * (q - 1) + ∫ s in s₀..β, normalizedRatio 1 s) := by
  unfold termIPocketRate
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_normalizedRatio_one.intervalIntegrable s₀ β),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Uniform rational lower bound on `termIPocketRate k q (β - 44 / 25) β` for all `β ≥ 2.0521`. -/
theorem termIPocketRate_ge_of_beta_ge (k : ℕ) (q : ℝ) {β : ℝ}
    (hβ : termIKPBetaFloor ≤ β) :
    16 * (k : ℝ) * ((44 / 25 : ℝ) * (q - 1) + 284933 / 625000) ≤
      termIPocketRate k q (β - termIKPShift) β := by
  rw [termIPocketRate_eq_shift_integral]
  have hsub : β - (β - termIKPShift) = (44 / 25 : ℝ) := by
    unfold termIKPShift; ring
  rw [hsub]
  have hint := integral_normalizedRatio_one_shift_ge_of_beta_ge hβ
  have hk : (0 : ℝ) ≤ 16 * (k : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hk

private theorem mul_exp_one_mul_exp_neg_lt_one_of_gt {C E : ℝ}
    (hgt : C < Real.exp (E - 1)) :
    C * Real.exp 1 * Real.exp (-E) < 1 := by
  have heq : Real.exp 1 * Real.exp (-E) = (Real.exp (E - 1))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1; ring
  rw [mul_assoc, heq, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
  exact hgt

private theorem exp_four_add_three_fifths_gt_80 :
    (80 : ℝ) < Real.exp (23 / 5 : ℝ) := by
  have he1 : (271 / 100 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he35 : (8 / 5 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by
    have h := Real.add_one_le_exp (3 / 5 : ℝ)
    linarith
  have hsplit : Real.exp (23 / 5 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (3 / 5 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; norm_num
  rw [hsplit]
  have hpow : (271 / 100 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by decide)
  have hnum : (80 : ℝ) < (271 / 100 : ℝ) ^ 4 * (8 / 5 : ℝ) := by norm_num
  exact lt_of_lt_of_le hnum (mul_le_mul (le_of_lt hpow) he35 (by norm_num)
    (pow_nonneg (Real.exp_pos 1).le 4))

private theorem exp_ten_gt_1200 :
    (1200 : ℝ) < Real.exp (10 : ℝ) := by
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hsplit : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hsplit]
  have hnum : (1200 : ℝ) < (5 / 2 : ℝ) ^ 10 := by norm_num
  exact lt_trans hnum (pow_lt_pow_left₀ he1 (by norm_num) (by decide))

/-- **KP `< 1` Certificate 1 — Fixed Single Plane `q ≥ 47 / 50` (`0.94`) Across All `β ≥ 2.0521`**:
`80 * e * exp (-E₁(0.94, β - 44/25, β)) < 1` and `0 < β - 44 / 25 < β`. -/
theorem kp_fixed_onePlane_094_lt_one {β : ℝ} (hβ : termIKPBetaFloor ≤ β) :
    0 < β - termIKPShift ∧ β - termIKPShift < β ∧
      (80 : ℝ) * Real.exp 1 *
        Real.exp (- termIPocketRate 1 (47 / 50) (β - termIKPShift) β) < 1 := by
  refine ⟨by unfold termIKPBetaFloor termIKPShift at *; linarith,
    by unfold termIKPShift; linarith, ?_⟩
  apply mul_exp_one_mul_exp_neg_lt_one_of_gt
  have hE := termIPocketRate_ge_of_beta_ge 1 (47 / 50) hβ
  have h23 : (23 / 5 : ℝ) ≤ termIPocketRate 1 (47 / 50) (β - termIKPShift) β - 1 := by
    linarith
  exact lt_of_lt_of_le exp_four_add_three_fifths_gt_80 (Real.exp_le_exp.mpr h23)

/-- **KP `< 1` Certificate 2 — 1-Plane Localized 4-Tube Pocket `q ≥ 61 / 50` (`1.22`, All `6` Planes)
Across All `β ≥ 2.0521`**:
`6 * 80 * e * exp (-E₁(1.22, β - 44/25, β)) < 1`. -/
theorem kp_onePlane_fourTube_122_lt_one {β : ℝ} (hβ : termIKPBetaFloor ≤ β) :
    (6 * 80 : ℝ) * Real.exp 1 *
      Real.exp (- termIPocketRate 1 (61 / 50) (β - termIKPShift) β) < 1 := by
  apply mul_exp_one_mul_exp_neg_lt_one_of_gt
  have hE := termIPocketRate_ge_of_beta_ge 1 (61 / 50) hβ
  have h10 : (10 : ℝ) ≤ termIPocketRate 1 (61 / 50) (β - termIKPShift) β - 1 := by
    linarith
  exact lt_of_lt_of_le (lt_trans (by norm_num : (6 * 80 : ℝ) < 1200) exp_ten_gt_1200)
    (Real.exp_le_exp.mpr h10)

/-- **KP `< 1` Certificate 3 — 1-Plane Localized 4-Tube Collective Zero `q ≥ 5 / 4` (`1.25`, All `6` Planes)
Across All `β ≥ 2.0521`**:
`6 * 80 * e * exp (-E₁(1.25, β - 44/25, β)) < 1`. -/
theorem kp_onePlane_fourTube_125_lt_one {β : ℝ} (hβ : termIKPBetaFloor ≤ β) :
    (6 * 80 : ℝ) * Real.exp 1 *
      Real.exp (- termIPocketRate 1 (5 / 4) (β - termIKPShift) β) < 1 := by
  apply mul_exp_one_mul_exp_neg_lt_one_of_gt
  have hE := termIPocketRate_ge_of_beta_ge 1 (5 / 4) hβ
  have h10 : (10 : ℝ) ≤ termIPocketRate 1 (5 / 4) (β - termIKPShift) β - 1 := by
    linarith
  exact lt_of_lt_of_le (lt_trans (by norm_num : (6 * 80 : ℝ) < 1200) exp_ten_gt_1200)
    (Real.exp_le_exp.mpr h10)

/-- **KP `< 1` Certificate 4 — 2-Plane Non-Abelian Commutator Pair `q ≥ 47 / 50` (`0.94`, All `15` Pairs)
Across All `β ≥ 2.0521`**:
`15 * 80 * e * exp (-E₂(0.94, β - 44/25, β)) < 1`. -/
theorem kp_twoPlane_commutatorPair_094_lt_one {β : ℝ} (hβ : termIKPBetaFloor ≤ β) :
    (15 * 80 : ℝ) * Real.exp 1 *
      Real.exp (- termIPocketRate 2 (47 / 50) (β - termIKPShift) β) < 1 := by
  apply mul_exp_one_mul_exp_neg_lt_one_of_gt
  have hE := termIPocketRate_ge_of_beta_ge 2 (47 / 50) hβ
  have h10 : (10 : ℝ) ≤ termIPocketRate 2 (47 / 50) (β - termIKPShift) β - 1 := by
    linarith
  have h1200 : (15 * 80 : ℝ) = 1200 := by norm_num
  rw [h1200]
  exact lt_of_lt_of_le exp_ten_gt_1200 (Real.exp_le_exp.mpr h10)

/-- **KP `< 1` Certificate 5 — 96-Plaquette Isotropic `2⁴`-Cell Average `q₉₆ ≥ 47 / 50` (`0.94`)
Across All `β ≥ 2.0521`**:
`80 * e * exp (-E₆(0.94, β - 44/25, β)) < 1`. -/
theorem kp_cell96_average_094_lt_one {β : ℝ} (hβ : termIKPBetaFloor ≤ β) :
    (80 : ℝ) * Real.exp 1 *
      Real.exp (- termIPocketRate 6 (47 / 50) (β - termIKPShift) β) < 1 := by
  apply mul_exp_one_mul_exp_neg_lt_one_of_gt
  have hE := termIPocketRate_ge_of_beta_ge 6 (47 / 50) hβ
  have h23 : (23 / 5 : ℝ) ≤ termIPocketRate 6 (47 / 50) (β - termIKPShift) β - 1 := by
    linarith
  exact lt_of_lt_of_le exp_four_add_three_fifths_gt_80 (Real.exp_le_exp.mpr h23)

/-! ## Section 1B: Trapezoidal Closed-`2⁴`-Block Multiplicity-`1` Tiling & `wilsonMeasure` Bad-Pocket KP Closure -/

/-- Oriented coordinate planes `(μ, ν)` (`0 ≤ μ < ν < 4`) of the 4D hypercubic lattice (`6` planes). -/
abbrev Plane4D := { P : Fin 4 × Fin 4 // P.1 < P.2 }

theorem card_plane4D : Fintype.card Plane4D = 6 := by decide

theorem card_powersetCard_two_plane4D :
    (Finset.powersetCard 2 (Finset.univ : Finset Plane4D)).card = 15 := by decide

/-- Width-`2` block profile `k = (2, 2, 2, 2)` for `2⁴` closed rectangular Wilson blocks. -/
def twoBlockWidth : Fin 4 → ℕ := fun _ => 2

theorem twoBlockWidth_pos (i : Fin 4) : 0 < twoBlockWidth i := by
  unfold twoBlockWidth; decide

/-- 1D trapezoidal reflection-symmetric weight on `{0, 1, 2}`:
`1` on `{0, 1}` (and `0` at `2`) along in-plane axes `i ∈ {μ, ν}`, and `(1 / 2, 1, 1 / 2)` along
perpendicular axes `i ∉ {μ, ν}` so site-reflected shared faces sum to multiplicity `1/2 + 1/2 = 1`. -/
noncomputable def trapAxisWeight (P : Plane4D) (i : Fin 4) (c : Fin 3) : ℝ :=
  if i = P.1.1 ∨ i = P.1.2 then
    if c.val < 2 then 1 else 0
  else
    if c.val = 1 then 1 else 1 / 2

theorem trapAxisWeight_nonneg (P : Plane4D) (i : Fin 4) (c : Fin 3) :
    0 ≤ trapAxisWeight P i c := by
  unfold trapAxisWeight
  split_ifs <;> norm_num

theorem sum_trapAxisWeight (P : Plane4D) (i : Fin 4) :
    (∑ c : Fin 3, trapAxisWeight P i c) = 2 := by
  simp only [Fin.sum_univ_three, trapAxisWeight, Fin.val_zero, Fin.val_one, Fin.val_two]
  by_cases h : i = P.1.1 ∨ i = P.1.2 <;> simp [h] <;> norm_num

/-- Local reference site `(c₀, c₁, c₂, c₃)` (`c_i ∈ {0, 1, 2}`) embedded into `Site4D L`. -/
def localTrapSite (L : Fin 4 → ℕ) (c : Fin 4 → Fin 3) : Site4D L :=
  fun i => ((c i).val : ZMod (L i))

/-- Reflection-symmetric trapezoidal closed-`2⁴`-block average plaquette defect on plane `P`:
`q̄_P(U) = (1 / 16) ∑_{c : Fin 4 → Fin 3} (∏_i w_{P, i}(c_i)) (1 - Re Tr U_{(c, P)} / N)`. -/
noncomputable def trapezoidalPlaneBlockDefect {N : ℕ} {L : Fin 4 → ℕ}
    (P : Plane4D) (U : GaugeConfig N L) : ℝ :=
  (1 / 16 : ℝ) * ∑ c : Fin 4 → Fin 3,
    (∏ i : Fin 4, trapAxisWeight P i (c i)) *
      (1 - ((plaquetteHolonomy U ⟨(localTrapSite L c, P.1), P.2⟩).1.trace.re) / (N : ℝ))

theorem continuous_trapezoidalPlaneBlockDefect {N : ℕ} {L : Fin 4 → ℕ} (P : Plane4D) :
    Continuous (trapezoidalPlaneBlockDefect (N := N) (L := L) P) := by
  unfold trapezoidalPlaneBlockDefect
  refine continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_const.mul ?_)
  have htr : Continuous (fun U : GaugeConfig N L =>
      (plaquetteHolonomy U ⟨(localTrapSite L c, P.1), P.2⟩).1.trace.re) :=
    Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy ⟨(localTrapSite L c, P.1), P.2⟩).subtype_val.matrix_trace)
  exact continuous_const.sub (htr.div_const _)

/-- Closed-block locality: `trapezoidalPlaneBlockDefect P` depends only on links inside
`IsWilsonClosedBlockLink twoBlockWidth` whenever `L i ≥ 4` for all `i`. -/
theorem trapezoidalPlaneBlockDefect_supp {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (hL4 : ∀ i : Fin 4, 4 ≤ L i) (P : Plane4D) (U₁ U₂ : GaugeConfig N L)
    (hU : ∀ e : Link4D L, IsWilsonClosedBlockLink twoBlockWidth e → U₁ e = U₂ e) :
    trapezoidalPlaneBlockDefect P U₁ = trapezoidalPlaneBlockDefect P U₂ := by
  unfold trapezoidalPlaneBlockDefect
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases P with ⟨⟨μ, ν⟩, hμν⟩
  by_cases hμ2 : (c μ).val < 2
  · by_cases hν2 : (c ν).val < 2
    · congr 2
      have hne : μ ≠ ν := ne_of_lt hμν
      have hcval (i : Fin 4) : (localTrapSite L c i).val = (c i).val := by
        dsimp only [localTrapSite]
        exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (c i).isLt (by have := hL4 i; omega))
      have hshift_val (α : Fin 4) (hα2 : (c α).val < 2) (i : Fin 4) :
          (shiftSite (localTrapSite L c) α i).val =
            if i = α then (c α).val + 1 else (c i).val := by
        unfold shiftSite
        by_cases hi : i = α
        · subst hi
          simp only [Function.update_self, ↓reduceIte, localTrapSite]
          rw [show (((c i).val : ZMod (L i)) + 1) = ((((c i).val + 1 : ℕ)) : ZMod (L i)) by
            push_cast; rfl]
          exact ZMod.val_natCast_of_lt (by have := hL4 i; omega)
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte, hcval i]
      have he1 : IsWilsonClosedBlockLink twoBlockWidth (localTrapSite L c, μ) := by
        intro i; dsimp only [twoBlockWidth]
        by_cases hi : μ = i
        · subst hi; simp [hcval μ, hμ2]
        · simp only [hi, ↓reduceIte, hcval i]; have := (c i).isLt; omega
      have he2 : IsWilsonClosedBlockLink twoBlockWidth (shiftSite (localTrapSite L c) μ, ν) := by
        intro i; dsimp only [twoBlockWidth]
        by_cases hi : ν = i
        · subst hi
          simp only [↓reduceIte, hshift_val μ hμ2 ν, hne.symm, hν2]
        · simp only [hi, ↓reduceIte, hshift_val μ hμ2 i]
          split_ifs
          · omega
          · have := (c i).isLt; omega
      have he3 : IsWilsonClosedBlockLink twoBlockWidth (shiftSite (localTrapSite L c) ν, μ) := by
        intro i; dsimp only [twoBlockWidth]
        by_cases hi : μ = i
        · subst hi
          simp only [↓reduceIte, hshift_val ν hν2 μ, hne, hμ2]
        · simp only [hi, ↓reduceIte, hshift_val ν hν2 i]
          split_ifs
          · omega
          · have := (c i).isLt; omega
      have he4 : IsWilsonClosedBlockLink twoBlockWidth (localTrapSite L c, ν) := by
        intro i; dsimp only [twoBlockWidth]
        by_cases hi : ν = i
        · subst hi; simp [hcval ν, hν2]
        · simp only [hi, ↓reduceIte, hcval i]; have := (c i).isLt; omega
      unfold plaquetteHolonomy
      dsimp only
      rw [hU _ he1, hU _ he2, hU _ he3, hU _ he4]
    · have hw0 : trapAxisWeight ⟨(μ, ν), hμν⟩ ν (c ν) = 0 := by
        simp [trapAxisWeight, hν2]
      have hprod0 : (∏ i : Fin 4, trapAxisWeight ⟨(μ, ν), hμν⟩ i (c i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ν) hw0
      simp [hprod0]
  · have hw0 : trapAxisWeight ⟨(μ, ν), hμν⟩ μ (c μ) = 0 := by
      simp [trapAxisWeight, hμ2]
    have hprod0 : (∏ i : Fin 4, trapAxisWeight ⟨(μ, ν), hμν⟩ i (c i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ μ) hw0
    simp [hprod0]

private theorem re_trace_conj_sun {N : ℕ} (g H : SUN N) :
    (g * H * g⁻¹).1.trace.re = H.1.trace.re := by
  have htr : (g * H * g⁻¹).1.trace = H.1.trace := by
    change (g.1 * H.1 * (g⁻¹).1).trace = H.1.trace
    rw [Matrix.trace_mul_cycle]
    have hinv : (g⁻¹ * g).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [inv_mul_cancel]; rfl
    change ((g⁻¹ * g).1 * H.1).trace = H.1.trace
    rw [hinv, Matrix.one_mul]
  exact congrArg Complex.re htr

private theorem group_four_refl_right {G : Type*} [Group G] (a b c d : G) :
    d * (c * b⁻¹ * a⁻¹ * d) * d⁻¹ = (a * b * c⁻¹ * d⁻¹)⁻¹ := by group

private theorem group_four_refl_left {G : Type*} [Group G] (a b c d : G) :
    a * (a⁻¹ * d * c * b⁻¹) * a⁻¹ = (a * b * c⁻¹ * d⁻¹)⁻¹ := by group

private theorem group_four_refl_both {G : Type*} [Group G] (a b c d : G) :
    (a * b) * (c⁻¹ * d⁻¹ * a * b) * (a * b)⁻¹ = a * b * c⁻¹ * d⁻¹ := by group

/-- 1D placed coordinate of `c ∈ Fin 3` under block reflection/shift `s : ZMod (2 * m)` (`k = 2`). -/
def placeTrapCoord {l m : ℕ} (h : l = 2 * (m * 2)) (s : ZMod (2 * m))
    (inPlane : Bool) (c : Fin 3) : ZMod l :=
  if s.val % 2 = 0 then
    ((c.val : ℕ) : ZMod l) + wilsonAxisBlockShift h s
  else
    ((2 : ℕ) : ZMod l) - ((c.val : ℕ) : ZMod l) - (if inPlane then 1 else 0) +
      wilsonAxisBlockShift h s

/-- 4D placed anchor site of `(t, c)` for a plaquette in coordinate plane `P`. -/
def placedTrapSite {L M : Fin 4 → ℕ} (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    (P : Plane4D) (t : WilsonBlockIndex M) (c : Fin 4 → Fin 3) : Site4D L :=
  fun i => placeTrapCoord (hL i) (t i) (decide (i = P.1.1 ∨ i = P.1.2)) (c i)

private theorem placedWilsonLink_localTrapSite
    {L M : Fin 4 → ℕ} (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {μ ν : Fin 4} (hμν : μ < ν) (t : WilsonBlockIndex M) (c : Fin 4 → Fin 3) :
    let P : Plane4D := ⟨(μ, ν), hμν⟩
    let y : Site4D L := placedTrapSite hL P t c
    placedWilsonLink hL Finset.univ t (localTrapSite L c, μ) =
      (if (t ν).val % 2 = 0 then y else shiftSite y ν, μ) ∧
    placedWilsonLink hL Finset.univ t (localTrapSite L c, ν) =
      (if (t μ).val % 2 = 0 then y else shiftSite y μ, ν) ∧
    placedWilsonLink hL Finset.univ t (shiftSite (localTrapSite L c) μ, ν) =
      (if (t μ).val % 2 = 0 then shiftSite y μ else y, ν) ∧
    placedWilsonLink hL Finset.univ t (shiftSite (localTrapSite L c) ν, μ) =
      (if (t ν).val % 2 = 0 then shiftSite y ν else y, μ) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  have hy_μ : placedTrapSite hL ⟨(μ, ν), hμν⟩ t c μ =
      placeTrapCoord (hL μ) (t μ) true (c μ) := by
    simp [placedTrapSite]
  have hy_ν : placedTrapSite hL ⟨(μ, ν), hμν⟩ t c ν =
      placeTrapCoord (hL ν) (t ν) true (c ν) := by
    simp [placedTrapSite]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [placedWilsonLink, localTrapSite, twoBlockWidth]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hiν : i = ν
    · rw [hiν]
      simp only [hne, ↓reduceIte]
      by_cases hp : (t ν).val % 2 = 0
      · simp only [hp, ↓reduceIte]; rw [hy_ν]; simp [placeTrapCoord, hp]
      · simp only [hp, ↓reduceIte, shiftSite, Function.update_self]
        rw [hy_ν]; simp only [placeTrapCoord, hp, ↓reduceIte]; ring
    · have hsh : (if (t ν).val % 2 = 0 then placedTrapSite hL ⟨(μ, ν), hμν⟩ t c
          else shiftSite (placedTrapSite hL ⟨(μ, ν), hμν⟩ t c) ν) i =
          placedTrapSite hL ⟨(μ, ν), hμν⟩ t c i := by
        split_ifs <;> simp [shiftSite, Function.update_of_ne hiν]
      rw [hsh]
      dsimp only [placedTrapSite, placeTrapCoord]
      by_cases hiμ : i = μ
      · rw [hiμ]; simp
      · have hne_μi : μ ≠ i := fun h => hiμ h.symm
        simp [hiμ, hiν, hne_μi]
  · refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [placedWilsonLink, localTrapSite, twoBlockWidth]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hiμ : i = μ
    · rw [hiμ]
      simp only [hne.symm, ↓reduceIte]
      by_cases hp : (t μ).val % 2 = 0
      · simp only [hp, ↓reduceIte]; rw [hy_μ]; simp [placeTrapCoord, hp]
      · simp only [hp, ↓reduceIte, shiftSite, Function.update_self]
        rw [hy_μ]; simp only [placeTrapCoord, hp, ↓reduceIte]; ring
    · have hsh : (if (t μ).val % 2 = 0 then placedTrapSite hL ⟨(μ, ν), hμν⟩ t c
          else shiftSite (placedTrapSite hL ⟨(μ, ν), hμν⟩ t c) μ) i =
          placedTrapSite hL ⟨(μ, ν), hμν⟩ t c i := by
        split_ifs <;> simp [shiftSite, Function.update_of_ne hiμ]
      rw [hsh]
      dsimp only [placedTrapSite, placeTrapCoord]
      by_cases hiν : i = ν
      · rw [hiν]; simp
      · have hne_νi : ν ≠ i := fun h => hiν h.symm
        simp [hiμ, hiν, hne_νi]
  · refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [placedWilsonLink, twoBlockWidth]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hiμ : i = μ
    · rw [hiμ]
      simp only [shiftSite, Function.update_self, localTrapSite, hne.symm, ↓reduceIte]
      by_cases hp : (t μ).val % 2 = 0
      · simp only [hp, ↓reduceIte, Function.update_self]; rw [hy_μ]
        simp only [placeTrapCoord, hp, ↓reduceIte]; ring
      · simp only [hp, ↓reduceIte]; rw [hy_μ]
        simp only [placeTrapCoord, hp, ↓reduceIte]; ring
    · have hshL : shiftSite (localTrapSite L c) μ i = ((c i).val : ZMod (L i)) := by
        simp [shiftSite, Function.update_of_ne hiμ, localTrapSite]
      have hshR : (if (t μ).val % 2 = 0 then shiftSite (placedTrapSite hL ⟨(μ, ν), hμν⟩ t c) μ
          else placedTrapSite hL ⟨(μ, ν), hμν⟩ t c) i =
          placedTrapSite hL ⟨(μ, ν), hμν⟩ t c i := by
        split_ifs <;> simp [shiftSite, Function.update_of_ne hiμ]
      rw [hshL, hshR]
      dsimp only [placedTrapSite, placeTrapCoord]
      by_cases hiν : i = ν
      · rw [hiν]; simp
      · have hne_νi : ν ≠ i := fun h => hiν h.symm
        simp [hiμ, hiν, hne_νi]
  · refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [placedWilsonLink, twoBlockWidth]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hiν : i = ν
    · rw [hiν]
      simp only [shiftSite, Function.update_self, localTrapSite, hne, ↓reduceIte]
      by_cases hp : (t ν).val % 2 = 0
      · simp only [hp, ↓reduceIte, Function.update_self]; rw [hy_ν]
        simp only [placeTrapCoord, hp, ↓reduceIte]; ring
      · simp only [hp, ↓reduceIte]; rw [hy_ν]
        simp only [placeTrapCoord, hp, ↓reduceIte]; ring
    · have hshL : shiftSite (localTrapSite L c) ν i = ((c i).val : ZMod (L i)) := by
        simp [shiftSite, Function.update_of_ne hiν, localTrapSite]
      have hshR : (if (t ν).val % 2 = 0 then shiftSite (placedTrapSite hL ⟨(μ, ν), hμν⟩ t c) ν
          else placedTrapSite hL ⟨(μ, ν), hμν⟩ t c) i =
          placedTrapSite hL ⟨(μ, ν), hμν⟩ t c i := by
        split_ifs <;> simp [shiftSite, Function.update_of_ne hiν]
      rw [hshL, hshR]
      dsimp only [placedTrapSite, placeTrapCoord]
      by_cases hiμ : i = μ
      · rw [hiμ]; simp
      · have hne_μi : μ ≠ i := fun h => hiμ h.symm
        simp [hiμ, hiν, hne_μi]

private theorem plaquetteHolonomy_wilsonBlockMoveOn_re_trace
    {N : ℕ} {L M : Fin 4 → ℕ} (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    (P : Plane4D) (t : WilsonBlockIndex M) (c : Fin 4 → Fin 3) (U : GaugeConfig N L) :
    (plaquetteHolonomy (wilsonBlockMoveOn hL Finset.univ t U)
        ⟨(localTrapSite L c, P.1), P.2⟩).1.trace.re =
      (plaquetteHolonomy U ⟨(placedTrapSite hL P t c, P.1), P.2⟩).1.trace.re := by
  rcases P with ⟨⟨μ, ν⟩, hμν⟩
  rcases placedWilsonLink_localTrapSite hL hμν t c with ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold plaquetteHolonomy
  dsimp only
  simp only [wilsonBlockMoveOn, Finset.mem_univ, true_and, h1, h2, h3, h4]
  set y : Site4D L := placedTrapSite hL ⟨(μ, ν), hμν⟩ t c
  set a := U (y, μ)
  set b := U (shiftSite y μ, ν)
  set c' := U (shiftSite y ν, μ)
  set d := U (y, ν)
  by_cases hpμ : (t μ).val % 2 = 0 <;> by_cases hpν : (t ν).val % 2 = 0
  · simp [hpμ, hpν]; rfl
  · simp only [hpμ, hpν, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, inv_inv]
    rw [← re_trace_conj_sun d (c' * b⁻¹ * a⁻¹ * d), group_four_refl_right, re_trace_sun_inv]
  · simp only [hpμ, hpν, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, inv_inv]
    rw [← re_trace_conj_sun a (a⁻¹ * d * c' * b⁻¹), group_four_refl_left, re_trace_sun_inv]
  · simp only [hpμ, hpν, ne_eq, not_false_eq_true, ↓reduceIte, inv_inv]
    rw [← re_trace_conj_sun (a * b) (c'⁻¹ * d⁻¹ * a * b), group_four_refl_both]

private theorem wilsonAxisBlockShift_natCast {l m k : ℕ} (h : l = 2 * (m * k)) (t : ℕ) :
    wilsonAxisBlockShift h (t : ZMod (2 * m)) = ((t * k : ℕ) : ZMod l) := by
  rw [← Int.cast_natCast (R := ZMod (2 * m)) t, wilsonAxisBlockShift, ZMod.lift_coe]
  change ((t : ℤ) : ZMod l) * (k : ZMod l) = _
  simp only [Int.cast_natCast, Nat.cast_mul]

private def blockTwoModEquiv (m : ℕ) [NeZero m] : Fin m × Fin 2 ≃ ZMod (2 * m) :=
  letI : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  { toFun := fun ⟨q, r⟩ => ((2 * q.val + r.val : ℕ) : ZMod (2 * m))
    invFun := fun s =>
      (⟨s.val / 2, by have := ZMod.val_lt s; omega⟩,
        ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩)
    left_inv := fun ⟨q, r⟩ => by
      have hlt : 2 * q.val + r.val < 2 * m := by have := q.isLt; have := r.isLt; omega
      ext <;> simp only [ZMod.val_natCast_of_lt hlt] <;> omega
    right_inv := fun s => by
      simp only
      have hdiv : 2 * (s.val / 2) + s.val % 2 = s.val := Nat.div_add_mod s.val 2
      rw [hdiv, ZMod.natCast_zmod_val] }

private def blockFourModEquiv {l m : ℕ} [NeZero m] (h : l = 2 * (m * 2)) :
    Fin m × Fin 4 ≃ ZMod l :=
  letI : NeZero l := ⟨by have := NeZero.pos m; omega⟩
  { toFun := fun ⟨q, u⟩ => ((4 * q.val + u.val : ℕ) : ZMod l)
    invFun := fun y =>
      (⟨y.val / 4, by have := ZMod.val_lt y; omega⟩,
        ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩)
    left_inv := fun ⟨q, u⟩ => by
      have hlt : 4 * q.val + u.val < l := by have := q.isLt; have := u.isLt; omega
      ext <;> simp only [ZMod.val_natCast_of_lt hlt] <;> omega
    right_inv := fun y => by
      simp only
      have hdiv : 4 * (y.val / 4) + y.val % 4 = y.val := Nat.div_add_mod y.val 4
      rw [hdiv, ZMod.natCast_zmod_val] }

private theorem placeTrapCoord_even {l m : ℕ} [NeZero m] (h : l = 2 * (m * 2))
    (q : Fin m) (inPlane : Bool) (c : Fin 3) :
    placeTrapCoord h (blockTwoModEquiv m (q, 0)) inPlane c =
      ((4 * q.val + c.val : ℕ) : ZMod l) := by
  have h2m : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have hlt : 2 * q.val + 0 < 2 * m := by have := q.isLt; omega
  have hval : (blockTwoModEquiv m (q, 0)).val = 2 * q.val := by
    change (((2 * q.val + 0 : ℕ) : ZMod (2 * m))).val = 2 * q.val
    rw [@ZMod.val_natCast_of_lt (2 * m) (2 * q.val + 0) hlt, Nat.add_zero]
  have hev : (blockTwoModEquiv m (q, 0)).val % 2 = 0 := by rw [hval]; omega
  unfold placeTrapCoord
  rw [ite_eq_left hev]
  have hsh : wilsonAxisBlockShift h (blockTwoModEquiv m (q, 0)) =
      ((4 * q.val : ℕ) : ZMod l) := by
    calc
      wilsonAxisBlockShift h (blockTwoModEquiv m (q, 0))
          = wilsonAxisBlockShift h (((2 * q.val : ℕ)) : ZMod (2 * m)) := by
              change wilsonAxisBlockShift h (((2 * q.val + 0 : ℕ)) : ZMod (2 * m)) = _
              rw [Nat.add_zero]
      _ = ((2 * q.val * 2 : ℕ) : ZMod l) := wilsonAxisBlockShift_natCast h (2 * q.val)
      _ = ((4 * q.val : ℕ) : ZMod l) := by congr 1; omega
  rw [hsh, Nat.cast_add, add_comm]

private theorem placeTrapCoord_odd {l m : ℕ} [NeZero m] (h : l = 2 * (m * 2))
    (q : Fin m) (inPlane : Bool) (c : Fin 3) :
    placeTrapCoord h (blockTwoModEquiv m (q, 1)) inPlane c =
      ((4 * q.val + 4 : ℕ) : ZMod l) - ((c.val : ℕ) : ZMod l) - (if inPlane then 1 else 0) := by
  have hlt : 2 * q.val + 1 < 2 * m := by have := q.isLt; omega
  have hval : (blockTwoModEquiv m (q, 1)).val = 2 * q.val + 1 := by
    change (((2 * q.val + 1 : ℕ) : ZMod (2 * m))).val = 2 * q.val + 1
    exact @ZMod.val_natCast_of_lt (2 * m) (2 * q.val + 1) hlt
  have hodd : (blockTwoModEquiv m (q, 1)).val % 2 ≠ 0 := by rw [hval]; omega
  unfold placeTrapCoord
  rw [ite_eq_right hodd]
  have hsh : wilsonAxisBlockShift h (blockTwoModEquiv m (q, 1)) =
      ((4 * q.val + 2 : ℕ) : ZMod l) := by
    calc
      wilsonAxisBlockShift h (blockTwoModEquiv m (q, 1))
          = wilsonAxisBlockShift h (((2 * q.val + 1 : ℕ)) : ZMod (2 * m)) := rfl
      _ = (((2 * q.val + 1) * 2 : ℕ) : ZMod l) := wilsonAxisBlockShift_natCast h (2 * q.val + 1)
      _ = ((4 * q.val + 2 : ℕ) : ZMod l) := by congr 1; omega
  rw [hsh]
  push_cast
  ring

/-- **1D Trapezoidal Partition-of-Unity Theorem (`k = 2`)**:
Along both in-plane (`inPlane = true`, weights `(1, 1, 0)`) and perpendicular (`inPlane = false`,
trapezoidal weights `(1/2, 1, 1/2)`) axes, summing over all `2 * m` reflected blocks visits every
fine coordinate `y : ZMod l` with exact weight `1`. -/
theorem sum_trapAxisWeight_placeTrapCoord {l m : ℕ} [NeZero l] [NeZero m]
    (h : l = 2 * (m * 2)) (P : Plane4D) (i : Fin 4) (f : ZMod l → ℝ) :
    (∑ s : ZMod (2 * m), ∑ c : Fin 3,
      trapAxisWeight P i c *
        f (placeTrapCoord h s (decide (i = P.1.1 ∨ i = P.1.2)) c)) =
      ∑ y : ZMod l, f y := by
  have hfour : ∀ g : ZMod l → ℝ,
      (∑ q : Fin m, (g ((4 * q.val + 0 : ℕ) : ZMod l) + g ((4 * q.val + 1 : ℕ) : ZMod l) +
        g ((4 * q.val + 2 : ℕ) : ZMod l) + g ((4 * q.val + 3 : ℕ) : ZMod l))) =
        ∑ y : ZMod l, g y := by
    intro g
    rw [← Fintype.sum_equiv (blockFourModEquiv h)
      (fun p : Fin m × Fin 4 => g (blockFourModEquiv h p)) g (fun _ => rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.sum_univ_four, blockFourModEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  rw [← Fintype.sum_equiv (blockTwoModEquiv m)
    (fun p : Fin m × Fin 2 => ∑ c : Fin 3,
      trapAxisWeight P i c *
        f (placeTrapCoord h (blockTwoModEquiv m p) (decide (i = P.1.1 ∨ i = P.1.2)) c))
    _ (fun _ => rfl),
    Fintype.sum_prod_type]
  by_cases hin : i = P.1.1 ∨ i = P.1.2
  · rw [← hfour f]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, trapAxisWeight, hin, decide_true, ↓reduceIte,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      placeTrapCoord_even h, placeTrapCoord_odd h]
    have e0 : f (4 * (q.val : ZMod l)) = f ((4 * q.val + 0 : ℕ) : ZMod l) := by
      congr 1; push_cast; ring
    have e1 : f (4 * (q.val : ZMod l) + 1) = f ((4 * q.val + 1 : ℕ) : ZMod l) := by
      congr 1; push_cast; ring
    have e2 : f (4 * (q.val : ZMod l) + 4 - 1 - 1) = f ((4 * q.val + 2 : ℕ) : ZMod l) := by
      congr 1; push_cast; ring
    have e3 : f (4 * (q.val : ZMod l) + 4 - 0 - 1) = f ((4 * q.val + 3 : ℕ) : ZMod l) := by
      congr 1; push_cast; ring
    simp only [Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    push_cast at e0 e1 e2 e3 ⊢
    linarith [e0, e1, e2, e3]
  · have hsplit :
      (∑ q : Fin m, ∑ x : Fin 2, ∑ c : Fin 3,
          trapAxisWeight P i c *
            f (placeTrapCoord h (blockTwoModEquiv m (q, x)) (decide (i = P.1.1 ∨ i = P.1.2)) c)) =
        (1 / 2 : ℝ) * (∑ q : Fin m,
          (f ((4 * q.val + 0 : ℕ) : ZMod l) + f ((4 * q.val + 1 : ℕ) : ZMod l) +
            f ((4 * q.val + 2 : ℕ) : ZMod l) + f ((4 * q.val + 3 : ℕ) : ZMod l))) +
        (1 / 2 : ℝ) * (∑ q : Fin m,
          (f (((4 * q.val + 0 : ℕ) : ZMod l) + 1) + f (((4 * q.val + 1 : ℕ) : ZMod l) + 1) +
            f (((4 * q.val + 2 : ℕ) : ZMod l) + 1) + f (((4 * q.val + 3 : ℕ) : ZMod l) + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, trapAxisWeight, hin, decide_false,
        Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        placeTrapCoord_even h, placeTrapCoord_odd h]
      have a3 : f (((4 * q.val + 4 : ℕ) : ZMod l) - ((0 : ℕ) : ZMod l) - 0) =
          f (((4 * q.val + 3 : ℕ) : ZMod l) + 1) := by congr 1; push_cast; ring
      have a4 : f (((4 * q.val + 4 : ℕ) : ZMod l) - ((1 : ℕ) : ZMod l) - 0) =
          f ((4 * q.val + 3 : ℕ) : ZMod l) := by congr 1; push_cast; ring
      have a5 : f (((4 * q.val + 4 : ℕ) : ZMod l) - ((2 : ℕ) : ZMod l) - 0) =
          f ((4 * q.val + 2 : ℕ) : ZMod l) := by congr 1; push_cast; ring
      have b0 : f (((4 * q.val + 0 : ℕ) : ZMod l) + 1) =
          f ((4 * q.val + 1 : ℕ) : ZMod l) := by congr 1; push_cast; ring
      have b1 : f (((4 * q.val + 1 : ℕ) : ZMod l) + 1) =
          f ((4 * q.val + 2 : ℕ) : ZMod l) := by congr 1; push_cast; ring
      have b2 : f (((4 * q.val + 2 : ℕ) : ZMod l) + 1) =
          f ((4 * q.val + 3 : ℕ) : ZMod l) := by congr 1; push_cast; ring
      rw [a3, a4, a5, b0, b1, b2]
      norm_num
      ring
    rw [hsplit, hfour f, hfour (fun y => f (y + 1))]
    have hshift_sum : (∑ y : ZMod l, f (y + 1)) = ∑ y : ZMod l, f y :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod l)) (fun y => f (y + 1)) f (fun _ => rfl)
    rw [hshift_sum]
    ring

/-- **4D Simultaneous All-Plane Multiplicity-`1` Block Disseminated Partition-of-Unity**:
For **every** coordinate plane `P : Plane4D` and **every** configuration `U : GaugeConfig N L`,
summing `16 * wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U` over all
`t : WilsonBlockIndex M` equals the exact plane defect sum across all sites of the 4D torus `L`. -/
theorem sum_wilsonRectBlockPlace_trapezoidalPlaneBlockDefect_eq
    {N : ℕ} {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    (P : Plane4D) (U : GaugeConfig N L) :
    (∑ t : WilsonBlockIndex M,
      16 * wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U) =
      ∑ y : Site4D L, (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)) := by
  let φ : Site4D L → ℝ := fun y =>
    1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)
  have hterm : ∀ t : WilsonBlockIndex M,
      16 * wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U =
        ∑ c : Fin 4 → Fin 3, (∏ i : Fin 4, trapAxisWeight P i (c i)) *
          φ (placedTrapSite hL P t c) := by
    intro t
    unfold wilsonRectBlockPlace trapezoidalPlaneBlockDefect
    rw [← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [plaquetteHolonomy_wilsonBlockMoveOn_re_trace hL P t c U]
  simp_rw [hterm]
  let Pair (i : Fin 4) := ZMod (2 * M i) × Fin 3
  let eqPair : (WilsonBlockIndex M × (Fin 4 → Fin 3)) ≃
      (((Pair 0 × Pair 1) × Pair 2) × Pair 3) :=
    { toFun := fun ⟨t, c⟩ => ((((t 0, c 0), (t 1, c 1)), (t 2, c 2)), (t 3, c 3))
      invFun := fun ⟨⟨⟨p₀, p₁⟩, p₂⟩, p₃⟩ =>
        (fun | 0 => p₀.1 | 1 => p₁.1 | 2 => p₂.1 | 3 => p₃.1,
         fun | 0 => p₀.2 | 1 => p₁.2 | 2 => p₂.2 | 3 => p₃.2)
      left_inv := fun ⟨t, c⟩ => by
        ext i <;> fin_cases i <;> rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  let eqSite : (((ZMod (L 0) × ZMod (L 1)) × ZMod (L 2)) × ZMod (L 3)) ≃ Site4D L :=
    { toFun := fun ⟨⟨⟨y₀, y₁⟩, y₂⟩, y₃⟩ => fun | 0 => y₀ | 1 => y₁ | 2 => y₂ | 3 => y₃
      invFun := fun y => (((y 0, y 1), y 2), y 3)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  let W (i : Fin 4) (p : Pair i) : ℝ := trapAxisWeight P i p.2
  let pl (i : Fin 4) (p : Pair i) : ZMod (L i) :=
    placeTrapCoord (hL i) p.1 (decide (i = P.1.1 ∨ i = P.1.2)) p.2
  have h1D (i : Fin 4) (g : ZMod (L i) → ℝ) :
      (∑ p : Pair i, W i p * g (pl i p)) = ∑ y : ZMod (L i), g y := by
    rw [Fintype.sum_prod_type]
    exact sum_trapAxisWeight_placeTrapCoord (hL i) P i g
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv eqPair _
      (fun q => (W 0 q.1.1.1 * W 1 q.1.1.2 * W 2 q.1.2 * W 3 q.2) *
        φ (eqSite (((pl 0 q.1.1.1, pl 1 q.1.1.2), pl 2 q.1.2), pl 3 q.2)))
      (fun ⟨t, c⟩ => by
        congr 1
        · simp [Fin.prod_univ_four, eqPair, W, mul_assoc]
        · congr 1; funext i; fin_cases i <;> rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have step3 (p₀ : Pair 0) (p₁ : Pair 1) (p₂ : Pair 2) :
      (∑ p₃ : Pair 3, (W 0 p₀ * W 1 p₁ * W 2 p₂ * W 3 p₃) *
        φ (eqSite (((pl 0 p₀, pl 1 p₁), pl 2 p₂), pl 3 p₃))) =
      (W 0 p₀ * W 1 p₁ * W 2 p₂) *
        ∑ y₃ : ZMod (L 3), φ (eqSite (((pl 0 p₀, pl 1 p₁), pl 2 p₂), y₃)) := by
    simp_rw [mul_assoc (W 0 p₀ * W 1 p₁ * W 2 p₂), ← Finset.mul_sum]
    rw [h1D 3 (fun y₃ => φ (eqSite (((pl 0 p₀, pl 1 p₁), pl 2 p₂), y₃)))]
  simp_rw [step3]
  have step2 (p₀ : Pair 0) (p₁ : Pair 1) :
      (∑ p₂ : Pair 2, (W 0 p₀ * W 1 p₁ * W 2 p₂) *
        ∑ y₃ : ZMod (L 3), φ (eqSite (((pl 0 p₀, pl 1 p₁), pl 2 p₂), y₃))) =
      (W 0 p₀ * W 1 p₁) *
        ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3), φ (eqSite (((pl 0 p₀, pl 1 p₁), y₂), y₃)) := by
    simp_rw [mul_assoc (W 0 p₀ * W 1 p₁), ← Finset.mul_sum]
    rw [h1D 2 (fun y₂ => ∑ y₃ : ZMod (L 3), φ (eqSite (((pl 0 p₀, pl 1 p₁), y₂), y₃)))]
  simp_rw [step2]
  have step1 (p₀ : Pair 0) :
      (∑ p₁ : Pair 1, (W 0 p₀ * W 1 p₁) *
        ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3), φ (eqSite (((pl 0 p₀, pl 1 p₁), y₂), y₃))) =
      W 0 p₀ *
        ∑ y₁ : ZMod (L 1), ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3),
          φ (eqSite (((pl 0 p₀, y₁), y₂), y₃)) := by
    simp_rw [mul_assoc (W 0 p₀), ← Finset.mul_sum]
    rw [h1D 1 (fun y₁ => ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3),
      φ (eqSite (((pl 0 p₀, y₁), y₂), y₃)))]
  simp_rw [step1]
  rw [h1D 0 (fun y₀ => ∑ y₁ : ZMod (L 1), ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3),
    φ (eqSite (((y₀, y₁), y₂), y₃)))]
  calc
    (∑ y₀ : ZMod (L 0), ∑ y₁ : ZMod (L 1), ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3),
        φ (eqSite (((y₀, y₁), y₂), y₃)))
        = ∑ p₀₁ : ZMod (L 0) × ZMod (L 1), ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3),
            φ (eqSite ((p₀₁, y₂), y₃)) :=
          (Fintype.sum_prod_type fun p₀₁ : ZMod (L 0) × ZMod (L 1) =>
            ∑ y₂ : ZMod (L 2), ∑ y₃ : ZMod (L 3), φ (eqSite ((p₀₁, y₂), y₃))).symm
    _ = ∑ p₀₁₂ : (ZMod (L 0) × ZMod (L 1)) × ZMod (L 2), ∑ y₃ : ZMod (L 3),
          φ (eqSite (p₀₁₂, y₃)) :=
          (Fintype.sum_prod_type fun p₀₁₂ : (ZMod (L 0) × ZMod (L 1)) × ZMod (L 2) =>
            ∑ y₃ : ZMod (L 3), φ (eqSite (p₀₁₂, y₃))).symm
    _ = ∑ q : ((ZMod (L 0) × ZMod (L 1)) × ZMod (L 2)) × ZMod (L 3), φ (eqSite q) :=
          (Fintype.sum_prod_type fun q => φ (eqSite q)).symm
    _ = ∑ y : Site4D L, φ y :=
          Fintype.sum_equiv eqSite (fun q => φ (eqSite q)) φ (fun _ => rfl)

/-- Anisotropic Wilson action assigning coupling `s₀` to plaquettes in coordinate planes `P ∈ 𝒮`
and coupling `β` to plaquettes in coordinate planes `P ∉ 𝒮`. -/
noncomputable def anisoPlaneWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) (U : GaugeConfig N L) : ℝ :=
  ∑ p : Plaquette4D L,
    (if (⟨p.1.2, p.2⟩ : Plane4D) ∈ 𝒮 then s₀ else β) *
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

/-- Anisotropic `𝒮`-plane Wilson partition function on the periodic 4D torus `L`. -/
noncomputable def anisoPlanePartitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) : ℝ :=
  ∫ U : GaugeConfig N L, Real.exp (- anisoPlaneWilsonAction β s₀ 𝒮 U) ∂(configHaar N L)

private theorem wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction
    {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) (U : GaugeConfig N L) :
    (β - s₀) * (∑ P ∈ 𝒮, ∑ y : Site4D L,
        (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))) -
      wilsonAction β U =
    - anisoPlaneWilsonAction β s₀ 𝒮 U := by
  let eqPlaq : (Site4D L × Plane4D) ≃ Plaquette4D L :=
    { toFun := fun ⟨y, P⟩ => ⟨(y, P.1), P.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hS : (∑ P ∈ 𝒮, ∑ y : Site4D L,
      (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))) =
      ∑ p : Plaquette4D L,
        (if (⟨p.1.2, p.2⟩ : Plane4D) ∈ 𝒮 then (1 : ℝ) else 0) *
          (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    rw [← Fintype.sum_equiv eqPlaq
      (fun q => (if q.2 ∈ 𝒮 then (1 : ℝ) else 0) *
        (1 - ((plaquetteHolonomy U (eqPlaq q)).1.trace.re) / (N : ℝ)))
      _ (fun _ => rfl),
      Fintype.sum_prod_type_right]
    have h1 : (∑ P : Plane4D, ∑ y : Site4D L,
        (if P ∈ 𝒮 then (1 : ℝ) else 0) *
          (1 - ((plaquetteHolonomy U (eqPlaq (y, P))).1.trace.re) / (N : ℝ))) =
        ∑ P : Plane4D,
          if P ∈ 𝒮 then ∑ y : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hP : P ∈ 𝒮 <;> simp [hP, eqPlaq]
    rw [h1, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun P : Plane4D => P ∈ 𝒮) = 𝒮 := by ext P; simp
    rw [hfilt]
  rw [hS, Finset.mul_sum]
  unfold wilsonAction anisoPlaneWilsonAction
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (⟨p.1.2, p.2⟩ : Plane4D) ∈ 𝒮
  · simp [hp]; ring
  · simp [hp]

/-- **Exact Disseminated Block Exponential Moment Identity**:
Disseminating `exp (16 (β - s₀) ∑_{P ∈ 𝒮} q̄_P)` across all `2⁴` blocks `t : WilsonBlockIndex M`
under `wilsonExpectation N L β` produces `anisoPlanePartitionFunction N L β s₀ 𝒮 / partitionFunction N L β`
with exact multiplicity `1` and zero boundary doubling. -/
theorem wilsonExpectation_prod_exp_trapezoidalPlaneBlockDefect_eq
    (N : ℕ) {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) :
    wilsonExpectation N L β
      (fun U => ∏ t : WilsonBlockIndex M,
        wilsonRectBlockPlace hL t
          (fun V => Real.exp (16 * (β - s₀) * ∑ P ∈ 𝒮, trapezoidalPlaneBlockDefect P V)) U) =
      anisoPlanePartitionFunction N L β s₀ 𝒮 / partitionFunction N L β := by
  unfold wilsonExpectation anisoPlanePartitionFunction
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have hplace : ∀ t : WilsonBlockIndex M,
      wilsonRectBlockPlace hL t
        (fun V => Real.exp (16 * (β - s₀) * ∑ P ∈ 𝒮, trapezoidalPlaneBlockDefect P V)) U =
      Real.exp ((β - s₀) * ∑ P ∈ 𝒮,
        16 * wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U) := by
    intro t
    unfold wilsonRectBlockPlace
    dsimp only
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  simp_rw [hplace]
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_wilsonRectBlockPlace_trapezoidalPlaneBlockDefect_eq hL _ U]
  unfold boltzmannWeight
  rw [← Real.exp_add, ← sub_eq_add_neg, wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction]

private theorem card_site4D_eq_sixteen_mul_card_wilsonBlockIndex
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i)) :
    Fintype.card (Site4D L) = 16 * Fintype.card (WilsonBlockIndex M) := by
  rw [Fintype.card_pi, Fintype.card_pi, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [ZMod.card, hL, twoBlockWidth]
  ring

/-- **Volume-Independent `SU(2)` Bad-Pocket Contour Bound Consuming `Theorem A`**:
Given `Theorem A`'s `𝒮`-plane anisotropic partition ratio upper bound
`anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤ exp (|𝒮| * |Site4D L| * ∫ s in s₀..β, (1 - normalizedRatio 1 s)) * partitionFunction 2 L β`
for `s₀ ≤ β`, any finite set of `2⁴` blocks `S : Finset (WilsonBlockIndex M)` simultaneously
satisfying `|𝒮| * q ≤ ∑_{P ∈ 𝒮} q̄_P(U_t)` has `wilsonMeasure 2 L β` probability at most
`exp (- termIPocketRate |𝒮| q s₀ β) ^ S.card`. -/
theorem su2_wilsonMeasure_trapezoidalPocket_contour_le_of_theoremA
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {β s₀ : ℝ} (hs₀ : s₀ ≤ β) (𝒮 : Finset Plane4D) (q : ℝ)
    (hThmA : anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤
      Real.exp ((𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ s in s₀..β, (1 - normalizedRatio 1 s)) * partitionFunction 2 L β)
    (S : Finset (WilsonBlockIndex M)) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ t ∈ S,
          (𝒮.card : ℝ) * q ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U } ≤
      Real.exp (- termIPocketRate 𝒮.card q s₀ β) ^ S.card := by
  have hL4 : ∀ i : Fin 4, 4 ≤ L i := by
    intro i; have := NeZero.pos (M i); have := hL i; unfold twoBlockWidth at this; omega
  let pLoc : GaugeConfig 2 L → ℝ :=
    fun V => (∑ P ∈ 𝒮, trapezoidalPlaneBlockDefect P V) - (𝒮.card : ℝ) * q
  have hp_cont : Continuous pLoc :=
    (continuous_finsetSum 𝒮 fun P _ => continuous_trapezoidalPlaneBlockDefect P).sub continuous_const
  have hp_supp : ∀ U₁ U₂ : GaugeConfig 2 L,
      (∀ e : Link4D L, IsWilsonClosedBlockLink twoBlockWidth e → U₁ e = U₂ e) →
        pLoc U₁ = pLoc U₂ := by
    intro U₁ U₂ hU
    dsimp only [pLoc]
    congr 1
    exact Finset.sum_congr rfl fun P _ => trapezoidalPlaneBlockDefect_supp hL4 P U₁ U₂ hU
  have hev_eq2 : ∀ U : GaugeConfig 2 L, ∀ t : WilsonBlockIndex M,
      (0 ≤ wilsonRectBlockPlace hL t pLoc U) ↔
        ((𝒮.card : ℝ) * q ≤ ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U) := by
    intro U t
    unfold wilsonRectBlockPlace
    dsimp only [pLoc]
    constructor <;> intro h <;> linarith
  let μ := wilsonMeasure 2 L β
  have hsub_ev : { U : GaugeConfig 2 L | ∀ t ∈ S,
        (𝒮.card : ℝ) * q ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U } ⊆
      { U : GaugeConfig 2 L | ∀ t ∈ S, 0 ≤ wilsonRectBlockPlace hL t pLoc U } :=
    fun U hU t ht => (hev_eq2 U t).mpr (hU t ht)
  have hcontour :
      (μ.real { U : GaugeConfig 2 L | ∀ t ∈ S,
          (𝒮.card : ℝ) * q ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U }) ^
        Fintype.card (WilsonBlockIndex M) ≤
      (μ.real { U : GaugeConfig 2 L | ∀ t : WilsonBlockIndex M,
          0 ≤ wilsonRectBlockPlace hL t pLoc U }) ^ S.card := by
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ev)) _).trans ?_
    exact wilson_rectBlock_closedEvent_contour_pow_le 2 L M twoBlockWidth hL
      twoBlockWidth_pos β pLoc hp_cont hp_supp S
  let B := Fintype.card (WilsonBlockIndex M)
  have hB_pos : 0 < B := Fintype.card_pos
  let EvAll : Set (GaugeConfig 2 L) :=
    { U : GaugeConfig 2 L | ∀ t : WilsonBlockIndex M, 0 ≤ wilsonRectBlockPlace hL t pLoc U }
  have hEvAll_meas : MeasurableSet EvAll := by
    have h1 : EvAll = ⋂ t : WilsonBlockIndex M,
        { U : GaugeConfig 2 L | 0 ≤ wilsonRectBlockPlace hL t pLoc U } := by ext U; simp [EvAll]
    rw [h1]
    exact MeasurableSet.iInter fun t =>
      measurableSet_le measurable_const
        (hp_cont.comp (continuous_wilsonBlockMoveOn hL Finset.univ t)).measurable
  let cTilt : ℝ := Real.exp ((B : ℝ) * (16 * (β - s₀) * ((𝒮.card : ℝ) * q)))
  let G : GaugeConfig 2 L → ℝ := fun U =>
    ∏ t : WilsonBlockIndex M,
      wilsonRectBlockPlace hL t
        (fun V => Real.exp (16 * (β - s₀) * ∑ P ∈ 𝒮, trapezoidalPlaneBlockDefect P V)) U
  have hG_int : Integrable G μ :=
    (continuous_finsetProd Finset.univ fun t _ =>
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum 𝒮 fun P _ => continuous_trapezoidalPlaneBlockDefect P))).comp
        (continuous_wilsonBlockMoveOn hL Finset.univ t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmarkov : cTilt * μ.real EvAll ≤ wilsonExpectation 2 L β G := by
    have hind : (∫ U, EvAll.indicator (fun _ => cTilt) U ∂μ) = cTilt * μ.real EvAll := by
      rw [integral_indicator_const _ hEvAll_meas, smul_eq_mul, mul_comm]
    rw [← hind, ← integral_wilsonMeasure]
    refine integral_mono ((integrable_const cTilt).indicator hEvAll_meas) hG_int fun U => ?_
    by_cases hU : U ∈ EvAll
    · rw [Set.indicator_of_mem hU]
      dsimp only [cTilt, G]
      have hpr : (∏ t : WilsonBlockIndex M,
          wilsonRectBlockPlace hL t
            (fun V => Real.exp (16 * (β - s₀) * ∑ P ∈ 𝒮, trapezoidalPlaneBlockDefect P V)) U) =
          Real.exp (∑ t : WilsonBlockIndex M,
            16 * (β - s₀) * ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U) := by
        have hpt : ∀ t : WilsonBlockIndex M,
            wilsonRectBlockPlace hL t
              (fun V => Real.exp (16 * (β - s₀) * ∑ P ∈ 𝒮, trapezoidalPlaneBlockDefect P V)) U =
            Real.exp (16 * (β - s₀) *
              ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U) := by
          intro t; unfold wilsonRectBlockPlace; rfl
        simp_rw [hpt]
        rw [← Real.exp_sum]
      rw [hpr]
      refine Real.exp_le_exp.mpr ?_
      have hconst_sum : (B : ℝ) * (16 * (β - s₀) * ((𝒮.card : ℝ) * q)) =
          ∑ _t : WilsonBlockIndex M, (16 * (β - s₀) * ((𝒮.card : ℝ) * q)) := by
        simp [B, Finset.sum_const, nsmul_eq_mul]
      rw [hconst_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      have ht := (hev_eq2 U t).mp (hU t)
      have hnn : 0 ≤ 16 * (β - s₀) := by linarith
      exact mul_le_mul_of_nonneg_left ht hnn
    · rw [Set.indicator_of_notMem hU]
      exact Finset.prod_nonneg fun t _ => (Real.exp_pos _).le
  have hZ_pos : 0 < partitionFunction 2 L β := partitionFunction_pos 2 L β
  have hEG_le : wilsonExpectation 2 L β G ≤
      Real.exp ((𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ s in s₀..β, (1 - normalizedRatio 1 s)) := by
    dsimp only [G]
    rw [wilsonExpectation_prod_exp_trapezoidalPlaneBlockDefect_eq 2 hL β s₀ 𝒮,
      div_le_iff₀ hZ_pos]
    exact hThmA
  have hAll_le : μ.real EvAll ≤ Real.exp (- termIPocketRate 𝒮.card q s₀ β) ^ B := by
    have hc_pos : 0 < cTilt := Real.exp_pos _
    have h1 : μ.real EvAll ≤ cTilt⁻¹ * wilsonExpectation 2 L β G :=
      (le_inv_mul_iff₀ hc_pos).mpr hmarkov
    refine h1.trans (le_trans (mul_le_mul_of_nonneg_left hEG_le (inv_nonneg.mpr hc_pos.le)) ?_)
    dsimp only [cTilt]
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [card_site4D_eq_sixteen_mul_card_wilsonBlockIndex hL]
    push_cast
    unfold termIPocketRate
    dsimp only [B]
    ring
  have hpow_le :
      (μ.real { U : GaugeConfig 2 L | ∀ t ∈ S,
          (𝒮.card : ℝ) * q ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U }) ^ B ≤
      (Real.exp (- termIPocketRate 𝒮.card q s₀ β) ^ S.card) ^ B := by
    calc
      _ ≤ (μ.real EvAll) ^ S.card := hcontour
      _ ≤ (Real.exp (- termIPocketRate 𝒮.card q s₀ β) ^ B) ^ S.card :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hAll_le S.card
      _ = (Real.exp (- termIPocketRate 𝒮.card q s₀ β) ^ S.card) ^ B := by
            rw [← pow_mul, mul_comm B S.card, pow_mul]
  exact le_of_pow_le_pow_left₀ hB_pos.ne'
    (pow_nonneg (Real.exp_pos _).le S.card) hpow_le

private theorem measureReal_subset_finset_iUnion_le
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Finset ι) {E : Set Ω} (A : ι → Set Ω)
    (hsub : E ⊆ ⋃ x ∈ F, A x) :
    μ.real E ≤ ∑ x ∈ F, μ.real (A x) := by
  classical
  have hle : μ E ≤ ∑ x ∈ F, μ (A x) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le F A)
  have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun x _ => measure_ne_top _ _) hle
  rwa [ENNReal.toReal_sum fun x _ => measure_ne_top _ _] at htr

/-- **Master Term-I `wilsonMeasure 2 L β` Bad-Pocket KP `< 1` Closure Across All `β ≥ 2.0521`
Consuming `Theorem A`**:
For any `2⁴`-tiled 4D periodic torus `L i = 2 * (M i * 2)` (`M i ≥ 1`), any `β ≥ 20521 / 10000`,
and any reference block `t₀ : WilsonBlockIndex M`, given `Theorem A` at `s₀ = β - 44 / 25 ∈ (0, β)`:
1. **1-Plane Localized 4-Tube Pocket (`q ≥ 61 / 50 = 1.22`, union over all `6` coordinate planes)**:
   `80 * e * μ_β { ∃ P : Plane4D, 61 / 50 ≤ q̄_P(t₀) } < 1`;
2. **2-Plane Non-Abelian Commutator Pair (`q ≥ 47 / 50 = 0.94`, union over all `15` plane-pairs)**:
   `80 * e * μ_β { ∃ 𝒮 ∈ powersetCard 2 univ, 2 * (47 / 50) ≤ ∑ P ∈ 𝒮, q̄_P(t₀) } < 1`;
3. **96-Plaquette Isotropic `2⁴`-Cell Average (`q₉₆ ≥ 47 / 50 = 0.94`)**:
   `80 * e * μ_β { 6 * (47 / 50) ≤ ∑ P : Plane4D, q̄_P(t₀) } < 1`. -/
theorem su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_theoremA
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {β : ℝ} (hβ : termIKPBetaFloor ≤ β)
    (hThmA : ∀ 𝒮 : Finset Plane4D,
      anisoPlanePartitionFunction 2 L β (β - termIKPShift) 𝒮 ≤
        Real.exp ((𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
          ∫ s in (β - termIKPShift)..β, (1 - normalizedRatio 1 s)) *
        partitionFunction 2 L β)
    (t₀ : WilsonBlockIndex M) :
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ P : Plane4D,
          (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Finset.powersetCard 2 (Finset.univ : Finset Plane4D),
          2 * (47 / 50 : ℝ) ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L |
          6 * (47 / 50 : ℝ) ≤
            ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 := by
  have hs₀ : β - termIKPShift ≤ β := by unfold termIKPShift; linarith
  have h80e_pos : 0 < (80 : ℝ) * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  let μ := wilsonMeasure 2 L β
  refine ⟨?_, ?_, ?_⟩
  · let A₁ (P : Plane4D) : Set (GaugeConfig 2 L) :=
      { U : GaugeConfig 2 L | ∀ t ∈ ({t₀} : Finset (WilsonBlockIndex M)),
        (({P} : Finset Plane4D).card : ℝ) * (61 / 50 : ℝ) ≤
          ∑ Q ∈ ({P} : Finset Plane4D),
            wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect Q) U }
    have hsub : { U : GaugeConfig 2 L | ∃ P : Plane4D,
        (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ⊆
        ⋃ P ∈ (Finset.univ : Finset Plane4D), A₁ P := by
      intro U ⟨P, hP⟩
      refine Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨Finset.mem_univ P, ?_⟩⟩
      intro t ht
      rcases Finset.mem_singleton.mp ht with rfl
      simpa using hP
    have hprob : μ.real { U : GaugeConfig 2 L | ∃ P : Plane4D,
        (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ≤
        (6 : ℝ) * Real.exp (- termIPocketRate 1 (61 / 50) (β - termIKPShift) β) := by
      refine (measureReal_subset_finset_iUnion_le μ Finset.univ A₁ hsub).trans ?_
      calc
        _ ≤ ∑ _P : Plane4D, Real.exp (- termIPocketRate 1 (61 / 50) (β - termIKPShift) β) := by
              refine Finset.sum_le_sum fun P _ => ?_
              have h1 := su2_wilsonMeasure_trapezoidalPocket_contour_le_of_theoremA hL hs₀
                {P} (61 / 50) (hThmA {P}) {t₀}
              rw [Finset.card_singleton, Finset.card_singleton, pow_one] at h1
              exact h1
        _ = (6 : ℝ) * Real.exp (- termIPocketRate 1 (61 / 50) (β - termIKPShift) β) := by
              rw [Finset.sum_const, Finset.card_univ, card_plane4D, nsmul_eq_mul]; norm_num
    calc
      (80 : ℝ) * Real.exp 1 * _
          ≤ (80 : ℝ) * Real.exp 1 *
              ((6 : ℝ) * Real.exp (- termIPocketRate 1 (61 / 50) (β - termIKPShift) β)) :=
            mul_le_mul_of_nonneg_left hprob h80e_pos.le
      _ = (6 * 80 : ℝ) * Real.exp 1 *
            Real.exp (- termIPocketRate 1 (61 / 50) (β - termIKPShift) β) := by ring
      _ < 1 := kp_onePlane_fourTube_122_lt_one hβ
  · let Pairs := Finset.powersetCard 2 (Finset.univ : Finset Plane4D)
    let A₂ (𝒮 : Finset Plane4D) : Set (GaugeConfig 2 L) :=
      { U : GaugeConfig 2 L | ∀ t ∈ ({t₀} : Finset (WilsonBlockIndex M)),
        (𝒮.card : ℝ) * (47 / 50 : ℝ) ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U }
    have hsub : { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Pairs,
        2 * (47 / 50 : ℝ) ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ⊆
        ⋃ 𝒮 ∈ Pairs, A₂ 𝒮 := by
      intro U ⟨𝒮, h𝒮, hle⟩
      refine Set.mem_iUnion.mpr ⟨𝒮, Set.mem_iUnion.mpr ⟨h𝒮, ?_⟩⟩
      intro t ht
      rcases Finset.mem_singleton.mp ht with rfl
      have hc : 𝒮.card = 2 := (Finset.mem_powersetCard.mp h𝒮).2
      rwa [hc, Nat.cast_ofNat]
    have hprob : μ.real { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Pairs,
        2 * (47 / 50 : ℝ) ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ≤
        (15 : ℝ) * Real.exp (- termIPocketRate 2 (47 / 50) (β - termIKPShift) β) := by
      refine (measureReal_subset_finset_iUnion_le μ Pairs A₂ hsub).trans ?_
      calc
        _ ≤ ∑ _𝒮 ∈ Pairs, Real.exp (- termIPocketRate 2 (47 / 50) (β - termIKPShift) β) := by
              refine Finset.sum_le_sum fun 𝒮 h𝒮 => ?_
              have hc : 𝒮.card = 2 := (Finset.mem_powersetCard.mp h𝒮).2
              have h1 := su2_wilsonMeasure_trapezoidalPocket_contour_le_of_theoremA hL hs₀
                𝒮 (47 / 50) (hThmA 𝒮) {t₀}
              dsimp only [μ, A₂]
              rw [hc]
              rw [Finset.card_singleton, pow_one, hc] at h1
              exact h1
        _ = (15 : ℝ) * Real.exp (- termIPocketRate 2 (47 / 50) (β - termIKPShift) β) := by
              rw [Finset.sum_const, card_powersetCard_two_plane4D, nsmul_eq_mul]; norm_num
    calc
      (80 : ℝ) * Real.exp 1 * _
          ≤ (80 : ℝ) * Real.exp 1 *
              ((15 : ℝ) * Real.exp (- termIPocketRate 2 (47 / 50) (β - termIKPShift) β)) :=
            mul_le_mul_of_nonneg_left hprob h80e_pos.le
      _ = (15 * 80 : ℝ) * Real.exp 1 *
            Real.exp (- termIPocketRate 2 (47 / 50) (β - termIKPShift) β) := by ring
      _ < 1 := kp_twoPlane_commutatorPair_094_lt_one hβ
  · have hsingle := su2_wilsonMeasure_trapezoidalPocket_contour_le_of_theoremA hL hs₀
      (Finset.univ : Finset Plane4D) (47 / 50) (hThmA Finset.univ) {t₀}
    have hcard6 : (Finset.univ : Finset Plane4D).card = 6 := by
      rw [Finset.card_univ, card_plane4D]
    rw [hcard6, Finset.card_singleton, pow_one] at hsingle
    have hsub : { U : GaugeConfig 2 L |
        6 * (47 / 50 : ℝ) ≤
          ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ⊆
      { U : GaugeConfig 2 L | ∀ t ∈ ({t₀} : Finset (WilsonBlockIndex M)),
        ((6 : ℕ) : ℝ) * (47 / 50 : ℝ) ≤
          ∑ P ∈ (Finset.univ : Finset Plane4D),
            wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U } := by
      intro U hU t ht
      rcases Finset.mem_singleton.mp ht with rfl
      simpa using hU
    have hprob : μ.real { U : GaugeConfig 2 L |
        6 * (47 / 50 : ℝ) ≤
          ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ≤
        Real.exp (- termIPocketRate 6 (47 / 50) (β - termIKPShift) β) :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans hsingle
    calc
      (80 : ℝ) * Real.exp 1 * _
          ≤ (80 : ℝ) * Real.exp 1 *
              Real.exp (- termIPocketRate 6 (47 / 50) (β - termIKPShift) β) :=
            mul_le_mul_of_nonneg_left hprob h80e_pos.le
      _ < 1 := kp_cell96_average_094_lt_one hβ


/-! ## Section 1C: Direct 1-Parameter Free-Energy Deduction from Single-Plaquette `Theorem A` (`⟨u_p⟩ ≥ I₂(s) / I₁(s)`) to All-Pocket KP `< 1` -/

/-- Total plaquette defect summed over all sites `y : Site4D L` and coordinate planes `P ∈ 𝒮`. -/
noncomputable def anisoPlaneDefectSum {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (𝒮 : Finset Plane4D) (U : GaugeConfig N L) : ℝ :=
  ∑ P ∈ 𝒮, ∑ y : Site4D L,
    (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))

/-- Expectation `<F>_{β, s, 𝒮}` under the plane-anisotropic `SU(N)` Wilson Gibbs law assigning
coupling `s` to planes `P ∈ 𝒮` and `β` to planes `P ∉ 𝒮`. -/
noncomputable def anisoPlaneExpectation (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s : ℝ) (𝒮 : Finset Plane4D) (F : GaugeConfig N L → ℝ) : ℝ :=
  (∫ U : GaugeConfig N L,
    Real.exp (- anisoPlaneWilsonAction β s 𝒮 U) * F U ∂(configHaar N L)) /
      anisoPlanePartitionFunction N L β s 𝒮

private theorem continuous_plaquetteReTrace {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) := by
  have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
      fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
    funext U
    change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp
    (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))

private theorem continuous_anisoPlaneDefectSum {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (𝒮 : Finset Plane4D) :
    Continuous (anisoPlaneDefectSum (N := N) (L := L) 𝒮) := by
  unfold anisoPlaneDefectSum
  refine continuous_finsetSum _ fun P _ => ?_
  refine continuous_finsetSum _ fun y _ => ?_
  exact continuous_const.sub ((continuous_plaquetteReTrace ⟨(y, P.1), P.2⟩).div_const _)

private theorem continuous_anisoPlaneBoltzmann {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β s : ℝ) (𝒮 : Finset Plane4D) :
    Continuous (fun U : GaugeConfig N L => Real.exp (- anisoPlaneWilsonAction β s 𝒮 U)) := by
  have hpt : (fun U : GaugeConfig N L => Real.exp (- anisoPlaneWilsonAction β s 𝒮 U)) =
      fun U => Real.exp ((β - s) * anisoPlaneDefectSum 𝒮 U - wilsonAction β U) := by
    funext U
    rw [← wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction β s 𝒮 U]
    rfl
  rw [hpt]
  exact Real.continuous_exp.comp
    ((continuous_const.mul (continuous_anisoPlaneDefectSum 𝒮)).sub (continuous_wilsonAction β))

private theorem abs_anisoPlaneDefectSum_le {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (𝒮 : Finset Plane4D) (U : GaugeConfig N L) :
    |anisoPlaneDefectSum 𝒮 U| ≤
      2 * (𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) := by
  unfold anisoPlaneDefectSum
  calc
    |∑ P ∈ 𝒮, ∑ y : Site4D L,
        (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))|
        ≤ ∑ P ∈ 𝒮, |∑ y : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P ∈ 𝒮, ∑ y : Site4D L,
          |1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)| := by
          refine Finset.sum_le_sum fun P _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P ∈ 𝒮, ∑ _y : Site4D L, (2 : ℝ) := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun y _ => ?_
          by_cases hN0 : N = 0
          · subst hN0; norm_num
          · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
            have habs : |((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)| ≤ 1 := by
              rw [abs_div, abs_of_pos hNr, div_le_one hNr]
              exact abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (plaquetteHolonomy U ⟨(y, P.1), P.2⟩).2).1)
            have htri := abs_sub (1 : ℝ)
              (((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))
            norm_num at htri
            linarith
    _ = 2 * (𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

theorem anisoPlanePartitionFunction_pos (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s : ℝ) (𝒮 : Finset Plane4D) :
    0 < anisoPlanePartitionFunction N L β s 𝒮 := by
  set M_D : ℝ := 2 * (𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ)
  set M_W : ℝ := |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))
  set c : ℝ := Real.exp (- (|β - s| * M_D + M_W))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable
      (fun U : GaugeConfig N L => Real.exp (- anisoPlaneWilsonAction β s 𝒮 U))
      (configHaar N L) :=
    (continuous_anisoPlaneBoltzmann β s 𝒮).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∀ U : GaugeConfig N L, c ≤ Real.exp (- anisoPlaneWilsonAction β s 𝒮 U) := by
    intro U
    refine Real.exp_le_exp.mpr ?_
    rw [← wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction β s 𝒮 U]
    change - (|β - s| * M_D + M_W) ≤ (β - s) * anisoPlaneDefectSum 𝒮 U - wilsonAction β U
    have h1 : - (|β - s| * M_D) ≤ (β - s) * anisoPlaneDefectSum 𝒮 U := by
      have habs : |(β - s) * anisoPlaneDefectSum 𝒮 U| ≤ |β - s| * M_D := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_anisoPlaneDefectSum_le 𝒮 U) (abs_nonneg _)
      exact (neg_le_neg habs).trans (neg_abs_le _)
    have h2 : wilsonAction β U ≤ M_W :=
      (le_abs_self _).trans (abs_wilsonAction_le β U)
    linarith
  have hint_le : (∫ _U : GaugeConfig N L, c ∂(configHaar N L)) ≤
      anisoPlanePartitionFunction N L β s 𝒮 :=
    integral_mono (integrable_const c) hint hle
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  exact lt_of_lt_of_le hc_pos hint_le

theorem anisoPlanePartitionFunction_self (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β : ℝ) (𝒮 : Finset Plane4D) :
    anisoPlanePartitionFunction N L β β 𝒮 = partitionFunction N L β := by
  unfold anisoPlanePartitionFunction partitionFunction boltzmannWeight
  congr 1
  funext U
  rw [← wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction β β 𝒮 U]
  simp

private theorem hasDerivAt_log_anisoPlanePartitionFunction
    (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s : ℝ) (𝒮 : Finset Plane4D) :
    HasDerivAt (fun x => Real.log (anisoPlanePartitionFunction N L β x 𝒮))
      (- anisoPlaneExpectation N L β s 𝒮 (anisoPlaneDefectSum 𝒮)) s := by
  set M_D : ℝ := 2 * (𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ)
  set M_W : ℝ := |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))
  let F : ℝ → GaugeConfig N L → ℝ :=
    fun x U => Real.exp ((β - x) * anisoPlaneDefectSum 𝒮 U - wilsonAction β U)
  let F' : ℝ → GaugeConfig N L → ℝ :=
    fun x U => - (F x U * anisoPlaneDefectSum 𝒮 U)
  have hF_cont (x : ℝ) : Continuous (F x) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_anisoPlaneDefectSum 𝒮)).sub (continuous_wilsonAction β))
  have hF'_cont (x : ℝ) : Continuous (F' x) :=
    ((hF_cont x).mul (continuous_anisoPlaneDefectSum 𝒮)).neg
  set B : ℝ := M_D * Real.exp ((|β - s| + 1) * M_D + M_W)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := configHaar N L) (F := F) (F' := F') (x₀ := s) (s := Metric.ball s 1)
    (bound := fun _ : GaugeConfig N L => B)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun x => (hF_cont x).aestronglyMeasurable)
    ((hF_cont s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont s).aestronglyMeasurable
    (Eventually.of_forall fun U x hx => by
      have hball : |x - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
      have hx_sub : |β - x| ≤ |β - s| + 1 := by
        have hh := abs_add_le (β - s) (s - x)
        rw [sub_add_sub_cancel] at hh
        have hsx : |s - x| < 1 := by rwa [abs_sub_comm]
        linarith
      have hD_le : |anisoPlaneDefectSum 𝒮 U| ≤ M_D := abs_anisoPlaneDefectSum_le 𝒮 U
      have hM_D_nn : 0 ≤ M_D := (abs_nonneg _).trans hD_le
      have hexp_arg : (β - x) * anisoPlaneDefectSum 𝒮 U - wilsonAction β U ≤
          (|β - s| + 1) * M_D + M_W := by
        have h1 : (β - x) * anisoPlaneDefectSum 𝒮 U ≤ (|β - s| + 1) * M_D := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hx_sub hD_le (abs_nonneg _) (by positivity)
        have h2 : - wilsonAction β U ≤ M_W :=
          (neg_le_abs _).trans (abs_wilsonAction_le β U)
        linarith
      dsimp only [F', F, B]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul hD_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_nonneg _) hM_D_nn)
    (integrable_const B)
    (Eventually.of_forall fun U x _ => by
      dsimp only [F, F']
      have hlin : HasDerivAt
          (fun t : ℝ => (β - t) * anisoPlaneDefectSum 𝒮 U - wilsonAction β U)
          (- anisoPlaneDefectSum 𝒮 U) x := by
        have h1 := (((hasDerivAt_const x β).sub (hasDerivAt_id x)).mul_const
          (anisoPlaneDefectSum 𝒮 U)).sub_const (wilsonAction β U)
        exact h1.congr_deriv (by ring)
      exact (hlin.exp).congr_deriv (by ring))).2
  have hZ_eq : (fun x => ∫ U : GaugeConfig N L, F x U ∂(configHaar N L)) =
      fun x => anisoPlanePartitionFunction N L β x 𝒮 := by
    funext x
    unfold anisoPlanePartitionFunction
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F]
    rw [← wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction β x 𝒮 U]
    rfl
  rw [hZ_eq] at hd
  have hd_log := hd.log (anisoPlanePartitionFunction_pos N L β s 𝒮).ne'
  refine hd_log.congr_deriv ?_
  unfold anisoPlaneExpectation
  have hint_neg :
      (∫ U : GaugeConfig N L, F' s U ∂(configHaar N L)) =
        - ∫ U : GaugeConfig N L,
            Real.exp (- anisoPlaneWilsonAction β s 𝒮 U) * anisoPlaneDefectSum 𝒮 U
            ∂(configHaar N L) := by
    dsimp only [F', F]
    rw [integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← wilsonAction_sub_tilt_eq_anisoPlaneWilsonAction β s 𝒮 U]
    rfl
  rw [hint_neg, neg_div]

private theorem anisoPlaneExpectation_anisoPlaneDefectSum_eq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s : ℝ) (𝒮 : Finset Plane4D) :
    anisoPlaneExpectation N L β s 𝒮 (anisoPlaneDefectSum 𝒮) =
      ∑ P ∈ 𝒮, ∑ y : Site4D L,
        (1 - anisoPlaneExpectation N L β s 𝒮
          (fun U => ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))) := by
  set W : GaugeConfig N L → ℝ := fun U => Real.exp (- anisoPlaneWilsonAction β s 𝒮 U)
  have hW_cont : Continuous W := continuous_anisoPlaneBoltzmann β s 𝒮
  have hZ_ne : anisoPlanePartitionFunction N L β s 𝒮 ≠ 0 :=
    (anisoPlanePartitionFunction_pos N L β s 𝒮).ne'
  unfold anisoPlaneExpectation anisoPlaneDefectSum
  have hnum :
      (∫ U : GaugeConfig N L,
        W U * (∑ P ∈ 𝒮, ∑ y : Site4D L,
          (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)))
        ∂(configHaar N L)) =
        ∑ P ∈ 𝒮, ∑ y : Site4D L,
          (anisoPlanePartitionFunction N L β s 𝒮 -
            ∫ U : GaugeConfig N L,
              W U * (((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))
              ∂(configHaar N L)) := by
    have hmul :
        (fun U : GaugeConfig N L =>
          W U * (∑ P ∈ 𝒮, ∑ y : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)))) =
        fun U => ∑ P ∈ 𝒮,
          (W U * ∑ y : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))) := by
      funext U; rw [Finset.mul_sum]
    have hintP : ∀ P ∈ 𝒮, Integrable
        (fun U : GaugeConfig N L =>
          W U * ∑ y : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)))
        (configHaar N L) := fun P _ =>
      (hW_cont.mul (continuous_finsetSum _ fun y _ =>
        continuous_const.sub
          ((continuous_plaquetteReTrace ⟨(y, P.1), P.2⟩).div_const _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hmul, integral_finsetSum 𝒮 hintP]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hmul2 :
        (fun U : GaugeConfig N L =>
          W U * ∑ y : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))) =
        fun U => ∑ y : Site4D L,
          (W U - W U * (((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ))) := by
      funext U; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hintY : ∀ y ∈ (Finset.univ : Finset (Site4D L)), Integrable
        (fun U : GaugeConfig N L =>
          W U - W U * (((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)))
        (configHaar N L) := fun y _ =>
      (hW_cont.sub (hW_cont.mul
        ((continuous_plaquetteReTrace ⟨(y, P.1), P.2⟩).div_const _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hmul2, integral_finsetSum Finset.univ hintY]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hWi : Integrable W (configHaar N L) :=
      hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hWui : Integrable
        (fun U : GaugeConfig N L =>
          W U * (((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (N : ℝ)))
        (configHaar N L) :=
      (hW_cont.mul ((continuous_plaquetteReTrace ⟨(y, P.1), P.2⟩).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hWi hWui]
    rfl
  change (∫ U : GaugeConfig N L, W U * _ ∂(configHaar N L)) /
      anisoPlanePartitionFunction N L β s 𝒮 = _
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sub_div, div_self hZ_ne]

/-- **Deduction of the Multi-Plane Anisotropic Partition Upper Bound from Single-Plaquette `Theorem A`**:
If across `s ∈ [s₀, β]` (`s₀ ≤ β`) every plaquette `(y, P)` in plane `P ∈ 𝒮` satisfies the
single-plaquette alignment lower bound `⟨u_{y, P}⟩_{β, s, 𝒮} ≥ normalizedRatio 1 s` (`= I₂(s) / I₁(s)`),
then
`anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤ exp (|𝒮| * |Site4D L| * ∫ s in s₀..β, (1 - normalizedRatio 1 s)) * partitionFunction 2 L β`. -/
theorem anisoPlanePartitionFunction_le_of_singlePlaquetteAlignment
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    {β s₀ : ℝ} (hs₀ : s₀ ≤ β) (𝒮 : Finset Plane4D)
    (hAlign : ∀ s ∈ Set.Icc s₀ β, ∀ P ∈ 𝒮, ∀ y : Site4D L,
      normalizedRatio 1 s ≤
        anisoPlaneExpectation 2 L β s 𝒮
          (fun U => ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / 2)) :
    anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤
      Real.exp ((𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ s in s₀..β, (1 - normalizedRatio 1 s)) * partitionFunction 2 L β := by
  set K : ℝ := (𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ)
  let g : ℝ → ℝ := fun s =>
    K * Real.log (su2SinglePlaquettePartition s) -
      Real.log (anisoPlanePartitionFunction 2 L β s 𝒮)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g
        (anisoPlaneExpectation 2 L β s 𝒮 (anisoPlaneDefectSum 𝒮) -
          K * (1 - normalizedRatio 1 s)) s := by
    intro s
    have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (HasDerivAt.neg (hasDerivAt_id s)).exp
    have hZ1 : HasDerivAt su2SinglePlaquettePartition
        (-(su2SinglePlaquettePartition s) * (1 - normalizedRatio 1 s)) s := by
      unfold su2SinglePlaquettePartition
      have h1 : HasDerivAt (fun x => (2 / Real.pi) * Real.exp (-x))
          ((2 / Real.pi) * (-Real.exp (-s))) s := hexp.const_mul (2 / Real.pi)
      have h2 := h1.mul (hasDerivAt_angularMoment 1 0 s)
      refine h2.congr_deriv ?_
      rw [normalizedRatio_one_eq_adjacentRatio_one, adjacentRatio]
      have h0ne : angularMoment 1 0 s ≠ 0 := (angularMoment_zero_pos 1 s).ne'
      field_simp [h0ne]
      ring
    have hlog1 : HasDerivAt (fun x => Real.log (su2SinglePlaquettePartition x))
        (-(1 - normalizedRatio 1 s)) s := by
      refine (hZ1.log (su2SinglePlaquettePartition_pos s).ne').congr_deriv ?_
      have hZ1ne : su2SinglePlaquettePartition s ≠ 0 := (su2SinglePlaquettePartition_pos s).ne'
      field_simp [hZ1ne]
    have hlogZ := hasDerivAt_log_anisoPlanePartitionFunction 2 L β s 𝒮
    exact ((hlog1.const_mul K).sub hlogZ).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Icc s₀ β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ β)
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
      fun s hs_int => ?_
    have hs : s ∈ Set.Icc s₀ β := interior_subset hs_int
    rw [(hg_deriv s).deriv, anisoPlaneExpectation_anisoPlaneDefectSum_eq]
    have hsum_le :
        (∑ P ∈ 𝒮, ∑ y : Site4D L,
          (1 - anisoPlaneExpectation 2 L β s 𝒮
            (fun U => ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / (2 : ℕ)))) ≤
          K * (1 - normalizedRatio 1 s) := by
      calc
        _ ≤ ∑ _P ∈ 𝒮, ∑ _y : Site4D L, (1 - normalizedRatio 1 s) := by
              refine Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun y _ => ?_
              have h := hAlign s hs P hP y
              norm_num at h ⊢
              linarith
        _ = K * (1 - normalizedRatio 1 s) := by
              simp only [K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
    linarith
  have hg_le : g β ≤ g s₀ :=
    hg_anti ⟨le_rfl, hs₀⟩ ⟨hs₀, le_rfl⟩ hs₀
  dsimp only [g] at hg_le
  have hlog_diff :
      Real.log (anisoPlanePartitionFunction 2 L β s₀ 𝒮) -
        Real.log (partitionFunction 2 L β) ≤
      K * ∫ s in s₀..β, (1 - normalizedRatio 1 s) := by
    rw [integral_one_sub_normalizedRatio_one_eq_log_partition_ratio s₀ β,
      Real.log_div (su2SinglePlaquettePartition_pos s₀).ne'
        (su2SinglePlaquettePartition_pos β).ne',
      ← anisoPlanePartitionFunction_self 2 L β 𝒮]
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_diff
  rw [Real.exp_sub,
    Real.exp_log (anisoPlanePartitionFunction_pos 2 L β s₀ 𝒮),
    Real.exp_log (partitionFunction_pos 2 L β)] at hexp_le
  exact (div_le_iff₀ (partitionFunction_pos 2 L β)).mp hexp_le

/-- **End-to-End Term-I All-Bad-Pocket KP `< 1` Closure Directly from Single-Plaquette `Theorem A`
(`⟨u_p⟩ ≥ I₂(s) / I₁(s)`) across All `β ≥ 20521 / 10000`**:
Consumes the single-plaquette Bessel alignment inequality
`modifiedBesselI 2 s / modifiedBesselI 1 s ≤ anisoPlaneExpectation 2 L β s 𝒮 u_p` on
`s ∈ [β - 44 / 25, β]` and certifies all three `2⁴`-cell bad-pocket KP `< 1` bounds on
`wilsonMeasure 2 L β`. -/
theorem su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_singlePlaquetteAlignment
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {β : ℝ} (hβ : termIKPBetaFloor ≤ β)
    (hAlign : ∀ 𝒮 : Finset Plane4D, ∀ s ∈ Set.Icc (β - termIKPShift) β,
      ∀ P ∈ 𝒮, ∀ y : Site4D L,
        modifiedBesselI 2 s / modifiedBesselI 1 s ≤
          anisoPlaneExpectation 2 L β s 𝒮
            (fun U => ((plaquetteHolonomy U ⟨(y, P.1), P.2⟩).1.trace.re) / 2))
    (t₀ : WilsonBlockIndex M) :
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ P : Plane4D,
          (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L |
          ∃ 𝒮 ∈ Finset.powersetCard 2 (Finset.univ : Finset Plane4D),
            2 * (47 / 50 : ℝ) ≤
              ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L |
          6 * (47 / 50 : ℝ) ≤
            ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 := by
  have hs₀_le : β - termIKPShift ≤ β := by unfold termIKPShift; linarith
  have hs₀_pos : 0 < β - termIKPShift := by
    unfold termIKPBetaFloor at hβ
    unfold termIKPShift
    linarith
  refine su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_theoremA hL hβ (fun 𝒮 => ?_) t₀
  refine anisoPlanePartitionFunction_le_of_singlePlaquetteAlignment hs₀_le 𝒮 ?_
  intro s hs P hP y
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
  rw [normalizedRatio_one_eq_bessel_quotient hs_pos]
  exact hAlign 𝒮 s hs P hP y


/-! ## Section 2: `M = 8` (`Fin 8` / General Finite `ι`) `SU(2)` Quaternion-Barycenter Fat-Tube Balancing & Unit-Haar-Jacobian Product Equivalence -/

/-- Real-quaternion `2 × 2` complex matrix subspace predicate
`M₁₁ = star M₀₀ ∧ M₁₀ = -star M₀₁`, closed under `1`, `+`, `*`, finite sums, and `SU(2)` conjugation. -/
def IsSU2QuaternionMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)

theorem isSU2QuaternionMatrix_of_sun2 (A : SUN 2) :
    IsSU2QuaternionMatrix A.1 :=
  su2_entries_conj A

theorem isSU2QuaternionMatrix_one :
    IsSU2QuaternionMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [IsSU2QuaternionMatrix]

theorem isSU2QuaternionMatrix_add {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) (hN : IsSU2QuaternionMatrix N) :
    IsSU2QuaternionMatrix (M + N) := by
  refine ⟨?_, ?_⟩
  · simp [hM.1, hN.1]
  · simp [hM.2, hN.2]; ring

theorem isSU2QuaternionMatrix_mul {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) (hN : IsSU2QuaternionMatrix N) :
    IsSU2QuaternionMatrix (M * N) := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]

theorem isSU2QuaternionMatrix_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ i ∈ s, IsSU2QuaternionMatrix (f i)) :
    IsSU2QuaternionMatrix (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsSU2QuaternionMatrix]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSU2QuaternionMatrix_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isSU2QuaternionMatrix_conj (g : SUN 2) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) :
    IsSU2QuaternionMatrix (g.1 * M * (g⁻¹).1) :=
  isSU2QuaternionMatrix_mul (isSU2QuaternionMatrix_mul (su2_entries_conj g) hM)
    (su2_entries_conj g⁻¹)

/-- Squared Euclidean quaternion norm `‖M‖_q² = |M₀₀|² + |M₀₁|²` on `2 × 2` matrices. -/
def quatMatrixNormSq (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (M 0 0).re ^ 2 + (M 0 0).im ^ 2 + (M 0 1).re ^ 2 + (M 0 1).im ^ 2

theorem quatMatrixNormSq_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ quatMatrixNormSq M := by
  unfold quatMatrixNormSq
  positivity

theorem det_eq_of_isSU2QuaternionMatrix {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) :
    M.det = (quatMatrixNormSq M : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.det_fin_two, hM.1, hM.2, quatMatrixNormSq, sq] <;> ring

theorem mul_conjTranspose_of_isSU2QuaternionMatrix {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) :
    M * Mᴴ = (quatMatrixNormSq M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, quatMatrixNormSq, sq] <;> ring)

theorem conjTranspose_mul_of_isSU2QuaternionMatrix {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) :
    Mᴴ * M = (quatMatrixNormSq M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, quatMatrixNormSq, sq] <;> ring)

theorem quatMatrixNormSq_le_zero_iff {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) :
    quatMatrixNormSq M ≤ 0 ↔ M = 0 := by
  constructor
  · intro hle
    unfold quatMatrixNormSq at hle
    have h00re : (M 0 0).re = 0 := by
      nlinarith [sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
        sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
    have h00im : (M 0 0).im = 0 := by
      nlinarith [sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
        sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
    have h01re : (M 0 1).re = 0 := by
      nlinarith [sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
        sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
    have h01im : (M 0 1).im = 0 := by
      nlinarith [sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
        sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
    have h00 : M 0 0 = 0 := by apply Complex.ext <;> simp [h00re, h00im]
    have h01 : M 0 1 = 0 := by apply Complex.ext <;> simp [h01re, h01im]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2, h00, h01]
  · rintro rfl
    simp [quatMatrixNormSq]

theorem quatMatrixNormSq_conj (g : SUN 2) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU2QuaternionMatrix M) :
    quatMatrixNormSq (g.1 * M * (g⁻¹).1) = quatMatrixNormSq M := by
  have hdet_conj := det_eq_of_isSU2QuaternionMatrix (isSU2QuaternionMatrix_conj g hM)
  have hg : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hginv : (g⁻¹).1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).2).2
  rw [Matrix.det_mul, Matrix.det_mul, hg, hginv, one_mul, mul_one,
    det_eq_of_isSU2QuaternionMatrix hM] at hdet_conj
  exact_mod_cast hdet_conj.symm

theorem sun2_inv_val (B : SUN 2) : (B⁻¹).1 = B.1ᴴ := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hstar : B.1ᴴ * B.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hinv : B.1 * (B⁻¹).1 = 1 := by
    change (B * B⁻¹).1 = (1 : SUN 2).1
    rw [mul_inv_cancel]
  calc
    (B⁻¹).1 = (B.1ᴴ * B.1) * (B⁻¹).1 := by rw [hstar, Matrix.one_mul]
    _ = B.1ᴴ * (B.1 * (B⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = B.1ᴴ := by rw [hinv, Matrix.mul_one]

private theorem re_trace_sum_fin2 {β : Type*} (u : Finset β)
    (f : β → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ b ∈ u, f b).trace.re = ∑ b ∈ u, (f b).trace.re := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Matrix.trace]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.trace_add, Complex.add_re, ih]

/-- **Exact `M`-Tube `SU(2)` Quaternion Pairwise Spread Identity**:
For any finite tube index type `α` and `SU(2)` holonomies `T : α → SUN 2`,
`∑ r, ∑ s, (1 - Re Tr (T_r T_s⁻¹) / 2) = |α|² - ‖∑ r, T_r‖_q²`. -/
theorem sum_su2TubePairwiseDefect_eq {α : Type*} [Fintype α] (T : α → SUN 2) :
    (∑ r : α, ∑ s : α, (1 - (T r * (T s)⁻¹).1.trace.re / 2)) =
      (Fintype.card α : ℝ) ^ 2 - quatMatrixNormSq (∑ r : α, (T r).1) := by
  set S : Matrix (Fin 2) (Fin 2) ℂ := ∑ r : α, (T r).1
  have hS : IsSU2QuaternionMatrix S :=
    isSU2QuaternionMatrix_sum Finset.univ (fun r => (T r).1)
      (fun r _ => su2_entries_conj (T r))
  have hSS_tr : (S * Sᴴ).trace.re = 2 * quatMatrixNormSq S := by
    rw [mul_conjTranspose_of_isSU2QuaternionMatrix hS]
    simp [Matrix.trace]
  have hct : Sᴴ = ∑ s : α, ((T s).1)ᴴ := by
    ext i j
    simp [S, Matrix.sum_apply]
  have hSS_expand : S * Sᴴ = ∑ r : α, ∑ s : α, (T r * (T s)⁻¹).1 := by
    rw [hct]
    dsimp only [S]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sun2_inv_val (T s)]
    rfl
  have htr_double :
      (∑ r : α, ∑ s : α, (T r * (T s)⁻¹).1.trace.re) = 2 * quatMatrixNormSq S := by
    rw [← hSS_tr, hSS_expand, re_trace_sum_fin2]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (re_trace_sum_fin2 Finset.univ (fun s => (T r * (T s)⁻¹).1)).symm
  have hlin :
      (∑ r : α, ∑ s : α, (1 - (T r * (T s)⁻¹).1.trace.re / 2)) =
        (∑ _r : α, ∑ _s : α, (1 : ℝ)) -
          (1 / 2 : ℝ) * (∑ r : α, ∑ s : α, (T r * (T s)⁻¹).1.trace.re) := by
    simp only [Finset.sum_sub_distrib, div_eq_inv_mul, ← Finset.mul_sum]
    ring
  have hones : (∑ _r : α, ∑ _s : α, (1 : ℝ)) = (Fintype.card α : ℝ) ^ 2 := by
    simp [sq]
  rw [hlin, hones, htr_double]
  ring

/-- `M = 8` specialization (`Fin 8`) of the `SU(2)` quaternion spread identity:
`∑_{r, s : Fin 8} (1 - Re Tr (T_r T_s⁻¹) / 2) = 64 - ‖∑_{r : Fin 8} T_r‖_q²`. -/
theorem su2EightTubePairwiseSpread_eq (T : Fin 8 → SUN 2) :
    (∑ r : Fin 8, ∑ s : Fin 8, (1 - (T r * (T s)⁻¹).1.trace.re / 2)) =
      64 - quatMatrixNormSq (∑ r : Fin 8, (T r).1) := by
  rw [sum_su2TubePairwiseDefect_eq]
  norm_num

/-- Cutoff-free radial quaternion projection onto `SUN 2`: maps `M` with `IsSU2QuaternionMatrix M`
to `‖M‖_q⁻¹ M ∈ SUN 2` when `‖M‖_q > 0`, and to `1 : SUN 2` on the zero-barycenter locus `M = 0`. -/
noncomputable def su2QuatProject (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : IsSU2QuaternionMatrix M) : SUN 2 :=
  if h : quatMatrixNormSq M ≤ 0 then 1
  else
    ⟨(((Real.sqrt (quatMatrixNormSq M))⁻¹ : ℝ) : ℂ) • M, by
      have hpos : 0 < quatMatrixNormSq M := lt_of_not_ge h
      set s : ℝ := Real.sqrt (quatMatrixNormSq M)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hsq : s ^ 2 = quatMatrixNormSq M := Real.sq_sqrt hpos.le
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          mul_conjTranspose_of_isSU2QuaternionMatrix hM]
        have hcoeffR : s⁻¹ * (s⁻¹ * quatMatrixNormSq M) = 1 := by
          rw [← hsq]; field_simp [hs_ne]
        have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * (quatMatrixNormSq M : ℂ)) = 1 := by
          exact_mod_cast hcoeffR
        rw [hcoeff, one_smul]
      · rw [Matrix.det_smul, Fintype.card_fin, det_eq_of_isSU2QuaternionMatrix hM]
        have hdetR : (s⁻¹) ^ 2 * quatMatrixNormSq M = 1 := by
          rw [← hsq]; field_simp [hs_ne]
        exact_mod_cast hdetR⟩

/-- Unnormalized `(1 + |ι|)`-tube quaternion sum `I₂ + ∑_{r : ι} Ξ_r` in relative detail variables. -/
def su2DetailTubeRawSum {ι : Type*} [Fintype ι] (Ξ : ι → SUN 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ r : ι, (Ξ r).1

theorem isSU2QuaternionMatrix_su2DetailTubeRawSum {ι : Type*} [Fintype ι] (Ξ : ι → SUN 2) :
    IsSU2QuaternionMatrix (su2DetailTubeRawSum Ξ) :=
  isSU2QuaternionMatrix_add isSU2QuaternionMatrix_one
    (isSU2QuaternionMatrix_sum Finset.univ (fun r => (Ξ r).1)
      (fun r _ => su2_entries_conj (Ξ r)))

/-- **Cutoff-Free `SU(2)` Quaternion-Barycenter Balancing Factor**:
Maps relative detail holonomies `Ξ : ι → SUN 2` (`|ι| = M - 1` detail tubes relative to reference
tube `0`) to `ψ(Ξ) = ‖I₂ + ∑_r Ξ_r‖_q⁻¹ (I₂ + ∑_r Ξ_r) ∈ SUN 2` (`1` on the measure-zero locus
`I₂ + ∑_r Ξ_r = 0`). -/
noncomputable def su2BarycenterBalance {ι : Type*} [Fintype ι] (Ξ : ι → SUN 2) : SUN 2 :=
  su2QuatProject (su2DetailTubeRawSum Ξ) (isSU2QuaternionMatrix_su2DetailTubeRawSum Ξ)

/-- `M = 8` (`1 + 7 = 8` parallel tubes) `SU(2)` quaternion-barycenter balancing map. -/
noncomputable abbrev su2EightTubeBarycenter : (Fin 7 → SUN 2) → SUN 2 :=
  su2BarycenterBalance

theorem measurable_su2BarycenterBalance {ι : Type*} [Fintype ι] :
    Measurable (su2BarycenterBalance (ι := ι)) := by
  have hentry : ∀ i j : Fin 2, Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) := by
    intro i j
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hraw_cont : Continuous (su2DetailTubeRawSum (ι := ι)) := by
    unfold su2DetailTubeRawSum
    exact continuous_const.add
      (continuous_finsetSum _ fun r _ => continuous_subtype_val.comp (continuous_apply r))
  have hnorm_cont : Continuous quatMatrixNormSq := by
    unfold quatMatrixNormSq
    have c00re := Complex.continuous_re.comp (hentry 0 0)
    have c00im := Complex.continuous_im.comp (hentry 0 0)
    have c01re := Complex.continuous_re.comp (hentry 0 1)
    have c01im := Complex.continuous_im.comp (hentry 0 1)
    exact (((c00re.pow 2).add (c00im.pow 2)).add (c01re.pow 2)).add (c01im.pow 2)
  have hn_cont : Continuous (fun Ξ : ι → SUN 2 => quatMatrixNormSq (su2DetailTubeRawSum Ξ)) :=
    hnorm_cont.comp hraw_cont
  let Uopen : Set (ι → SUN 2) :=
    { Ξ : ι → SUN 2 | 0 < quatMatrixNormSq (su2DetailTubeRawSum Ξ) }
  have hU_open : IsOpen Uopen := isOpen_lt continuous_const hn_cont
  have hcont_on : ContinuousOn (su2BarycenterBalance (ι := ι)) Uopen := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : Uopen => (su2BarycenterBalance x.1).1)
    have hpt : (fun x : Uopen => (su2BarycenterBalance x.1).1) =
        fun x : Uopen =>
          (((Real.sqrt (quatMatrixNormSq (su2DetailTubeRawSum x.1)))⁻¹ : ℝ) : ℂ) •
            su2DetailTubeRawSum x.1 := by
      funext ⟨Ξ, hΞ⟩
      have hnot : ¬(quatMatrixNormSq (su2DetailTubeRawSum Ξ) ≤ 0) := not_le_of_gt hΞ
      simp [su2BarycenterBalance, su2QuatProject, hnot]
    rw [hpt]
    have hpos_sub : ∀ x : Uopen,
        Real.sqrt (quatMatrixNormSq (su2DetailTubeRawSum x.1)) ≠ 0 :=
      fun ⟨_, hΞ⟩ => ne_of_gt (Real.sqrt_pos.mpr hΞ)
    have hcoef_cont : Continuous (fun x : Uopen =>
        (((Real.sqrt (quatMatrixNormSq (su2DetailTubeRawSum x.1)))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((Real.continuous_sqrt.comp (hn_cont.comp continuous_subtype_val)).inv₀ hpos_sub))
    exact hcoef_cont.smul (hraw_cont.comp continuous_subtype_val)
  refine measurable_of_isOpen fun V hV => ?_
  have hsplit : su2BarycenterBalance ⁻¹' V =
      (Uopen ∩ su2BarycenterBalance ⁻¹' V) ∪ (Uopenᶜ ∩ su2BarycenterBalance ⁻¹' V) := by
    ext Ξ
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · exact (hcont_on.isOpen_inter_preimage hU_open hV).measurableSet
  · by_cases h1 : (1 : SUN 2) ∈ V
    · have heq : Uopenᶜ ∩ su2BarycenterBalance ⁻¹' V = Uopenᶜ := by
        ext Ξ
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, and_iff_left_iff_imp]
        intro hnot
        have hle : quatMatrixNormSq (su2DetailTubeRawSum Ξ) ≤ 0 := not_lt.mp hnot
        simpa [su2BarycenterBalance, su2QuatProject, hle] using h1
      rw [heq]
      exact hU_open.isClosed_compl.measurableSet
    · have heq : Uopenᶜ ∩ su2BarycenterBalance ⁻¹' V = ∅ := by
        ext Ξ
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hnot
        have hle : quatMatrixNormSq (su2DetailTubeRawSum Ξ) ≤ 0 := not_lt.mp hnot
        simpa [su2BarycenterBalance, su2QuatProject, hle] using h1
      rw [heq]
      exact MeasurableSet.empty

theorem su2DetailTubeRawSum_conj {ι : Type*} [Fintype ι] (g : SUN 2) (Ξ : ι → SUN 2) :
    su2DetailTubeRawSum (fun r => g * Ξ r * g⁻¹) =
      g.1 * su2DetailTubeRawSum Ξ * (g⁻¹).1 := by
  unfold su2DetailTubeRawSum
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = g.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (g⁻¹).1 := by
    rw [Matrix.mul_one]
    change (1 : SUN 2).1 = (g * g⁻¹).1
    rw [mul_inv_cancel]
  have hsum : (∑ r : ι, (g * Ξ r * g⁻¹).1) = g.1 * (∑ r : ι, (Ξ r).1) * (g⁻¹).1 := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => rfl
  rw [Matrix.mul_add, Matrix.add_mul, ← h1, ← hsum]

/-- **Global `SU(2)` Conjugation Equivariance of `su2BarycenterBalance`**
(holding everywhere on `ι → SUN 2`, including on the zero-barycenter singular locus). -/
theorem su2BarycenterBalance_conj {ι : Type*} [Fintype ι] (g : SUN 2) (Ξ : ι → SUN 2) :
    su2BarycenterBalance (fun r => g * Ξ r * g⁻¹) =
      g * su2BarycenterBalance Ξ * g⁻¹ := by
  have hM := isSU2QuaternionMatrix_su2DetailTubeRawSum Ξ
  have hraw := su2DetailTubeRawSum_conj g Ξ
  have hnorm :
      quatMatrixNormSq (su2DetailTubeRawSum (fun r => g * Ξ r * g⁻¹)) =
        quatMatrixNormSq (su2DetailTubeRawSum Ξ) := by
    rw [hraw]
    exact quatMatrixNormSq_conj g hM
  unfold su2BarycenterBalance su2QuatProject
  by_cases hle : quatMatrixNormSq (su2DetailTubeRawSum Ξ) ≤ 0
  · have hle' : quatMatrixNormSq (su2DetailTubeRawSum (fun r => g * Ξ r * g⁻¹)) ≤ 0 := by
      rwa [hnorm]
    rw [dite_eq_left hle', dite_eq_left hle]
    simp
  · have hle' : ¬(quatMatrixNormSq (su2DetailTubeRawSum (fun r => g * Ξ r * g⁻¹)) ≤ 0) := by
      rwa [hnorm]
    rw [dite_eq_right hle', dite_eq_right hle]
    apply Subtype.ext
    change (((Real.sqrt (quatMatrixNormSq
        (su2DetailTubeRawSum (fun r => g * Ξ r * g⁻¹))))⁻¹ : ℝ) : ℂ) •
          su2DetailTubeRawSum (fun r => g * Ξ r * g⁻¹) =
      g.1 * ((((Real.sqrt (quatMatrixNormSq (su2DetailTubeRawSum Ξ)))⁻¹ : ℝ) : ℂ) •
        su2DetailTubeRawSum Ξ) * (g⁻¹).1
    rw [hnorm, hraw, Matrix.mul_smul, Matrix.smul_mul]

/-- **Exact Coarse Barycenter Alignment Identity**:
Under the skew-product reconstruction `W₀ = ψ(Ξ)⁻¹ V`, `W_r = Ξ_r W₀`, the sum of all `1 + |ι|`
parallel tube matrices equals `‖I₂ + ∑_r Ξ_r‖_q • V` identically everywhere (including on the
zero-barycenter singular locus, where both sides vanish). -/
theorem su2BarycenterBalance_reconstructedSum_eq {ι : Type*} [Fintype ι]
    (V : SUN 2) (Ξ : ι → SUN 2) :
    let W₀ : SUN 2 := (su2BarycenterBalance Ξ)⁻¹ * V
    W₀.1 + (∑ r : ι, (Ξ r * W₀).1) =
      ((Real.sqrt (quatMatrixNormSq (su2DetailTubeRawSum Ξ)) : ℝ) : ℂ) • V.1 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℂ := su2DetailTubeRawSum Ξ
  set ψ : SUN 2 := su2BarycenterBalance Ξ
  have hM : IsSU2QuaternionMatrix M := isSU2QuaternionMatrix_su2DetailTubeRawSum Ξ
  have hfactor :
      ((ψ⁻¹ * V).1 + ∑ r : ι, (Ξ r * (ψ⁻¹ * V)).1) = M * (ψ⁻¹).1 * V.1 := by
    have hw0 : (ψ⁻¹ * V).1 = (ψ⁻¹).1 * V.1 := rfl
    have hwr : (∑ r : ι, (Ξ r * (ψ⁻¹ * V)).1) = (∑ r : ι, (Ξ r).1) * ((ψ⁻¹).1 * V.1) := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ => rfl
    rw [hw0, hwr]
    calc
      (ψ⁻¹).1 * V.1 + (∑ r : ι, (Ξ r).1) * ((ψ⁻¹).1 * V.1)
          = (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((ψ⁻¹).1 * V.1) +
              (∑ r : ι, (Ξ r).1) * ((ψ⁻¹).1 * V.1) := by rw [Matrix.one_mul]
      _ = M * ((ψ⁻¹).1 * V.1) := by rw [← Matrix.add_mul]; rfl
      _ = M * (ψ⁻¹).1 * V.1 := (Matrix.mul_assoc _ _ _).symm
  rw [hfactor]
  by_cases hle : quatMatrixNormSq M ≤ 0
  · have hM0 : M = 0 := (quatMatrixNormSq_le_zero_iff hM).mp hle
    have hnorm0 : quatMatrixNormSq M = 0 :=
      le_antisymm hle (quatMatrixNormSq_nonneg M)
    rw [hnorm0, Real.sqrt_zero, hM0]
    simp
  · have hpos : 0 < quatMatrixNormSq M := lt_of_not_ge hle
    set s : ℝ := Real.sqrt (quatMatrixNormSq M)
    have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsq : s ^ 2 = quatMatrixNormSq M := Real.sq_sqrt hpos.le
    have hψ_val : ψ.1 = ((s⁻¹ : ℝ) : ℂ) • M := by
      dsimp only [ψ, su2BarycenterBalance, su2QuatProject, M, s]
      rw [dite_eq_right hle]
    have hψ_inv : (ψ⁻¹).1 = ((s⁻¹ : ℝ) : ℂ) • Mᴴ := by
      rw [sun2_inv_val ψ, hψ_val, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    rw [hψ_inv, Matrix.mul_smul, mul_conjTranspose_of_isSU2QuaternionMatrix hM,
      smul_smul, Matrix.smul_mul, Matrix.one_mul]
    have hcoeffR : s⁻¹ * quatMatrixNormSq M = s := by
      rw [← hsq]; field_simp [hs_ne]
    have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (quatMatrixNormSq M : ℂ) = (s : ℂ) := by
      exact_mod_cast hcoeffR
    rw [hcoeff]

/-- **Indexed `SU(2)` Quaternion-Barycenter Balanced-Tube Measurable Equivalence**:
For any finite family `Base` of coarse fat tubes and finite detail fiber `ι` (`1 + |ι|` parallel
tubes per coarse variable), maps `(V, Ξ)` bijectively to `(W₀, W)` with
`W₀ b = (su2BarycenterBalance (Ξ b))⁻¹ * V b` and `W (b, r) = Ξ (b, r) * W₀ b`. -/
noncomputable def su2BarycenterBalancedTubeEquiv
    (Base ι : Type*) [Fintype Base] [Fintype ι] :
    ((Base → SUN 2) × (Base × ι → SUN 2)) ≃ᵐ ((Base → SUN 2) × (Base × ι → SUN 2)) :=
  indexedBalancedTubeEquiv (N := 2) (Base := Base) (Detail := Base × ι) Prod.fst
    (fun Ξ b => su2BarycenterBalance (fun r => Ξ (b, r)))
    (fun b => measurable_su2BarycenterBalance.comp
      (Measurable.of_eval fun r => measurable_pi_apply (b, r)))

/-- **Unit-Haar-Jacobian Product Measure Preservation of `su2BarycenterBalancedTubeEquiv`**:
The `SU(2)` quaternion-barycenter fat-tube reparametrization preserves product `SU(2)` Haar
probability measure identically (unit Jacobian `1`, zero volume distortion). -/
theorem measurePreserving_su2BarycenterBalancedTubeEquiv
    (Base ι : Type*) [Fintype Base] [Fintype ι] :
    MeasurePreserving (su2BarycenterBalancedTubeEquiv Base ι)
      ((Measure.pi fun _ : Base => sunHaar 2).prod (Measure.pi fun _ : Base × ι => sunHaar 2))
      ((Measure.pi fun _ : Base => sunHaar 2).prod (Measure.pi fun _ : Base × ι => sunHaar 2)) :=
  measurePreserving_indexedBalancedTubeEquiv (N := 2) (Base := Base) (Detail := Base × ι) Prod.fst
    (fun Ξ b => su2BarycenterBalance (fun r => Ξ (b, r)))
    (fun b => measurable_su2BarycenterBalance.comp
      (Measurable.of_eval fun r => measurable_pi_apply (b, r)))

/-- `M = 8` (`1 + 7 = 8` parallel tubes per `2³` transverse block, `ι = Fin 7`) measurable equivalence. -/
noncomputable abbrev su2EightTubeBalancedEquiv (Base : Type*) [Fintype Base] :
    ((Base → SUN 2) × (Base × Fin 7 → SUN 2)) ≃ᵐ ((Base → SUN 2) × (Base × Fin 7 → SUN 2)) :=
  su2BarycenterBalancedTubeEquiv Base (Fin 7)

/-- Unit-Haar-Jacobian product preservation for the `M = 8` (`1 + 7 = 8`) quaternion-barycenter map. -/
theorem measurePreserving_su2EightTubeBalancedEquiv (Base : Type*) [Fintype Base] :
    MeasurePreserving (su2EightTubeBalancedEquiv Base)
      ((Measure.pi fun _ : Base => sunHaar 2).prod
        (Measure.pi fun _ : Base × Fin 7 => sunHaar 2))
      ((Measure.pi fun _ : Base => sunHaar 2).prod
        (Measure.pi fun _ : Base × Fin 7 => sunHaar 2)) :=
  measurePreserving_su2BarycenterBalancedTubeEquiv Base (Fin 7)


/-! ## Section 3: `Theorem 3.7C` — Law-of-Total-Covariance Frustrated-Pocket Conditioning Decomposition & Kramers-Free Bounded-Oscillation Excision -/

/-- Total real covariance `Cov_μ(F, G) = ∫ F G dμ - (∫ F dμ) (∫ G dμ)`. -/
noncomputable def covTotal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : Ω → ℝ) : ℝ :=
  (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ)

/-- Fiberwise conditional covariance `Cov_μ(F, G | m) = μ[F G | m] - μ[F | m] * μ[G | m]`
with respect to a pocket sub-`σ`-algebra `m`. -/
noncomputable def condCov {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℝ) : Ω → ℝ :=
  μ[(fun ω => F ω * G ω) | m] - μ[F | m] * μ[G | m]

private theorem memLp_two_of_ae_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F μ) {a b : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, a ≤ F ω ∧ F ω ≤ b) :
    MemLp F 2 μ := by
  refine MemLp.of_bound hF (max |a| |b|) (hbdd.mono fun ω ⟨h1, h2⟩ => ?_)
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have ha : -max |a| |b| ≤ a := by
      have : -|a| ≤ a := neg_abs_le a
      linarith [le_max_left |a| |b|]
    exact ha.trans h1
  · exact h2.trans ((le_abs_self b).trans (le_max_right |a| |b|))

/-- Conditional expectation preserves almost-everywhere interval bounds `[a, b]` on any finite
measure space (`m ≤ m₀`). -/
theorem ae_Icc_condExp_of_ae_Icc {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : Integrable F μ) {a b : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, a ≤ F ω ∧ F ω ≤ b) :
    ∀ᵐ ω ∂μ, a ≤ (μ[F | m]) ω ∧ (μ[F | m]) ω ≤ b := by
  have hlo : (fun _ : Ω => a) ≤ᵐ[μ] F := hbdd.mono fun _ h => h.1
  have hhi : F ≤ᵐ[μ] (fun _ : Ω => b) := hbdd.mono fun _ h => h.2
  have hce_lo := condExp_mono (m := m) (integrable_const a) hF hlo
  have hce_hi := condExp_mono (m := m) hF (integrable_const b) hhi
  rw [condExp_const hm a] at hce_lo
  rw [condExp_const hm b] at hce_hi
  exact (hce_lo.and hce_hi).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2⟩

/-- **Law of Total Covariance (`Theorem 3.7C`, Exact Decomposition)**:
For any finite measure `μ`, sub-`σ`-algebra `m ≤ m₀`, and `L²(μ)` observables `F, G`,
`Cov_μ(F, G) = ∫ Cov_μ(F, G | m) dμ + Cov_μ(μ[F | m], μ[G | m])`. -/
theorem law_of_total_covariance {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covTotal μ F G =
      (∫ ω, condCov m μ F G ω ∂μ) + covTotal μ (μ[F | m]) (μ[G | m]) := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hF_ce : MemLp (μ[F | m]) 2 μ := hF.condExp (by norm_num)
  have hG_ce : MemLp (μ[G | m]) 2 μ := hG.condExp (by norm_num)
  have hint_prod : Integrable (fun ω => (μ[F | m]) ω * (μ[G | m]) ω) μ :=
    hF_ce.integrable_mul hG_ce
  have hint_ce : Integrable (μ[(fun ω => F ω * G ω) | m]) μ := integrable_condExp
  unfold condCov covTotal
  have hsub :
      (∫ ω, (μ[(fun ω => F ω * G ω) | m] - μ[F | m] * μ[G | m]) ω ∂μ) =
        (∫ ω, (μ[(fun ω => F ω * G ω) | m]) ω ∂μ) -
          (∫ ω, (μ[F | m]) ω * (μ[G | m]) ω ∂μ) :=
    integral_sub hint_ce hint_prod
  rw [hsub, integral_condExp hm, integral_condExp hm, integral_condExp hm]
  ring

/-- Centered representation of `covTotal` on any probability space. -/
theorem covTotal_eq_integral_centered {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covTotal μ F G =
      ∫ ω, (F ω - ∫ x, F x ∂μ) * (G ω - ∫ x, G x ∂μ) ∂μ := by
  set mF : ℝ := ∫ x, F x ∂μ
  set mG : ℝ := ∫ x, G x ∂μ
  have hFi : Integrable F μ := hF.integrable (by norm_num)
  have hGi : Integrable G μ := hG.integrable (by norm_num)
  have hFGi : Integrable (fun ω => F ω * G ω) μ := hF.integrable_mul hG
  have hmGF : Integrable (fun ω => mG * F ω) μ := hFi.const_mul mG
  have hmFG : Integrable (fun ω => mF * G ω) μ := hGi.const_mul mF
  have hsub1 : Integrable (fun ω => F ω * G ω - mG * F ω) μ := hFGi.sub hmGF
  have hsub2 : Integrable (fun ω => (F ω * G ω - mG * F ω) - mF * G ω) μ := hsub1.sub hmFG
  have hexp :
      (fun ω => (F ω - mF) * (G ω - mG)) =
        fun ω => ((F ω * G ω - mG * F ω) - mF * G ω) + mF * mG := by
    funext ω; ring
  rw [hexp,
    integral_add hsub2 (integrable_const (mF * mG)),
    integral_sub hsub1 hmFG,
    integral_sub hFGi hmGF,
    integral_const_mul, integral_const_mul, integral_const]
  have huniv : μ.real Set.univ = 1 := probReal_univ
  rw [huniv, smul_eq_mul, one_mul]
  unfold covTotal
  dsimp only [mF, mG]
  ring

theorem covTotal_self_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    0 ≤ covTotal μ F F := by
  rw [covTotal_eq_integral_centered μ hF hF]
  exact integral_nonneg fun _ => mul_self_nonneg _

theorem covTotal_sub_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (cF cG : ℝ) :
    covTotal μ (fun ω => F ω - cF) (fun ω => G ω - cG) = covTotal μ F G := by
  have hcF2 : MemLp (fun _ : Ω => cF) 2 μ := memLp_const cF
  have hcG2 : MemLp (fun _ : Ω => cG) 2 μ := memLp_const cG
  have hFc : MemLp (fun ω => F ω - cF) 2 μ := hF.sub hcF2
  have hGc : MemLp (fun ω => G ω - cG) 2 μ := hG.sub hcG2
  rw [covTotal_eq_integral_centered μ hFc hGc,
    covTotal_eq_integral_centered μ hF hG]
  have hFi : Integrable F μ := hF.integrable (by norm_num)
  have hGi : Integrable G μ := hG.integrable (by norm_num)
  have hmF : (∫ x, (F x - cF) ∂μ) = (∫ x, F x ∂μ) - cF := by
    rw [integral_sub hFi (integrable_const cF), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hmG : (∫ x, (G x - cG) ∂μ) = (∫ x, G x ∂μ) - cG := by
    rw [integral_sub hGi (integrable_const cG), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hmF, hmG]
  congr 1
  funext ω
  ring

private theorem covTotal_self_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {R : ℝ} (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ R) :
    covTotal μ X X ≤ R ^ 2 := by
  have hsq : (fun ω => X ω * X ω) ≤ᵐ[μ] (fun _ : Ω => R ^ 2) :=
    hbdd.mono fun ω hω => by
      have h1 : |X ω| ≤ |R| := hω.trans (le_abs_self R)
      simpa [sq] using sq_le_sq.mpr h1
  have hint_le : (∫ ω, X ω * X ω ∂μ) ≤ R ^ 2 := by
    calc
      (∫ ω, X ω * X ω ∂μ)
          ≤ ∫ _ω, R ^ 2 ∂μ :=
            integral_mono_ae (hX.integrable_mul hX) (integrable_const (R ^ 2)) hsq
      _ = R ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold covTotal
  nlinarith [mul_self_nonneg (∫ ω, X ω ∂μ)]

private theorem abs_covTotal_le_half_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |covTotal μ X Y| ≤ (covTotal μ X X + covTotal μ Y Y) / 2 := by
  have hXi : Integrable X μ := hX.integrable (by norm_num)
  have hYi : Integrable Y μ := hY.integrable (by norm_num)
  have hXXi : Integrable (fun ω => X ω * X ω) μ := hX.integrable_mul hX
  have hYYi : Integrable (fun ω => Y ω * Y ω) μ := hY.integrable_mul hY
  have hXYi : Integrable (fun ω => X ω * Y ω) μ := hX.integrable_mul hY
  have h2XYi : Integrable (fun ω => 2 * (X ω * Y ω)) μ := hXYi.const_mul 2
  have hadd1 : Integrable (fun ω => X ω * X ω + 2 * (X ω * Y ω)) μ := hXXi.add h2XYi
  have hsub1 : Integrable (fun ω => X ω * X ω - 2 * (X ω * Y ω)) μ := hXXi.sub h2XYi
  have hplus_nn : 0 ≤ covTotal μ (fun ω => X ω + Y ω) (fun ω => X ω + Y ω) :=
    covTotal_self_nonneg μ (hX.add hY)
  have hminus_nn : 0 ≤ covTotal μ (fun ω => X ω - Y ω) (fun ω => X ω - Y ω) :=
    covTotal_self_nonneg μ (hX.sub hY)
  have hplus_eq :
      covTotal μ (fun ω => X ω + Y ω) (fun ω => X ω + Y ω) =
        covTotal μ X X + 2 * covTotal μ X Y + covTotal μ Y Y := by
    unfold covTotal
    have hp1 : (fun ω => (X ω + Y ω) * (X ω + Y ω)) =
        fun ω => (X ω * X ω + 2 * (X ω * Y ω)) + Y ω * Y ω := by funext ω; ring
    rw [hp1, integral_add hadd1 hYYi,
      integral_add hXXi h2XYi, integral_const_mul,
      integral_add hXi hYi]
    ring
  have hminus_eq :
      covTotal μ (fun ω => X ω - Y ω) (fun ω => X ω - Y ω) =
        covTotal μ X X - 2 * covTotal μ X Y + covTotal μ Y Y := by
    unfold covTotal
    have hm1 : (fun ω => (X ω - Y ω) * (X ω - Y ω)) =
        fun ω => (X ω * X ω - 2 * (X ω * Y ω)) + Y ω * Y ω := by funext ω; ring
    rw [hm1, integral_add hsub1 hYYi,
      integral_sub hXXi h2XYi, integral_const_mul,
      integral_sub hXi hYi]
    ring
  rw [hplus_eq] at hplus_nn
  rw [hminus_eq] at hminus_nn
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- **Sharp `1 / 4` Popoviciu Oscillation Bound on `covTotal` (Kramers-Free)**:
For any probability measure `μ` and a.e.-bounded observables `aF ≤ F ≤ bF`, `aG ≤ G ≤ bG`,
`|Cov_μ(F, G)| ≤ (1 / 4) (bF - aF) (bG - aG)`. -/
theorem abs_covTotal_le_quarter_osc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℝ}
    (hF_meas : AEStronglyMeasurable F μ) (hG_meas : AEStronglyMeasurable G μ)
    {aF bF aG bG : ℝ}
    (hF_bdd : ∀ᵐ ω ∂μ, aF ≤ F ω ∧ F ω ≤ bF)
    (hG_bdd : ∀ᵐ ω ∂μ, aG ≤ G ω ∧ G ω ≤ bG) :
    |covTotal μ F G| ≤ (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
  have hF2 : MemLp F 2 μ := memLp_two_of_ae_Icc μ hF_meas hF_bdd
  have hG2 : MemLp G 2 μ := memLp_two_of_ae_Icc μ hG_meas hG_bdd
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  rcases (hF_bdd.and hG_bdd).exists with ⟨_, ⟨haF1, haF2⟩, ⟨haG1, haG2⟩⟩
  have habF : aF ≤ bF := haF1.trans haF2
  have habG : aG ≤ bG := haG1.trans haG2
  set cF : ℝ := (aF + bF) / 2
  set rF : ℝ := (bF - aF) / 2
  set cG : ℝ := (aG + bG) / 2
  set rG : ℝ := (bG - aG) / 2
  have hrF_nn : 0 ≤ rF := by dsimp [rF]; linarith
  have hrG_nn : 0 ≤ rG := by dsimp [rG]; linarith
  let F₀ : Ω → ℝ := fun ω => F ω - cF
  let G₀ : Ω → ℝ := fun ω => G ω - cG
  have hF₀2 : MemLp F₀ 2 μ := hF2.sub (memLp_const cF)
  have hG₀2 : MemLp G₀ 2 μ := hG2.sub (memLp_const cG)
  have hF₀_abs : ∀ᵐ ω ∂μ, |F₀ ω| ≤ rF :=
    hF_bdd.mono fun ω ⟨h1, h2⟩ => abs_le.mpr ⟨by dsimp [F₀, cF, rF]; linarith,
      by dsimp [F₀, cF, rF]; linarith⟩
  have hG₀_abs : ∀ᵐ ω ∂μ, |G₀ ω| ≤ rG :=
    hG_bdd.mono fun ω ⟨h1, h2⟩ => abs_le.mpr ⟨by dsimp [G₀, cG, rG]; linarith,
      by dsimp [G₀, cG, rG]; linarith⟩
  rw [← covTotal_sub_const μ hF2 hG2 cF cG]
  change |covTotal μ F₀ G₀| ≤ (1 / 4 : ℝ) * (bF - aF) * (bG - aG)
  have hquarter : rF * rG = (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
    dsimp [rF, rG]; ring
  rw [← hquarter]
  by_cases hrF0 : rF = 0
  · have hzero : covTotal μ F₀ G₀ = 0 := by
      have hF₀_ae0 : F₀ =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
        hF₀_abs.mono fun ω hω => abs_nonpos_iff.mp (hrF0 ▸ hω)
      have hFG0 : (fun ω => F₀ ω * G₀ ω) =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
        hF₀_ae0.mono fun ω hω => by simp [hω]
      unfold covTotal
      rw [integral_congr_ae hFG0, integral_congr_ae hF₀_ae0]
      simp
    rw [hzero, hrF0]; simp
  · by_cases hrG0 : rG = 0
    · have hzero : covTotal μ F₀ G₀ = 0 := by
        have hG₀_ae0 : G₀ =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
          hG₀_abs.mono fun ω hω => abs_nonpos_iff.mp (hrG0 ▸ hω)
        have hFG0 : (fun ω => F₀ ω * G₀ ω) =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
          hG₀_ae0.mono fun ω hω => by simp [hω]
        unfold covTotal
        rw [integral_congr_ae hFG0, integral_congr_ae hG₀_ae0]
        simp
      rw [hzero, hrG0]; simp
    · have hrF_pos : 0 < rF := lt_of_le_of_ne hrF_nn (Ne.symm hrF0)
      have hrG_pos : 0 < rG := lt_of_le_of_ne hrG_nn (Ne.symm hrG0)
      have hrFG_pos : 0 < rF * rG := mul_pos hrF_pos hrG_pos
      let X : Ω → ℝ := fun ω => rG * F₀ ω
      let Y : Ω → ℝ := fun ω => rF * G₀ ω
      have hX2 : MemLp X 2 μ := hF₀2.const_mul rG
      have hY2 : MemLp Y 2 μ := hG₀2.const_mul rF
      have hX_abs : ∀ᵐ ω ∂μ, |X ω| ≤ rF * rG :=
        hF₀_abs.mono fun ω hω => by
          dsimp [X]
          rw [abs_mul, abs_of_nonneg hrG_nn, mul_comm]
          exact mul_le_mul_of_nonneg_right hω hrG_nn
      have hY_abs : ∀ᵐ ω ∂μ, |Y ω| ≤ rF * rG :=
        hG₀_abs.mono fun ω hω => by
          dsimp [Y]
          rw [abs_mul, abs_of_nonneg hrF_nn]
          exact mul_le_mul_of_nonneg_left hω hrF_nn
      have hXY_cov : covTotal μ X Y = (rF * rG) * covTotal μ F₀ G₀ := by
        unfold covTotal
        dsimp [X, Y]
        have hmul : (fun ω => (rG * F₀ ω) * (rF * G₀ ω)) =
            fun ω => (rF * rG) * (F₀ ω * G₀ ω) := by funext ω; ring
        rw [hmul, integral_const_mul, integral_const_mul, integral_const_mul]
        ring
      have hcs := abs_covTotal_le_half_sum μ hX2 hY2
      have hXX := covTotal_self_le_of_abs_le μ hX2 hX_abs
      have hYY := covTotal_self_le_of_abs_le μ hY2 hY_abs
      have hprod_le : |covTotal μ X Y| ≤ (rF * rG) * (rF * rG) := by
        calc
          |covTotal μ X Y| ≤ (covTotal μ X X + covTotal μ Y Y) / 2 := hcs
          _ ≤ ((rF * rG) ^ 2 + (rF * rG) ^ 2) / 2 := by linarith
          _ = (rF * rG) * (rF * rG) := by ring
      rw [hXY_cov, abs_mul, abs_of_pos hrFG_pos] at hprod_le
      exact le_of_mul_le_mul_left hprod_le hrFG_pos

/-- **Kramers-Free `1 / 4` Oscillation Bound on Conditioned-Mean Covariance**:
Because conditional expectation `μ[· | m]` preserves `[aF, bF]` and `[aG, bG]` almost everywhere,
the coarse between-pocket covariance `Cov_μ(μ[F | m], μ[G | m])` is bounded unconditionally by
`(1 / 4) (bF - aF) (bG - aG)`, completely independent of `β` (zero Kramers `exp (+c β)` factor). -/
theorem abs_covTotal_condExp_le_quarter_osc {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : Ω → ℝ}
    (hF_meas : AEStronglyMeasurable F μ) (hG_meas : AEStronglyMeasurable G μ)
    {aF bF aG bG : ℝ}
    (hF_bdd : ∀ᵐ ω ∂μ, aF ≤ F ω ∧ F ω ≤ bF)
    (hG_bdd : ∀ᵐ ω ∂μ, aG ≤ G ω ∧ G ω ≤ bG) :
    |covTotal μ (μ[F | m]) (μ[G | m])| ≤ (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
  have hFi : Integrable F μ := (memLp_two_of_ae_Icc μ hF_meas hF_bdd).integrable (by norm_num)
  have hGi : Integrable G μ := (memLp_two_of_ae_Icc μ hG_meas hG_bdd).integrable (by norm_num)
  have hF_ce_meas : AEStronglyMeasurable (μ[F | m]) μ :=
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  have hG_ce_meas : AEStronglyMeasurable (μ[G | m]) μ :=
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  exact abs_covTotal_le_quarter_osc μ hF_ce_meas hG_ce_meas
    (ae_Icc_condExp_of_ae_Icc m hm μ hFi hF_bdd)
    (ae_Icc_condExp_of_ae_Icc m hm μ hGi hG_bdd)

/-- Centered conditional-expectation representation of `condCov`:
`Cov_μ(F, G | m) =ᵐ[μ] μ[(F - μ[F | m]) (G - μ[G | m]) | m]`. -/
theorem condCov_ae_eq_condExp_centered {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    μ[(fun ω => (F ω - (μ[F | m]) ω) * (G ω - (μ[G | m]) ω)) | m] =ᵐ[μ]
      condCov m μ F G := by
  set mF : Ω → ℝ := μ[F | m]
  set mG : Ω → ℝ := μ[G | m]
  have hmF_sm : StronglyMeasurable[m] mF := stronglyMeasurable_condExp
  have hmG_sm : StronglyMeasurable[m] mG := stronglyMeasurable_condExp
  have hmF2 : MemLp mF 2 μ := hF.condExp (by norm_num)
  have hmG2 : MemLp mG 2 μ := hG.condExp (by norm_num)
  have hFi : Integrable F μ := hF.integrable (by norm_num)
  have hGi : Integrable G μ := hG.integrable (by norm_num)
  have hFGi : Integrable (fun ω => F ω * G ω) μ := hF.integrable_mul hG
  have hmFGi : Integrable (mF * G) μ := hmF2.integrable_mul hG
  have hFmGi : Integrable (F * mG) μ := hF.integrable_mul hmG2
  have hmFmGi : Integrable (mF * mG) μ := hmF2.integrable_mul hmG2
  have hexp :
      (fun ω => (F ω - mF ω) * (G ω - mG ω)) =
        (((fun ω => F ω * G ω) - mF * G) - F * mG) + mF * mG := by
    funext ω; simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  rw [hexp]
  have h1 := condExp_add (((hFGi.sub hmFGi).sub hFmGi)) hmFmGi m
  have h2 := condExp_sub (hFGi.sub hmFGi) hFmGi m
  have h3 := condExp_sub hFGi hmFGi m
  have hp1 : μ[mF * G | m] =ᵐ[μ] mF * mG :=
    condExp_mul_of_stronglyMeasurable_left hmF_sm hmFGi hGi
  have hp2 : μ[F * mG | m] =ᵐ[μ] mF * mG :=
    condExp_mul_of_stronglyMeasurable_right hmG_sm hFmGi hFi
  have hp3 : μ[mF * mG | m] =ᵐ[μ] mF * mG := by
    have hmul1 : mF * mG = (mF * mG) * (fun _ : Ω => (1 : ℝ)) := by
      funext ω; simp
    have hce1 := condExp_mul_of_stronglyMeasurable_left (m := m)
      (hmF_sm.mul hmG_sm) (by simpa [← hmul1] using hmFmGi) (integrable_const (1 : ℝ))
    rw [← hmul1, condExp_const hm (1 : ℝ)] at hce1
    exact hce1.mono fun ω hω => by simpa using hω
  refine (h1.and (h2.and (h3.and (hp1.and (hp2.and hp3))))).mono ?_
  intro ω ⟨e1, e2, e3, p1, p2, p3⟩
  unfold condCov
  dsimp only [mF, mG, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at e1 e2 e3 p1 p2 p3 ⊢
  linarith

theorem condCov_self_ae_nonneg {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    ∀ᵐ ω ∂μ, 0 ≤ condCov m μ F F ω := by
  have hmF2 : MemLp (μ[F | m]) 2 μ := hF.condExp (by norm_num)
  let g : Ω → ℝ := fun ω => (F ω - (μ[F | m]) ω) * (F ω - (μ[F | m]) ω)
  have hg_int : Integrable g μ := (hF.sub hmF2).integrable_mul (hF.sub hmF2)
  have hg_nn : (fun _ : Ω => (0 : ℝ)) ≤ᵐ[μ] g :=
    Eventually.of_forall fun _ => mul_self_nonneg _
  have hce := condExp_mono (m := m) (integrable_const (0 : ℝ)) hg_int hg_nn
  rw [condExp_const hm (0 : ℝ)] at hce
  have hcent := condCov_ae_eq_condExp_centered m hm μ hF hF
  exact (hce.and hcent).mono fun ω ⟨h1, h2⟩ => by
    dsimp only [g] at h1 h2
    linarith

theorem condCov_sub_const_ae_eq {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (cF cG : ℝ) :
    condCov m μ (fun ω => F ω - cF) (fun ω => G ω - cG) =ᵐ[μ] condCov m μ F G := by
  have hFi : Integrable F μ := hF.integrable (by norm_num)
  have hGi : Integrable G μ := hG.integrable (by norm_num)
  have hFGi : Integrable (fun ω => F ω * G ω) μ := hF.integrable_mul hG
  have hceF : μ[(fun ω => F ω - cF) | m] =ᵐ[μ] fun ω => (μ[F | m]) ω - cF := by
    have h1 := condExp_sub hFi (integrable_const cF) m
    rw [condExp_const hm cF] at h1
    exact h1
  have hceG : μ[(fun ω => G ω - cG) | m] =ᵐ[μ] fun ω => (μ[G | m]) ω - cG := by
    have h1 := condExp_sub hGi (integrable_const cG) m
    rw [condExp_const hm cG] at h1
    exact h1
  have hexp :
      (fun ω => (F ω - cF) * (G ω - cG)) =
        (((fun ω => F ω * G ω) - cG • F) - cF • G) + (fun _ => cF * cG) := by
    funext ω; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hceFG :
      μ[(fun ω => (F ω - cF) * (G ω - cG)) | m] =ᵐ[μ]
        fun ω => (μ[(fun x => F x * G x) | m]) ω - cG * (μ[F | m]) ω -
          cF * (μ[G | m]) ω + cF * cG := by
    rw [hexp]
    have a1 := condExp_add (((hFGi.sub (hFi.smul cG)).sub (hGi.smul cF)))
      (integrable_const (cF * cG)) m
    have a2 := condExp_sub (hFGi.sub (hFi.smul cG)) (hGi.smul cF) m
    have a3 := condExp_sub hFGi (hFi.smul cG) m
    have s1 : μ[cG • F | m] =ᵐ[μ] cG • μ[F | m] := condExp_smul cG F m
    have s2 : μ[cF • G | m] =ᵐ[μ] cF • μ[G | m] := condExp_smul cF G m
    rw [condExp_const hm (cF * cG)] at a1
    refine (a1.and (a2.and (a3.and (s1.and s2)))).mono ?_
    intro ω ⟨e1, e2, e3, u1, u2⟩
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 u1 u2 ⊢
    linarith
  refine (hceFG.and (hceF.and hceG)).mono fun ω ⟨eFG, eF, eG⟩ => ?_
  unfold condCov
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  rw [eFG, eF, eG]
  ring

private theorem condCov_self_ae_le_of_abs_le {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {R : ℝ} (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ R) :
    ∀ᵐ ω ∂μ, condCov m μ X X ω ≤ R ^ 2 := by
  have hsq : (fun ω => X ω * X ω) ≤ᵐ[μ] (fun _ : Ω => R ^ 2) :=
    hbdd.mono fun ω hω => by
      have h1 : |X ω| ≤ |R| := hω.trans (le_abs_self R)
      simpa [sq] using sq_le_sq.mpr h1
  have hce := condExp_mono (m := m) (hX.integrable_mul hX) (integrable_const (R ^ 2)) hsq
  rw [condExp_const hm (R ^ 2)] at hce
  exact hce.mono fun ω hω => by
    unfold condCov
    change (μ[(fun x => X x * X x) | m]) ω ≤ R ^ 2 at hω
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    nlinarith [mul_self_nonneg ((μ[X | m]) ω)]

private theorem abs_condCov_ae_le_half_sum {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∀ᵐ ω ∂μ, |condCov m μ X Y ω| ≤ (condCov m μ X X ω + condCov m μ Y Y ω) / 2 := by
  have hXi : Integrable X μ := hX.integrable (by norm_num)
  have hYi : Integrable Y μ := hY.integrable (by norm_num)
  have hXXi : Integrable (fun ω => X ω * X ω) μ := hX.integrable_mul hX
  have hYYi : Integrable (fun ω => Y ω * Y ω) μ := hY.integrable_mul hY
  have hXYi : Integrable (fun ω => X ω * Y ω) μ := hX.integrable_mul hY
  have hp_nn := condCov_self_ae_nonneg m hm μ (hX.add hY)
  have hm_nn := condCov_self_ae_nonneg m hm μ (hX.sub hY)
  have hp_eq :
      condCov m μ (X + Y) (X + Y) =ᵐ[μ]
        fun ω => condCov m μ X X ω + 2 * condCov m μ X Y ω + condCov m μ Y Y ω := by
    have hexp : (fun ω => (X + Y) ω * (X + Y) ω) =
        ((fun ω => X ω * X ω) + (2 : ℝ) • (fun ω => X ω * Y ω)) + (fun ω => Y ω * Y ω) := by
      funext ω; simp [Pi.add_apply, Pi.smul_apply]; ring
    have a1 := condExp_add (hXXi.add (hXYi.smul (2 : ℝ))) hYYi m
    have a2 := condExp_add hXXi (hXYi.smul (2 : ℝ)) m
    have s1 : μ[(2 : ℝ) • (fun ω => X ω * Y ω) | m] =ᵐ[μ]
        (2 : ℝ) • μ[(fun ω => X ω * Y ω) | m] :=
      condExp_smul (2 : ℝ) (fun ω => X ω * Y ω) m
    have c1 := condExp_add hXi hYi m
    unfold condCov
    rw [hexp]
    refine (a1.and (a2.and (s1.and c1))).mono fun ω ⟨e1, e2, e3, e4⟩ => ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    ring
  have hm_eq :
      condCov m μ (X - Y) (X - Y) =ᵐ[μ]
        fun ω => condCov m μ X X ω - 2 * condCov m μ X Y ω + condCov m μ Y Y ω := by
    have hexp : (fun ω => (X - Y) ω * (X - Y) ω) =
        ((fun ω => X ω * X ω) - (2 : ℝ) • (fun ω => X ω * Y ω)) + (fun ω => Y ω * Y ω) := by
      funext ω; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    have a1 := condExp_add (hXXi.sub (hXYi.smul (2 : ℝ))) hYYi m
    have a2 := condExp_sub hXXi (hXYi.smul (2 : ℝ)) m
    have s1 : μ[(2 : ℝ) • (fun ω => X ω * Y ω) | m] =ᵐ[μ]
        (2 : ℝ) • μ[(fun ω => X ω * Y ω) | m] :=
      condExp_smul (2 : ℝ) (fun ω => X ω * Y ω) m
    have c1 := condExp_sub hXi hYi m
    unfold condCov
    rw [hexp]
    refine (a1.and (a2.and (s1.and c1))).mono fun ω ⟨e1, e2, e3, e4⟩ => ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    ring
  refine (hp_nn.and (hm_nn.and (hp_eq.and hm_eq))).mono fun ω ⟨n1, n2, q1, q2⟩ => ?_
  rw [q1] at n1
  rw [q2] at n2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Sharp `1 / 4` Popoviciu Oscillation Bound on Fiberwise `condCov` (Kramers-Free)**:
For any finite measure `μ`, sub-`σ`-algebra `m ≤ m₀`, and a.e.-bounded observables
`aF ≤ F ≤ bF`, `aG ≤ G ≤ bG`,
`|Cov_μ(F, G | m)(ω)| ≤ (1 / 4) (bF - aF) (bG - aG)` almost everywhere. -/
theorem abs_condCov_ae_le_quarter_osc {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω → ℝ}
    (hF_meas : AEStronglyMeasurable F μ) (hG_meas : AEStronglyMeasurable G μ)
    {aF bF aG bG : ℝ}
    (hF_bdd : ∀ᵐ ω ∂μ, aF ≤ F ω ∧ F ω ≤ bF)
    (hG_bdd : ∀ᵐ ω ∂μ, aG ≤ G ω ∧ G ω ≤ bG) :
    ∀ᵐ ω ∂μ, |condCov m μ F G ω| ≤ (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  have : (ae μ).NeBot := ae_neBot.mpr hμ0
  have hF2 : MemLp F 2 μ := memLp_two_of_ae_Icc μ hF_meas hF_bdd
  have hG2 : MemLp G 2 μ := memLp_two_of_ae_Icc μ hG_meas hG_bdd
  rcases (hF_bdd.and hG_bdd).exists with ⟨_, ⟨haF1, haF2⟩, ⟨haG1, haG2⟩⟩
  have habF : aF ≤ bF := haF1.trans haF2
  have habG : aG ≤ bG := haG1.trans haG2
  set cF : ℝ := (aF + bF) / 2
  set rF : ℝ := (bF - aF) / 2
  set cG : ℝ := (aG + bG) / 2
  set rG : ℝ := (bG - aG) / 2
  have hrF_nn : 0 ≤ rF := by dsimp [rF]; linarith
  have hrG_nn : 0 ≤ rG := by dsimp [rG]; linarith
  let F₀ : Ω → ℝ := fun ω => F ω - cF
  let G₀ : Ω → ℝ := fun ω => G ω - cG
  have hF₀2 : MemLp F₀ 2 μ := hF2.sub (memLp_const cF)
  have hG₀2 : MemLp G₀ 2 μ := hG2.sub (memLp_const cG)
  have hF₀_abs : ∀ᵐ ω ∂μ, |F₀ ω| ≤ rF :=
    hF_bdd.mono fun ω ⟨h1, h2⟩ => abs_le.mpr ⟨by dsimp [F₀, cF, rF]; linarith,
      by dsimp [F₀, cF, rF]; linarith⟩
  have hG₀_abs : ∀ᵐ ω ∂μ, |G₀ ω| ≤ rG :=
    hG_bdd.mono fun ω ⟨h1, h2⟩ => abs_le.mpr ⟨by dsimp [G₀, cG, rG]; linarith,
      by dsimp [G₀, cG, rG]; linarith⟩
  have hshift := condCov_sub_const_ae_eq m hm μ hF2 hG2 cF cG
  have hquarter : rF * rG = (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
    dsimp [rF, rG]; ring
  rw [← hquarter]
  suffices h₀ : ∀ᵐ ω ∂μ, |condCov m μ F₀ G₀ ω| ≤ rF * rG by
    exact (hshift.and h₀).mono fun ω ⟨heq, hle⟩ => by
      rwa [← heq]
  by_cases hrF0 : rF = 0
  · have hF₀_ae0 : F₀ =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
      hF₀_abs.mono fun ω hω => abs_nonpos_iff.mp (hrF0 ▸ hω)
    have hFG0 : (fun ω => F₀ ω * G₀ ω) =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
      hF₀_ae0.mono fun ω hω => by simp [hω]
    have hce1 := (condExp_congr_ae (m := m) hFG0).trans
      (Eventually.of_forall (congrFun (condExp_const hm (0 : ℝ))))
    have hce2 := (condExp_congr_ae (m := m) hF₀_ae0).trans
      (Eventually.of_forall (congrFun (condExp_const hm (0 : ℝ))))
    exact (hce1.and hce2).mono fun ω ⟨e1, e2⟩ => by
      unfold condCov
      dsimp only [Pi.sub_apply, Pi.mul_apply] at e1 e2 ⊢
      rw [e1, e2, hrF0]; simp
  · by_cases hrG0 : rG = 0
    · have hG₀_ae0 : G₀ =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
        hG₀_abs.mono fun ω hω => abs_nonpos_iff.mp (hrG0 ▸ hω)
      have hFG0 : (fun ω => F₀ ω * G₀ ω) =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) :=
        hG₀_ae0.mono fun ω hω => by simp [hω]
      have hce1 := (condExp_congr_ae (m := m) hFG0).trans
        (Eventually.of_forall (congrFun (condExp_const hm (0 : ℝ))))
      have hce2 := (condExp_congr_ae (m := m) hG₀_ae0).trans
        (Eventually.of_forall (congrFun (condExp_const hm (0 : ℝ))))
      exact (hce1.and hce2).mono fun ω ⟨e1, e2⟩ => by
        unfold condCov
        dsimp only [Pi.sub_apply, Pi.mul_apply] at e1 e2 ⊢
        rw [e1, e2, hrG0]; simp
    · have hrF_pos : 0 < rF := lt_of_le_of_ne hrF_nn (Ne.symm hrF0)
      have hrG_pos : 0 < rG := lt_of_le_of_ne hrG_nn (Ne.symm hrG0)
      have hrFG_pos : 0 < rF * rG := mul_pos hrF_pos hrG_pos
      let X : Ω → ℝ := fun ω => rG * F₀ ω
      let Y : Ω → ℝ := fun ω => rF * G₀ ω
      have hX2 : MemLp X 2 μ := hF₀2.const_mul rG
      have hY2 : MemLp Y 2 μ := hG₀2.const_mul rF
      have hX_abs : ∀ᵐ ω ∂μ, |X ω| ≤ rF * rG :=
        hF₀_abs.mono fun ω hω => by
          dsimp [X]
          rw [abs_mul, abs_of_nonneg hrG_nn, mul_comm]
          exact mul_le_mul_of_nonneg_right hω hrG_nn
      have hY_abs : ∀ᵐ ω ∂μ, |Y ω| ≤ rF * rG :=
        hG₀_abs.mono fun ω hω => by
          dsimp [Y]
          rw [abs_mul, abs_of_nonneg hrF_nn]
          exact mul_le_mul_of_nonneg_left hω hrF_nn
      have hscale :
          condCov m μ X Y =ᵐ[μ] fun ω => (rF * rG) * condCov m μ F₀ G₀ ω := by
        have hmul : (fun ω => X ω * Y ω) = (rF * rG) • (fun ω => F₀ ω * G₀ ω) := by
          funext ω; dsimp [X, Y, Pi.smul_apply]; ring
        have s1 : μ[(fun ω => X ω * Y ω) | m] =ᵐ[μ]
            (rF * rG) • μ[(fun ω => F₀ ω * G₀ ω) | m] := by
          rw [hmul]; exact condExp_smul (rF * rG) (fun ω => F₀ ω * G₀ ω) m
        have s2 : μ[X | m] =ᵐ[μ] rG • μ[F₀ | m] := condExp_smul rG F₀ m
        have s3 : μ[Y | m] =ᵐ[μ] rF • μ[G₀ | m] := condExp_smul rF G₀ m
        exact (s1.and (s2.and s3)).mono fun ω ⟨e1, e2, e3⟩ => by
          unfold condCov
          dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
          rw [e1, e2, e3]
          ring
      have hcs := abs_condCov_ae_le_half_sum m hm μ hX2 hY2
      have hXX := condCov_self_ae_le_of_abs_le m hm μ hX2 hX_abs
      have hYY := condCov_self_ae_le_of_abs_le m hm μ hY2 hY_abs
      refine (hscale.and (hcs.and (hXX.and hYY))).mono fun ω ⟨esc, ecs, exx, eyy⟩ => ?_
      have hprod_le : |condCov m μ X Y ω| ≤ (rF * rG) * (rF * rG) := by
        calc
          |condCov m μ X Y ω| ≤ (condCov m μ X X ω + condCov m μ Y Y ω) / 2 := ecs
          _ ≤ ((rF * rG) ^ 2 + (rF * rG) ^ 2) / 2 := by linarith
          _ = (rF * rG) * (rF * rG) := by ring
      rw [esc, abs_mul, abs_of_pos hrFG_pos] at hprod_le
      exact le_of_mul_le_mul_left hprod_le hrFG_pos

private theorem setIntegral_le_const_mul_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {φ : Ω → ℝ} (hφ : Integrable φ μ) {c : ℝ}
    (hle : ∀ᵐ ω ∂μ, ω ∈ s → φ ω ≤ c) :
    (∫ ω in s, φ ω ∂μ) ≤ c * μ.real s := by
  rw [← integral_indicator hs]
  have hpt : s.indicator φ ≤ᵐ[μ] s.indicator (fun _ => c) :=
    hle.mono fun ω hω => by
      by_cases h : ω ∈ s
      · simp [h, hω h]
      · simp [h]
  calc
    (∫ ω, s.indicator φ ω ∂μ)
        ≤ ∫ ω, s.indicator (fun _ => c) ω ∂μ :=
          integral_mono_ae (hφ.indicator hs) ((integrable_const c).indicator hs) hpt
    _ = ∫ _ω in s, c ∂μ := integral_indicator hs
    _ = c * μ.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **`Theorem 3.7C` — Frustrated-Pocket Conditioned Covariance & Good/Bad Excision Bound**:
For any probability measure `μ`, pocket sub-`σ`-algebra `m ≤ m₀`, good-pocket event `Good`
(`MeasurableSet Good`), and a.e.-bounded observables `aF ≤ F ≤ bF`, `aG ≤ G ≤ bG`:
if fiberwise conditional covariance on `Good` satisfies `|Cov_μ(F, G | m)(ω)| ≤ ε_good`, then
`|Cov_μ(F, G)| ≤ ε_good * μ.real Good + (1 / 4) (bF - aF) (bG - aG) * μ.real Goodᶜ + |Cov_μ(μ[F | m], μ[G | m])|`,
where **both** the bad-pocket excision penalty and `|Cov_μ(μ[F | m], μ[G | m])|` satisfy the
`β`-independent `(1 / 4) (bF - aF) (bG - aG)` Popoviciu bound with zero Kramers `exp (+c β)`
tunneling factor. -/
theorem theorem37C_pocketConditioned_covariance_bound {Ω : Type*}
    (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Good : Set Ω} (hGood : MeasurableSet Good)
    {F G : Ω → ℝ}
    (hF_meas : AEStronglyMeasurable F μ) (hG_meas : AEStronglyMeasurable G μ)
    {aF bF aG bG ε_good : ℝ}
    (hF_bdd : ∀ᵐ ω ∂μ, aF ≤ F ω ∧ F ω ≤ bF)
    (hG_bdd : ∀ᵐ ω ∂μ, aG ≤ G ω ∧ G ω ≤ bG)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ Good → |condCov m μ F G ω| ≤ ε_good) :
    |covTotal μ F G| ≤
      ε_good * μ.real Good +
        (1 / 4 : ℝ) * (bF - aF) * (bG - aG) * μ.real Goodᶜ +
        |covTotal μ (μ[F | m]) (μ[G | m])| := by
  have hF2 : MemLp F 2 μ := memLp_two_of_ae_Icc μ hF_meas hF_bdd
  have hG2 : MemLp G 2 μ := memLp_two_of_ae_Icc μ hG_meas hG_bdd
  have hlotc := law_of_total_covariance m hm μ hF2 hG2
  have hcond_int : Integrable (condCov m μ F G) μ := by
    unfold condCov
    exact integrable_condExp.sub ((hF2.condExp (by norm_num)).integrable_mul
      (hG2.condExp (by norm_num)))
  have habs_int : Integrable (fun ω => |condCov m μ F G ω|) μ := by
    simpa only [Real.norm_eq_abs] using hcond_int.norm
  have hsplit := (integral_add_compl hGood habs_int).symm
  have hgood_int :
      (∫ ω in Good, |condCov m μ F G ω| ∂μ) ≤ ε_good * μ.real Good :=
    setIntegral_le_const_mul_measureReal μ hGood habs_int hgood
  have hbad_ae := abs_condCov_ae_le_quarter_osc m hm μ hF_meas hG_meas hF_bdd hG_bdd
  have hbad_int :
      (∫ ω in Goodᶜ, |condCov m μ F G ω| ∂μ) ≤
        (1 / 4 : ℝ) * (bF - aF) * (bG - aG) * μ.real Goodᶜ :=
    setIntegral_le_const_mul_measureReal μ hGood.compl habs_int
      (hbad_ae.mono fun _ hle _ => hle)
  calc
    |covTotal μ F G|
        = |(∫ ω, condCov m μ F G ω ∂μ) + covTotal μ (μ[F | m]) (μ[G | m])| := by
          rw [hlotc]
    _ ≤ |∫ ω, condCov m μ F G ω ∂μ| + |covTotal μ (μ[F | m]) (μ[G | m])| :=
          abs_add_le _ _
    _ ≤ (∫ ω, |condCov m μ F G ω| ∂μ) + |covTotal μ (μ[F | m]) (μ[G | m])| := by
          have hint_abs : |∫ ω, condCov m μ F G ω ∂μ| ≤ ∫ ω, |condCov m μ F G ω| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (condCov m μ F G)
          linarith
    _ = (∫ ω in Good, |condCov m μ F G ω| ∂μ) +
          (∫ ω in Goodᶜ, |condCov m μ F G ω| ∂μ) +
          |covTotal μ (μ[F | m]) (μ[G | m])| := by
          rw [hsplit, add_assoc]
    _ ≤ ε_good * μ.real Good +
          (1 / 4 : ℝ) * (bF - aF) * (bG - aG) * μ.real Goodᶜ +
          |covTotal μ (μ[F | m]) (μ[G | m])| := by
          linarith

/-- Explicit pocket-observable specialization (`m = MeasurableSpace.comap U_B mβ`,
`Good = U_B ⁻¹' 𝒢`) of **`Theorem 3.7C`**, matching `Cov_μ(F, G) = E[Cov(F, G | U_B)] + Cov(E[F | U_B], E[G | U_B])`
with Kramers-free bad-pocket excision `μ.real (U_B ⁻¹' 𝒢)ᶜ`. -/
theorem theorem37C_comap_pocketConditioned_covariance_bound
    {Ω β_pocket : Type*} [m₀ : MeasurableSpace Ω] [mβ : MeasurableSpace β_pocket]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U_B : Ω → β_pocket) (hUB : Measurable U_B)
    {𝒢 : Set β_pocket} (h𝒢 : MeasurableSet 𝒢)
    {F G : Ω → ℝ}
    (hF_meas : AEStronglyMeasurable F μ) (hG_meas : AEStronglyMeasurable G μ)
    {aF bF aG bG ε_good : ℝ}
    (hF_bdd : ∀ᵐ ω ∂μ, aF ≤ F ω ∧ F ω ≤ bF)
    (hG_bdd : ∀ᵐ ω ∂μ, aG ≤ G ω ∧ G ω ≤ bG)
    (hgood : ∀ᵐ ω ∂μ, U_B ω ∈ 𝒢 →
      |condCov (MeasurableSpace.comap U_B mβ) μ F G ω| ≤ ε_good) :
    |covTotal μ F G| ≤
      ε_good * μ.real (U_B ⁻¹' 𝒢) +
        (1 / 4 : ℝ) * (bF - aF) * (bG - aG) * μ.real (U_B ⁻¹' 𝒢)ᶜ +
        |covTotal μ (μ[F | MeasurableSpace.comap U_B mβ])
          (μ[G | MeasurableSpace.comap U_B mβ])| ∧
      |covTotal μ (μ[F | MeasurableSpace.comap U_B mβ])
        (μ[G | MeasurableSpace.comap U_B mβ])| ≤
        (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
  have hm : MeasurableSpace.comap U_B mβ ≤ m₀ := hUB.comap_le
  have hGood : MeasurableSet (U_B ⁻¹' 𝒢) := h𝒢.preimage hUB
  exact ⟨theorem37C_pocketConditioned_covariance_bound
    (MeasurableSpace.comap U_B mβ) hm μ hGood hF_meas hG_meas hF_bdd hG_bdd hgood,
    abs_covTotal_condExp_le_quarter_osc
      (MeasurableSpace.comap U_B mβ) hm μ hF_meas hG_meas hF_bdd hG_bdd⟩

end TruthMines.YangMills4DMassGap
