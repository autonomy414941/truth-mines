module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.Core.MeasureTheory.GaugeTheory.FourAxisPlaquetteChessboard
public import TruthMines.YangMills4DMassGap.SingleTorusBalancedTubeUrsellAndBesselBridge

/-!
# UV Balanced-Tube Euclidean Haar Strong Convexity, Wrapping-Contour Peierls Suppression, and End-to-End `72 / 10000 ≤ 1 / 100` Rational Telescope Budget

Unconditional Front-1 ultraviolet (`β ≥ β_UV`) and end-to-end rational telescope components for the
four-dimensional `SU(2)` single-torus balanced-tube multi-octave renormalization group cascade:

1. **Global `1`-Strong Euclidean Convexity of the `SU(2)` Unit-Ball Haar Potential**:
   On `su2UnitBallMeasure` (`dμ(u) = (4 / π²) √(1 - ‖u‖²) 1_{‖u‖ < 1} du` from
   `SU2GeodesicMidpointMeasure.lean`), the negative log-density
   `su2UnitBallHaarPotential u = -(1 / 2) log(1 - ‖u‖²)` satisfies the quadratic lower bound
   `(1 / 2) ‖u‖² ≤ su2UnitBallHaarPotential u`, the exact Hessian Brascamp–Lieb floor
   `‖ξ‖² ≤ ‖ξ‖² / (1 - ‖u‖²) + 2 ⟪u, ξ⟫² / (1 - ‖u‖²)²`, and derivative-free global midpoint
   `1`-strong convexity
   `su2UnitBallHaarPotential ((1 / 2) • (u + v)) + (1 / 8) ‖u - v‖² ≤
     (1 / 2) (su2UnitBallHaarPotential u + su2UnitBallHaarPotential v)`
   everywhere on `Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1`.

2. **UV Wrapping-Contour Peierls Bad-Event Tail Without `16^K` Volume-Entropy Blowup**:
   Using `FourAxisPlaquetteChessboard.su2_wilsonMeasure_forall_plaquetteDefect_ge_le`, any finite
   family `ℱ` of dense-bad wrapping plaquette subsets (`|ℱ| ≤ 16 ℓ⁴ 16^ℓ`, `ℓ ≤ 2 |P|` for all
   `P ∈ ℱ`) has union probability bounded volume-independently by `16 * ℓ⁴ * (1 / 4)^ℓ` whenever
   `su2PeierlsPlaquetteFactor β δ r ≤ (1 / 64)^12` (certified unconditionally for `β ≥ 91` at
   `(δ, r) = (37 / 20, 1 / 20)` via pure rational bounds), directly yielding the unnormalized
   Boltzmann bad-event bound `∫_{Bad} boltzmannWeight β ≤ η * partitionFunction 2 L β`.

3. **All-Octave Peierls Log-Penalty Sum and End-to-End `72 / 10000 ≤ 1 / 100` Rational Telescope
   Master Cascade (`b₀ = 14`)**:
   Across all `K : ℕ`, summing `-log(1 - η_half m) - (1 / 2) log(1 - η_iso m)` under
   `η_half m, η_iso m ≤ 16 * (2^m * 14)⁴ * (1 / 4)^(2^m * 14)` never exceeds `35 / 10000`.
   Combined with `a_IR ≤ 14 / 10000` and `sum_stepwiseWrapping_base14_quarter_le ≤ 23 / 10000`,
   the total UV-to-IR defect budget is at most `72 / 10000 ≤ 1 / 100`, triggering
   `singleTorusPartitionDefect_su2_macroscopic_cascade_of_stepwiseTelescopingChain`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open _root_.MeasureTheory Set Finset

/-! ## Section 1: Global Euclidean `1`-Strong Convexity of the `SU(2)` Unit-Ball Haar Potential -/

/-- Negative log-density `V_Haar(u) = -(1 / 2) log(1 - ‖u‖²)` of the Euclidean unit-3-ball `SU(2)`
detail measure `su2UnitBallMeasure` (`ρ(u) = (4 / π²) √(1 - ‖u‖²)` on `‖u‖ < 1`). -/
noncomputable def su2UnitBallHaarPotential (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - ‖u‖ ^ 2)

@[simp]
theorem su2UnitBallHaarPotential_zero :
    su2UnitBallHaarPotential (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp [su2UnitBallHaarPotential]

/-- Global quadratic lower bound `(1 / 2) ‖u‖² ≤ V_Haar(u)` everywhere on `‖u‖ < 1`. -/
theorem half_norm_sq_le_su2UnitBallHaarPotential
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ su2UnitBallHaarPotential u := by
  unfold su2UnitBallHaarPotential
  have h1m_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hexp : 1 - ‖u‖ ^ 2 ≤ Real.exp (- ‖u‖ ^ 2) := by
    have h := Real.add_one_le_exp (- ‖u‖ ^ 2)
    linarith
  have hlog : Real.log (1 - ‖u‖ ^ 2) ≤ - ‖u‖ ^ 2 := by
    calc
      Real.log (1 - ‖u‖ ^ 2) ≤ Real.log (Real.exp (- ‖u‖ ^ 2)) :=
        Real.log_le_log h1m_pos hexp
      _ = - ‖u‖ ^ 2 := Real.log_exp _
  linarith

/-- **Global Brascamp–Lieb Hessian Quadratic Form Floor `∇²_u V_Haar(u) ⪰ I₃`**:
For every `u ∈ B³(0, 1)` (`‖u‖ < 1`) and every tangent vector `ξ ∈ ℝ³`,
`‖ξ‖² ≤ ‖ξ‖² / (1 - ‖u‖²) + 2 ⟪u, ξ⟫² / (1 - ‖u‖²)²`. -/
theorem su2UnitBallHaarHessianQuadForm_ge_norm_sq
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖ξ‖ ^ 2 ≤
      ‖ξ‖ ^ 2 / (1 - ‖u‖ ^ 2) +
        2 * (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u ξ) ^ 2 / (1 - ‖u‖ ^ 2) ^ 2 := by
  have h1m_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1m_le : 1 - ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
  have hfirst : ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 / (1 - ‖u‖ ^ 2) := by
    rw [le_div_iff₀ h1m_pos]
    nlinarith [sq_nonneg ‖ξ‖]
  have hsecond : 0 ≤ 2 * (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u ξ) ^ 2 / (1 - ‖u‖ ^ 2) ^ 2 := by
    positivity
  linarith

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) :
    1 - x⁻¹ ≤ Real.log x := by
  have h := Real.add_one_le_exp (- Real.log x)
  rw [Real.exp_neg, Real.exp_log hx] at h
  linarith

private lemma half_add_log_le_log_midpoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * (Real.log a + Real.log b) ≤ Real.log ((a + b) / 2) := by
  have hsq : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    have hdiff : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
    rw [hmul]
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hpos_sq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hlog_le : Real.log (Real.sqrt (a * b)) ≤ Real.log ((a + b) / 2) :=
    Real.log_le_log hpos_sq hsq
  rw [Real.log_sqrt (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne'] at hlog_le
  linarith

/-- **Derivative-Free Global `1`-Strong Midpoint Convexity of `su2UnitBallHaarPotential`**:
Everywhere on the open unit 3-ball `‖u‖ < 1, ‖v‖ < 1`,
`V_Haar((u + v) / 2) + (1 / 8) ‖u - v‖² ≤ (1 / 2) (V_Haar(u) + V_Haar(v))`. -/
theorem su2UnitBallHaarPotential_midpoint_strongConvex
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    su2UnitBallHaarPotential ((1 / 2 : ℝ) • (u + v)) + (1 / 8 : ℝ) * ‖u - v‖ ^ 2 ≤
      (1 / 2 : ℝ) * (su2UnitBallHaarPotential u + su2UnitBallHaarPotential v) := by
  unfold su2UnitBallHaarPotential
  set a : ℝ := 1 - ‖u‖ ^ 2
  set b : ℝ := 1 - ‖v‖ ^ 2
  set m : ℝ := (a + b) / 2
  set d : ℝ := (1 / 4 : ℝ) * ‖u - v‖ ^ 2
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith [norm_nonneg u]
  have hb_pos : 0 < b := by dsimp only [b]; nlinarith [norm_nonneg v]
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  -- Parallelogram identity in `EuclideanSpace ℝ (Fin 3)`:
  -- `‖(1/2) • (u + v)‖^2 = (‖u‖^2 + ‖v‖^2) / 2 - (1/4) ‖u - v‖^2`
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℝ u v
    nlinarith [hp]
  have hmid_norm : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - d := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    dsimp only [d]
    linarith [hpara]
  have h1m_mid : 1 - ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = m + d := by
    rw [hmid_norm]
    dsimp only [m, a, b]
    ring
  have hmd_pos : 0 < m + d := by linarith
  have hmd_le_one : m + d ≤ 1 := by
    rw [← h1m_mid]
    nlinarith [sq_nonneg ‖(1 / 2 : ℝ) • (u + v)‖]
  -- Apply `1 - x⁻¹ ≤ log x` to `x = (m + d) / m`:
  have hratio_pos : 0 < (m + d) / m := div_pos hmd_pos hm_pos
  have hlog_step : d ≤ Real.log (m + d) - Real.log m := by
    have h1 := one_sub_inv_le_log hratio_pos
    rw [inv_div] at h1
    have hlhs : 1 - m / (m + d) = d / (m + d) := by
      field_simp [hmd_pos.ne']
      ring
    rw [hlhs, Real.log_div hmd_pos.ne' hm_pos.ne'] at h1
    have hd_le_div : d ≤ d / (m + d) := by
      rw [le_div_iff₀ hmd_pos]
      nlinarith
    linarith
  have hamgm : (1 / 2 : ℝ) * (Real.log a + Real.log b) ≤ Real.log m :=
    half_add_log_le_log_midpoint ha_pos hb_pos
  rw [h1m_mid]
  dsimp only [d] at hlog_step
  linarith


/-! ## Section 2: UV Wrapping-Contour Peierls Tail Bound Without `16^K` Volume-Entropy Blowup -/

/-- Single-cell volume-independent `SU(2)` 4-axis chessboard Peierls factor from
`FourAxisPlaquetteChessboard.su2_wilsonMeasure_forall_plaquetteDefect_ge_le`. -/
noncomputable def su2PeierlsPlaquetteFactor (β δ r : ℝ) : ℝ :=
  Real.exp (- (β * (δ - 192 * r ^ 2))) *
    (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4

theorem su2PeierlsPlaquetteFactor_nonneg (β δ : ℝ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 ≤ su2PeierlsPlaquetteFactor β δ r := by
  unfold su2PeierlsPlaquetteFactor
  have h1m : 0 < 1 - r ^ 2 := by nlinarith
  have hden : 0 < (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1m
    positivity
  positivity

/-- **Explicit Rational UV Coupling Certificate (`β ≥ 91` at `δ = 37 / 20, r = 1 / 20`)**:
For every `β ≥ 91`, the unmodified 4-axis `SU(2)` single-plaquette chessboard factor
`su2PeierlsPlaquetteFactor β (37 / 20) (1 / 20)` is at most `(1 / 64)^12 = 2^(-72)`, certified
purely via `Real.pi_lt_four` (`π < 4`) and `2 ≤ exp 1`. -/
theorem su2PeierlsPlaquetteFactor_le_inv_64_pow_12_of_ninetyOne_le
    {β : ℝ} (hβ : 91 ≤ β) :
    su2PeierlsPlaquetteFactor β (37 / 20) (1 / 20) ≤ (1 / 64 : ℝ) ^ 12 := by
  unfold su2PeierlsPlaquetteFactor
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hsq_ge : (19 / 20 : ℝ) ≤ Real.sqrt (1 - (1 / 20 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 20)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfac_ge : (16 / (3 * (4 : ℝ))) ≤ 16 / (3 * Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hvol_ge :
      (1 / 8192 : ℝ) ≤
        (16 / (3 * Real.pi)) * Real.sqrt (1 - (1 / 20 : ℝ) ^ 2) * (1 / 20 : ℝ) ^ 3 := by
    have h1 : (1 / 8192 : ℝ) ≤
        (16 / (3 * (4 : ℝ))) * (19 / 20 : ℝ) * (1 / 20 : ℝ) ^ 3 := by norm_num
    have h2 : (16 / (3 * (4 : ℝ))) * (19 / 20 : ℝ) * (1 / 20 : ℝ) ^ 3 ≤
        (16 / (3 * Real.pi)) * Real.sqrt (1 - (1 / 20 : ℝ) ^ 2) * (1 / 20 : ℝ) ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul hfac_ge hsq_ge (by norm_num) (by positivity)
    linarith
  have hinv_le :
      (((16 / (3 * Real.pi)) * Real.sqrt (1 - (1 / 20 : ℝ) ^ 2) * (1 / 20 : ℝ) ^ 3)⁻¹) ≤
        8192 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8192) hvol_ge
    have h8 : ((1 / 8192 : ℝ)⁻¹) = 8192 := by norm_num
    rwa [h8] at h
  have hinv4_le :
      (((16 / (3 * Real.pi)) * Real.sqrt (1 - (1 / 20 : ℝ) ^ 2) * (1 / 20 : ℝ) ^ 3)⁻¹) ^ 4 ≤
        (8192 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hinv_le 4
  have hexp1_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have hexp_124 : Real.exp (- 124) ≤ (1 / 2 : ℝ) ^ 124 := by
    have hpow : (2 : ℝ) ^ 124 ≤ (Real.exp 1) ^ 124 :=
      pow_le_pow_left₀ (by norm_num) hexp1_ge_two 124
    have hexp_nat : (Real.exp 1) ^ 124 = Real.exp 124 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp_nat] at hpow
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 124) hpow
    have h2 : ((2 : ℝ) ^ 124)⁻¹ = (1 / 2 : ℝ) ^ 124 := by norm_num
    rwa [← h2]
  have hexp_beta : Real.exp (- (β * ((37 / 20 : ℝ) - 192 * (1 / 20 : ℝ) ^ 2))) ≤
      Real.exp (- 124) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    Real.exp (- (β * ((37 / 20 : ℝ) - 192 * (1 / 20 : ℝ) ^ 2))) *
        (((16 / (3 * Real.pi)) * Real.sqrt (1 - (1 / 20 : ℝ) ^ 2) * (1 / 20 : ℝ) ^ 3)⁻¹) ^ 4 ≤
        ((1 / 2 : ℝ) ^ 124) * ((8192 : ℝ) ^ 4) :=
      mul_le_mul (hexp_beta.trans hexp_124) hinv4_le (by positivity) (by norm_num)
    _ = (1 / 64 : ℝ) ^ 12 := by norm_num

/-- **Volume-Entropy-Free UV Wrapping-Contour Peierls Bad-Event Bound**:
On any periodic 4D torus `L` whose four sides are even and at least `4`, for any finite family `ℱ`
of dense-bad wrapping plaquette subsets (`|ℱ| ≤ 16 * ℓ⁴ * 16^ℓ` and `ℓ ≤ 2 * P.card` for every
`P ∈ ℱ`), whenever `su2PeierlsPlaquetteFactor β δ r ≤ (1 / 64)^12`, the union probability under
`wilsonMeasure 2 L β` is bounded by `16 * ℓ⁴ * (1 / 4)^ℓ` with zero volume-entropy blowup. -/
theorem su2_wilsonMeasure_biUnion_wrappingContours_le_quarter_pow
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, Even (L α))
    (hL4 : ∀ α : Fin 4, 4 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (δ : ℝ)
    (ℓ : ℕ)
    (ℱ : Finset (Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L)))
    (hcard_F : (ℱ.card : ℝ) ≤ 16 * (ℓ : ℝ) ^ 4 * (16 : ℝ) ^ ℓ)
    (hsize_P : ∀ P ∈ ℱ, ℓ ≤ 2 * P.card)
    (hUV : su2PeierlsPlaquetteFactor β δ r ≤ (1 / 64 : ℝ) ^ 12) :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        (⋃ P ∈ ℱ,
          { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
            ∀ p ∈ P,
              δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }) ≤
      16 * (ℓ : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ ℓ) := by
  let E : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) →
      Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :=
    fun P =>
      { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
        ∀ p ∈ P,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }
  let k : ℕ := (ℓ + 11) / 12
  have hℓ_le_12k : ℓ ≤ 12 * k := by dsimp only [k]; omega
  have hq_nn : 0 ≤ su2PeierlsPlaquetteFactor β δ r :=
    su2PeierlsPlaquetteFactor_nonneg β δ hr₀ hr₁
  have hterm : ∀ P ∈ ℱ,
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
        (1 / 64 : ℝ) ^ ℓ := by
    intro P hP
    have hP_card : ℓ ≤ 2 * P.card := hsize_P P hP
    have hk : 6 * k ≤ P.card + 5 := by dsimp only [k]; omega
    have hchess :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2_wilsonMeasure_forall_plaquetteDefect_ge_le
        L heven hL4 hβ hr₀ hr₁ δ P hk
    change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
      (su2PeierlsPlaquetteFactor β δ r) ^ k at hchess
    calc
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
          (su2PeierlsPlaquetteFactor β δ r) ^ k := hchess
      _ ≤ ((1 / 64 : ℝ) ^ 12) ^ k := pow_le_pow_left₀ hq_nn hUV k
      _ = (1 / 64 : ℝ) ^ (12 * k) := (pow_mul (1 / 64 : ℝ) 12 k).symm
      _ ≤ (1 / 64 : ℝ) ^ ℓ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ_le_12k
  calc
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (⋃ P ∈ ℱ, E P) ≤
        ∑ P ∈ ℱ, (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) :=
      measureReal_biUnion_finset_le ℱ E
    _ ≤ ∑ _P ∈ ℱ, ((1 / 64 : ℝ) ^ ℓ) := Finset.sum_le_sum hterm
    _ = (ℱ.card : ℝ) * ((1 / 64 : ℝ) ^ ℓ) := by simp
    _ ≤ (16 * (ℓ : ℝ) ^ 4 * (16 : ℝ) ^ ℓ) * ((1 / 64 : ℝ) ^ ℓ) :=
      mul_le_mul_of_nonneg_right hcard_F (by positivity)
    _ = 16 * (ℓ : ℝ) ^ 4 * ((16 : ℝ) ^ ℓ * (1 / 64 : ℝ) ^ ℓ) := by ring
    _ = 16 * (ℓ : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ ℓ) := by
      rw [← mul_pow]
      norm_num

/-- **Unnormalized Boltzmann Set-Integral Conversion of `wilsonMeasure` Probability Bounds**
(directly matching the `hbad_half` hypothesis format of `SingleTorusBalancedTubeUrsellAndBesselBridge`):
For any measurable bad set `S` with `(wilsonMeasure N L β).real S ≤ η`,
`∫ U in S, boltzmannWeight β U ∂(configHaar N L) ≤ η * partitionFunction N L β`. -/
theorem boltzmannSetIntegral_le_of_wilsonMeasureReal_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {S : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig N L)}
    (hS : MeasurableSet S) {η : ℝ}
    (hη : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure N L β).real S ≤ η) :
    (∫ U in S, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β U
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L)) ≤
      η * _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction N L β := by
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_pos N L β
  have hid := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.integral_wilsonMeasure
    (N := N) (L := L) β (S.indicator fun _ => (1 : ℝ))
  have hlhs :
      (∫ U, S.indicator (fun _ => (1 : ℝ)) U
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure N L β)) =
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure N L β).real S := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hrhs :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation N L β
        (S.indicator fun _ => (1 : ℝ)) =
      (∫ U in S, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β U
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L)) /
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction N L β := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation
    congr 1
    have hpt : (fun U => S.indicator (fun _ => (1 : ℝ)) U *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β U) =
        S.indicator (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β) := by
      funext U
      by_cases hU : U ∈ S <;> simp [hU]
    rw [hpt, integral_indicator hS]
  rw [hlhs, hrhs] at hid
  rw [hid] at hη
  exact (div_le_iff₀ hZ_pos).mp hη


/-! ## Section 3: All-Octave Peierls Log-Penalty Sum and End-to-End `72 / 10000 ≤ 1 / 100` Rational Telescope Cascade (`b₀ = 14`) -/

private lemma neg_log_one_sub_le_div {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    - Real.log (1 - x) ≤ x / (1 - x) := by
  have h1m_pos : 0 < 1 - x := by linarith
  have h_up := one_sub_inv_le_log h1m_pos
  have hrew : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [h1m_pos.ne']
    ring
  linarith [h_up, hrew]

private lemma base14_stepwise_term_le_bound (m : ℕ) :
    16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)) ≤
      23 / 10000 := by
  let f : ℕ → ℝ := fun j =>
    16 * ((2 ^ j * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ j * 14))
  have hle : f m ≤ ∑ j ∈ Finset.range (m + 1), f j :=
    Finset.single_le_sum (f := f) (fun j _ => by dsimp only [f]; positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact hle.trans (sum_stepwiseWrapping_base14_quarter_le (m + 1))

/-- **All-Octave Uniform Rational Peierls Bad-Event Log-Penalty Sum (`b₀ = 14, q = 1 / 4`)**:
Across **every** number of octaves `K : ℕ`, whenever
`0 ≤ η_half m ≤ 16 * (2^m * 14)⁴ * (1 / 4)^(2^m * 14)` and
`0 ≤ η_iso m ≤ 16 * (2^m * 14)⁴ * (1 / 4)^(2^m * 14)` for all `m < K`,
`∑_{m < K} (-log(1 - η_half m) - (1 / 2) log(1 - η_iso m)) ≤ 35 / 10000`. -/
theorem sum_stepwisePeierlsLogPenalty_base14_quarter_le
    (K : ℕ) (η_half η_iso : ℕ → ℝ)
    (hη_half_nn : ∀ m < K, 0 ≤ η_half m)
    (hη_iso_nn : ∀ m < K, 0 ≤ η_iso m)
    (hη_half_le : ∀ m < K,
      η_half m ≤ 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)))
    (hη_iso_le : ∀ m < K,
      η_iso m ≤ 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14))) :
    (∑ m ∈ Finset.range K,
      (- Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤
      35 / 10000 := by
  let T : ℕ → ℝ := fun m =>
    16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14))
  let C_fac : ℝ := (3 / 2 : ℝ) / (1 - (23 / 10000 : ℝ))
  have hpt : ∀ m ∈ Finset.range K,
      (- Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m)) ≤
        C_fac * T m := by
    intro m hm
    have hm_lt : m < K := Finset.mem_range.mp hm
    have hTm_le : T m ≤ 23 / 10000 := base14_stepwise_term_le_bound m
    have hh_le_T : η_half m ≤ T m := hη_half_le m hm_lt
    have hi_le_T : η_iso m ≤ T m := hη_iso_le m hm_lt
    have hh_le_top : η_half m ≤ 23 / 10000 := hh_le_T.trans hTm_le
    have hi_le_top : η_iso m ≤ 23 / 10000 := hi_le_T.trans hTm_le
    have hh_lt1 : η_half m < 1 := by linarith
    have hi_lt1 : η_iso m < 1 := by linarith
    have h1 := neg_log_one_sub_le_div (hη_half_nn m hm_lt) hh_lt1
    have h2 := neg_log_one_sub_le_div (hη_iso_nn m hm_lt) hi_lt1
    have hden_pos : (0 : ℝ) < 1 - (23 / 10000 : ℝ) := by norm_num
    have hd1 : η_half m / (1 - η_half m) ≤ T m / (1 - (23 / 10000 : ℝ)) := by
      calc
        η_half m / (1 - η_half m) ≤ η_half m / (1 - (23 / 10000 : ℝ)) :=
          div_le_div_of_nonneg_left (hη_half_nn m hm_lt) hden_pos (by linarith)
        _ ≤ T m / (1 - (23 / 10000 : ℝ)) :=
          div_le_div_of_nonneg_right hh_le_T hden_pos.le
    have hd2 : η_iso m / (1 - η_iso m) ≤ T m / (1 - (23 / 10000 : ℝ)) := by
      calc
        η_iso m / (1 - η_iso m) ≤ η_iso m / (1 - (23 / 10000 : ℝ)) :=
          div_le_div_of_nonneg_left (hη_iso_nn m hm_lt) hden_pos (by linarith)
        _ ≤ T m / (1 - (23 / 10000 : ℝ)) :=
          div_le_div_of_nonneg_right hi_le_T hden_pos.le
    have hcf : C_fac * T m =
        T m / (1 - (23 / 10000 : ℝ)) + (1 / 2 : ℝ) * (T m / (1 - (23 / 10000 : ℝ))) := by
      dsimp only [C_fac]
      ring
    linarith
  have hsum_T : (∑ m ∈ Finset.range K, T m) ≤ 23 / 10000 :=
    sum_stepwiseWrapping_base14_quarter_le K
  calc
    (∑ m ∈ Finset.range K,
        (- Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤
        ∑ m ∈ Finset.range K, C_fac * T m := Finset.sum_le_sum hpt
    _ = C_fac * ∑ m ∈ Finset.range K, T m := (Finset.mul_sum _ _ _).symm
    _ ≤ C_fac * (23 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_T (by dsimp only [C_fac]; norm_num)
    _ ≤ 35 / 10000 := by dsimp only [C_fac]; norm_num

/-- **End-to-End Rational UV-to-IR Telescope Budget Inequality (`72 / 10000 ≤ 1 / 100`, `b₀ = 14`)**:
Across **every** number of octaves `K : ℕ`, whenever the coarse IR base defect satisfies
`a_IR ≤ 14 / 10000`, the stepwise wrapping error satisfies `ε_wrap m ≤ (1 / 4)^(2^m * 14)`, and
the stepwise Peierls bad-event probabilities satisfy
`0 ≤ η_half m, η_iso m ≤ 16 * (2^m * 14)⁴ * (1 / 4)^(2^m * 14)` for all `m < K`, the total
stepwise defect budget is at most `72 / 10000 = 0.0072 ≤ 1 / 100`. -/
theorem endToEndSU2RationalBudget_base14_le_one_hundredth
    (K : ℕ) {a_IR : ℝ} (ha_IR : a_IR ≤ 14 / 10000)
    (ε_wrap η_half η_iso : ℕ → ℝ)
    (hε_wrap : ∀ m < K, ε_wrap m ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14))
    (hη_half_nn : ∀ m < K, 0 ≤ η_half m)
    (hη_iso_nn : ∀ m < K, 0 ≤ η_iso m)
    (hη_half_le : ∀ m < K,
      η_half m ≤ 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)))
    (hη_iso_le : ∀ m < K,
      η_iso m ≤ 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14))) :
    a_IR + (∑ m ∈ Finset.range K,
      (16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m -
        Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤
      72 / 10000 ∧
    a_IR + (∑ m ∈ Finset.range K,
      (16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m -
        Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤
      1 / 100 := by
  have hw_le :
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) ≤ 23 / 10000 := by
    calc
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) ≤
          ∑ m ∈ Finset.range K,
            16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        exact mul_le_mul_of_nonneg_left (hε_wrap m (Finset.mem_range.mp hm)) (by positivity)
      _ ≤ 23 / 10000 := sum_stepwiseWrapping_base14_quarter_le K
  have hp_le := sum_stepwisePeierlsLogPenalty_base14_quarter_le K η_half η_iso
    hη_half_nn hη_iso_nn hη_half_le hη_iso_le
  have hsplit :
      (∑ m ∈ Finset.range K,
        (16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m -
          Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) =
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) +
      (∑ m ∈ Finset.range K,
        (- Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit]
  refine ⟨by linarith, by linarith⟩

/-- **Master End-to-End `SU(2)` Macroscopic Quadratic Contraction Cascade Driven by the
`72 / 10000 ≤ 1 / 100` Base-`14` UV-to-IR Rational Budget**:
Specializing `singleTorusPartitionDefect_su2_macroscopic_cascade_of_stepwiseTelescopingChain` to
`b₀ = 2 * 7 = 14` (`m₀ = 7`), whenever the `K`-octave stepwise chain satisfies
`powTwoWeightDefect 2 14 0 (W_half 0) (W_iso 0) ≤ 14 / 10000`,
`ε_wrap m ≤ (1 / 4)^(2^m * 14)`, and
`0 ≤ η_half m, η_iso m ≤ 16 * (2^m * 14)⁴ * (1 / 4)^(2^m * 14)` for all `m < K`, every macroscopic
dyadic scale `n : ℕ` above `2^K * 14` satisfies
`singleTorusPartitionDefect 2 (2 ^ (n + K) * 14) β ≤ (1 / 88) * (22 / 25) ^ (2 ^ n)`. -/
theorem singleTorusPartitionDefect_su2_macroscopic_cascade_of_uvToIrRationalBudget_base14
    (K : ℕ) (β : ℝ)
    (c_h C_h c_i C_i : ℕ → ℝ)
    (W_half : ∀ m : ℕ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (halfTorusDim 14)) → ℝ)
    (W_iso : ∀ m : ℕ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (isoDoubleTorusDim 14)) → ℝ)
    (hWh : ∀ m ≤ K, IsBalancedRGWeight 2 (powTwoTorusDim m (halfTorusDim 14)) (c_h m) (C_h m) (W_half m))
    (hWi : ∀ m ≤ K, IsBalancedRGWeight 2 (powTwoTorusDim m (isoDoubleTorusDim 14)) (c_i m) (C_i m) (W_iso m))
    (htop_half : W_half K = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
    (htop_iso : W_iso K = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
    (G_half : ∀ m : ℕ, Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (halfTorusDim 14))))
    (G_iso : ∀ m : ℕ, Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (isoDoubleTorusDim 14))))
    (hG_half : ∀ m < K, MeasurableSet (G_half m))
    (hG_iso : ∀ m < K, MeasurableSet (G_iso m))
    (f_bulk ε_wrap η_half η_iso : ℕ → ℝ)
    (hε_wrap : ∀ m < K, ε_wrap m ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14))
    (hη_half_nn : ∀ m < K, 0 ≤ η_half m)
    (hη_iso_nn : ∀ m < K, 0 ≤ η_iso m)
    (hη_half_le : ∀ m < K,
      η_half m ≤ 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)))
    (hη_iso_le : ∀ m < K,
      η_iso m ≤ 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)))
    (hwrap_half : ∀ m < K, ∀ V ∈ G_half m,
      fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
        (powTwoTorusDim m (halfTorusDim 14)) (W_half (m + 1)) V ≤
        Real.exp ((8 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4) * (f_bulk m + ε_wrap m)) * W_half m V)
    (hwrap_iso : ∀ m < K, ∀ V ∈ G_iso m,
      Real.exp ((16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4) * (f_bulk m - ε_wrap m)) * W_iso m V ≤
        fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
          (powTwoTorusDim m (isoDoubleTorusDim 14)) (W_iso (m + 1)) V)
    (hbad_half : ∀ m < K,
      (∫ V in (G_half m)ᶜ,
        fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
          (powTwoTorusDim m (halfTorusDim 14)) (W_half (m + 1)) V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (halfTorusDim 14)))) ≤
      η_half m * ∫ U, W_half (m + 1) U
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim (m + 1) (halfTorusDim 14))))
    (hbad_iso : ∀ m < K,
      (∫ V in (G_iso m)ᶜ, W_iso m V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (isoDoubleTorusDim 14)))) ≤
      η_iso m * ∫ V, W_iso m V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (isoDoubleTorusDim 14))))
    (hIR : powTwoWeightDefect 2 14 0 (W_half 0) (W_iso 0) ≤ 14 / 10000) :
    ∀ n : ℕ,
      letI : NeZero (2 ^ (n + K) * 14) :=
        ⟨Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)⟩
      singleTorusPartitionDefect 2 (2 ^ (n + K) * 14) β ≤
        (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) := by
  have hη_half_lt : ∀ m < K, η_half m < 1 := by
    intro m hm
    have h1 := hη_half_le m hm
    have h2 := base14_stepwise_term_le_bound m
    linarith
  have hη_iso_lt : ∀ m < K, η_iso m < 1 := by
    intro m hm
    have h1 := hη_iso_le m hm
    have h2 := base14_stepwise_term_le_bound m
    linarith
  have hbudget := (endToEndSU2RationalBudget_base14_le_one_hundredth
    K (le_refl (14 / 10000 : ℝ)) ε_wrap η_half η_iso
    hε_wrap hη_half_nn hη_iso_nn hη_half_le hη_iso_le).2
  simpa only [show 2 * 7 = 14 from rfl] using
    (singleTorusPartitionDefect_su2_macroscopic_cascade_of_stepwiseTelescopingChain
      K 7 β c_h C_h c_i C_i W_half W_iso hWh hWi htop_half htop_iso
      G_half G_iso hG_half hG_iso f_bulk ε_wrap η_half η_iso
      hη_half_lt hη_iso_lt hwrap_half hwrap_iso hbad_half hbad_iso
      hIR hbudget)

end TruthMines.YangMills4DMassGap
