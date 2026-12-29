module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Results.YangMills4DSU3Griffiths.Statement
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCouplingDerivative
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

/-!
# 4D `SU(3)` Wilson Lattice Yang–Mills Model, Bi-Invariant Haar Measure, and Simple Closed Loops

Standard homogeneous isotropic four-dimensional `SU(3)` Wilson lattice gauge theory on periodic
4D hypercubic tori `(ℤ / M ℤ)⁴`:
- The compact Lie group `SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ` equipped with its unique
  normalized bi-invariant Borel probability Haar measure `sunHaar 3` and exact `ℤ₃` center phase
  subgroup `centerPhase3`;
- 4D periodic hypercubic lattice sites `Site4D M`, directed links `Link4D M`, oriented elementary
  plaquettes `Plaquette4D M`, gauge configurations `GaugeConfig3 M := Link4D M → SU3`, and product
  Haar probability measure `configHaar3 M`;
- Oriented plaquette holonomy `plaquetteHolonomy`, normalized real plaquette trace
  `plaquetteRealTrace U p = (1 / 3) Re Tr(U_p)`, standard 4D `SU(3)` Wilson action
  `wilsonAction3 β U = β ∑_p (1 - (1 / 3) Re Tr(U_p))`, partition function positivity, Gibbs
  expectation `wilsonExpectation3`, connected covariance `wilsonCovariance3`, and exact
  fluctuation–dissipation `β`-derivative `d/dβ ⟨F⟩_β = ∑_Q Cov_β(F, (1 / 3) Re Tr(U_Q))`;
- General oriented lattice paths and simple (vertex-disjoint, link-disjoint, non-self-intersecting)
  closed Wilson loops `IsSimpleClosedLoop`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DSU3Griffiths

open TruthMines.Core.MeasureTheory.GaugeTheory
  (SUN centerPhase centerPhase_inv)

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix


/-! ## Section 2: Algebraic `ℤ₃` Center Subgroup `Z(SU(3))` -/

/-- Center character `k ↦ exp(2πi k / 3)` on `ZMod 3`, aliasing Mathlib's `ZMod.stdAddChar`. -/
noncomputable abbrev omega3Pow (k : ZMod 3) : ℂ :=
  ZMod.stdAddChar k

theorem omega3Pow_zero : omega3Pow 0 = 1 :=
  AddChar.map_zero_eq_one ZMod.stdAddChar

theorem omega3Pow_add (a b : ZMod 3) : omega3Pow (a + b) = omega3Pow a * omega3Pow b :=
  AddChar.map_add_eq_mul ZMod.stdAddChar a b

theorem omega3Pow_eq_one_iff (k : ZMod 3) : omega3Pow k = 1 ↔ k = 0 := by
  constructor
  · intro hk
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    exact hk
  · rintro rfl
    exact omega3Pow_zero

/-- Center element `exp(2πi k / 3) I₃ ∈ SU(3)` for `k : ZMod 3`, specializing `centerPhase 3`. -/
noncomputable abbrev centerPhase3 (k : ZMod 3) : SU3 :=
  centerPhase 3 k

theorem centerPhase3_inv (k : ZMod 3) : (centerPhase3 k)⁻¹ = centerPhase3 (-k) :=
  centerPhase_inv 3 k

/-! ## Section 3: 4D Periodic Hypercubic `SU(3)` Wilson Lattice Gauge Theory -/


theorem continuous_plaquetteHolonomy {M : ℕ} (p : Plaquette4D M) :
    Continuous (fun U : GaugeConfig3 M => plaquetteHolonomy U p) :=
  TruthMines.Core.MeasureTheory.GaugeTheory.continuous_plaquetteHolonomy (N := 3) (L := fun _ => M) p

theorem abs_re_trace_le_three_of_su3 (g : SU3) : |g.1.trace.re| ≤ 3 := by
  simpa using TruthMines.Core.MeasureTheory.GaugeTheory.abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp g.2).1)


theorem continuous_plaquetteRealTrace {M : ℕ} (p : Plaquette4D M) :
    Continuous (fun U : GaugeConfig3 M => plaquetteRealTrace U p) := by
  unfold plaquetteRealTrace
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const 3

theorem abs_plaquetteRealTrace_le_one {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) :
    |plaquetteRealTrace U p| ≤ 1 := by
  unfold plaquetteRealTrace
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
  exact abs_re_trace_le_three_of_su3 (plaquetteHolonomy U p)

/-- Unit-coupling 4D `SU(3)` Wilson action `S₁(U) = ∑_p (1 - (1 / 3) Re Tr(U_p))`. -/
noncomputable def unitWilsonAction3 {M : ℕ} [NeZero M] (U : GaugeConfig3 M) : ℝ :=
  ∑ p : Plaquette4D M, (1 - plaquetteRealTrace U p)

/-- Standard 4D `SU(3)` Wilson lattice action `S_W(β, U) = β ∑_p (1 - (1 / 3) Re Tr(U_p))`. -/
noncomputable abbrev wilsonAction3 {M : ℕ} [NeZero M] (β : ℝ) (U : GaugeConfig3 M) : ℝ :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction 3 (fun _ => M) (fun _ => ‹NeZero M›) β U

/-- Sum of all normalized real plaquette traces `H(U) = ∑_p (1 / 3) Re Tr(U_p)`. -/
noncomputable def totalPlaquetteRealTrace {M : ℕ} [NeZero M] (U : GaugeConfig3 M) : ℝ :=
  ∑ p : Plaquette4D M, plaquetteRealTrace U p

theorem unitWilsonAction3_eq_card_sub {M : ℕ} [NeZero M] (U : GaugeConfig3 M) :
    unitWilsonAction3 U = (Fintype.card (Plaquette4D M) : ℝ) - totalPlaquetteRealTrace U := by
  unfold unitWilsonAction3 totalPlaquetteRealTrace
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem continuous_totalPlaquetteRealTrace {M : ℕ} [NeZero M] :
    Continuous (totalPlaquetteRealTrace (M := M)) := by
  unfold totalPlaquetteRealTrace
  exact continuous_finsetSum _ fun p _ => continuous_plaquetteRealTrace p

theorem abs_totalPlaquetteRealTrace_le_card {M : ℕ} [NeZero M] (U : GaugeConfig3 M) :
    |totalPlaquetteRealTrace U| ≤ (Fintype.card (Plaquette4D M) : ℝ) := by
  unfold totalPlaquetteRealTrace
  calc
    |∑ p : Plaquette4D M, plaquetteRealTrace U p|
        ≤ ∑ p : Plaquette4D M, |plaquetteRealTrace U p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D M, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => abs_plaquetteRealTrace_le_one U p
    _ = (Fintype.card (Plaquette4D M) : ℝ) := by simp


theorem continuous_boltzmannWeight3 {M : ℕ} [NeZero M] (β : ℝ) :
    Continuous (fun U : GaugeConfig3 M => boltzmannWeight3 β U) :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.continuous_boltzmannWeight 3 (fun _ => M) (fun _ => ‹NeZero M›) β


theorem partitionFunction3_pos (M : ℕ) [NeZero M] (β : ℝ) :
    0 < partitionFunction3 M β :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_pos 3 (fun _ => M) (fun _ => ‹NeZero M›) β


theorem wilsonExpectation3_const (M : ℕ) [NeZero M] (β c : ℝ) :
    wilsonExpectation3 M β (fun _ => c) = c := by
  unfold wilsonExpectation3 TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation
  have hZ : (∫ U : GaugeConfig3 M, boltzmannWeight3 β U ∂(configHaar3 M)) =
      partitionFunction3 M β := rfl
  rw [integral_const_mul, hZ, mul_div_assoc, div_self (ne_of_gt (partitionFunction3_pos M β)),
    mul_one]

theorem wilsonExpectation3_const_mul (M : ℕ) [NeZero M] (β c : ℝ)
    (F : GaugeConfig3 M → ℝ) :
    wilsonExpectation3 M β (fun U => c * F U) = c * wilsonExpectation3 M β F := by
  unfold wilsonExpectation3 TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation
  have hpt : (fun U : GaugeConfig3 M => (c * F U) * boltzmannWeight3 β U) =
      fun U => c * (F U * boltzmannWeight3 β U) := by funext U; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

theorem wilsonExpectation3_add (M : ℕ) [NeZero M] (β : ℝ)
    {F G : GaugeConfig3 M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonExpectation3 M β (fun U => F U + G U) =
      wilsonExpectation3 M β F + wilsonExpectation3 M β G := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  unfold wilsonExpectation3 TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation
  have hpt : (fun U : GaugeConfig3 M => (F U + G U) * boltzmannWeight3 β U) =
      fun U => F U * boltzmannWeight3 β U + G U * boltzmannWeight3 β U := by
    funext U; ring
  have hiF : Integrable (fun U => F U * boltzmannWeight3 β U) (configHaar3 M) :=
    (hF.mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun U => G U * boltzmannWeight3 β U) (configHaar3 M) :=
    (hG.mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_add hiF hiG, add_div]

theorem wilsonExpectation3_finset_sum (M : ℕ) [NeZero M] {ι : Type*} [DecidableEq ι]
    (β : ℝ) (s : Finset ι) (F : ι → GaugeConfig3 M → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpectation3 M β (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, wilsonExpectation3 M β (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using wilsonExpectation3_const M β 0
  | insert a s ha ih =>
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Continuous (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hpt : (fun U : GaugeConfig3 M => ∑ i ∈ insert a s, F i U) =
        fun U => F a U + ∑ i ∈ s, F i U := by
      funext U; exact Finset.sum_insert ha
    rw [hpt, wilsonExpectation3_add M β hFa (continuous_finsetSum s hFs),
      Finset.sum_insert ha, ih hFs]

theorem wilsonCovariance3_eq_expectation_mul_sub (M : ℕ) [NeZero M] (β : ℝ)
    {F G : GaugeConfig3 M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCovariance3 M β F G =
      wilsonExpectation3 M β (fun U => F U * G U) -
        wilsonExpectation3 M β F * wilsonExpectation3 M β G := by
  unfold wilsonCovariance3
  set cF : ℝ := wilsonExpectation3 M β F
  set cG : ℝ := wilsonExpectation3 M β G
  have hpt : (fun U : GaugeConfig3 M => (F U - cF) * (G U - cG)) =
      fun U => (F U * G U + (-cG) * F U) + ((-cF) * G U + cF * cG) := by
    funext U; ring
  have hc1 : Continuous (fun U : GaugeConfig3 M => F U * G U) := hF.mul hG
  have hc2 : Continuous (fun U : GaugeConfig3 M => (-cG) * F U) := continuous_const.mul hF
  have hc3 : Continuous (fun U : GaugeConfig3 M => (-cF) * G U) := continuous_const.mul hG
  have hc12 : Continuous (fun U : GaugeConfig3 M => F U * G U + (-cG) * F U) := hc1.add hc2
  have hc34 : Continuous (fun U : GaugeConfig3 M => (-cF) * G U + cF * cG) :=
    hc3.add continuous_const
  rw [hpt,
    wilsonExpectation3_add M β (F := fun U => F U * G U + (-cG) * F U)
      (G := fun U => (-cF) * G U + cF * cG) hc12 hc34,
    wilsonExpectation3_add M β (F := fun U => F U * G U) (G := fun U => (-cG) * F U) hc1 hc2,
    wilsonExpectation3_add M β (F := fun U => (-cF) * G U) (G := fun _ => cF * cG)
      hc3 continuous_const,
    wilsonExpectation3_const_mul, wilsonExpectation3_const_mul, wilsonExpectation3_const]
  ring

theorem wilsonCovariance3_finset_sum_right (M : ℕ) [NeZero M] {ι : Type*} [DecidableEq ι]
    (β : ℝ) {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    (s : Finset ι) (G : ι → GaugeConfig3 M → ℝ) (hG : ∀ i ∈ s, Continuous (G i)) :
    wilsonCovariance3 M β F (fun U => ∑ i ∈ s, G i U) =
      ∑ i ∈ s, wilsonCovariance3 M β F (G i) := by
  rw [wilsonCovariance3_eq_expectation_mul_sub M β hF (continuous_finsetSum s hG)]
  have hmul : (fun U : GaugeConfig3 M => F U * ∑ i ∈ s, G i U) =
      fun U => ∑ i ∈ s, F U * G i U := by
    funext U; exact Finset.mul_sum s (fun i => G i U) (F U)
  rw [hmul, wilsonExpectation3_finset_sum M β s (fun i U => F U * G i U)
    (fun i hi => hF.mul (hG i hi)),
    wilsonExpectation3_finset_sum M β s G hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (wilsonCovariance3_eq_expectation_mul_sub M β hF (hG i hi)).symm

/-- Shifted-exponent representation canceling the constant `exp(-β |Plaq(M)|)` factor:
`⟨F⟩_{3, M, β} = (∫ F(U) exp(β H(U)) dμ_M) / (∫ exp(β H(U)) dμ_M)`. -/
theorem wilsonExpectation3_eq_shifted (M : ℕ) [NeZero M] (β : ℝ)
    (F : GaugeConfig3 M → ℝ) :
    wilsonExpectation3 M β F =
      (∫ U : GaugeConfig3 M,
          F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)) /
        (∫ U : GaugeConfig3 M,
          Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)) := by
  unfold wilsonExpectation3 TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction
  set C : ℝ := Real.exp (-(β * (Fintype.card (Plaquette4D M) : ℝ)))
  have hC : C ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hbw : ∀ U : GaugeConfig3 M,
      boltzmannWeight3 β U = C * Real.exp (β * totalPlaquetteRealTrace U) := by
    intro U
    change Real.exp (-(β * unitWilsonAction3 U)) = _
    rw [unitWilsonAction3_eq_card_sub]
    dsimp only [C]
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : (fun U : GaugeConfig3 M => F U * boltzmannWeight3 β U) =
      fun U => C * (F U * Real.exp (β * totalPlaquetteRealTrace U)) := by
    funext U; rw [hbw U]; ring
  have hden : (fun U : GaugeConfig3 M => boltzmannWeight3 β U) =
      fun U => C * Real.exp (β * totalPlaquetteRealTrace U) := by
    funext U; exact hbw U
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hC]

theorem hasDerivAt_integral_mul_exp_shifted (M : ℕ) [NeZero M]
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) (β₀ : ℝ) :
    HasDerivAt
      (fun β : ℝ => ∫ U : GaugeConfig3 M,
        F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M))
      (∫ U : GaugeConfig3 M,
        F U * totalPlaquetteRealTrace U *
          Real.exp (β₀ * totalPlaquetteRealTrace U) ∂(configHaar3 M))
      β₀ := by
  exact TruthMines.Core.Probability.StatMech.hasDerivAt_compact_exp_integral
    (μ := configHaar3 M) hF continuous_totalPlaquetteRealTrace β₀

theorem shiftedPartition3_pos (M : ℕ) [NeZero M] (β : ℝ) :
    0 < ∫ U : GaugeConfig3 M, Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set c : ℝ := Real.exp (-(|β| * (Fintype.card (Plaquette4D M) : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable
      (fun U : GaugeConfig3 M => Real.exp (β * totalPlaquetteRealTrace U)) (configHaar3 M) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_totalPlaquetteRealTrace)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : c ≤ ∫ U : GaugeConfig3 M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M) := by
    have hc_int : ∫ _U : GaugeConfig3 M, c ∂(configHaar3 M) = c := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun U => ?_
    apply Real.exp_le_exp.mpr
    have hprod : |β * totalPlaquetteRealTrace U| ≤
        |β| * (Fintype.card (Plaquette4D M) : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_totalPlaquetteRealTrace_le_card U) (abs_nonneg β)
    linarith [neg_abs_le (β * totalPlaquetteRealTrace U)]
  exact lt_of_lt_of_le hc_pos hle

/-- Exact 4D `SU(3)` fluctuation–dissipation theorem:
`d/dβ ⟨F⟩_{3, M, β} = Cov_{3, M, β}(F, H) = ∑_Q Cov_{3, M, β}(F, (1 / 3) Re Tr(U_Q))`. -/
theorem hasDerivAt_wilsonExpectation3 (M : ℕ) [NeZero M]
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b : ℝ => wilsonExpectation3 M b F)
      (∑ Q : Plaquette4D M,
        wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q))
      β := by
  let P : ℝ := (Fintype.card (Plaquette4D M) : ℝ)
  have hS (U : GaugeConfig3 M) : wilsonAction3 1 U = P - totalPlaquetteRealTrace U := by
    have he : wilsonAction3 1 U = unitWilsonAction3 U := by
      simp [TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction, unitWilsonAction3, plaquetteRealTrace]
    exact he.trans (unitWilsonAction3_eq_card_sub U)
  have hD := TruthMines.Core.MeasureTheory.GaugeTheory.hasDerivAt_wilsonMeasure_integral
    3 (L := fun _ => M) hF β
  dsimp only at hD
  have hfun : (fun b : ℝ => ∫ U,
      F U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 3 (fun _ => M) b)) =
      (fun b : ℝ => wilsonExpectation3 M b F) := by
    funext b
    exact TruthMines.Core.MeasureTheory.GaugeTheory.integral_wilsonMeasure b F
  rw [hfun] at hD
  convert hD using 1
  rw [← wilsonCovariance3_finset_sum_right M β hF Finset.univ
    (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)]
  change wilsonCovariance3 M β F totalPlaquetteRealTrace = _
  rw [wilsonCovariance3_eq_expectation_mul_sub M β hF continuous_totalPlaquetteRealTrace]
  let μ := TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 3 (fun _ => M) β
  have hFint : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHint : Integrable totalPlaquetteRealTrace μ :=
    continuous_totalPlaquetteRealTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ U, wilsonAction3 1 U ∂μ) = P - ∫ U, totalPlaquetteRealTrace U ∂μ := by
    simp_rw [hS]
    rw [integral_sub (integrable_const P) hHint]
    simp only [integral_const, probReal_univ, one_smul]
  have hpt : (fun U : GaugeConfig3 M =>
      -((wilsonAction3 1 U - (∫ V, wilsonAction3 1 V ∂μ)) * F U)) =
      fun U => F U * totalPlaquetteRealTrace U -
        (∫ V, totalPlaquetteRealTrace V ∂μ) * F U := by
    funext U
    rw [hS U, hmean]
    ring
  change _ = -(∫ U, (wilsonAction3 1 U - (∫ V, wilsonAction3 1 V ∂μ)) * F U ∂μ)
  have hI : Integrable (fun U : GaugeConfig3 M => F U * totalPlaquetteRealTrace U) μ :=
    (hF.mul continuous_totalPlaquetteRealTrace).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (fun U : GaugeConfig3 M =>
      (∫ V, totalPlaquetteRealTrace V ∂μ) * F U) μ := hFint.const_mul _
  rw [← integral_neg, hpt, integral_sub hI hJ, integral_const_mul]
  simp only [μ, TruthMines.Core.MeasureTheory.GaugeTheory.integral_wilsonMeasure]
  ring

/-! ## Section 4: Oriented Lattice Paths, Simple Closed Wilson Loops, and Local Gauge Invariance -/


theorem continuous_stepHolonomy {M : ℕ} (oe : OrientedLink4D M) :
    Continuous (fun U : GaugeConfig3 M => stepHolonomy U oe) := by
  unfold stepHolonomy
  split_ifs
  · exact continuous_apply oe.1
  · exact (continuous_apply oe.1).inv

theorem continuous_loopHolonomy {M : ℕ} (γ : List (OrientedLink4D M)) :
    Continuous (fun U : GaugeConfig3 M => loopHolonomy U γ) := by
  induction γ with
  | nil =>
    simpa [loopHolonomy] using (continuous_const : Continuous (fun _ : GaugeConfig3 M => (1 : SU3)))
  | cons oe rest ih =>
    have hcons : (fun U : GaugeConfig3 M => loopHolonomy U (oe :: rest)) =
        fun U => stepHolonomy U oe * loopHolonomy U rest := by
      funext U; simp [loopHolonomy]
    rw [hcons]
    exact (continuous_stepHolonomy oe).mul ih

theorem continuous_wilsonLoopReal {M : ℕ} (γ : List (OrientedLink4D M)) :
    Continuous (wilsonLoopReal γ) := by
  unfold wilsonLoopReal
  exact (Complex.continuous_re.comp
    ((continuous_loopHolonomy γ).subtype_val.matrix_trace)).div_const 3

theorem abs_wilsonLoopReal_le_one {M : ℕ} (γ : List (OrientedLink4D M))
    (U : GaugeConfig3 M) :
    |wilsonLoopReal γ U| ≤ 1 := by
  unfold wilsonLoopReal
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
  exact abs_re_trace_le_three_of_su3 (loopHolonomy U γ)


end TruthMines.Results.YangMills4DSU3Griffiths
