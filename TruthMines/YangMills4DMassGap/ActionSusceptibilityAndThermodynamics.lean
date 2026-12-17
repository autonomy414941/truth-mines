module

public import TruthMines.YangMills4DMassGap.HypercubicSymmetryAndRungCoercivity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 4D `SU(N)` Action Susceptibility, Fluctuation–Dissipation Thermodynamics, and Universal `Ω(β⁻²)` Specific-Heat Coercivity

This module establishes the non-perturbative thermodynamic and fluctuation–dissipation calculus
for 4D `SU(N)` Wilson lattice gauge theory (`N ≥ 2`, arbitrary 4D periodic torus `L : Fin 4 → ℕ`,
`∀ μ, 2 ≤ L μ`) and combines it with the universal `𝔰𝔲(N)` Dyson–Schwinger Casimir kernel and
4D hypercubic `S₄` symmetry from `GeneralObservableCoercivity` and
`HypercubicSymmetryAndRungCoercivity`:

1. **Exact 4D Fluctuation–Dissipation Theorem & Specific Heat** (Section 1):
   - Exact β-differentiation of the partition function (`hasDerivAt_partitionFunction`), arbitrary
     continuous observables (`hasDerivAt_wilsonExpectation`: `d/dβ ⟨F⟩_β = Cov_β(F, P_tot)`), and
     the average plaquette (`hasDerivAt_avgPlaquette`: `d/dβ avgPlaquette = plaquetteSusceptibility4D`).
   - Exact Fluctuation–Dissipation variance floor (`wilsonVariance_ge_deriv_sq_div_plaquetteSusceptibility4D`),
     Fundamental Theorem of Calculus identity (`intervalIntegral_plaquetteSusceptibility4D_eq`), and
     4D-volume-uniform Mean Value Theorem upper bound on `plaquetteSusceptibility4D` across every
     coupling interval `(β₁, β₂)` (`exists_beta_plaquetteSusceptibility4D_le`).

2. **Exact Single-Link Pythagoras, Multi-Link Variance Telescope, and Unconditional 4D-Volume-Uniform
   `Ω(β⁻²)` Specific-Heat Lower Bound** (Section 2):
   - Exact single-link orthogonal decomposition `Var_β(F) = ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β +
     Var_β(linkGibbsUpdate e₀ β F)` (`wilsonVariance_eq_linkGibbsUpdate_fluct_add`) and multi-link
     variance telescope `pastLinkGibbsFluctSum N L es β F ≤ Var_β(F)`
     (`pastLinkGibbsFluctSum_le_wilsonVariance`).
   - Exact Dyson–Schwinger identity for `totalPlaquetteSum` (`wilsonCovariance_totalPlaquetteSum_dsCasimirKernel`),
     unconditional 4D-volume-uniform, sharp `Ω(β⁻²)` 4D plaquette-susceptibility lower bound
     `((N² - 1) / (1296 N² β²)) * avgPlaquette(β)² ≤ plaquetteSusceptibility4D N L β` across all
     `N ≥ 2`, `L_μ ≥ 2`, `β > 0` (`plaquetteSusceptibility4D_ge_inv_beta_sq`), strict monotonicity
     of `avgPlaquette` on `(0, ∞)` (`avgPlaquette_strictMonoOn_Ioi`), and weak-coupling `β`- and
     `V_4`-uniform positive 4D specific-heat floor `((N² - 1) / (5184 N²)) ≤ specificHeat4D N L β`
     (`specificHeat4D_ge_const_of_weakCoupling`).

3. **Exact `foldedTransfer` / `blockFoldedTransfer` Covariance Self-Adjointness & IR Rung-`j`
   Casimir-Kernel Intertwining** (Section 3):
   - Exact covariance self-adjointness (`wilsonCovariance_foldedTransfer_left`,
     `wilsonCovariance_blockFoldedTransfer_left`) and intertwined extensive IR rung-`j` coercivity
     (`blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_intertwined`) rewriting
     `Cov_β(T_j h, dsCasimirKernel β e_j)` as `Cov_β(h, T_j (dsCasimirKernel β e_j))`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace TruthMines.YangMills4DMassGap

/-! ## Section 1: Exact 4D `SU(N)` Fluctuation–Dissipation Theorem & Specific Heat -/

/-- Unit-coupling 4D Wilson action `S_1(U) = ∑_p (1 - (1/N) Re Tr(U_p))`. -/
noncomputable def unitWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : ℝ :=
  wilsonAction 1 U

/-- Total 4D plaquette trace sum `P_tot(U) = ∑_p (1/N) Re Tr(U_p)`. -/
noncomputable def totalPlaquetteSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : ℝ :=
  ∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)

/-- 4D plaquette susceptibility `χ_plaq^{4D}(β) = Var_β(P_tot) / |Plaq(L)| = d/dβ avgPlaquette(β)`. -/
noncomputable def plaquetteSusceptibility4D (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : ℝ :=
  wilsonVariance N L β totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ)

/-- Dimensionless 4D specific heat per plaquette `C_V(β) = β² χ_plaq^{4D}(β)`. -/
noncomputable def specificHeat4D (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  β ^ 2 * plaquetteSusceptibility4D N L β

theorem wilsonAction_eq_mul_unitWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U = β * unitWilsonAction U := by
  simp [unitWilsonAction, wilsonAction]

theorem unitWilsonAction_eq_card_sub_totalPlaquetteSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) :
    unitWilsonAction U = (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteSum U := by
  unfold unitWilsonAction wilsonAction totalPlaquetteSum
  rw [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem continuous_unitWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (unitWilsonAction (N := N) (L := L)) :=
  continuous_wilsonAction 1

theorem continuous_totalPlaquetteSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (totalPlaquetteSum (N := N) (L := L)) := by
  unfold totalPlaquetteSum
  refine continuous_finsetSum _ fun p _ => ?_
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _

private theorem wilsonExpectation_nonneg_p25 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) (hF : ∀ U : GaugeConfig N L, 0 ≤ F U) :
    0 ≤ wilsonExpectation N L β F := by
  unfold wilsonExpectation
  refine div_nonneg (integral_nonneg fun U => ?_) (le_of_lt (partitionFunction_pos N L β))
  exact mul_nonneg (hF U) (le_of_lt (boltzmannWeight_pos β U))

private theorem abs_unitWilsonAction_le_p25 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) :
    |unitWilsonAction U| ≤ 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
  unfold unitWilsonAction wilsonAction
  rw [one_mul]
  calc |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))|
      ≤ ∑ p : Plaquette4D L, |1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have htr : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
          rcases Nat.eq_zero_or_pos N with rfl | hNpos
          · simp
          · rw [abs_div, abs_of_pos (a := (N : ℝ)) (Nat.cast_pos.mpr hNpos), div_le_one (Nat.cast_pos.mpr hNpos)]
            have hre := Complex.abs_re_le_norm (plaquetteHolonomy U p).1.trace
            have htrN : ‖(plaquetteHolonomy U p).1.trace‖ ≤ (N : ℝ) := by
              have hU := (plaquetteHolonomy U p).2.1
              have hdiag : ∀ i : Fin N, ‖(plaquetteHolonomy U p).1 i i‖ ≤ 1 := fun i => by
                have hcol : ∑ j : Fin N, ‖(plaquetteHolonomy U p).1 j i‖ ^ 2 = 1 := by
                  have h1 := congrFun (congrFun hU.1 i) i
                  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
                  have hre1 := congrArg Complex.re h1
                  simp only [Complex.re_sum, Complex.one_re] at hre1
                  have hterm : ∀ j : Fin N,
                      (star (plaquetteHolonomy U p).1 i j *
                        (plaquetteHolonomy U p).1 j i).re =
                      ‖(plaquetteHolonomy U p).1 j i‖ ^ 2 := fun j => by
                    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul',
                      ← Complex.ofReal_pow, Complex.ofReal_re]
                  rw [← hre1]
                  exact Finset.sum_congr rfl fun j _ => (hterm j).symm
                have hle : ‖(plaquetteHolonomy U p).1 i i‖ ^ 2 ≤ 1 := by
                  rw [← hcol]
                  exact Finset.single_le_sum (f := fun j : Fin N => ‖(plaquetteHolonomy U p).1 j i‖ ^ 2)
                    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
                nlinarith [norm_nonneg ((plaquetteHolonomy U p).1 i i)]
              calc ‖(plaquetteHolonomy U p).1.trace‖
                  = ‖∑ i : Fin N, (plaquetteHolonomy U p).1 i i‖ := rfl
                _ ≤ ∑ i : Fin N, ‖(plaquetteHolonomy U p).1 i i‖ := norm_sum_le _ _
                _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
                _ = (N : ℝ) := by simp
            linarith
        have htri := abs_sub (1 : ℝ) (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
        norm_num at htri
        linarith
    _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem avgPlaquette_eq_wilsonExpectation_totalPlaquetteSum_div
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    avgPlaquette N L β =
      wilsonExpectation N L β totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ) := by
  unfold avgPlaquette totalPlaquetteSum
  have hsum : wilsonExpectation N L β
        (fun U => ∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) =
      ∑ p : Plaquette4D L,
        wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    classical
    have hE : ∀ (s : Finset (Plaquette4D L)) (F : Plaquette4D L → GaugeConfig N L → ℝ),
        (∀ i ∈ s, Continuous (F i)) →
        wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
          ∑ i ∈ s, wilsonExpectation N L β (F i) := by
      intro s F hFc
      induction s using Finset.induction_on with
      | empty => simp [wilsonExpectation]
      | insert a s ha ih =>
        have hpt : (fun U => ∑ i ∈ insert a s, F i U) = fun U => F a U + ∑ i ∈ s, F i U := by
          funext U; exact Finset.sum_insert ha
        rw [hpt, wilsonExpectation_add β (hFc a (Finset.mem_insert_self a s))
          (continuous_finsetSum _ fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
          Finset.sum_insert ha, ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]
    exact hE Finset.univ _ fun p _ =>
      (Complex.continuous_re.comp
        ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _
  have hpt : (fun U : GaugeConfig N L =>
      (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
        (Fintype.card (Plaquette4D L) : ℝ)) =
      fun U => (1 / (Fintype.card (Plaquette4D L) : ℝ)) *
        ∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := by
    funext U; ring
  rw [hpt, wilsonExpectation_const_mul, hsum]
  ring

/-- Exact β-derivative of the weighted integral `∫ F(U) e^{-β S_1(U)} dμ_Haar(U)`. -/
theorem hasDerivAt_integral_mul_boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β₀ : ℝ) :
    HasDerivAt
      (fun β : ℝ => ∫ U : GaugeConfig N L, F U * boltzmannWeight β U ∂(configHaar N L))
      (- ∫ U : GaugeConfig N L,
          F U * unitWilsonAction U * boltzmannWeight β₀ U ∂(configHaar N L))
      β₀ := by
  have : CompactSpace (GaugeConfig N L) := Pi.compactSpace
  obtain ⟨CF, hCF⟩ : ∃ C : ℝ, ∀ U : GaugeConfig N L, |F U| ≤ C := by
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.abs.continuousOn
    exact ⟨|F U₀|, fun U => hmax (Set.mem_univ U)⟩
  let A : ℝ := 2 * (Fintype.card (Plaquette4D L) : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  let bound : GaugeConfig N L → ℝ :=
    fun _ => (max CF 0) * A * Real.exp ((|β₀| + 1) * A)
  have hF_meas : ∀ᶠ β in 𝓝 β₀,
      AEStronglyMeasurable (fun U : GaugeConfig N L => F U * boltzmannWeight β U)
        (configHaar N L) :=
    Filter.Eventually.of_forall fun β =>
      (hF.mul (continuous_boltzmannWeight β)).aestronglyMeasurable
  have hF_int : Integrable (fun U : GaugeConfig N L => F U * boltzmannWeight β₀ U)
      (configHaar N L) :=
    (hF.mul (continuous_boltzmannWeight β₀)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun U : GaugeConfig N L => -(F U * unitWilsonAction U * boltzmannWeight β₀ U))
      (configHaar N L) :=
    (((hF.mul continuous_unitWilsonAction).mul (continuous_boltzmannWeight β₀)).neg).aestronglyMeasurable
  have hbound_int : Integrable bound (configHaar N L) := integrable_const _
  have hderiv : ∀ U : GaugeConfig N L, ∀ β ∈ Metric.ball β₀ 1,
      HasDerivAt (fun b : ℝ => F U * boltzmannWeight b U)
        (-(F U * unitWilsonAction U * boltzmannWeight β U)) β := by
    intro U β _
    have h1 : HasDerivAt (fun b : ℝ => -(b * unitWilsonAction U)) (-unitWilsonAction U) β := by
      have hmul : HasDerivAt (fun b : ℝ => b * unitWilsonAction U) (1 * unitWilsonAction U) β :=
        (hasDerivAt_id β).mul_const (unitWilsonAction U)
      have hneg : HasDerivAt (fun b : ℝ => -(b * unitWilsonAction U)) (-(1 * unitWilsonAction U)) β :=
        hmul.neg
      simpa [one_mul] using hneg
    have h2 : HasDerivAt (fun b : ℝ => Real.exp (-(b * unitWilsonAction U)))
        (Real.exp (-(β * unitWilsonAction U)) * (-unitWilsonAction U)) β :=
      h1.exp
    have h3 : HasDerivAt (fun b : ℝ => F U * Real.exp (-(b * unitWilsonAction U)))
        (F U * (Real.exp (-(β * unitWilsonAction U)) * (-unitWilsonAction U))) β :=
      h2.const_mul (F U)
    have hfun : (fun b : ℝ => F U * boltzmannWeight b U) =
        fun b : ℝ => F U * Real.exp (-(b * unitWilsonAction U)) := by
      funext b
      simp [boltzmannWeight, wilsonAction_eq_mul_unitWilsonAction]
    rw [hfun]
    convert h3 using 1
    simp [boltzmannWeight, wilsonAction_eq_mul_unitWilsonAction]
    ring
  have hle : ∀ᵐ U ∂(configHaar N L), ∀ β ∈ Metric.ball β₀ 1,
      ‖-(F U * unitWilsonAction U * boltzmannWeight β U)‖ ≤ bound U := by
    refine Filter.Eventually.of_forall fun U β hβ => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hβ
    have hβ_abs : |β| ≤ |β₀| + 1 := by
      have h1 : |β| - |β₀| ≤ |β - β₀| := abs_sub_abs_le_abs_sub β β₀
      linarith
    have hU_abs : |unitWilsonAction U| ≤ A := abs_unitWilsonAction_le_p25 U
    have hexp_le : boltzmannWeight β U ≤ Real.exp ((|β₀| + 1) * A) := by
      unfold boltzmannWeight
      apply Real.exp_le_exp.mpr
      rw [wilsonAction_eq_mul_unitWilsonAction]
      have hprod : |β * unitWilsonAction U| ≤ (|β₀| + 1) * A := by
        rw [abs_mul]
        exact mul_le_mul hβ_abs hU_abs (abs_nonneg _) (by positivity)
      linarith [neg_abs_le (β * unitWilsonAction U)]
    have hCF_le : |F U| ≤ max CF 0 := le_trans (hCF U) (le_max_left _ _)
    have hCF_nn : 0 ≤ max CF 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
    dsimp only [bound]
    exact mul_le_mul (mul_le_mul hCF_le hU_abs (abs_nonneg _) hCF_nn) hexp_le
      (le_of_lt (boltzmannWeight_pos β U)) (mul_nonneg hCF_nn hA_nn)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds β₀ zero_lt_one) hF_meas hF_int hF'_meas hle hbound_int
    (Filter.Eventually.of_forall hderiv)).2
  simpa [integral_neg] using hmain

/-- Exact β-derivative of the 4D `SU(N)` partition function `Z(N, L, β)`. -/
theorem hasDerivAt_partitionFunction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β₀ : ℝ) :
    HasDerivAt (partitionFunction N L)
      (- ∫ U : GaugeConfig N L, unitWilsonAction U * boltzmannWeight β₀ U ∂(configHaar N L))
      β₀ := by
  have h := hasDerivAt_integral_mul_boltzmannWeight (N := N) (L := L)
    (F := fun _ => (1 : ℝ)) continuous_const β₀
  have hfun : (fun β : ℝ => ∫ U : GaugeConfig N L, (1 : ℝ) * boltzmannWeight β U ∂(configHaar N L)) =
      partitionFunction N L := by
    funext β; simp [partitionFunction]
  rw [hfun] at h
  simpa [one_mul] using h

/-- **Exact 4D `SU(N)` Fluctuation–Dissipation Theorem**:
For every continuous observable `F : GaugeConfig N L → ℝ` and every coupling `β : ℝ`,
`d/dβ ⟨F⟩_{N, L, β} = Cov_{N, L, β}(F, totalPlaquetteSum)`. -/
theorem hasDerivAt_wilsonExpectation {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b : ℝ => wilsonExpectation N L b F)
      (wilsonCovariance N L β F totalPlaquetteSum) β := by
  have hnum := hasDerivAt_integral_mul_boltzmannWeight hF β
  have hden := hasDerivAt_partitionFunction (N := N) (L := L) β
  have hZpos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hZne : partitionFunction N L β ≠ 0 := ne_of_gt hZpos
  have hquot := HasDerivAt.div hnum hden hZne
  have hfun : ((fun b : ℝ =>
      ∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
        partitionFunction N L) =
      fun b : ℝ => wilsonExpectation N L b F := rfl
  rw [hfun] at hquot
  convert hquot using 1
  -- Show `Cov_β(F, P_tot) = (-E[F S_1] Z + E[F] E[S_1] Z) / Z²`
  have hcov_neg : wilsonCovariance N L β F totalPlaquetteSum =
      - wilsonCovariance N L β F unitWilsonAction := by
    unfold wilsonCovariance
    have hEU : wilsonExpectation N L β unitWilsonAction =
        (Fintype.card (Plaquette4D L) : ℝ) - wilsonExpectation N L β totalPlaquetteSum := by
      have hpt : (unitWilsonAction (N := N) (L := L)) =
          fun U => (Fintype.card (Plaquette4D L) : ℝ) + (-1 : ℝ) * totalPlaquetteSum U := by
        funext U; rw [unitWilsonAction_eq_card_sub_totalPlaquetteSum]; ring
      rw [hpt, wilsonExpectation_add β (f := fun _ => (Fintype.card (Plaquette4D L) : ℝ))
        (g := fun U => (-1 : ℝ) * totalPlaquetteSum U)
        continuous_const (continuous_const.mul continuous_totalPlaquetteSum),
        wilsonExpectation_const, wilsonExpectation_const_mul]
      ring
    have hpt2 : (fun U : GaugeConfig N L =>
        (F U - wilsonExpectation N L β F) *
          (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum)) =
        fun U => (-1 : ℝ) * ((F U - wilsonExpectation N L β F) *
          (unitWilsonAction U - wilsonExpectation N L β unitWilsonAction)) := by
      funext U
      rw [unitWilsonAction_eq_card_sub_totalPlaquetteSum, hEU]
      ring
    rw [hpt2, wilsonExpectation_const_mul]
    ring
  rw [hcov_neg]
  have hcov_expand : wilsonCovariance N L β F unitWilsonAction =
      wilsonExpectation N L β (fun U => F U * unitWilsonAction U) -
        wilsonExpectation N L β F * wilsonExpectation N L β unitWilsonAction := by
    unfold wilsonCovariance
    have hpt : (fun U : GaugeConfig N L =>
        (F U - wilsonExpectation N L β F) *
          (unitWilsonAction U - wilsonExpectation N L β unitWilsonAction)) =
        fun U => (F U * unitWilsonAction U +
          (-wilsonExpectation N L β unitWilsonAction) * F U) +
          ((-wilsonExpectation N L β F) * unitWilsonAction U +
            wilsonExpectation N L β F * wilsonExpectation N L β unitWilsonAction) := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => F U * unitWilsonAction U + (-wilsonExpectation N L β unitWilsonAction) * F U)
        (g := fun U => (-wilsonExpectation N L β F) * unitWilsonAction U +
          wilsonExpectation N L β F * wilsonExpectation N L β unitWilsonAction)
        ((hF.mul continuous_unitWilsonAction).add (continuous_const.mul hF))
        ((continuous_const.mul continuous_unitWilsonAction).add continuous_const),
      wilsonExpectation_add β
        (f := fun U => F U * unitWilsonAction U)
        (g := fun U => (-wilsonExpectation N L β unitWilsonAction) * F U)
        (hF.mul continuous_unitWilsonAction) (continuous_const.mul hF),
      wilsonExpectation_add β
        (f := fun U => (-wilsonExpectation N L β F) * unitWilsonAction U)
        (g := fun _ => wilsonExpectation N L β F * wilsonExpectation N L β unitWilsonAction)
        (continuous_const.mul continuous_unitWilsonAction) continuous_const,
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const]
    ring
  rw [hcov_expand]
  unfold wilsonExpectation
  field_simp [hZne]
  ring

/-- Exact β-derivative of the 4D average plaquette:
`d/dβ avgPlaquette N L β = plaquetteSusceptibility4D N L β = Var_β(P_tot) / |Plaq(L)|`. -/
theorem hasDerivAt_avgPlaquette {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (avgPlaquette N L) (plaquetteSusceptibility4D N L β) β := by
  have hfun : avgPlaquette N L = fun b : ℝ =>
      wilsonExpectation N L b totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ) := by
    funext b; exact avgPlaquette_eq_wilsonExpectation_totalPlaquetteSum_div b
  rw [hfun]
  have h := (hasDerivAt_wilsonExpectation (N := N) (L := L) continuous_totalPlaquetteSum β).div_const
    (Fintype.card (Plaquette4D L) : ℝ)
  have hvar : wilsonCovariance N L β totalPlaquetteSum totalPlaquetteSum =
      wilsonVariance N L β totalPlaquetteSum := by
    unfold wilsonCovariance wilsonVariance
    congr 1; funext U; ring
  simpa [plaquetteSusceptibility4D, hvar] using h

/-- Exact Fluctuation–Dissipation Cauchy–Schwarz inequality:
`(d/dβ ⟨F⟩_β)² ≤ |Plaq(L)| · χ_plaq^{4D}(β) · Var_β(F)`. -/
theorem deriv_wilsonExpectation_sq_le_plaquetteSusceptibility4D_mul_variance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    (wilsonCovariance N L β F totalPlaquetteSum) ^ 2 ≤
      (Fintype.card (Plaquette4D L) : ℝ) * plaquetteSusceptibility4D N L β *
        wilsonVariance N L β F := by
  have hPpos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr (card_plaquette4D_pos L)
  have hPne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hPpos
  have hprod : (Fintype.card (Plaquette4D L) : ℝ) * plaquetteSusceptibility4D N L β =
      wilsonVariance N L β totalPlaquetteSum := by
    unfold plaquetteSusceptibility4D
    field_simp [hPne]
  rw [hprod]
  -- Cauchy–Schwarz for `wilsonCovariance`: `Cov(F, G)² ≤ Var(G) * Var(F)`
  let dF : GaugeConfig N L → ℝ := fun U => F U - wilsonExpectation N L β F
  let dG : GaugeConfig N L → ℝ := fun U =>
    totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum
  have hdF : Continuous dF := hF.sub continuous_const
  have hdG : Continuous dG := continuous_totalPlaquetteSum.sub continuous_const
  have hquad : ∀ t : ℝ, 0 ≤ wilsonExpectation N L β (fun U => (dF U + t * dG U) ^ 2) := fun t =>
    wilsonExpectation_nonneg_p25 β _ (fun U => sq_nonneg _)
  have hexpand : ∀ t : ℝ,
      wilsonExpectation N L β (fun U => (dF U + t * dG U) ^ 2) =
        wilsonVariance N L β F + 2 * t * wilsonCovariance N L β F totalPlaquetteSum +
          t ^ 2 * wilsonVariance N L β totalPlaquetteSum := by
    intro t
    let c2 : ℝ := 2 * t
    let c3 : ℝ := t ^ 2
    have hpt : (fun U => (dF U + t * dG U) ^ 2) =
        fun U => (dF U * dF U + c2 * (dF U * dG U)) + c3 * (dG U * dG U) := by
      funext U; dsimp only [c2, c3]; ring
    have hc1 : Continuous (fun U : GaugeConfig N L => dF U * dF U) := hdF.mul hdF
    have hc2 : Continuous (fun U : GaugeConfig N L => c2 * (dF U * dG U)) :=
      continuous_const.mul (hdF.mul hdG)
    have hc3 : Continuous (fun U : GaugeConfig N L => c3 * (dG U * dG U)) :=
      continuous_const.mul (hdG.mul hdG)
    have hsqF : (fun U : GaugeConfig N L => dF U * dF U) = fun U => (dF U) ^ 2 := by
      funext U; ring
    have hsqG : (fun U : GaugeConfig N L => dG U * dG U) = fun U => (dG U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => dF U * dF U + c2 * (dF U * dG U))
        (g := fun U => c3 * (dG U * dG U)) (hc1.add hc2) hc3,
      wilsonExpectation_add β (f := fun U => dF U * dF U)
        (g := fun U => c2 * (dF U * dG U)) hc1 hc2,
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, hsqF, hsqG]
    rfl
  by_cases hVG : wilsonVariance N L β totalPlaquetteSum = 0
  · rw [hVG, zero_mul]
    by_contra hlt
    push Not at hlt
    have hcov_ne : wilsonCovariance N L β F totalPlaquetteSum ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hlt; linarith
    let t : ℝ := -(wilsonVariance N L β F + 1) / (2 * wilsonCovariance N L β F totalPlaquetteSum)
    have h0 := hquad t
    rw [hexpand t, hVG, mul_zero, add_zero] at h0
    have h2t : 2 * t * wilsonCovariance N L β F totalPlaquetteSum =
        -(wilsonVariance N L β F + 1) := by
      dsimp only [t]; field_simp [hcov_ne]
    linarith
  · have hVG_nn : 0 ≤ wilsonVariance N L β totalPlaquetteSum :=
      wilsonExpectation_nonneg_p25 β _ (fun U => sq_nonneg _)
    have hVG_pos : 0 < wilsonVariance N L β totalPlaquetteSum :=
      lt_of_le_of_ne hVG_nn (Ne.symm hVG)
    let t : ℝ := -wilsonCovariance N L β F totalPlaquetteSum /
      wilsonVariance N L β totalPlaquetteSum
    have h0 := hquad t
    rw [hexpand t] at h0
    have hmul := mul_nonneg (le_of_lt hVG_pos) h0
    have halg : wilsonVariance N L β totalPlaquetteSum *
        (wilsonVariance N L β F + 2 * t * wilsonCovariance N L β F totalPlaquetteSum +
          t ^ 2 * wilsonVariance N L β totalPlaquetteSum) =
        wilsonVariance N L β totalPlaquetteSum * wilsonVariance N L β F -
          (wilsonCovariance N L β F totalPlaquetteSum) ^ 2 := by
      dsimp only [t]; field_simp [ne_of_gt hVG_pos]; ring
    linarith

/-- Continuity of `plaquetteSusceptibility4D N L` in the coupling `β : ℝ`. -/
theorem continuous_plaquetteSusceptibility4D (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Continuous (plaquetteSusceptibility4D N L) := by
  have hcont_w : ∀ {F : GaugeConfig N L → ℝ}, Continuous F →
      Continuous (fun β : ℝ => wilsonExpectation N L β F) := fun hF =>
    Differentiable.continuous fun β => (hasDerivAt_wilsonExpectation hF β).differentiableAt
  have hvar_eq : (fun β : ℝ => wilsonVariance N L β totalPlaquetteSum) =
      fun β => wilsonExpectation N L β (fun U => (totalPlaquetteSum U) ^ 2) -
        (wilsonExpectation N L β totalPlaquetteSum) ^ 2 := by
    funext β
    unfold wilsonVariance
    let c2 : ℝ := -2 * wilsonExpectation N L β totalPlaquetteSum
    let c3 : ℝ := (wilsonExpectation N L β totalPlaquetteSum) ^ 2
    have hpt : (fun U : GaugeConfig N L =>
        (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) ^ 2) =
        fun U => (totalPlaquetteSum U * totalPlaquetteSum U + c2 * totalPlaquetteSum U) + c3 := by
      funext U; dsimp only [c2, c3]; ring
    have hc1 : Continuous (fun U : GaugeConfig N L => totalPlaquetteSum U * totalPlaquetteSum U) :=
      continuous_totalPlaquetteSum.mul continuous_totalPlaquetteSum
    have hc2 : Continuous (fun U : GaugeConfig N L => c2 * totalPlaquetteSum U) :=
      continuous_const.mul continuous_totalPlaquetteSum
    have hsqP : (fun U : GaugeConfig N L => totalPlaquetteSum U * totalPlaquetteSum U) =
        fun U => (totalPlaquetteSum U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => totalPlaquetteSum U * totalPlaquetteSum U + c2 * totalPlaquetteSum U)
        (g := fun _ => c3)
        (hc1.add hc2) continuous_const,
      wilsonExpectation_add β
        (f := fun U => totalPlaquetteSum U * totalPlaquetteSum U)
        (g := fun U => c2 * totalPlaquetteSum U)
        hc1 hc2,
      wilsonExpectation_const_mul, wilsonExpectation_const, hsqP]
    ring
  unfold plaquetteSusceptibility4D
  have hsqP : (fun U : GaugeConfig N L => (totalPlaquetteSum U) ^ 2) =
      fun U => totalPlaquetteSum U * totalPlaquetteSum U := by
    funext U; ring
  have hfun : (fun β : ℝ => wilsonVariance N L β totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ)) =
      fun β => ((wilsonExpectation N L β (fun U => totalPlaquetteSum U * totalPlaquetteSum U) -
        wilsonExpectation N L β totalPlaquetteSum * wilsonExpectation N L β totalPlaquetteSum)) /
          (Fintype.card (Plaquette4D L) : ℝ) := by
    funext β; rw [congrFun hvar_eq β, hsqP]; ring
  rw [hfun]
  exact ((hcont_w (continuous_totalPlaquetteSum.mul continuous_totalPlaquetteSum)).sub
    ((hcont_w continuous_totalPlaquetteSum).mul (hcont_w continuous_totalPlaquetteSum))).div_const _

/-- Exact Fundamental Theorem of Calculus identity for the 4D plaquette susceptibility:
`∫_{β₁}^{β₂} χ_plaq^{4D}(β) dβ = avgPlaquette(β₂) - avgPlaquette(β₁)`. -/
theorem intervalIntegral_plaquetteSusceptibility4D_eq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β₁ β₂ : ℝ) :
    ∫ β in β₁..β₂, plaquetteSusceptibility4D N L β =
      avgPlaquette N L β₂ - avgPlaquette N L β₁ := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun β _ => hasDerivAt_avgPlaquette β)
    ((continuous_plaquetteSusceptibility4D N L).intervalIntegrable β₁ β₂)

/-- **4D-Volume-Uniform Mean Value Theorem Upper Bound on 4D Plaquette Susceptibility**:
For every `N ≥ 2`, every 4D torus `L` (`∀ μ, 2 ≤ L μ`), and every coupling interval `0 < β₁ < β₂`,
there exists `β* ∈ (β₁, β₂)` whose 4D plaquette susceptibility satisfies
`χ_plaq^{4D}(β*) = (avgPlaquette(β₂) - avgPlaquette(β₁)) / (β₂ - β₁) ≤ (1 - avgPlaquette(β₁)) / (β₂ - β₁)`. -/
theorem exists_beta_plaquetteSusceptibility4D_le
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) :
    ∃ βstar ∈ Set.Ioo β₁ β₂,
      plaquetteSusceptibility4D N L βstar =
        (avgPlaquette N L β₂ - avgPlaquette N L β₁) / (β₂ - β₁) ∧
      plaquetteSusceptibility4D N L βstar ≤
        (1 - avgPlaquette N L β₁) / (β₂ - β₁) := by
  have hcont : ContinuousOn (avgPlaquette N L) (Set.Icc β₁ β₂) :=
    (Differentiable.continuous fun β => (hasDerivAt_avgPlaquette β).differentiableAt).continuousOn
  have hderiv : ∀ β ∈ Set.Ioo β₁ β₂, HasDerivAt (avgPlaquette N L)
      (plaquetteSusceptibility4D N L β) β := fun β _ => hasDerivAt_avgPlaquette β
  obtain ⟨βstar, hmem, hslope⟩ := exists_hasDerivAt_eq_slope (avgPlaquette N L)
    (plaquetteSusceptibility4D N L) hβ₁₂ hcont hderiv
  refine ⟨βstar, hmem, hslope, ?_⟩
  rw [hslope]
  have hβ₂_pos : 0 < β₂ := lt_trans hβ₁ hβ₁₂
  have hlt1 : avgPlaquette N L β₂ < 1 := avgPlaquette_lt_one hN hL hβ₂_pos
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-! ## Section 2: Single-Link Pythagoras, Multi-Link Telescope & Sharp `Ω(β⁻²)` Specific-Heat Floor -/

/-- Exact single-link orthogonal variance decomposition (Pythagoras):
`Var_β(F) = ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β + Var_β(linkGibbsUpdate e₀ β F)`. -/
theorem wilsonVariance_eq_linkGibbsUpdate_fluct_add
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonVariance N L β F =
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) +
        wilsonVariance N L β (linkGibbsUpdate e₀ β F) := by
  let G : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
  have hG : Continuous G := continuous_linkGibbsUpdate e₀ β hF
  have hEG : wilsonExpectation N L β G = wilsonExpectation N L β F :=
    wilsonExpectation_linkGibbsUpdate e₀ β hF
  let c : ℝ := wilsonExpectation N L β F
  have hcross : wilsonExpectation N L β (fun U => (F U - G U) * (G U - c)) = 0 := by
    have hpt : (fun U => (F U - G U) * (G U - c)) =
        fun U => F U * (G U - c) + (-1 : ℝ) * (G U * (G U - c)) := by
      funext U; ring
    have hGsub_cont : Continuous (fun U => G U - c) := hG.sub continuous_const
    have hGsub_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
        (G (Function.update U e₀ V) - c) = G U - c := fun U V => by
      dsimp only [G]; rw [linkGibbsUpdate_update_self]
    have hmul_eq : wilsonExpectation N L β (fun U => G U * (G U - c)) =
        wilsonExpectation N L β (fun U => F U * (G U - c)) :=
      wilsonExpectation_linkGibbsUpdate_mul e₀ β hF hGsub_cont hGsub_indep
    rw [hpt,
      wilsonExpectation_add β (f := fun U => F U * (G U - c))
        (g := fun U => (-1 : ℝ) * (G U * (G U - c)))
        (hF.mul hGsub_cont) (continuous_const.mul (hG.mul hGsub_cont)),
      wilsonExpectation_const_mul, hmul_eq]
    ring
  unfold wilsonVariance
  rw [hEG]
  have hsq : (fun U : GaugeConfig N L => (F U - c) ^ 2) =
      fun U => ((F U - G U) ^ 2 + (G U - c) ^ 2) + (2 : ℝ) * ((F U - G U) * (G U - c)) := by
    funext U; ring
  have hc1 : Continuous (fun U : GaugeConfig N L => (F U - G U) ^ 2) := (hF.sub hG).pow 2
  have hc2 : Continuous (fun U : GaugeConfig N L => (G U - c) ^ 2) := (hG.sub continuous_const).pow 2
  have hc3 : Continuous (fun U : GaugeConfig N L => (2 : ℝ) * ((F U - G U) * (G U - c))) :=
    continuous_const.mul ((hF.sub hG).mul (hG.sub continuous_const))
  rw [hsq,
    wilsonExpectation_add β
      (f := fun U => (F U - G U) ^ 2 + (G U - c) ^ 2)
      (g := fun U => (2 : ℝ) * ((F U - G U) * (G U - c))) (hc1.add hc2) hc3,
    wilsonExpectation_add β (f := fun U => (F U - G U) ^ 2) (g := fun U => (G U - c) ^ 2) hc1 hc2,
    wilsonExpectation_const_mul, hcross, mul_zero, add_zero]

/-- Multi-link orthogonal variance telescope: for ANY list of links `es` and continuous `F`,
`pastLinkGibbsFluctSum N L es β F ≤ wilsonVariance N L β F`. -/
theorem pastLinkGibbsFluctSum_le_wilsonVariance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    pastLinkGibbsFluctSum N L es β F ≤ wilsonVariance N L β F := by
  induction es generalizing F with
  | nil =>
    simp only [pastLinkGibbsFluctSum]
    exact wilsonExpectation_nonneg_p25 β _ (fun U => sq_nonneg _)
  | cons e rest ih =>
    simp only [pastLinkGibbsFluctSum]
    have hpyth := wilsonVariance_eq_linkGibbsUpdate_fluct_add e β hF
    have hrest := ih (continuous_linkGibbsUpdate e β hF)
    linarith

/-- Exact `𝔰𝔲(N)` Dyson–Schwinger covariance identity for `totalPlaquetteSum` at any link `e₀`:
`Cov_β(P_tot, dsCasimirKernel β e₀) = -((N² - 1) / N) ∑_{p ∋ e₀} ⟨P_p⟩_β`. -/
theorem wilsonCovariance_totalPlaquetteSum_dsCasimirKernel
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L) :
    wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e₀) =
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
        ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e₀ ∈ boundaryFinset p),
          wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
  have hds := dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette hN hL β e₀
    (ι := Plaquette4D L) id (fun _ => (1 : ℝ)) 0
  dsimp only [id_eq] at hds
  have hF_eq : (fun U : GaugeConfig N L =>
      (∑ i : Plaquette4D L, (1 : ℝ) * (((plaquetteHolonomy U i).1.trace.re) / (N : ℝ))) + 0) =
      totalPlaquetteSum := by
    funext U; simp [totalPlaquetteSum]
  rw [hF_eq] at hds
  have hcov_eq : wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e₀) =
      wilsonExpectation N L β
        (fun U => (totalPlaquetteSum U - linkGibbsUpdate e₀ β totalPlaquetteSum U) *
          dsCasimirKernel β e₀ U) := by
    unfold wilsonCovariance
    rw [wilsonExpectation_dsCasimirKernel_eq_zero hN hL β e₀]
    have h1 : (fun U : GaugeConfig N L =>
        (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) *
          (dsCasimirKernel β e₀ U - 0)) =
        fun U => totalPlaquetteSum U * dsCasimirKernel β e₀ U +
          (-wilsonExpectation N L β totalPlaquetteSum) * dsCasimirKernel β e₀ U := by
      funext U; ring
    have h2 : (fun U : GaugeConfig N L =>
        (totalPlaquetteSum U - linkGibbsUpdate e₀ β totalPlaquetteSum U) *
          dsCasimirKernel β e₀ U) =
        fun U => totalPlaquetteSum U * dsCasimirKernel β e₀ U +
          (-1 : ℝ) * (linkGibbsUpdate e₀ β totalPlaquetteSum U * dsCasimirKernel β e₀ U) := by
      funext U; ring
    have hFc : Continuous (fun U : GaugeConfig N L =>
        totalPlaquetteSum U * dsCasimirKernel β e₀ U) :=
      continuous_totalPlaquetteSum.mul (continuous_dsCasimirKernel β e₀)
    have hCc : Continuous (fun U : GaugeConfig N L =>
        (-wilsonExpectation N L β totalPlaquetteSum) * dsCasimirKernel β e₀ U) :=
      continuous_const.mul (continuous_dsCasimirKernel β e₀)
    have hUc : Continuous (fun U : GaugeConfig N L =>
        (-1 : ℝ) * (linkGibbsUpdate e₀ β totalPlaquetteSum U * dsCasimirKernel β e₀ U)) :=
      continuous_const.mul
        ((continuous_linkGibbsUpdate e₀ β continuous_totalPlaquetteSum).mul
          (continuous_dsCasimirKernel β e₀))
    rw [h1, h2,
      wilsonExpectation_add β (f := fun U => totalPlaquetteSum U * dsCasimirKernel β e₀ U)
        (g := fun U => (-wilsonExpectation N L β totalPlaquetteSum) * dsCasimirKernel β e₀ U)
        hFc hCc,
      wilsonExpectation_add β (f := fun U => totalPlaquetteSum U * dsCasimirKernel β e₀ U)
        (g := fun U => (-1 : ℝ) * (linkGibbsUpdate e₀ β totalPlaquetteSum U * dsCasimirKernel β e₀ U))
        hFc hUc,
      wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      wilsonExpectation_dsCasimirKernel_eq_zero hN hL β e₀,
      wilsonExpectation_indep_mul_dsCasimirKernel_eq_zero hN hL β e₀
        (continuous_linkGibbsUpdate e₀ β continuous_totalPlaquetteSum)
        (fun U V => linkGibbsUpdate_update_self e₀ β totalPlaquetteSum U V)]
    ring
  rw [hcov_eq]
  simpa [totalPlaquetteSum, dsCasimirKernel, one_mul] using hds.symm

private theorem card_plaquette4D_eq_six_mul_prod_p25 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * (L 0 * L 1 * L 2 * L 3) := by
  have h1 : Fintype.card (Plaquette4D L) =
      Fintype.card (Site4D L) * Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } := by
    have e : Plaquette4D L ≃ Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
      { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
        invFun := fun ⟨x, q⟩ => ⟨(x, q.1), q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsite : Fintype.card (Site4D L) = L 0 * L 1 * L 2 * L 3 := by
    simp [Site4D, Fin.prod_univ_four, ZMod.card, Nat.mul_assoc]
  have hpair : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
  rw [h1, hsite, hpair, mul_comm]

private theorem exists_dir_incidentPlaquette_sum_ge_six_avgPlaquette
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) :
    ∃ μ : Fin 4,
      6 * avgPlaquette N L β ≤
        ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
            (fun p => ((0 : Site4D L), μ) ∈ boundaryFinset p),
          wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
  let S : Fin 4 → ℝ := fun μ =>
    ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
        (fun p => ((0 : Site4D L), μ) ∈ boundaryFinset p),
      wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
  -- By 4D translation invariance, `S μ` is constant over all `x : Site4D L`
  have htrans : ∀ (μ : Fin 4) (x : Site4D L),
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
          (fun p => (x, μ) ∈ boundaryFinset p),
        wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) = S μ := by
    intro μ x
    dsimp only [S]
    refine Finset.sum_bij (fun p _ => plaquetteTranslateEquiv L (-x) p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmem := hp.2
      unfold boundaryFinset at hmem ⊢; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem ⊢
      rcases hmem with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h1 : (linkTranslateEquiv L (-x) (x, μ)) = ((0 : Site4D L), μ) := by
        apply Prod.ext
        · funext ν; simp [linkTranslateEquiv, siteTranslate]
        · rfl
      rw [← h1, ← ha]
      have hshift_tr : ∀ (z y : Site4D L) (ν : Fin 4),
          shiftSite (siteTranslate z y) ν = siteTranslate z (shiftSite y ν) := by
        intro z y ν; funext ρ
        by_cases h : ρ = ν
        · subst h; simp [shiftSite, siteTranslate, add_assoc, add_comm]
        · simp [shiftSite, siteTranslate, h]
      fin_cases a <;>
        simp [plaquetteBoundaryLinks, plaquetteTranslateEquiv, linkTranslateEquiv, hshift_tr]
    · intro p₁ _ p₂ _ h
      exact (plaquetteTranslateEquiv L (-x)).injective h
    · intro p' hp'
      rw [Finset.mem_filter] at hp'
      refine ⟨plaquetteTranslateEquiv L x p', ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmem := hp'.2
        unfold boundaryFinset at hmem ⊢; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem ⊢
        rcases hmem with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have h1 : (linkTranslateEquiv L x ((0 : Site4D L), μ)) = (x, μ) := by
          apply Prod.ext
          · funext ν; simp [linkTranslateEquiv, siteTranslate]
          · rfl
        have hshift_tr : ∀ (z y : Site4D L) (ν : Fin 4),
            shiftSite (siteTranslate z y) ν = siteTranslate z (shiftSite y ν) := by
          intro z y ν; funext ρ
          by_cases h : ρ = ν
          · subst h; simp [shiftSite, siteTranslate, add_assoc, add_comm]
          · simp [shiftSite, siteTranslate, h]
        rw [← h1, ← ha]
        fin_cases a <;>
          simp [plaquetteBoundaryLinks, plaquetteTranslateEquiv, linkTranslateEquiv, hshift_tr]
      · apply Subtype.ext
        apply Prod.ext
        · funext ν; simp [plaquetteTranslateEquiv, siteTranslate]
        · rfl
    · intro p _
      rw [← wilsonExpectation_configTranslate (-x) β
        (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))]
      congr 1; funext U
      rw [plaquetteHolonomy_configTranslate]
  -- Double counting `(e, p)` with `e ∈ boundaryFinset p`:
  -- On one hand `∑_e ∑_{p ∋ e} ⟨P_p⟩ = |Site4D| * ∑_μ S μ`.
  -- On the other hand `∑_p |boundaryFinset p| * ⟨P_p⟩ = 4 * ∑_p ⟨P_p⟩ = 4 * |Plaq| * avgPlaquette`.
  have hcard_bdy : ∀ p : Plaquette4D L, (boundaryFinset p).card = 4 := by
    intro p
    -- The 4 boundary links of a plaquette `p = (x, α, γ)` (`α < γ`) are distinct when `L_μ ≥ 2`
    have hne_dir : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2
    have hshift_ne : ∀ (y : Site4D L) (ν : Fin 4), shiftSite y ν ≠ y := by
      intro y ν heq
      have hν := congrFun heq ν
      simp only [shiftSite, Function.update_self] at hν
      have h1 : (1 : ZMod (L ν)) = 0 := by linear_combination hν
      have : Fact (1 < L ν) := ⟨by have := hL ν; omega⟩
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_one, ZMod.val_zero] at hv
      omega
    unfold boundaryFinset
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [plaquetteBoundaryLinks, Prod.mk.injEq] at hab <;>
        try rfl
      · exact absurd hab.2 hne_dir
      · exact absurd hab.1.symm (hshift_ne p.1.1 p.1.2.2)
      · exact absurd hab.2 hne_dir
      · exact absurd hab.2.symm hne_dir
      · exact absurd hab.2.symm hne_dir
      · exact absurd hab.1 (hshift_ne p.1.1 p.1.2.1)
      · exact absurd hab.1 (hshift_ne p.1.1 p.1.2.2)
      · exact absurd hab.2 hne_dir
      · exact absurd hab.2 hne_dir
      · exact absurd hab.2.symm hne_dir
      · exact absurd hab.1.symm (hshift_ne p.1.1 p.1.2.1)
      · exact absurd hab.2.symm hne_dir
  have hdouble : (Fintype.card (Site4D L) : ℝ) * (∑ μ : Fin 4, S μ) =
      4 * ((Fintype.card (Plaquette4D L) : ℝ) * avgPlaquette N L β) := by
    have hPne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (card_plaquette4D_pos L))
    have havg : (Fintype.card (Plaquette4D L) : ℝ) * avgPlaquette N L β =
        ∑ p : Plaquette4D L,
          wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
      rw [avgPlaquette_eq_wilsonExpectation_totalPlaquetteSum_div, mul_div_cancel₀ _ hPne]
      have hE : ∀ (s : Finset (Plaquette4D L)) (F : Plaquette4D L → GaugeConfig N L → ℝ),
          (∀ i ∈ s, Continuous (F i)) →
          wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
            ∑ i ∈ s, wilsonExpectation N L β (F i) := by
        intro s F hFc
        classical
        induction s using Finset.induction_on with
        | empty => simp [wilsonExpectation]
        | insert a s ha ih =>
          have hpt : (fun U => ∑ i ∈ insert a s, F i U) = fun U => F a U + ∑ i ∈ s, F i U := by
            funext U; exact Finset.sum_insert ha
          rw [hpt, wilsonExpectation_add β (hFc a (Finset.mem_insert_self a s))
            (continuous_finsetSum _ fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
            Finset.sum_insert ha, ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]
      exact hE Finset.univ _ fun p _ =>
        (Complex.continuous_re.comp
          ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _
    rw [havg]
    have hLhs : (Fintype.card (Site4D L) : ℝ) * (∑ μ : Fin 4, S μ) =
        ∑ e : Link4D L,
          ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e ∈ boundaryFinset p),
            wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [htrans]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hLhs]
    calc ∑ e : Link4D L,
          ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e ∈ boundaryFinset p),
            wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
        = ∑ e : Link4D L, ∑ p : Plaquette4D L,
            if e ∈ boundaryFinset p then
              wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ p : Plaquette4D L, ∑ e : Link4D L,
            if e ∈ boundaryFinset p then
              wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ p : Plaquette4D L,
            4 * wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
          have hfilt : (Finset.univ : Finset (Link4D L)).filter (fun e => e ∈ boundaryFinset p) =
              boundaryFinset p := by ext e; simp
          rw [hfilt, hcard_bdy p, nsmul_eq_mul]
          norm_num
      _ = 4 * ∑ p : Plaquette4D L,
            wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
          rw [← Finset.mul_sum]
  have hsite_card : (Fintype.card (Site4D L) : ℝ) = (L 0 * L 1 * L 2 * L 3 : ℝ) := by
    have : Fintype.card (Site4D L) = L 0 * L 1 * L 2 * L 3 := by
      simp [Site4D, Fin.prod_univ_four, ZMod.card, Nat.mul_assoc]
    exact_mod_cast this
  have hplaq_card : (Fintype.card (Plaquette4D L) : ℝ) = 6 * (L 0 * L 1 * L 2 * L 3 : ℝ) := by
    have h := card_plaquette4D_eq_six_mul_prod_p25 L
    exact_mod_cast h
  have hVpos : (0 : ℝ) < (L 0 * L 1 * L 2 * L 3 : ℝ) := by
    have h0 : 0 < L 0 := by have := hL 0; omega
    have h1 : 0 < L 1 := by have := hL 1; omega
    have h2 : 0 < L 2 := by have := hL 2; omega
    have h3 : 0 < L 3 := by have := hL 3; omega
    positivity
  have hsumS : ∑ μ : Fin 4, S μ = 24 * avgPlaquette N L β := by
    rw [hsite_card, hplaq_card] at hdouble
    nlinarith
  by_contra hnone
  push Not at hnone
  have hlt : ∑ μ : Fin 4, S μ < ∑ _μ : Fin 4, (6 * avgPlaquette N L β) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun μ _ => hnone μ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  norm_num at hlt
  linarith

/-- **Unconditional, 4D-Volume-Uniform, Sharp `Ω(β⁻²)` Lower Bound on 4D Plaquette Susceptibility**:
For EVERY `N ≥ 2`, EVERY 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), and EVERY `β > 0`,
`((N² - 1) / (1296 N² β²)) * avgPlaquette(β)² ≤ plaquetteSusceptibility4D N L β`.
In particular, `plaquetteSusceptibility4D N L β > 0` everywhere on `(0, ∞)`. -/
private theorem mem_boundaryFinset_permutePlaquetteEquiv
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (p : Plaquette4D L) (e : Link4D L) :
    permuteLinkEquiv σ L e ∈ boundaryFinset (permutePlaquetteEquiv σ L p) ↔
      e ∈ boundaryFinset p := by
  have hne : σ p.1.2.1 ≠ σ p.1.2.2 := fun h => ne_of_lt p.2 (σ.injective h)
  let rev : Fin 4 → Fin 4 := fun
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
  have hrev_inv : ∀ a : Fin 4, rev (rev a) = a := by
    intro a; fin_cases a <;> rfl
  have hstep : ∀ a : Fin 4,
      permuteLinkEquiv σ L (plaquetteBoundaryLinks p a) =
        plaquetteBoundaryLinks (permutePlaquetteEquiv σ L p)
          (if σ p.1.2.1 < σ p.1.2.2 then a else rev a) := by
    intro a
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : min (σ p.1.2.1) (σ p.1.2.2) = σ p.1.2.1 := min_eq_left (le_of_lt hlt)
      have hmax : max (σ p.1.2.1) (σ p.1.2.2) = σ p.1.2.2 := max_eq_right (le_of_lt hlt)
      simp only [hlt, ite_true]
      fin_cases a <;>
        simp only [plaquetteBoundaryLinks, permutePlaquetteEquiv, permutePlaqPairFun,
          permuteLinkEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply,
          permuteSiteEquiv_shiftSite, hmin, hmax]
    · have hnotlt : ¬ (σ p.1.2.1 < σ p.1.2.2) := not_lt.mpr (le_of_lt hgt)
      have hmin : min (σ p.1.2.1) (σ p.1.2.2) = σ p.1.2.2 := min_eq_right (le_of_lt hgt)
      have hmax : max (σ p.1.2.1) (σ p.1.2.2) = σ p.1.2.1 := max_eq_left (le_of_lt hgt)
      simp only [hnotlt, ite_false]
      fin_cases a <;>
        simp only [rev, plaquetteBoundaryLinks, permutePlaquetteEquiv, permutePlaqPairFun,
          permuteLinkEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply,
          permuteSiteEquiv_shiftSite, hmin, hmax]
  unfold boundaryFinset
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    by_cases hlt : σ p.1.2.1 < σ p.1.2.2
    · refine ⟨a, (permuteLinkEquiv σ L).injective ?_⟩
      rw [hstep a]; simp only [hlt, ite_true]; exact ha
    · refine ⟨rev a, (permuteLinkEquiv σ L).injective ?_⟩
      rw [hstep (rev a)]; simp only [hlt, ite_false, hrev_inv]; exact ha
  · rintro ⟨a, ha⟩
    refine ⟨if σ p.1.2.1 < σ p.1.2.2 then a else rev a, ?_⟩
    rw [← hstep a, ha]

private theorem exists_plaquetteDisjoint_mu0_links
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    ∃ es : List (Link4D L),
      es.Nodup ∧
      (∀ e ∈ es, e.2 = 0) ∧
      (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅) ∧
      es.length = L 0 * (L 1 / 2) * (L 2 / 2) * (L 3 / 2) := by
  let n0 : ℕ := L 0
  let n1 : ℕ := L 1 / 2
  let n2 : ℕ := L 2 / 2
  let n3 : ℕ := L 3 / 2
  let siteOf : Fin n0 × Fin n1 × Fin n2 × Fin n3 → Site4D L := fun ⟨a0, a1, a2, a3⟩ μ =>
    match μ with
    | ⟨0, _⟩ => (a0.1 : ZMod (L 0))
    | ⟨1, _⟩ => ((2 * a1.1 : ℕ) : ZMod (L 1))
    | ⟨2, _⟩ => ((2 * a2.1 : ℕ) : ZMod (L 2))
    | ⟨3, _⟩ => ((2 * a3.1 : ℕ) : ZMod (L 3))
  let linkOf : Fin n0 × Fin n1 × Fin n2 × Fin n3 → Link4D L := fun idx => (siteOf idx, 0)
  let idxList : List (Fin n0 × Fin n1 × Fin n2 × Fin n3) :=
    (Finset.univ : Finset (Fin n0 × Fin n1 × Fin n2 × Fin n3)).toList
  let es : List (Link4D L) := idxList.map linkOf
  have hlinkOf_inj : Function.Injective linkOf := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ heq
    have hs : siteOf (a0, a1, a2, a3) = siteOf (b0, b1, b2, b3) := congrArg Prod.fst heq
    have h0 : a0 = b0 := by
      have h := congrFun hs 0
      dsimp only [siteOf] at h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a0.2, ZMod.val_natCast_of_lt b0.2] at hv
      exact Fin.ext hv
    have h1 : a1 = b1 := by
      have h := congrFun hs 1
      dsimp only [siteOf] at h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : 2 * a1.1 < L 1),
        ZMod.val_natCast_of_lt (by omega : 2 * b1.1 < L 1)] at hv
      exact Fin.ext (by omega)
    have h2 : a2 = b2 := by
      have h := congrFun hs 2
      dsimp only [siteOf] at h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : 2 * a2.1 < L 2),
        ZMod.val_natCast_of_lt (by omega : 2 * b2.1 < L 2)] at hv
      exact Fin.ext (by omega)
    have h3 : a3 = b3 := by
      have h := congrFun hs 3
      dsimp only [siteOf] at h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : 2 * a3.1 < L 3),
        ZMod.val_natCast_of_lt (by omega : 2 * b3.1 < L 3)] at hv
      exact Fin.ext (by omega)
    subst h0; subst h1; subst h2; subst h3; rfl
  refine ⟨es, (Finset.nodup_toList _).map hlinkOf_inj, ?_, ?_, ?_⟩
  · intro e he
    rw [List.mem_map] at he
    rcases he with ⟨idx, _, rfl⟩
    rfl
  · intro e₁ he₁ e₂ he₂ hne
    rw [List.mem_map] at he₁ he₂
    rcases he₁ with ⟨⟨a0, a1, a2, a3⟩, _, rfl⟩
    rcases he₂ with ⟨⟨b0, b1, b2, b3⟩, _, rfl⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    unfold sharedIncidentPlaquettes incidentPlaquettes at hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hm1⟩, hm2⟩
    have hmem_cases : ∀ {x : Site4D L}, (x, (0 : Fin 4)) ∈ boundaryFinset p →
        (p.1.1 = x ∧ p.1.2.1 = 0) ∨
        (shiftSite p.1.1 p.1.2.1 = x ∧ p.1.2.2 = 0) ∨
        (shiftSite p.1.1 p.1.2.2 = x ∧ p.1.2.1 = 0) ∨
        (p.1.1 = x ∧ p.1.2.2 = 0) := by
      intro x hm
      unfold boundaryFinset at hm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨a, ha⟩
      fin_cases a <;> simp [plaquetteBoundaryLinks] at ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr ha))
    replace hm1 := hmem_cases hm1
    replace hm2 := hmem_cases hm2
    have hdiff_one_impossible : ∀ {m : ℕ} [NeZero m] {u v : Fin (m / 2)},
        ((2 * u.1 : ℕ) : ZMod m) + 1 ≠ ((2 * v.1 : ℕ) : ZMod m) := by
      intro m _ u v heq
      have hu : 2 * u.1 + 1 < m := by omega
      have hv : 2 * v.1 < m := by omega
      have heq' : ((2 * u.1 + 1 : ℕ) : ZMod m) = ((2 * v.1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, Nat.cast_one]; exact heq
      have hval := congrArg ZMod.val heq'
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
      omega
    have hsite_diff : ∀ {ρ : Fin 4}, ρ ≠ 0 →
        siteOf (a0, a1, a2, a3) ≠ shiftSite (siteOf (b0, b1, b2, b3)) ρ := by
      intro ρ hρ hseq
      have hρv := congrFun hseq ρ
      rw [shiftSite, Function.update_self] at hρv
      fin_cases ρ
      · exact hρ rfl
      · exact hdiff_one_impossible (u := b1) (v := a1) hρv.symm
      · exact hdiff_one_impossible (u := b2) (v := a2) hρv.symm
      · exact hdiff_one_impossible (u := b3) (v := a3) hρv.symm
    have hsite_diff_sym : ∀ {ρ : Fin 4}, ρ ≠ 0 →
        siteOf (b0, b1, b2, b3) ≠ shiftSite (siteOf (a0, a1, a2, a3)) ρ := by
      intro ρ hρ hseq
      have hρv := congrFun hseq ρ
      rw [shiftSite, Function.update_self] at hρv
      fin_cases ρ
      · exact hρ rfl
      · exact hdiff_one_impossible (u := a1) (v := b1) hρv.symm
      · exact hdiff_one_impossible (u := a2) (v := b2) hρv.symm
      · exact hdiff_one_impossible (u := a3) (v := b3) hρv.symm
    have hplt : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2
    rcases hm1 with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ <;>
    rcases hm2 with ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩
    · exact hne (Prod.ext (hs1.symm.trans hs2) rfl)
    · exact hplt (hd1.trans hd2.symm)
    · exact hsite_diff_sym (fun h => hplt (hd1.trans h.symm)) (hs2.symm.trans (by rw [hs1]))
    · exact hplt (hd1.trans hd2.symm)
    · exact hplt (hd2.trans hd1.symm)
    · exact hne (Prod.ext (hs1.symm.trans hs2) rfl)
    · exact hplt (hd2.trans hd1.symm)
    · exact hsite_diff (fun h => hplt (h.trans hd1.symm)) (hs1.symm.trans (by rw [hs2]))
    · exact hsite_diff (fun h => hplt (hd2.trans h.symm)) (hs1.symm.trans (by rw [hs2]))
    · exact hplt (hd1.trans hd2.symm)
    · exact hne (Prod.ext (hs1.symm.trans hs2) rfl)
    · exact hplt (hd1.trans hd2.symm)
    · exact hplt (hd2.trans hd1.symm)
    · exact hsite_diff_sym (fun h => hplt (h.trans hd2.symm)) (hs2.symm.trans (by rw [hs1]))
    · exact hplt (hd2.trans hd1.symm)
    · exact hne (Prod.ext (hs1.symm.trans hs2) rfl)
  · simp [es, idxList, n0, n1, n2, n3, mul_assoc]

private theorem plaquetteSusceptibility4D_ge_of_mu0_sum
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c)
    (h0_sum : c ≤
      ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
          (fun p => ((0 : Site4D L), (0 : Fin 4)) ∈ boundaryFinset p),
        wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) :
    (((N : ℝ) ^ 2 - 1) / (46656 * (N : ℝ) ^ 2 * β ^ 2)) * c ^ 2 ≤
      plaquetteSusceptibility4D N L β := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  obtain ⟨es, hnd, hdir0, hdisj, hlen_es⟩ := exists_plaquetteDisjoint_mu0_links (L := L)
  let e0 : Link4D L := ((0 : Site4D L), 0)
  have hcov_const : ∀ e ∈ es,
      wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e) =
        wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e0) := by
    intro e he
    let z : Site4D L := e.1
    have he_eq : linkTranslateEquiv L z e0 = e := by
      apply Prod.ext
      · funext ν; simp [linkTranslateEquiv, siteTranslate, e0, z]
      · exact (hdir0 e he).symm
    have hPtot_tr : (fun U : GaugeConfig N L => totalPlaquetteSum (configTranslate z U)) =
        totalPlaquetteSum := by
      funext U
      unfold totalPlaquetteSum
      refine Finset.sum_bij (fun p _ => plaquetteTranslateEquiv L z p) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h; exact (plaquetteTranslateEquiv L z).injective h
      · intro p' _; exact ⟨(plaquetteTranslateEquiv L z).symm p', Finset.mem_univ _,
          Equiv.apply_symm_apply _ p'⟩
      · intro p _; rw [plaquetteHolonomy_configTranslate]
    have hK_tr : (fun U : GaugeConfig N L => dsCasimirKernel β e0 (configTranslate z U)) =
        dsCasimirKernel β e := by
      funext U
      rw [← he_eq, dsCasimirKernel_configTranslate]
    rw [← wilsonCovariance_configTranslate z β totalPlaquetteSum (dsCasimirKernel β e0),
      hPtot_tr, hK_tr]
  have hfluct := pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div hN hL hβ es hdisj hnd
    continuous_totalPlaquetteSum
  have hvar_ge := le_trans hfluct (pastLinkGibbsFluctSum_le_wilsonVariance es β continuous_totalPlaquetteSum)
  have hsum_eq : (es.map (fun e =>
        (wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum =
      (es.length : ℝ) *
        ((wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e0)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
    have hmap : es.map (fun e =>
          (wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e)) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
        List.replicate es.length
          ((wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e0)) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp
      · simp only [List.getElem_map, List.getElem_replicate]
        rw [hcov_const _ (List.getElem_mem _)]
    rw [hmap, List.sum_replicate, nsmul_eq_mul]
  rw [hsum_eq] at hvar_ge
  have hcov_sq_ge : (((N : ℝ) ^ 2 - 1) / (N : ℝ) * c) ^ 2 ≤
      (wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e0)) ^ 2 := by
    rw [wilsonCovariance_totalPlaquetteSum_dsCasimirKernel hN1 hL β e0]
    have hcoeff_nn : 0 ≤ ((N : ℝ) ^ 2 - 1) / (N : ℝ) := div_nonneg (le_of_lt hN2_pos) (le_of_lt hNr_pos)
    have hprod_le : ((N : ℝ) ^ 2 - 1) / (N : ℝ) * c ≤
        ((N : ℝ) ^ 2 - 1) / (N : ℝ) *
          ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e0 ∈ boundaryFinset p),
            wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h0_sum hcoeff_nn
    have hneg_sq : ∀ a b : ℝ, (-a * b) ^ 2 = (a * b) ^ 2 := fun a b => by ring
    rw [hneg_sq]
    exact pow_le_pow_left₀ (mul_nonneg hcoeff_nn hc) hprod_le 2
  have hvol_le : L 0 * L 1 * L 2 * L 3 ≤ 27 * es.length := by
    rw [hlen_es]
    have h1 : L 1 ≤ 3 * (L 1 / 2) := by have := hL 1; omega
    have h2 : L 2 ≤ 3 * (L 2 / 2) := by have := hL 2; omega
    have h3 : L 3 ≤ 3 * (L 3 / 2) := by have := hL 3; omega
    calc L 0 * L 1 * L 2 * L 3
        ≤ L 0 * (3 * (L 1 / 2)) * (3 * (L 2 / 2)) * (3 * (L 3 / 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
      _ = 27 * (L 0 * (L 1 / 2) * (L 2 / 2) * (L 3 / 2)) := by ring
  have hP_le : (Fintype.card (Plaquette4D L) : ℝ) ≤ 162 * (es.length : ℝ) := by
    have hnat : Fintype.card (Plaquette4D L) ≤ 162 * es.length := by
      rw [card_plaquette4D_eq_six_mul_prod_p25 L]
      omega
    calc (Fintype.card (Plaquette4D L) : ℝ)
        ≤ ((162 * es.length : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      _ = 162 * (es.length : ℝ) := by rw [Nat.cast_mul]; norm_num
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr (card_plaquette4D_pos L)
  have hdiv_ge : (1 : ℝ) / 162 ≤ (es.length : ℝ) / (Fintype.card (Plaquette4D L) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 162) hP_pos]
    linarith
  unfold plaquetteSusceptibility4D
  have hdenom_pos : (0 : ℝ) < 288 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
  have hstep1 : (es.length : ℝ) / (Fintype.card (Plaquette4D L) : ℝ) *
      ((wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e0)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
      wilsonVariance N L β totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hvar_ge (le_of_lt hP_pos)
  have hstep2 : (1 : ℝ) / 162 *
      ((((N : ℝ) ^ 2 - 1) / (N : ℝ) * c) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
      (es.length : ℝ) / (Fintype.card (Plaquette4D L) : ℝ) *
        ((wilsonCovariance N L β totalPlaquetteSum (dsCasimirKernel β e0)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) :=
    mul_le_mul hdiv_ge
      (div_le_div_of_nonneg_right hcov_sq_ge (le_of_lt hdenom_pos))
      (div_nonneg (sq_nonneg _) (le_of_lt hdenom_pos))
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hP_pos))
  have halg : (1 : ℝ) / 162 *
      ((((N : ℝ) ^ 2 - 1) / (N : ℝ) * c) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
      (((N : ℝ) ^ 2 - 1) / (46656 * (N : ℝ) ^ 2 * β ^ 2)) * c ^ 2 := by
    have hN2_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN2_pos
    have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hN2_ne, hNr_ne, hβ_ne]
    ring
  linarith

theorem plaquetteSusceptibility4D_ge_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) :
    (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2 ≤
      plaquetteSusceptibility4D N L β := by
  obtain ⟨μstar, hμstar⟩ := exists_dir_incidentPlaquette_sum_ge_six_avgPlaquette (N := N) hL β
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μstar
  let L' : Fin 4 → ℕ := permuteDim σ L
  have : ∀ ν, NeZero (L' ν) := fun ν => instNeZeroPermuteDim σ ν
  have hL' : ∀ ν : Fin 4, 2 ≤ L' ν := fun ν => hL (σ.symm ν)
  have hPtot_pull : (fun U' : GaugeConfig N L' =>
      totalPlaquetteSum (pullPermute N L σ U')) = totalPlaquetteSum := by
    funext U'
    unfold totalPlaquetteSum
    refine Finset.sum_bij (fun p _ => permutePlaquetteEquiv σ L p) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact (permutePlaquetteEquiv σ L).injective h
    · intro p' _; exact ⟨(permutePlaquetteEquiv σ L).symm p', Finset.mem_univ _,
        Equiv.apply_symm_apply _ p'⟩
    · intro p _; rw [re_trace_plaquetteHolonomy_pullPermute]
  have hsusc_eq : plaquetteSusceptibility4D N L β = plaquetteSusceptibility4D N L' β := by
    unfold plaquetteSusceptibility4D
    rw [← wilsonVariance_pullPermute σ β totalPlaquetteSum, hPtot_pull,
      Fintype.card_congr (permutePlaquetteEquiv σ L)]
  have h0_sum : 6 * avgPlaquette N L β ≤
      ∑ p' ∈ (Finset.univ : Finset (Plaquette4D L')).filter
          (fun p' => ((0 : Site4D L'), (0 : Fin 4)) ∈ boundaryFinset p'),
        wilsonExpectation N L' β (fun U' => ((plaquetteHolonomy U' p').1.trace.re) / (N : ℝ)) := by
    refine le_trans hμstar (le_of_eq ?_)
    refine Finset.sum_bij (fun p _ => permutePlaquetteEquiv σ L p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlink0 : permuteLinkEquiv σ L ((0 : Site4D L), μstar) = ((0 : Site4D L'), (0 : Fin 4)) := by
        apply Prod.ext
        · funext ν; rfl
        · simp [permuteLinkEquiv, σ]
      rw [← hlink0, mem_boundaryFinset_permutePlaquetteEquiv]
      exact hp.2
    · intro p₁ _ p₂ _ h; exact (permutePlaquetteEquiv σ L).injective h
    · intro p' hp'
      rw [Finset.mem_filter] at hp'
      refine ⟨(permutePlaquetteEquiv σ L).symm p', ?_, Equiv.apply_symm_apply _ p'⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlink0 : permuteLinkEquiv σ L ((0 : Site4D L), μstar) = ((0 : Site4D L'), (0 : Fin 4)) := by
        apply Prod.ext
        · funext ν; rfl
        · simp [permuteLinkEquiv, σ]
      have hmem := hp'.2
      rw [← hlink0, ← Equiv.apply_symm_apply (permutePlaquetteEquiv σ L) p',
        mem_boundaryFinset_permutePlaquetteEquiv] at hmem
      exact hmem
    · intro p _
      rw [← wilsonExpectation_pullPermute σ β
        (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))]
      congr 1; funext U'
      rw [re_trace_plaquetteHolonomy_pullPermute]
  have havg_nn : 0 ≤ avgPlaquette N L β := avgPlaquette_nonneg hN hL (le_of_lt hβ)
  have hbound := plaquetteSusceptibility4D_ge_of_mu0_sum hN hL' hβ (by linarith) h0_sum
  rw [hsusc_eq]
  calc (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2
      = (((N : ℝ) ^ 2 - 1) / (46656 * (N : ℝ) ^ 2 * β ^ 2)) * (6 * avgPlaquette N L β) ^ 2 := by ring
    _ ≤ plaquetteSusceptibility4D N L' β := hbound

/-- Strict positivity of the 4D plaquette susceptibility on `(0, ∞)`. -/
theorem plaquetteSusceptibility4D_pos
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) :
    0 < plaquetteSusceptibility4D N L β := by
  have hge := plaquetteSusceptibility4D_ge_inv_beta_sq hN hL hβ
  have havg : 0 < avgPlaquette N L β := avgPlaquette_pos hN hL hβ
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hpos : 0 < (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2 := by
    positivity
  linarith

/-- Strict monotonicity of the 4D `SU(N)` average plaquette on `(0, ∞)`. -/
theorem avgPlaquette_strictMonoOn_Ioi
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) :
    StrictMonoOn (avgPlaquette N L) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · exact (Differentiable.continuous fun β =>
      (hasDerivAt_avgPlaquette β).differentiableAt).continuousOn
  · intro β hβ
    rw [interior_Ioi] at hβ
    rw [(hasDerivAt_avgPlaquette β).deriv]
    exact plaquetteSusceptibility4D_pos hN hL hβ

/-- **Weak-Coupling `β`-Uniform and 4D-Volume-Uniform Positive 4D Specific-Heat Floor**:
For every `N ≥ 2`, there exists `β₀ > 0` (independent of the 4D torus `L`) such that for EVERY
4D periodic torus `L` (`∀ μ, 2 ≤ L μ`) and EVERY `β ≥ β₀`,
`((N² - 1) / (5184 N²)) ≤ specificHeat4D N L β = β² · χ_plaq^{4D}(β)`. -/
theorem specificHeat4D_ge_const_of_weakCoupling {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], (∀ μ, 2 ≤ L μ) →
        ∀ {β : ℝ}, β₀ ≤ β →
          ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2) ≤ specificHeat4D N L β := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨β₀, hβ₀_pos, hdef⟩ := exists_beta_plaquetteDefect_le hN1 (ε := 1 / 2) (by norm_num)
  refine ⟨β₀, hβ₀_pos, fun L _ hL β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have havg_ge : (1 : ℝ) / 2 ≤ avgPlaquette N L β := by
    have h := (hdef L hβ).2
    linarith
  have hge := plaquetteSusceptibility4D_ge_inv_beta_sq hN hL hβ_pos
  have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg β)
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hsq_ge : (1 : ℝ) / 4 ≤ (avgPlaquette N L β) ^ 2 := by nlinarith
  unfold specificHeat4D
  have hsimp : β ^ 2 * ((((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) *
      (avgPlaquette N L β) ^ 2) =
      (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * (avgPlaquette N L β) ^ 2 := by
    field_simp [hβ_ne]
  rw [hsimp] at hmul
  have hlow : ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2) =
      (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * ((1 : ℝ) / 4) := by ring
  rw [hlow]
  exact le_trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity)) hmul

/-! ## Section 3: Exact `foldedTransfer` / `blockFoldedTransfer` Covariance Self-Adjointness & IR Intertwining -/

/-- Exact `L²(μ_β)` covariance self-adjointness of `foldedTransfer M k β` on past-`k` observables:
`Cov_β(foldedTransfer M k β F, G) = Cov_β(F, foldedTransfer M k β G)`. -/
theorem wilsonCovariance_foldedTransfer_left
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hG_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → G U₁ = G U₂) :
    wilsonCovariance N L β (foldedTransfer M k β F) G =
      wilsonCovariance N L β F (foldedTransfer M k β G) := by
  have h := foldedTransfer_selfAdjoint_and_orthProj_past heven hk β hF hG hF_past hG_past
  exact h.2.2.2.2.1.trans h.2.2.2.2.2

/-- Exact `L²(μ_β)` covariance self-adjointness of `blockFoldedTransfer M k β j` (`1 ≤ j`,
`k + j ≤ M`) on past-`(k + j - 1)` observables. -/
private theorem isPastFoldedLink_mono_p25 {L : Fin 4 → ℕ} {M m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {e : Link4D L} (he : IsPastFoldedLink M m₁ e) : IsPastFoldedLink M m₂ e := by
  unfold IsPastFoldedLink at he ⊢
  split_ifs at he ⊢
  · rcases he with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases he with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem wilsonCovariance_blockFoldedTransfer_left
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k j : ℕ} (heven : L 0 = 2 * M) (hj : 1 ≤ j) (hkj : k + j ≤ M) (β : ℝ)
    {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hG_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → G U₁ = G U₂) :
    wilsonCovariance N L β (blockFoldedTransfer M k β j F) G =
      wilsonCovariance N L β F (blockFoldedTransfer M k β j G) := by
  rw [blockFoldedTransfer_eq_foldedTransfer_last heven hj hkj β hF hF_past,
    blockFoldedTransfer_eq_foldedTransfer_last heven hj hkj β hG hG_past]
  have hF' : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (k + j - 1) e → U₁ e = U₂ e) → F U₁ = F U₂ :=
    fun U₁ U₂ hU => hF_past U₁ U₂ fun e he => hU e (isPastFoldedLink_mono_p25 (by omega) he)
  have hG' : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (k + j - 1) e → U₁ e = U₂ e) → G U₁ = G U₂ :=
    fun U₁ U₂ hU => hG_past U₁ U₂ fun e he => hU e (isPastFoldedLink_mono_p25 (by omega) he)
  exact wilsonCovariance_foldedTransfer_left heven (by omega) β hF hG hF' hG'

/-- Every link `e` on a plaquette incident to a zero-slice spatial link `e₀ = (x₀, μ₀)` (`x₀ 0 = 0`,
`μ₀ ≠ 0`) lies inside `IsPastFoldedLink M 1` (`M ≥ 2`), so `dsCasimirKernel β e₀` is a past-`m`
observable for every `1 ≤ m < M`. -/
theorem dsCasimirKernel_congr_isPastFoldedLink_of_zeroSlice
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M m : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hm : 1 ≤ m) (_hmM : m < M)
    (β : ℝ) {e₀ : Link4D L} (he₀0 : e₀.1 0 = 0) (he₀μ : e₀.2 ≠ 0)
    {U₁ U₂ : GaugeConfig N L}
    (hU : ∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) :
    dsCasimirKernel β e₀ U₁ = dsCasimirKernel β e₀ U₂ := by
  have hlink_past : ∀ {p : Plaquette4D L}, e₀ ∈ boundaryFinset p →
      ∀ e ∈ boundaryFinset p, IsPastFoldedLink M m e := by
    intro p hp e he
    -- First show `p.1.1 0 ∈ {0, 2M - 1}`
    unfold boundaryFinset at hp he
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp he
    rcases hp with ⟨a, ha⟩
    rcases he with ⟨b, hb⟩
    -- Check `e.1 0` and `e.2` via cases on `a, b : Fin 4`
    have hL0_pos : 0 < 2 * M := by omega
    have hval_zero : ((0 : ZMod (L 0)).val) = 0 := ZMod.val_zero
    have hval_one : ((1 : ZMod (L 0)).val) = 1 := by
      have : Fact (1 < L 0) := ⟨by omega⟩
      exact ZMod.val_one (L 0)
    have hval_neg1 : ((-1 : ZMod (L 0)).val) = 2 * M - 1 := by
      have hne : (1 : ZMod (L 0)) ≠ 0 := by
        intro h10
        have := congrArg ZMod.val h10
        rw [hval_one, hval_zero] at this
        omega
      have : NeZero (1 : ZMod (L 0)) := ⟨hne⟩
      rw [ZMod.val_neg_of_ne_zero (1 : ZMod (L 0)), hval_one, heven]
    -- `p.1.1 0` is either `0` or `-1` (when `p.1.2.1 = 0` and `a = 2`, i.e., `shiftSite p.1.1 0 = e₀.1`)
    have hp0_cases : (p.1.1 0 = 0 ∧ p.1.2.1 ≠ 0 ∧ p.1.2.2 ≠ 0) ∨
        (p.1.1 0 = 0 ∧ p.1.2.1 = 0 ∧ p.1.2.2 ≠ 0) ∨
        (p.1.1 0 = -1 ∧ p.1.2.1 = 0 ∧ p.1.2.2 ≠ 0) := by
      have hlt : p.1.2.1 < p.1.2.2 := p.2
      have h2ne0 : p.1.2.2 ≠ 0 := by
        intro h20; rw [h20] at hlt; exact absurd hlt (Fin.not_lt_zero _)
      fin_cases a <;> simp only [plaquetteBoundaryLinks] at ha
      · have hs := congrFun (congrArg Prod.fst ha) 0
        have hd := congrArg Prod.snd ha
        dsimp only at hs hd
        rw [he₀0] at hs
        exact Or.inl ⟨hs, hd.symm ▸ he₀μ, h2ne0⟩
      · have hs := congrFun (congrArg Prod.fst ha) 0
        dsimp only at hs
        rw [he₀0] at hs
        by_cases h10 : p.1.2.1 = 0
        · rw [h10, shiftSite, Function.update_self] at hs
          exact Or.inr (Or.inr ⟨by linear_combination hs, h10, h2ne0⟩)
        · rw [shiftSite, Function.update_of_ne (Ne.symm h10)] at hs
          exact Or.inl ⟨hs, h10, h2ne0⟩
      · have hs := congrFun (congrArg Prod.fst ha) 0
        have hd := congrArg Prod.snd ha
        dsimp only at hs hd
        rw [he₀0, shiftSite, Function.update_of_ne (Ne.symm h2ne0)] at hs
        exact Or.inl ⟨hs, hd.symm ▸ he₀μ, h2ne0⟩
      · have hs := congrFun (congrArg Prod.fst ha) 0
        dsimp only at hs
        rw [he₀0] at hs
        by_cases h10 : p.1.2.1 = 0
        · exact Or.inr (Or.inl ⟨hs, h10, h2ne0⟩)
        · exact Or.inl ⟨hs, h10, h2ne0⟩
    -- Now check `IsPastFoldedLink M m e` for each of the 3 cases and `b : Fin 4`
    rcases hp0_cases with ⟨hp0, h10, h20⟩ | ⟨hp0, h10, h20⟩ | ⟨hp0, h10, h20⟩
    · -- Spatial plaquette at `t = 0`: all 4 links have `e.1 0 = 0` and `e.2 ≠ 0`
      rw [← hb]
      fin_cases b <;>
        simp [IsPastFoldedLink, plaquetteBoundaryLinks, shiftSite, Function.update_of_ne,
          Ne.symm h10, Ne.symm h20, hp0, hval_zero, h10, h20]
    · -- Temporal plaquette `(0, i)` at `t = 0`: links have `(t=0, dir=0)`, `(t=1, dir=i)`, `(t=0, dir=i)`
      have hupd1 : shiftSite p.1.1 0 0 = 1 := by
        unfold shiftSite; rw [Function.update_self, hp0, zero_add]
      have hupd2 : shiftSite p.1.1 p.1.2.2 0 = 0 := by
        unfold shiftSite; rw [Function.update_of_ne (Ne.symm h20), hp0]
      rw [← hb]
      fin_cases b <;>
        simp only [IsPastFoldedLink, plaquetteBoundaryLinks, hupd1, hupd2, h10, hp0,
          hval_zero, hval_one, ite_true, ite_false, h20]
      · left; omega
      · left; omega
      · left; omega
      · left; omega
    · -- Temporal plaquette `(0, i)` at `t = 2M - 1`: links have `(t=2M-1, dir=0)`, `(t=0, dir=i)`, `(t=2M-1, dir=i)`
      have hupd1 : shiftSite p.1.1 0 0 = 0 := by
        unfold shiftSite; rw [Function.update_self, hp0, neg_add_cancel]
      have hupd2 : shiftSite p.1.1 p.1.2.2 0 = -1 := by
        unfold shiftSite; rw [Function.update_of_ne (Ne.symm h20), hp0]
      rw [← hb]
      fin_cases b <;>
        simp only [IsPastFoldedLink, plaquetteBoundaryLinks, hupd1, hupd2, h10, hp0,
          hval_zero, hval_neg1, ite_true, ite_false, h20]
      · right; omega
      · left; omega
      · right; omega
      · right; omega
  have hroot : ∀ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e₀ ∈ boundaryFinset p),
      rootedIncidentHolonomy U₁ e₀ p = rootedIncidentHolonomy U₂ e₀ p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have h4 : ∀ a : Fin 4, U₁ (plaquetteBoundaryLinks p a) = U₂ (plaquetteBoundaryLinks p a) := fun a =>
      hU _ (hlink_past hp.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    unfold rootedIncidentHolonomy
    have h0 := h4 0; have h1 := h4 1; have h2 := h4 2; have h3 := h4 3
    simp only [plaquetteBoundaryLinks] at h0 h1 h2 h3
    split_ifs <;> simp [h0, h1, h2, h3]
  unfold dsCasimirKernel actionFirstVar actionSecondVar incidentPlaquettes
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsum1 : ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e₀ ∈ boundaryFinset p),
        ((suGenerator N α * (rootedIncidentHolonomy U₁ e₀ p).1).trace.im) =
      ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e₀ ∈ boundaryFinset p),
        ((suGenerator N α * (rootedIncidentHolonomy U₂ e₀ p).1).trace.im) :=
    Finset.sum_congr rfl fun p hp => by rw [hroot p hp]
  have hsum2 : ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e₀ ∈ boundaryFinset p),
        (((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U₁ e₀ p).1).trace.re) =
      ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => e₀ ∈ boundaryFinset p),
        (((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U₂ e₀ p).1).trace.re) :=
    Finset.sum_congr rfl fun p hp => by rw [hroot p hp]
  rw [hsum1, hsum2]

/-- **Exact Time-Evolved Zero-Slice Casimir-Kernel Intertwining**:
For any zero-slice observable `h`, any zero-slice spatial link `e₀` (`e₀.1 0 = 0`, `e₀.2 ≠ 0`),
and any rung `2 ≤ j ≤ M`, `Cov_β(T_j h, dsCasimirKernel β e₀) = Cov_β(h, T_j (dsCasimirKernel β e₀))`. -/
theorem wilsonCovariance_blockFoldedTransfer_zeroSlice_dsCasimirKernel
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M j : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hj : 2 ≤ j) (hjM : j ≤ M)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh_cont : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → h U₁ = h U₂)
    {e₀ : Link4D L} (he₀0 : e₀.1 0 = 0) (he₀μ : e₀.2 ≠ 0) :
    wilsonCovariance N L β (blockFoldedTransfer M 0 β j h) (dsCasimirKernel β e₀) =
      wilsonCovariance N L β h (foldedTransfer M (j - 1) β (dsCasimirKernel β e₀)) := by
  rw [blockFoldedTransfer_eq_foldedTransfer_last heven (by omega) (by omega) β hh_cont hh_past]
  have hh_past' : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (0 + j - 1) e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun U₁ U₂ hU => hh_past U₁ U₂ fun e he => hU e (isPastFoldedLink_mono_p25 (by omega) he)
  have hds_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (0 + j - 1) e → U₁ e = U₂ e) →
      dsCasimirKernel β e₀ U₁ = dsCasimirKernel β e₀ U₂ := fun U₁ U₂ hU =>
    dsCasimirKernel_congr_isPastFoldedLink_of_zeroSlice heven hM2 (by omega) (by omega)
      β he₀0 he₀μ hU
  simpa using wilsonCovariance_foldedTransfer_left heven (by omega) β hh_cont
    (continuous_dsCasimirKernel β e₀) hh_past' hds_past

end TruthMines.YangMills4DMassGap
