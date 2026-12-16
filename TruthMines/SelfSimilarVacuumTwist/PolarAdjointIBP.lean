import TruthMines.SelfSimilarVacuumTwist.PolarBoundaryPairs2

/-!
# Second Full 4D Multivariable Integration-by-Parts Identity (`polarAdjointMIBP`)

Assembles the full 4D Cartesian multivariable integration-by-parts theorem
`polarAdjointMIBP_linearizedRicciWithin_eq` for arbitrary `C²` symmetric self-similar (`L^W_K ζ = 2 ζ`)
metric perturbations on `SelfSimilarDoubleCone`, together with the continuous cube representation
`polarAdjointMIBP_sub_axialLambdaIBP_eq`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

private theorem phiBulkTable_at_one (s φ : ℝ) {ζ : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => ζ x μ ν) SelfSimilarDoubleCone) :
    ((evalTableConeJet1 hC2 phiBulkTable).pj (unitRadiusEmbed s 1 φ)).val = 0 := by
  rw [evalTableConeJet1_pj]
  have h0 : unitRadiusEmbed s 1 φ 0 = s := rfl
  have h1 : unitRadiusEmbed s 1 φ 1 = 0 := by simp [unitRadiusEmbed]
  have h2 : unitRadiusEmbed s 1 φ 2 = 0 := by simp [unitRadiusEmbed]
  have h3 : unitRadiusEmbed s 1 φ 3 = 1 := rfl
  rw [h0, h1, h2, h3]
  dsimp only [evalTableJet1, upperPairs, evalTableJet1Aux]
  have hp : ∀ (a b : Fin 4),
      (evalPairJet1List a b (phiBulkTable a b) s 0 0 1
        (jetHWithin ζ (unitRadiusEmbed s 1 φ))
        (jetD1Within ζ (unitRadiusEmbed s 1 φ))
        (jetD2Within ζ (unitRadiusEmbed s 1 φ))).val = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (dsimp only [phiBulkTable, evalPairJet1List, PolyJet1.const, PolyJet1.add, PolyJet1.mul,
         fin4R, fin4R2, fin4R3, fin4R4, fin4L5, fin4L5_2, fin4L15, fin4L15_2, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
       try (simp only [Poly4.toPolyJet1_val, Poly4.evalVal]; ring))
  simp only [PolyJet1.add, PolyJet1.const, hp, add_zero]

private theorem phiBulkTable_at_neg_one (s φ : ℝ) {ζ : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => ζ x μ ν) SelfSimilarDoubleCone) :
    ((evalTableConeJet1 hC2 phiBulkTable).pj (unitRadiusEmbed s (-1) φ)).val = 0 := by
  rw [evalTableConeJet1_pj]
  have h0 : unitRadiusEmbed s (-1) φ 0 = s := rfl
  have h1 : unitRadiusEmbed s (-1) φ 1 = 0 := by simp [unitRadiusEmbed]
  have h2 : unitRadiusEmbed s (-1) φ 2 = 0 := by simp [unitRadiusEmbed]
  have h3 : unitRadiusEmbed s (-1) φ 3 = -1 := rfl
  rw [h0, h1, h2, h3]
  dsimp only [evalTableJet1, upperPairs, evalTableJet1Aux]
  have hp : ∀ (a b : Fin 4),
      (evalPairJet1List a b (phiBulkTable a b) s 0 0 (-1)
        (jetHWithin ζ (unitRadiusEmbed s (-1) φ))
        (jetD1Within ζ (unitRadiusEmbed s (-1) φ))
        (jetD2Within ζ (unitRadiusEmbed s (-1) φ))).val = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (dsimp only [phiBulkTable, evalPairJet1List, PolyJet1.const, PolyJet1.add, PolyJet1.mul,
         fin4R, fin4R2, fin4R3, fin4R4, fin4L5, fin4L5_2, fin4L15, fin4L15_2, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
       try (simp only [Poly4.toPolyJet1_val, Poly4.evalVal]; ring))
  simp only [PolyJet1.add, PolyJet1.const, hp, add_zero]

private theorem phiBdTable_at_one (s φ : ℝ) {ζ : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => ζ x μ ν) SelfSimilarDoubleCone) :
    ((evalTableConeJet1 hC2 phiBdTable).pj (unitRadiusEmbed s 1 φ)).val = 0 := by
  rw [evalTableConeJet1_pj]
  have h0 : unitRadiusEmbed s 1 φ 0 = s := rfl
  have h1 : unitRadiusEmbed s 1 φ 1 = 0 := by simp [unitRadiusEmbed]
  have h2 : unitRadiusEmbed s 1 φ 2 = 0 := by simp [unitRadiusEmbed]
  have h3 : unitRadiusEmbed s 1 φ 3 = 1 := rfl
  rw [h0, h1, h2, h3]
  dsimp only [evalTableJet1, upperPairs, evalTableJet1Aux]
  have hp : ∀ (a b : Fin 4),
      (evalPairJet1List a b (phiBdTable a b) s 0 0 1
        (jetHWithin ζ (unitRadiusEmbed s 1 φ))
        (jetD1Within ζ (unitRadiusEmbed s 1 φ))
        (jetD2Within ζ (unitRadiusEmbed s 1 φ))).val = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (dsimp only [phiBdTable, evalPairJet1List, PolyJet1.const, PolyJet1.add, PolyJet1.mul,
         fin4R, fin4R2, fin4R3, fin4R4, fin4L5, fin4L5_2, fin4L15, fin4L15_2, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
       try (simp only [Poly4.toPolyJet1_val, Poly4.evalVal]; ring))
  simp only [PolyJet1.add, PolyJet1.const, hp, add_zero]

private theorem phiBdTable_at_neg_one (s φ : ℝ) {ζ : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => ζ x μ ν) SelfSimilarDoubleCone) :
    ((evalTableConeJet1 hC2 phiBdTable).pj (unitRadiusEmbed s (-1) φ)).val = 0 := by
  rw [evalTableConeJet1_pj]
  have h0 : unitRadiusEmbed s (-1) φ 0 = s := rfl
  have h1 : unitRadiusEmbed s (-1) φ 1 = 0 := by simp [unitRadiusEmbed]
  have h2 : unitRadiusEmbed s (-1) φ 2 = 0 := by simp [unitRadiusEmbed]
  have h3 : unitRadiusEmbed s (-1) φ 3 = -1 := rfl
  rw [h0, h1, h2, h3]
  dsimp only [evalTableJet1, upperPairs, evalTableJet1Aux]
  have hp : ∀ (a b : Fin 4),
      (evalPairJet1List a b (phiBdTable a b) s 0 0 (-1)
        (jetHWithin ζ (unitRadiusEmbed s (-1) φ))
        (jetD1Within ζ (unitRadiusEmbed s (-1) φ))
        (jetD2Within ζ (unitRadiusEmbed s (-1) φ))).val = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (dsimp only [phiBdTable, evalPairJet1List, PolyJet1.const, PolyJet1.add, PolyJet1.mul,
         fin4R, fin4R2, fin4R3, fin4R4, fin4L5, fin4L5_2, fin4L15, fin4L15_2, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
       try (simp only [Poly4.toPolyJet1_val, Poly4.evalVal]; ring))
  simp only [PolyJet1.add, PolyJet1.const, hp, add_zero]

/-! ## Part 4: Full 4D Multivariable Integration-by-Parts Theorem for `polarAdjointMIBP` -/

def polarBulkDiffFn (Rlin Rcross : Spacetime4 → MetricTensor4) (s u φ : ℝ) : ℝ :=
  let x := unitRadiusEmbed s u φ
  ((-(3 * s ^ 2 - 5) / 16 + (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * legendreP2 u +
      ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * legendreP4 u) *
      bilinearEval (Rlin x) ![1, 0, 0, 0] ![1, 0, 0, 0] +
    (s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8 + (-5 * s * (5 * s ^ 2 - 1) / 7) * legendreP2 u +
      (s * (5 * s ^ 2 + 6) / 70) * legendreP4 u) *
      bilinearEval (Rlin x) ![1, 0, 0, 0] ![0, x 1, x 2, x 3] +
    (-(3 * s ^ 2 - 13) / 16 + (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * legendreP2 u +
      (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * legendreP4 u) *
      bilinearEval (Rlin x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3] +
    (3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16 + (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * legendreP2 u +
      (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * legendreP4 u) *
      ((Rlin x 1 1 + Rlin x 2 2 + Rlin x 3 3) -
        bilinearEval (Rlin x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3]) +
    ((5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ) +
      ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) *
      (bilinearEval (Rlin x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
          ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] -
        bilinearEval (Rlin x) (azimuthalKillingVec x) (azimuthalKillingVec x))) -
  (legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) *
      bilinearEval (Rcross x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x)) +
    ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 *
      bilinearEval (Rcross x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
        (azimuthalKillingVec x)))

def polarBdTermFn (Rlin Rcross : Spacetime4 → MetricTensor4) (s u φ : ℝ) : ℝ :=
  let x := unitRadiusEmbed s u φ
  ((5 / 21 : ℝ) * legendreP2 u - (33 / 560 : ℝ) * legendreP4 u) *
    ((Rlin x 1 1 + Rlin x 2 2 + Rlin x 3 3) -
      bilinearEval (Rlin x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3]) +
  ((-5 / 42 : ℝ) * (-3 / 2 : ℝ) + (11 / 1680 : ℝ) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) *
    (bilinearEval (Rlin x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
        ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] -
      bilinearEval (Rlin x) (azimuthalKillingVec x) (azimuthalKillingVec x)) +
  (5 / 48 : ℝ) * 3 *
    bilinearEval (Rcross x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
      (azimuthalKillingVec x)

private theorem continuousOn_quadraticRicciSymWithin_fg {ζ : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => ζ x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContinuousOn
      (fun x => quadraticRicciSymWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave ζ x α β)
      SelfSimilarDoubleCone := by
  have hfg0 : ∀ μ ν : Fin 4,
      ContinuousOn (fun x => fgAxialQuadrupoleWave x μ ν) SelfSimilarDoubleCone := by
    intro μ ν
    refine ContinuousOn.congr ?_ (fun x hx => jetHWithin_fg_cone hx μ ν)
    have hnum : Continuous (fgQuadrupoleNum μ ν) := by
      unfold fgQuadrupoleNum fgWaveFactor1Num fgPolyA fgPolyB azimCoord spatialRadiusSq
      fin_cases μ <;> fin_cases ν <;> dsimp <;> fun_prop
    have hden : ContinuousOn (fun x => 2 * spatialRadius x ^ 5) SelfSimilarDoubleCone := by
      unfold spatialRadius spatialRadiusSq; fun_prop
    refine continuousOn_div_real hnum.continuousOn hden fun x hx => ?_
    have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
    positivity
  have hfg1 : ∀ μ ν σ : Fin 4,
      ContinuousOn
        (fun x => partialDerivWithin SelfSimilarDoubleCone
          (fun y => fgAxialQuadrupoleWave y μ ν) σ x)
        SelfSimilarDoubleCone := by
    intro μ ν σ
    refine ContinuousOn.congr ?_ (fun x hx => jetD1Within_fg_cone hx μ ν σ)
    have hnum : Continuous (fgQuadrupoleFirstDerivNum μ ν σ) := by
      unfold fgQuadrupoleFirstDerivNum fgQuadrupoleNumDeriv1 fgQuadrupoleNum
        fgWaveFactor1NumDeriv1 fgWaveFactor1Num azimCoord azimuthalKillingDeriv1
        spatialCoord spatialCoordDeriv1 fgPolyADeriv1 fgPolyBDeriv1 fgPolyA fgPolyB spatialRadiusSq
      fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> dsimp <;> fun_prop
    have hden : ContinuousOn (fun x => 2 * spatialRadius x ^ 7) SelfSimilarDoubleCone := by
      unfold spatialRadius spatialRadiusSq; fun_prop
    refine continuousOn_div_real hnum.continuousOn hden fun x hx => ?_
    have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
    positivity
  have hfg2 : ∀ μ ν σ τ : Fin 4,
      ContinuousOn
        (fun x => partialDerivWithin SelfSimilarDoubleCone
          (fun z => partialDerivWithin SelfSimilarDoubleCone
            (fun y => fgAxialQuadrupoleWave y μ ν) σ z) τ x)
        SelfSimilarDoubleCone := by
    intro μ ν σ τ
    refine ContinuousOn.congr ?_ (fun x hx => jetD2Within_fg_cone hx μ ν σ τ)
    have hnum : Continuous (fgQuadrupoleSecondDerivNum μ ν σ τ) := by
      unfold fgQuadrupoleSecondDerivNum fgQuadrupoleFirstDerivNumDeriv1 fgQuadrupoleFirstDerivNum
        fgQuadrupoleNumDeriv2 fgQuadrupoleNumDeriv1 fgQuadrupoleNum
        fgWaveFactor1NumDeriv2 fgWaveFactor1NumDeriv1 fgWaveFactor1Num
        azimCoord azimuthalKillingDeriv1 spatialCoord spatialCoordDeriv1
        fgPolyADeriv2 fgPolyBDeriv2 fgPolyADeriv1 fgPolyBDeriv1 fgPolyA fgPolyB spatialRadiusSq
      fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> fin_cases τ <;> dsimp <;> fun_prop
    have hden : ContinuousOn (fun x => 2 * spatialRadius x ^ 9) SelfSimilarDoubleCone := by
      unfold spatialRadius spatialRadiusSq; fun_prop
    refine continuousOn_div_real hnum.continuousOn hden fun x hx => ?_
    have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
    positivity
  have hz0 : ∀ μ ν : Fin 4, ContinuousOn (fun x => ζ x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hC2 μ ν).continuousOn
  have hz1 : ∀ μ ν σ : Fin 4,
      ContinuousOn (fun x => partialDerivWithin SelfSimilarDoubleCone (fun y => ζ y μ ν) σ x)
        SelfSimilarDoubleCone :=
    fun μ ν σ => continuousOn_partialDerivWithin_of_contDiffOn (hC2 μ ν)
      (by norm_num) σ
  have hz2 : ∀ μ ν σ τ : Fin 4,
      ContinuousOn
        (fun x => partialDerivWithin SelfSimilarDoubleCone
          (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => ζ y μ ν) σ z) τ x)
        SelfSimilarDoubleCone :=
    fun μ ν σ τ => continuousOn_partialDerivWithin_second_of_contDiffOn (hC2 μ ν)
      σ τ
  have hpre_fg : ∀ δ a b : Fin 4,
      ContinuousOn (fun x => preChristoffelWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x δ a b)
        SelfSimilarDoubleCone :=
    fun δ a b => continuousOn_const.mul (((hfg1 δ b a).add (hfg1 δ a b)).sub (hfg1 a b δ))
  have hpre_z : ∀ δ a b : Fin 4,
      ContinuousOn (fun x => preChristoffelWithin SelfSimilarDoubleCone ζ x δ a b)
        SelfSimilarDoubleCone :=
    fun δ a b => continuousOn_const.mul (((hz1 δ b a).add (hz1 δ a b)).sub (hz1 a b δ))
  have hdpre_fg : ∀ δ a b σ : Fin 4,
      ContinuousOn (fun x => dPreChristoffelWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x δ a b σ)
        SelfSimilarDoubleCone :=
    fun δ a b σ => continuousOn_const.mul (((hfg2 δ b a σ).add (hfg2 δ a b σ)).sub (hfg2 a b δ σ))
  have hdpre_z : ∀ δ a b σ : Fin 4,
      ContinuousOn (fun x => dPreChristoffelWithin SelfSimilarDoubleCone ζ x δ a b σ)
        SelfSimilarDoubleCone :=
    fun δ a b σ => continuousOn_const.mul (((hz2 δ b a σ).add (hz2 δ a b σ)).sub (hz2 a b δ σ))
  have hbilin : ∀ (P Q : Spacetime4 → MetricTensor4),
      (∀ μ ν, ContinuousOn (fun x => P x μ ν) SelfSimilarDoubleCone) →
      (∀ μ ν σ, ContinuousOn (fun x => partialDerivWithin SelfSimilarDoubleCone (fun y => P y μ ν) σ x)
        SelfSimilarDoubleCone) →
      (∀ δ a b, ContinuousOn (fun x => preChristoffelWithin SelfSimilarDoubleCone P x δ a b)
        SelfSimilarDoubleCone) →
      (∀ δ a b, ContinuousOn (fun x => preChristoffelWithin SelfSimilarDoubleCone Q x δ a b)
        SelfSimilarDoubleCone) →
      (∀ δ a b σ, ContinuousOn (fun x => dPreChristoffelWithin SelfSimilarDoubleCone Q x δ a b σ)
        SelfSimilarDoubleCone) →
      ContinuousOn (fun x => quadraticRicciBilinWithin SelfSimilarDoubleCone P Q x α β)
        SelfSimilarDoubleCone := by
    intro P Q hP0 hP1 hPpre hQpre hQdpre
    simp only [quadraticRicciBilinWithin, Matrix.of_apply]
    refine continuousOn_finsetSum Finset.univ fun γ _ => ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum Finset.univ fun δ _ => ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
      · exact ((continuousOn_const.mul (hP0 γ δ)).mul continuousOn_const).neg.mul
          ((hQdpre δ α β γ).sub (hQdpre δ α γ β))
      · exact ((continuousOn_const.mul (hP1 γ δ γ)).mul continuousOn_const).mul (hQpre δ α β)
      · exact ((continuousOn_const.mul (hP1 γ δ β)).mul continuousOn_const).mul (hQpre δ α γ)
    · refine continuousOn_finsetSum Finset.univ fun ρ _ => ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.mul (hPpre γ γ ρ)).mul (continuousOn_const.mul (hQpre ρ α β))
      · exact (continuousOn_const.mul (hPpre γ β ρ)).mul (continuousOn_const.mul (hQpre ρ α γ))
  unfold quadraticRicciSymWithin
  simp only [Matrix.add_apply]
  exact (hbilin _ _ hfg0 hfg1 hpre_fg hpre_z hdpre_z).add
    (hbilin _ _ hz0 hz1 hpre_z hpre_fg hdpre_fg)

private theorem contOnCube_bilinearEval {R : Spacetime4 → MetricTensor4}
    (hR : ∀ α β : Fin 4, ContinuousOn (fun x => R x α β) SelfSimilarDoubleCone)
    {v w : Spacetime4 → Spacetime4}
    (hv : ∀ α : Fin 4, ContOnCube (fun s u φ => v (unitRadiusEmbed s u φ) α))
    (hw : ∀ α : Fin 4, ContOnCube (fun s u φ => w (unitRadiusEmbed s u φ) α)) :
    ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ
      bilinearEval (R x) (v x) (w x)) := by
  have hrew : (fun s u φ =>
      let x := unitRadiusEmbed s u φ
      bilinearEval (R x) (v x) (w x)) =
      fun s u φ =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          v (unitRadiusEmbed s u φ) μ * R (unitRadiusEmbed s u φ) μ ν *
            w (unitRadiusEmbed s u φ) ν := by
    funext s u φ; rfl
  rw [hrew]
  unfold ContOnCube
  refine continuousOn_finsetSum Finset.univ fun μ _ =>
    continuousOn_finsetSum Finset.univ fun ν _ => ?_
  exact ((hv μ).mul (ContOnCube.embed (hR μ ν))).mul (hw ν)

theorem integral_sphereAvg_add {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) :
    (∫ s in (-1 : ℝ)..1, sphereAvg F s) + (∫ s in (-1 : ℝ)..1, sphereAvg G s) =
      ∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => F s u φ + G s u φ) s := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_of_continuousOn_Icc hle hF.continuousOn_sphereAvg)
    (intervalIntegrable_of_continuousOn_Icc hle hG.continuousOn_sphereAvg)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hle] at hs
  exact (hF.sphereAvg_add hG hs).symm

theorem integral_sphereAvg_sub {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) :
    (∫ s in (-1 : ℝ)..1, sphereAvg F s) - (∫ s in (-1 : ℝ)..1, sphereAvg G s) =
      ∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => F s u φ - G s u φ) s := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_of_continuousOn_Icc hle hF.continuousOn_sphereAvg)
    (intervalIntegrable_of_continuousOn_Icc hle hG.continuousOn_sphereAvg)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hle] at hs
  exact (hF.sphereAvg_sub hG hs).symm

private theorem polarAdjointMIBP_sub_axialLambdaIBP_abstract
    (f00 f01 f11 fTr fTF g13 g23 : ℝ → ℝ → ℝ → ℝ)
    (hF00 : ContOnCube f00) (hF01 : ContOnCube f01) (hF11 : ContOnCube f11)
    (hFTr : ContOnCube fTr) (hFTF : ContOnCube fTF)
    (hG13 : ContOnCube g13) (hG23 : ContOnCube g23) :
    let bulkFn (s u φ : ℝ) : ℝ :=
      ((-(3 * s ^ 2 - 5) / 16 + (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * legendreP2 u +
          ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * legendreP4 u) * f00 s u φ +
        (s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8 + (-5 * s * (5 * s ^ 2 - 1) / 7) * legendreP2 u +
          (s * (5 * s ^ 2 + 6) / 70) * legendreP4 u) * f01 s u φ +
        (-(3 * s ^ 2 - 13) / 16 + (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * legendreP2 u +
          (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * legendreP4 u) * f11 s u φ +
        (3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16 + (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * legendreP2 u +
          (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * legendreP4 u) * fTr s u φ +
        ((5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ) +
          ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) * fTF s u φ) -
      (legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) * g13 s u φ) +
        ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 * g23 s u φ))
    let bdFn (s u φ : ℝ) : ℝ :=
      ((5 / 21 : ℝ) * legendreP2 u - (33 / 560 : ℝ) * legendreP4 u) * fTr s u φ +
      ((-5 / 42 : ℝ) * (-3 / 2 : ℝ) + (11 / 1680 : ℝ) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) * fTF s u φ +
      (5 / 48 : ℝ) * 3 * g23 s u φ
    let r00 (s u : ℝ) := azimuthalAvg (fun φ => f00 s u φ)
    let r01 (s u : ℝ) := azimuthalAvg (fun φ => f01 s u φ)
    let r11 (s u : ℝ) := azimuthalAvg (fun φ => f11 s u φ)
    let rTr (s u : ℝ) := azimuthalAvg (fun φ => fTr s u φ)
    let rTF (s u : ℝ) := azimuthalAvg (fun φ => fTF s u φ)
    let pairTerm (wb wbd pr : ℝ → ℝ) : ℝ :=
      (∫ s in (-1 : ℝ)..1, wb s * pr s) + (wbd 1 * pr 1 - wbd (-1) * pr (-1))
    let mVal :=
      (pairTerm (fun s => -(3 * s ^ 2 - 5) / 16) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r00 s u) +
       pairTerm (fun s => s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r01 s u) +
       pairTerm (fun s => -(3 * s ^ 2 - 13) / 16) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r11 s u) +
       pairTerm (fun s => 3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, rTr s u)) +
      (pairTerm (fun s => -5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r00 s u * legendreP2 u) +
       pairTerm (fun s => -5 * s * (5 * s ^ 2 - 1) / 7) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r01 s u * legendreP2 u) +
       pairTerm (fun s => -5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r11 s u * legendreP2 u) +
       pairTerm (fun s => 5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) (fun s => 5 * s / 21) (fun s => ∫ u in (-1 : ℝ)..1, rTr s u * legendreP2 u) +
       pairTerm (fun s => 5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) (fun s => -5 * s / 42) (fun s => ∫ u in (-1 : ℝ)..1, (-3 / 2 : ℝ) * rTF s u)) +
      (pairTerm (fun s => (10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r00 s u * legendreP4 u) +
       pairTerm (fun s => s * (5 * s ^ 2 + 6) / 70) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r01 s u * legendreP4 u) +
       pairTerm (fun s => -(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) (fun _ => 0) (fun s => ∫ u in (-1 : ℝ)..1, r11 s u * legendreP4 u) +
       pairTerm (fun s => -3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) (fun s => -33 * s / 560) (fun s => ∫ u in (-1 : ℝ)..1, rTr s u * legendreP4 u) +
       pairTerm (fun s => (60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) (fun s => 11 * s / 1680) (fun s => ∫ u in (-1 : ℝ)..1, (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * rTF s u))
    let r13Proj (s : ℝ) : ℝ := (5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1, (-3 * u) * azimuthalAvg (fun φ => g13 s u φ)
    let r23Proj (s : ℝ) : ℝ := (5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1, (3 : ℝ) * azimuthalAvg (fun φ => g23 s u φ)
    let lVal :=
      (∫ s in (-1 : ℝ)..1, (legendreP2 s * r13Proj s + ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * r23Proj s)) -
      (r23Proj 1 + r23Proj (-1))
    ContOnCube bulkFn ∧ ContOnCube bdFn ∧
      mVal - lVal = (∫ s in (-1 : ℝ)..1, sphereAvg bulkFn s) + sphereAvg bdFn 1 + sphereAvg bdFn (-1) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hFC13 : ContOnCube (fun s u φ => (5 / 12 : ℝ) * (-3 * u) * g13 s u φ) :=
    ((ContOnCube.const (5 / 12 : ℝ)).mul ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul hG13
  have hFC23 : ContOnCube (fun s u φ => (5 / 48 : ℝ) * 3 * g23 s u φ) :=
    ((ContOnCube.const (5 / 48 : ℝ)).mul (ContOnCube.const 3)).mul hG23
  have hw_all : ∀ (w : ℝ → ℝ → ℝ) {G : ℝ → ℝ → ℝ → ℝ},
      Continuous (fun p : (ℝ × ℝ) × ℝ => w p.1.1 p.1.2) → ContOnCube G →
      ContOnCube (fun s u φ => w s u * G s u φ) :=
    fun _ {_} hw hG => hw.continuousOn.mul hG
  have hc1 := hw_all (fun s _ => -(3 * s ^ 2 - 5) / 16) (by fun_prop) hF00
  have hc2 := hw_all (fun s _ => s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8) (by fun_prop) hF01
  have hc3 := hw_all (fun s _ => -(3 * s ^ 2 - 13) / 16) (by fun_prop) hF11
  have hc4 := hw_all (fun s _ => 3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16) (by fun_prop) hFTr
  have hc5 := hw_all (fun s u => (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * legendreP2 u)
    (by unfold legendreP2; fun_prop) hF00
  have hc6 := hw_all (fun s u => (-5 * s * (5 * s ^ 2 - 1) / 7) * legendreP2 u)
    (by unfold legendreP2; fun_prop) hF01
  have hc7 := hw_all (fun s u => (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * legendreP2 u)
    (by unfold legendreP2; fun_prop) hF11
  have hc8 := hw_all (fun s u => (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * legendreP2 u)
    (by unfold legendreP2; fun_prop) hFTr
  have hc9 := hw_all (fun s _ => (5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ))
    (by fun_prop) hFTF
  have hc10 := hw_all (fun s u => ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * legendreP4 u)
    (by unfold legendreP4; fun_prop) hF00
  have hc11 := hw_all (fun s u => (s * (5 * s ^ 2 + 6) / 70) * legendreP4 u)
    (by unfold legendreP4; fun_prop) hF01
  have hc12 := hw_all (fun s u => (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * legendreP4 u)
    (by unfold legendreP4; fun_prop) hF11
  have hc13 := hw_all (fun s u => (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * legendreP4 u)
    (by unfold legendreP4; fun_prop) hFTr
  have hc14 := hw_all (fun s u => ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * ((-15 / 4 : ℝ) * (7 * u ^ 2 - 1)))
    (by fun_prop) hFTF
  have hcL1 := hw_all (fun s _ => legendreP2 s) (by unfold legendreP2; fun_prop) hFC13
  have hcL2 := hw_all (fun s _ => (9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s)
    (by unfold legendreP2; fun_prop) hFC23
  have hcb1 := hw_all (fun _ u => (5 / 21 : ℝ) * legendreP2 u)
    (by unfold legendreP2; fun_prop) hFTr
  have hcb2 := hw_all (fun _ _ => (-5 / 42 : ℝ) * (-3 / 2 : ℝ)) (by fun_prop) hFTF
  have hcb3 := hw_all (fun _ u => (-33 / 560 : ℝ) * legendreP4 u)
    (by unfold legendreP4; fun_prop) hFTr
  have hcb4 := hw_all (fun _ u => (11 / 1680 : ℝ) * ((-15 / 4 : ℝ) * (7 * u ^ 2 - 1)))
    (by fun_prop) hFTF
  dsimp only []
  refine ⟨?_, ?_, ?_⟩
  · have hm := (((((((((((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6).add hc7).add hc8).add hc9).add
      hc10).add hc11).add hc12).add hc13).add hc14).sub (hcL1.add hcL2)
    exact hm.congr fun ⟨⟨s, u⟩, φ⟩ _ => by dsimp only []; ring
  · have hb := (((hcb1.add hcb2).add hcb3).add hcb4).add hFC23
    exact hb.congr fun ⟨⟨s, u⟩, φ⟩ _ => by dsimp only []; ring
  · have h_s_u_r : ∀ {G : ℝ → ℝ → ℝ → ℝ} (wb wu : ℝ → ℝ),
        (∫ s in (-1 : ℝ)..1, wb s * (∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => G s u φ) * wu u)) =
        (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (wb s * wu u) * G s u φ) s) := by
      intro G wb wu
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold sphereAvg
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      rw [intervalIntegral.integral_const_mul]
      ring
    have h_s_u_l : ∀ {G : ℝ → ℝ → ℝ → ℝ} (wb wu : ℝ → ℝ),
        (∫ s in (-1 : ℝ)..1, wb s * (∫ u in (-1 : ℝ)..1, wu u * azimuthalAvg (fun φ => G s u φ))) =
        (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (wb s * wu u) * G s u φ) s) := by
      intro G wb wu
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold sphereAvg
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      rw [intervalIntegral.integral_const_mul]
      ring
    have h_s_1 : ∀ {G : ℝ → ℝ → ℝ → ℝ} (wb : ℝ → ℝ),
        (∫ s in (-1 : ℝ)..1, wb s * (∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => G s u φ))) =
        (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => wb s * G s u φ) s) := by
      intro G wb
      refine intervalIntegral.integral_congr fun s _ => (sphereAvg_s_mul wb G s).symm
    have h_bd_r : ∀ {G : ℝ → ℝ → ℝ → ℝ} (c : ℝ) (wu : ℝ → ℝ) (s : ℝ),
        c * (∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => G s u φ) * wu u) =
        sphereAvg (fun s u φ => (c * wu u) * G s u φ) s := by
      intro G c wu s
      unfold sphereAvg
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      rw [intervalIntegral.integral_const_mul]
      ring
    have h_bd_l : ∀ {G : ℝ → ℝ → ℝ → ℝ} (c : ℝ) (wu : ℝ → ℝ) (s : ℝ),
        c * (∫ u in (-1 : ℝ)..1, wu u * azimuthalAvg (fun φ => G s u φ)) =
        sphereAvg (fun s u φ => (c * wu u) * G s u φ) s := by
      intro G c wu s
      unfold sphereAvg
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [h_s_1 (fun s => -(3 * s ^ 2 - 5) / 16),
      h_s_1 (fun s => s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8),
      h_s_1 (fun s => -(3 * s ^ 2 - 13) / 16),
      h_s_1 (fun s => 3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16),
      h_s_u_r (fun s => -5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) legendreP2,
      h_s_u_r (fun s => -5 * s * (5 * s ^ 2 - 1) / 7) legendreP2,
      h_s_u_r (fun s => -5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) legendreP2,
      h_s_u_r (fun s => 5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) legendreP2,
      h_s_u_l (fun s => 5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) (fun _ => (-3 / 2 : ℝ)),
      h_s_u_r (fun s => (10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) legendreP4,
      h_s_u_r (fun s => s * (5 * s ^ 2 + 6) / 70) legendreP4,
      h_s_u_r (fun s => -(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) legendreP4,
      h_s_u_r (fun s => -3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) legendreP4,
      h_s_u_l (fun s => (60 * s ^ 4 - 51 * s ^ 2 - 2) / 560)
        (fun u => (-15 / 4 : ℝ) * (7 * u ^ 2 - 1))]
    have hL_int :
        (∫ s in (-1 : ℝ)..1,
          (legendreP2 s *
              ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1, (-3 * u) * azimuthalAvg (fun φ => g13 s u φ)) +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
              ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1, (3 : ℝ) * azimuthalAvg (fun φ => g23 s u φ)))) =
        ∫ s in (-1 : ℝ)..1,
          sphereAvg (fun s u φ =>
            legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) * g13 s u φ) +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 * g23 s u φ)) s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hle] at hs
      have h13s : legendreP2 s *
          ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1, (-3 * u) * azimuthalAvg (fun φ => g13 s u φ)) =
          sphereAvg (fun s u φ => legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) * g13 s u φ)) s := by
        unfold sphereAvg
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold azimuthalAvg
        dsimp only []
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have h23s : ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
          ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1, (3 : ℝ) * azimuthalAvg (fun φ => g23 s u φ)) =
          sphereAvg (fun s u φ =>
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 * g23 s u φ)) s := by
        unfold sphereAvg
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold azimuthalAvg
        dsimp only []
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      rw [h13s, h23s, hcL1.sphereAvg_add hcL2 hs]
    have hL_bd : ∀ s : ℝ,
        ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1, (3 : ℝ) * azimuthalAvg (fun φ => g23 s u φ)) =
        sphereAvg (fun s u φ => (5 / 48 : ℝ) * 3 * g23 s u φ) s := by
      intro s
      unfold sphereAvg
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      dsimp only []
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hL_int, hL_bd 1, hL_bd (-1)]
    have hbulk_sum :
        ((((∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (-(3 * s ^ 2 - 5) / 16) * f00 s u φ) s) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8) * f01 s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (-(3 * s ^ 2 - 13) / 16) * f11 s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16) * fTr s u φ) s)) +
        (((((∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * legendreP2 u) * f00 s u φ) s) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((-5 * s * (5 * s ^ 2 - 1) / 7) * legendreP2 u) * f01 s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * legendreP2 u) * f11 s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * legendreP2 u) * fTr s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ)) * fTF s u φ) s)) +
        (((((∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * legendreP4 u) * f00 s u φ) s) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((s * (5 * s ^ 2 + 6) / 70) * legendreP4 u) * f01 s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * legendreP4 u) * f11 s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => ((-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * legendreP4 u) * fTr s u φ) s)) +
          (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => (((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * ((-15 / 4 : ℝ) * (7 * u ^ 2 - 1))) * fTF s u φ) s)) -
        (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ =>
            legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) * g13 s u φ) +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 * g23 s u φ)) s) =
        ∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ =>
          ((-(3 * s ^ 2 - 5) / 16 + (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * legendreP2 u +
              ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * legendreP4 u) * f00 s u φ +
            (s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8 + (-5 * s * (5 * s ^ 2 - 1) / 7) * legendreP2 u +
              (s * (5 * s ^ 2 + 6) / 70) * legendreP4 u) * f01 s u φ +
            (-(3 * s ^ 2 - 13) / 16 + (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * legendreP2 u +
              (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * legendreP4 u) * f11 s u φ +
            (3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16 + (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * legendreP2 u +
              (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * legendreP4 u) * fTr s u φ +
            ((5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ) +
              ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) * fTF s u φ) -
          (legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) * g13 s u φ) +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 * g23 s u φ))) s := by
      rw [integral_sphereAvg_add hc1 hc2,
        integral_sphereAvg_add (hc1.add hc2) hc3,
        integral_sphereAvg_add ((hc1.add hc2).add hc3) hc4,
        integral_sphereAvg_add hc5 hc6,
        integral_sphereAvg_add (hc5.add hc6) hc7,
        integral_sphereAvg_add ((hc5.add hc6).add hc7) hc8,
        integral_sphereAvg_add (((hc5.add hc6).add hc7).add hc8) hc9,
        integral_sphereAvg_add hc10 hc11,
        integral_sphereAvg_add (hc10.add hc11) hc12,
        integral_sphereAvg_add ((hc10.add hc11).add hc12) hc13,
        integral_sphereAvg_add (((hc10.add hc11).add hc12).add hc13) hc14,
        integral_sphereAvg_add (((hc1.add hc2).add hc3).add hc4)
          ((((hc5.add hc6).add hc7).add hc8).add hc9),
        integral_sphereAvg_add
          ((((hc1.add hc2).add hc3).add hc4).add ((((hc5.add hc6).add hc7).add hc8).add hc9))
          ((((hc10.add hc11).add hc12).add hc13).add hc14),
        integral_sphereAvg_sub
          (((((hc1.add hc2).add hc3).add hc4).add ((((hc5.add hc6).add hc7).add hc8).add hc9)).add
            ((((hc10.add hc11).add hc12).add hc13).add hc14))
          (hcL1.add hcL2)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold sphereAvg
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp only []
      ring
    have hbd_sum : ∀ {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1),
        (5 / 21 : ℝ) * (∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => fTr s u φ) * legendreP2 u) +
        (-5 / 42 : ℝ) * (∫ u in (-1 : ℝ)..1, (-3 / 2 : ℝ) * azimuthalAvg (fun φ => fTF s u φ)) +
        (-33 / 560 : ℝ) * (∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => fTr s u φ) * legendreP4 u) +
        (11 / 1680 : ℝ) * (∫ u in (-1 : ℝ)..1, (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * azimuthalAvg (fun φ => fTF s u φ)) +
        sphereAvg (fun s u φ => (5 / 48 : ℝ) * 3 * g23 s u φ) s =
        sphereAvg (fun s u φ =>
          ((5 / 21 : ℝ) * legendreP2 u - (33 / 560 : ℝ) * legendreP4 u) * fTr s u φ +
          ((-5 / 42 : ℝ) * (-3 / 2 : ℝ) + (11 / 1680 : ℝ) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) * fTF s u φ +
          (5 / 48 : ℝ) * 3 * g23 s u φ) s := by
      intro s hs
      rw [h_bd_r (5 / 21 : ℝ) legendreP2 s,
        h_bd_l (-5 / 42 : ℝ) (fun _ => (-3 / 2 : ℝ)) s,
        h_bd_r (-33 / 560 : ℝ) legendreP4 s,
        h_bd_l (11 / 1680 : ℝ) (fun u => (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)) s,
        ← hcb1.sphereAvg_add hcb2 hs,
        ← (hcb1.add hcb2).sphereAvg_add hcb3 hs,
        ← ((hcb1.add hcb2).add hcb3).sphereAvg_add hcb4 hs,
        ← (((hcb1.add hcb2).add hcb3).add hcb4).sphereAvg_add hFC23 hs]
      unfold sphereAvg
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold azimuthalAvg
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp only []
      ring
    have h1s := hbd_sum h1_mem
    have hm1s := hbd_sum hm1_mem
    linarith [hbulk_sum, h1s, hm1s]

theorem polarAdjointMIBP_sub_axialLambdaIBP_eq
    {Rlin Rcross : Spacetime4 → MetricTensor4}
    (hRlin : ∀ α β : Fin 4, ContinuousOn (fun x => Rlin x α β) SelfSimilarDoubleCone)
    (hRcross : ∀ α β : Fin 4, ContinuousOn (fun x => Rcross x α β) SelfSimilarDoubleCone) :
    ContOnCube (polarBulkDiffFn Rlin Rcross) ∧
    ContOnCube (polarBdTermFn Rlin Rcross) ∧
    polarAdjointMIBP Rlin - axialLambdaIBP Rcross =
      (∫ s in (-1 : ℝ)..1, sphereAvg (polarBulkDiffFn Rlin Rcross) s) +
        sphereAvg (polarBdTermFn Rlin Rcross) 1 +
        sphereAvg (polarBdTermFn Rlin Rcross) (-1) := by
  have hv_et : ∀ α : Fin 4, ContOnCube (fun s u φ => (![1, 0, 0, 0] : Spacetime4) α) := by
    intro α; fin_cases α <;> dsimp <;> exact ContOnCube.const _
  have hv_er : ∀ α : Fin 4, ContOnCube (fun s u φ =>
      (![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3] : Spacetime4) α) := by
    intro α; fin_cases α
    · exact ContOnCube.const 0
    · exact ContOnCube.y1
    · exact ContOnCube.y2
    · exact ContOnCube.u
  have hv_du : ∀ α : Fin 4, ContOnCube (fun s u φ =>
      (![0, -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 1,
        -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 2,
        1 - unitRadiusEmbed s u φ 3 ^ 2] : Spacetime4) α) := by
    intro α; fin_cases α
    · exact ContOnCube.const 0
    · exact ContOnCube.u.neg.mul ContOnCube.y1
    · exact ContOnCube.u.neg.mul ContOnCube.y2
    · exact (ContOnCube.const 1).sub (ContOnCube.u.pow 2)
  have hv_eph : ∀ α : Fin 4, ContOnCube (fun s u φ =>
      azimuthalKillingVec (unitRadiusEmbed s u φ) α) := by
    intro α; fin_cases α
    · exact ContOnCube.const 0
    · exact ContOnCube.y2.neg
    · exact ContOnCube.y1
    · exact ContOnCube.const 0
  have hF00 : ContOnCube (fun s u φ =>
      bilinearEval (Rlin (unitRadiusEmbed s u φ)) ![1, 0, 0, 0] ![1, 0, 0, 0]) :=
    contOnCube_bilinearEval hRlin (v := fun _ => ![1, 0, 0, 0]) (w := fun _ => ![1, 0, 0, 0]) hv_et hv_et
  have hF01 : ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ; bilinearEval (Rlin x) ![1, 0, 0, 0] ![0, x 1, x 2, x 3]) :=
    contOnCube_bilinearEval hRlin (v := fun _ => ![1, 0, 0, 0]) (w := fun x => ![0, x 1, x 2, x 3]) hv_et hv_er
  have hF11 : ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ; bilinearEval (Rlin x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3]) :=
    contOnCube_bilinearEval hRlin (v := fun x => ![0, x 1, x 2, x 3]) (w := fun x => ![0, x 1, x 2, x 3]) hv_er hv_er
  have hFTr : ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ
      (Rlin x 1 1 + Rlin x 2 2 + Rlin x 3 3) -
        bilinearEval (Rlin x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3]) :=
    (((ContOnCube.embed (hRlin 1 1)).add (ContOnCube.embed (hRlin 2 2))).add
      (ContOnCube.embed (hRlin 3 3))).sub hF11
  have hFTF : ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ
      let duScaled : Spacetime4 := ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
      bilinearEval (Rlin x) duScaled duScaled -
        bilinearEval (Rlin x) (azimuthalKillingVec x) (azimuthalKillingVec x)) :=
    (contOnCube_bilinearEval hRlin
      (v := fun x => ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2])
      (w := fun x => ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]) hv_du hv_du).sub
      (contOnCube_bilinearEval hRlin (v := azimuthalKillingVec) (w := azimuthalKillingVec) hv_eph hv_eph)
  have hG13 : ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ
      bilinearEval (Rcross x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x)) :=
    contOnCube_bilinearEval hRcross (v := fun x => ![0, x 1, x 2, x 3]) (w := azimuthalKillingVec) hv_er hv_eph
  have hG23 : ContOnCube (fun s u φ =>
      let x := unitRadiusEmbed s u φ
      bilinearEval (Rcross x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] (azimuthalKillingVec x)) :=
    contOnCube_bilinearEval hRcross
      (v := fun x => ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]) (w := azimuthalKillingVec) hv_du hv_eph
  exact polarAdjointMIBP_sub_axialLambdaIBP_abstract _ _ _ _ _ _ _
    hF00 hF01 hF11 hFTr hFTF hG13 hG23

/-- **Second Full 4D Multivariable Integration-by-Parts Identity (`polarAdjointMIBP`)**. -/
theorem polarAdjointMIBP_linearizedRicciWithin_eq
    (ζ : Spacetime4 → MetricTensor4)
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => ζ x μ ν) SelfSimilarDoubleCone)
    (hsym : ∀ x ∈ SelfSimilarDoubleCone, (ζ x).IsSymm)
    (hhom : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec ζ x = (2 : ℝ) • ζ x) :
    polarAdjointMIBP (linearizedRicciWithin SelfSimilarDoubleCone ζ) =
      axialLambdaIBP
        (quadraticRicciSymWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave ζ) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  let Rlin := linearizedRicciWithin SelfSimilarDoubleCone ζ
  let Rcross := quadraticRicciSymWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave ζ
  have hRlin_cont : ∀ α β : Fin 4, ContinuousOn (fun x => Rlin x α β) SelfSimilarDoubleCone :=
    fun α β => continuousOn_linearizedRicciWithin hC2 α β
  have hRcross_cont : ∀ α β : Fin 4, ContinuousOn (fun x => Rcross x α β) SelfSimilarDoubleCone :=
    fun α β => continuousOn_quadraticRicciSymWithin_fg hC2 α β
  obtain ⟨hL_bulk, hF_bd, hcomb⟩ := polarAdjointMIBP_sub_axialLambdaIBP_eq hRlin_cont hRcross_cont
  suffices hdiff : polarAdjointMIBP Rlin - axialLambdaIBP Rcross = 0 by linarith
  rw [hcomb]
  obtain ⟨PrimC, hPrimC⟩ : ∃ c : ConeJet1 ζ, c = evalTableConeJet1 hC2 primSTable := ⟨_, rfl⟩
  obtain ⟨PhiBulkC, hPhiBulkC⟩ : ∃ c : ConeJet1 ζ, c = evalTableConeJet1 hC2 phiBulkTable := ⟨_, rfl⟩
  obtain ⟨PsiBulkC, hPsiBulkC⟩ : ∃ c : ConeJet1 ζ, c = evalTableConeJet1 hC2 psiBulkTable := ⟨_, rfl⟩
  obtain ⟨PhiBdC, hPhiBdC⟩ : ∃ c : ConeJet1 ζ, c = evalTableConeJet1 hC2 phiBdTable := ⟨_, rfl⟩
  obtain ⟨PsiBdC, hPsiBdC⟩ : ∃ c : ConeJet1 ζ, c = evalTableConeJet1 hC2 psiBdTable := ⟨_, rfl⟩
  obtain ⟨qConeT, hqConeT⟩ : ∃ t, t = qConeTable := ⟨_, rfl⟩
  let A_ds : ℝ → ℝ → ℝ → ℝ := fun s u φ => dsPJ (PrimC.pj (unitRadiusEmbed s u φ))
  let P_val : ℝ → ℝ → ℝ → ℝ := fun s u φ => (PrimC.pj (unitRadiusEmbed s u φ)).val
  have hA_ds : ContOnCube A_ds := ContOnCube.embed (PrimC.contOn_d 0)
  have hP_val : ContOnCube P_val := ContOnCube.embed PrimC.contOn
  have hbulk_div : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      sphereAvg (polarBulkDiffFn Rlin Rcross) s = sphereAvg A_ds s := by
    refine sphereAvg_eq_of_divergence hL_bulk hA_ds PhiBulkC PsiBulkC
      (fun s _ φ => by rw [hPhiBulkC]; exact phiBulkTable_at_one s φ hC2)
      (fun s _ φ => by rw [hPhiBulkC]; exact phiBulkTable_at_neg_one s φ hC2) ?_
    intro s hs u hu φ
    have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    let x := unitRadiusEmbed s u φ
    have hx_int : x ∈ SelfSimilarDoubleConeInterior :=
      unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs huIcc φ
    have hx_cone : x ∈ SelfSimilarDoubleCone := selfSimilarDoubleConeInterior_subset hx_int
    have h0 : x 0 = s := rfl
    have h3 : x 3 = u := rfl
    have hRlin_jet : ∀ α β, Rlin x α β = linRicJet (jetD2Within ζ x) α β :=
      linearizedRicciWithin_eq_linRicJet_on_interior hC2 hx_int
    have hRcross_jet : ∀ α β, Rcross x α β =
        quadRicCrossFGJet s (x 1) (x 2) u (jetHWithin ζ x) (jetD1Within ζ x) (jetD2Within ζ x) α β :=
      quadraticRicciSymWithin_fg_unitRadius ζ hsIcc huIcc φ
    have hbil_eq : ∀ (M : MetricTensor4) (N : Fin 4 → Fin 4 → ℝ) (v w : Spacetime4),
        (∀ α β, M α β = N α β) → bilinearEval M v w = bilJet N v w := by
      intro M N v w hMN
      unfold bilinearEval bilJet
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hMN μ ν]
    have hvec_et : (![1, 0, 0, 0] : Spacetime4) = etJet := by ext i; fin_cases i <;> rfl
    have hvec_er : (![0, x 1, x 2, x 3] : Spacetime4) = erJet (x 1) (x 2) u := by
      ext i; fin_cases i <;> rfl
    have hvec_du : (![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] : Spacetime4) = duSJet (x 1) (x 2) u := by
      ext i; fin_cases i <;> rfl
    have hvec_eph : azimuthalKillingVec x = ephJet (x 1) (x 2) := by ext i; fin_cases i <;> rfl
    have heul1 : ∀ μ ν, s * jetD1Within ζ x μ ν 0 + x 1 * jetD1Within ζ x μ ν 1 +
        x 2 * jetD1Within ζ x μ ν 2 + u * jetD1Within ζ x μ ν 3 = 0 := by
      intro μ ν
      have h := euler_first_order_on_interior hhom hx_int μ ν
      simp only [Fin.sum_univ_four] at h
      unfold jetD1Within
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ 0 hx_int,
        partialDerivWithin_eq_partialDeriv_on_interior _ 1 hx_int,
        partialDerivWithin_eq_partialDeriv_on_interior _ 2 hx_int,
        partialDerivWithin_eq_partialDeriv_on_interior _ 3 hx_int]
      rw [h0, h3] at h; linarith
    have heul2 : ∀ μ ν α, jetD1Within ζ x μ ν α + s * jetD2Within ζ x μ ν 0 α +
        x 1 * jetD2Within ζ x μ ν 1 α + x 2 * jetD2Within ζ x μ ν 2 α +
        u * jetD2Within ζ x μ ν 3 α = 0 := by
      intro μ ν α
      have h := euler_second_order_on_interior hC2 hhom hx_int μ ν α
      simp only [Fin.sum_univ_four] at h
      have hc : ∀ β, partialDeriv (fun z => partialDeriv (fun y => ζ y μ ν) α z) β x =
          jetD2Within ζ x μ ν β α := by
        intro β
        rw [← jetD2Within_comm_on_interior hC2 hx_int μ ν α β]
        unfold jetD2Within
        exact (partialDerivWithin_second_eq_on_interior _ α β hx_int).symm
      rw [hc 0, hc 1, hc 2, hc 3] at h
      unfold jetD1Within
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ α hx_int]
      rw [h0, h3] at h; linarith
    have hrem := bulkRemJet_eq_zero s (x 1) (x 2) u
      (jetHWithin ζ x) (jetD1Within ζ x) (jetD2Within ζ x)
      (jetHWithin_symm hsym hx_cone)
      (jetD1Within_symm_on_interior hsym hx_int)
      (jetD2Within_symm_on_interior hsym hx_int)
      (jetD2Within_comm_on_interior hC2 hx_int)
      (sphere_rel_unitRadiusEmbed s huIcc φ)
      heul1 heul2
    dsimp only [A_ds]
    rw [hPrimC, hPhiBulkC, hPsiBulkC,
      evalTableConeJet1_pj hC2 primSTable x,
      evalTableConeJet1_pj hC2 phiBulkTable x,
      evalTableConeJet1_pj hC2 psiBulkTable x]
    simp only [h0, h3]
    unfold bulkRemJet bulkDiffJet at hrem
    unfold polarBulkDiffFn
    dsimp only [x] at *
    rw [hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rcross x) _ _ _ hRcross_jet,
      hbil_eq (Rcross x) _ _ _ hRcross_jet,
      hRlin_jet 1 1, hRlin_jet 2 2, hRlin_jet 3 3,
      hvec_et, hvec_er, hvec_du, hvec_eph]
    linarith [hrem]
  have hint_eq :
      (∫ s in (-1 : ℝ)..1, sphereAvg (polarBulkDiffFn Rlin Rcross) s) =
        sphereAvg P_val 1 - sphereAvg P_val (-1) := by
    have hcongr : (∫ s in (-1 : ℝ)..1, sphereAvg (polarBulkDiffFn Rlin Rcross) s) =
        ∫ s in (-1 : ℝ)..1, sphereAvg A_ds s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hle] at hs
      exact hbulk_div s hs
    rw [hcongr, hA_ds.integral_sphereAvg_swap]
    have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hftc : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        azimuthalAvg (fun φ => ∫ s in (-1 : ℝ)..1, A_ds s u φ) =
          azimuthalAvg (fun φ => P_val 1 u φ) - azimuthalAvg (fun φ => P_val (-1) u φ) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hphi : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          (∫ s in (-1 : ℝ)..1, A_ds s u φ) = P_val 1 u φ - P_val (-1) u φ := by
        intro φ hφ
        rw [Set.uIcc_of_le hle_phi] at hφ
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hP_val.continuousOn_s hu hφ)
          (fun s hs => PrimC.hasDerivAt_s hs hu φ)
          (intervalIntegrable_of_continuousOn_Icc hle (hA_ds.continuousOn_s hu hφ))
      unfold azimuthalAvg
      rw [intervalIntegral.integral_congr hphi,
        intervalIntegral.integral_sub
          (intervalIntegrable_of_continuousOn_Icc hle_phi (hP_val.continuousOn_phi h1_mem hu))
          (intervalIntegrable_of_continuousOn_Icc hle_phi (hP_val.continuousOn_phi hm1_mem hu))]
      ring
    have hftc' : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        azimuthalAvg (fun φ => ∫ s in (-1 : ℝ)..1, A_ds s u φ) =
          azimuthalAvg (fun φ => P_val 1 u φ - P_val (-1) u φ) := by
      intro u hu
      rw [hftc u hu]
      rw [Set.uIcc_of_le hle] at hu
      unfold azimuthalAvg
      dsimp only []
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_of_continuousOn_Icc hle_phi (hP_val.continuousOn_phi h1_mem hu))
        (intervalIntegrable_of_continuousOn_Icc hle_phi (hP_val.continuousOn_phi hm1_mem hu))]
      ring
    rw [intervalIntegral.integral_congr hftc']
    exact (hP_val.fix_s h1_mem).sphereAvg_sub (hP_val.fix_s hm1_mem) h1_mem
  let L_bd : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    s ^ 2 * (s * P_val s u φ + polarBdTermFn Rlin Rcross s u φ)
  let A_cone : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    (s ^ 2 - 1) *
      (let x := unitRadiusEmbed s u φ
       evalTableJet2 qConeT s (x 1) (x 2) u
         (jetHWithin ζ x) (jetD1Within ζ x) (jetD2Within ζ x))
  have hL_bd_cont : ContOnCube L_bd :=
    (ContOnCube.s.pow 2).mul ((ContOnCube.s.mul hP_val).add hF_bd)
  have hA_cone_cont : ContOnCube A_cone :=
    ((ContOnCube.s.pow 2).sub (ContOnCube.const 1)).mul (contOnCube_evalTableJet2 hC2 qConeT)
  have hbd_div : ∀ s ∈ Set.Icc (-1 : ℝ) 1, sphereAvg L_bd s = sphereAvg A_cone s := by
    refine sphereAvg_eq_of_divergence hL_bd_cont hA_cone_cont PhiBdC PsiBdC
      (fun s _ φ => by rw [hPhiBdC]; exact phiBdTable_at_one s φ hC2)
      (fun s _ φ => by rw [hPhiBdC]; exact phiBdTable_at_neg_one s φ hC2) ?_
    intro s hs u hu φ
    have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    let x := unitRadiusEmbed s u φ
    have hx_int : x ∈ SelfSimilarDoubleConeInterior :=
      unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs huIcc φ
    have hx_cone : x ∈ SelfSimilarDoubleCone := selfSimilarDoubleConeInterior_subset hx_int
    have h0 : x 0 = s := rfl
    have h3 : x 3 = u := rfl
    have hRlin_jet : ∀ α β, Rlin x α β = linRicJet (jetD2Within ζ x) α β :=
      linearizedRicciWithin_eq_linRicJet_on_interior hC2 hx_int
    have hRcross_jet : ∀ α β, Rcross x α β =
        quadRicCrossFGJet s (x 1) (x 2) u (jetHWithin ζ x) (jetD1Within ζ x) (jetD2Within ζ x) α β :=
      quadraticRicciSymWithin_fg_unitRadius ζ hsIcc huIcc φ
    have hbil_eq : ∀ (M : MetricTensor4) (N : Fin 4 → Fin 4 → ℝ) (v w : Spacetime4),
        (∀ α β, M α β = N α β) → bilinearEval M v w = bilJet N v w := by
      intro M N v w hMN
      unfold bilinearEval bilJet
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hMN μ ν]
    have hvec_er : (![0, x 1, x 2, x 3] : Spacetime4) = erJet (x 1) (x 2) u := by
      ext i; fin_cases i <;> rfl
    have hvec_du : (![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] : Spacetime4) = duSJet (x 1) (x 2) u := by
      ext i; fin_cases i <;> rfl
    have hvec_eph : azimuthalKillingVec x = ephJet (x 1) (x 2) := by ext i; fin_cases i <;> rfl
    have heul1 : ∀ μ ν, s * jetD1Within ζ x μ ν 0 + x 1 * jetD1Within ζ x μ ν 1 +
        x 2 * jetD1Within ζ x μ ν 2 + u * jetD1Within ζ x μ ν 3 = 0 := by
      intro μ ν
      have h := euler_first_order_on_interior hhom hx_int μ ν
      simp only [Fin.sum_univ_four] at h
      unfold jetD1Within
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ 0 hx_int,
        partialDerivWithin_eq_partialDeriv_on_interior _ 1 hx_int,
        partialDerivWithin_eq_partialDeriv_on_interior _ 2 hx_int,
        partialDerivWithin_eq_partialDeriv_on_interior _ 3 hx_int]
      rw [h0, h3] at h; linarith
    have heul2 : ∀ μ ν α, jetD1Within ζ x μ ν α + s * jetD2Within ζ x μ ν 0 α +
        x 1 * jetD2Within ζ x μ ν 1 α + x 2 * jetD2Within ζ x μ ν 2 α +
        u * jetD2Within ζ x μ ν 3 α = 0 := by
      intro μ ν α
      have h := euler_second_order_on_interior hC2 hhom hx_int μ ν α
      simp only [Fin.sum_univ_four] at h
      have hc : ∀ β, partialDeriv (fun z => partialDeriv (fun y => ζ y μ ν) α z) β x =
          jetD2Within ζ x μ ν β α := by
        intro β
        rw [← jetD2Within_comm_on_interior hC2 hx_int μ ν α β]
        unfold jetD2Within
        exact (partialDerivWithin_second_eq_on_interior _ α β hx_int).symm
      rw [hc 0, hc 1, hc 2, hc 3] at h
      unfold jetD1Within
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ α hx_int]
      rw [h0, h3] at h; linarith
    have hrem := bdRemJet_eq_zero s (x 1) (x 2) u
      (jetHWithin ζ x) (jetD1Within ζ x) (jetD2Within ζ x)
      (jetHWithin_symm hsym hx_cone)
      (jetD1Within_symm_on_interior hsym hx_int)
      (jetD2Within_symm_on_interior hsym hx_int)
      (jetD2Within_comm_on_interior hC2 hx_int)
      (sphere_rel_unitRadiusEmbed s huIcc φ)
      heul1 heul2
    dsimp only [L_bd, A_cone, P_val]
    rw [hqConeT, hPrimC, hPhiBdC, hPsiBdC,
      evalTableConeJet1_pj hC2 primSTable x,
      evalTableConeJet1_pj hC2 phiBdTable x,
      evalTableConeJet1_pj hC2 psiBdTable x]
    simp only [h0, h3]
    unfold bdRemJet bdTermJet at hrem
    unfold polarBdTermFn
    dsimp only [x] at *
    rw [hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rlin x) (linRicJet (jetD2Within ζ x)) _ _ hRlin_jet,
      hbil_eq (Rcross x) _ _ _ hRcross_jet,
      hRlin_jet 1 1, hRlin_jet 2 2, hRlin_jet 3 3,
      hvec_er, hvec_du, hvec_eph]
    linarith [hrem]
  have hbd_1 : sphereAvg P_val 1 + sphereAvg (polarBdTermFn Rlin Rcross) 1 = 0 := by
    have h1 := hbd_div 1 h1_mem
    have hA1 : sphereAvg A_cone 1 = 0 := by
      unfold sphereAvg A_cone azimuthalAvg
      norm_num
    have hL1 : sphereAvg L_bd 1 =
        sphereAvg P_val 1 + sphereAvg (polarBdTermFn Rlin Rcross) 1 := by
      have heq : sphereAvg L_bd 1 =
          sphereAvg (fun s u φ => P_val s u φ + polarBdTermFn Rlin Rcross s u φ) 1 := by
        unfold sphereAvg L_bd azimuthalAvg
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 1
        refine intervalIntegral.integral_congr fun φ _ => ?_
        dsimp only []
        ring
      rw [heq, hP_val.sphereAvg_add hF_bd h1_mem]
    linarith
  have hbd_m1 : -sphereAvg P_val (-1) + sphereAvg (polarBdTermFn Rlin Rcross) (-1) = 0 := by
    have hm1 := hbd_div (-1) hm1_mem
    have hAm1 : sphereAvg A_cone (-1) = 0 := by
      unfold sphereAvg A_cone azimuthalAvg
      norm_num
    have hLm1 : sphereAvg L_bd (-1) =
        sphereAvg (fun s u φ => -P_val s u φ) (-1) + sphereAvg (polarBdTermFn Rlin Rcross) (-1) := by
      have heq : sphereAvg L_bd (-1) =
          sphereAvg (fun s u φ => -P_val s u φ + polarBdTermFn Rlin Rcross s u φ) (-1) := by
        unfold sphereAvg L_bd azimuthalAvg
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 1
        refine intervalIntegral.integral_congr fun φ _ => ?_
        dsimp only []
        ring
      rw [heq, hP_val.neg.sphereAvg_add hF_bd hm1_mem]
    have hneg : sphereAvg (fun s u φ => -P_val s u φ) (-1) = -sphereAvg P_val (-1) := by
      have h := sphereAvg_s_mul (fun _ => (-1 : ℝ)) P_val (-1)
      simpa using h
    linarith
  rw [hint_eq]
  linarith [hbd_1, hbd_m1]

end

end TruthMines.SelfSimilarVacuumTwist
