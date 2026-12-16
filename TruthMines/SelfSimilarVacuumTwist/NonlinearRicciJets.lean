import TruthMines.SelfSimilarVacuumTwist.MultivariableIBP

/-!
# Second 4D Multivariable Integration-by-Parts Identity (`polarAdjointMIBP`) and Third-Order `16 / 33` Evaluation

This module formalizes:
1. The domain-intrinsic quadratic and cubic 4D Ricci operators (`quadraticRicciBilinWithin`,
   `quadraticRicciSymWithin`, `cubicRicciTrilinWithin`, `cubicRicciWithin`) around Minkowski
   spacetime `η` on `U ⊆ ℝ⁴`;
2. Exact 4D third-order evaluations on the Fefferman–Graham axial quadrupole seed wave
   `fgAxialQuadrupoleWave` (`g^(1)_FG`) proving
   `axialLambdaIBP (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave) -
     polarAdjointMIBP (quadraticRicciBilinWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave fgAxialQuadrupoleWave) = 16 / 33`;
3. The second full 4D Cartesian multivariable integration-by-parts theorem
   `polarAdjointMIBP_linearizedRicciWithin_eq`:
   for **every** `C²` symmetric degree-0-homogeneous (`L^W_K ζ = 2 ζ`) `4 × 4` Cartesian metric
   perturbation `ζ : Spacetime4 → MetricTensor4` on `SelfSimilarDoubleCone`—with **zero boundary,
   axisymmetry, parity, harmonic, or gauge conditions**—
   `polarAdjointMIBP (linearizedRicciWithin SelfSimilarDoubleCone ζ) =
     axialLambdaIBP (quadraticRicciSymWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave ζ)`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Domain-Intrinsic Quadratic and Cubic 4D Ricci Operators -/

def preChristoffelWithin (U : Set Spacetime4) (K : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (δ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDerivWithin U (fun y => K y δ β) α x +
      partialDerivWithin U (fun y => K y δ α) β x -
      partialDerivWithin U (fun y => K y α β) δ x)

def dPreChristoffelWithin (U : Set Spacetime4) (K : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (δ α β σ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDerivWithin U (fun z => partialDerivWithin U (fun y => K y δ β) α z) σ x +
      partialDerivWithin U (fun z => partialDerivWithin U (fun y => K y δ α) β z) σ x -
      partialDerivWithin U (fun z => partialDerivWithin U (fun y => K y α β) δ z) σ x)

def quadraticRicciBilinWithin (U : Set Spacetime4)
    (P Q : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun α β =>
    ∑ γ : Fin 4,
      ((∑ δ : Fin 4,
          (-(minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ) *
              (dPreChristoffelWithin U Q x δ α β γ - dPreChristoffelWithin U Q x δ α γ β) -
            (minkowskiMetric γ γ * partialDerivWithin U (fun y => P y γ δ) γ x *
                minkowskiMetric δ δ) *
              preChristoffelWithin U Q x δ α β +
            (minkowskiMetric γ γ * partialDerivWithin U (fun y => P y γ δ) β x *
                minkowskiMetric δ δ) *
              preChristoffelWithin U Q x δ α γ)) +
        ∑ ρ : Fin 4,
          ((minkowskiMetric γ γ * preChristoffelWithin U P x γ γ ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin U Q x ρ α β) -
            (minkowskiMetric γ γ * preChristoffelWithin U P x γ β ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin U Q x ρ α γ)))

def quadraticRicciSymWithin (U : Set Spacetime4)
    (P Q : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  quadraticRicciBilinWithin U P Q x + quadraticRicciBilinWithin U Q P x

def cubicRicciTrilinWithin (U : Set Spacetime4)
    (P Q S : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  let ePQ (γ δ : Fin 4) : ℝ :=
    ∑ μ : Fin 4,
      minkowskiMetric γ γ * P x γ μ * minkowskiMetric μ μ * Q x μ δ * minkowskiMetric δ δ
  let dePQ (γ δ σ : Fin 4) : ℝ :=
    ∑ μ : Fin 4,
      minkowskiMetric γ γ *
        (partialDerivWithin U (fun y => P y γ μ) σ x * Q x μ δ +
          P x γ μ * partialDerivWithin U (fun y => Q y μ δ) σ x) *
        minkowskiMetric μ μ * minkowskiMetric δ δ
  let g2QS (ρ a b : Fin 4) : ℝ :=
    -∑ δ : Fin 4,
      minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ * preChristoffelWithin U S x δ a b
  let g2PQ (γ a b : Fin 4) : ℝ :=
    -∑ δ : Fin 4,
      minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ * preChristoffelWithin U Q x δ a b
  Matrix.of fun α β =>
    ∑ γ : Fin 4,
      ((∑ δ : Fin 4,
          (ePQ γ δ * (dPreChristoffelWithin U S x δ α β γ - dPreChristoffelWithin U S x δ α γ β) +
            dePQ γ δ γ * preChristoffelWithin U S x δ α β -
            dePQ γ δ β * preChristoffelWithin U S x δ α γ)) +
        ∑ ρ : Fin 4,
          ((minkowskiMetric γ γ * preChristoffelWithin U P x γ γ ρ) * g2QS ρ α β -
            (minkowskiMetric γ γ * preChristoffelWithin U P x γ β ρ) * g2QS ρ α γ +
            g2PQ γ γ ρ * (minkowskiMetric ρ ρ * preChristoffelWithin U S x ρ α β) -
            g2PQ γ β ρ * (minkowskiMetric ρ ρ * preChristoffelWithin U S x ρ α γ)))

def cubicRicciWithin (U : Set Spacetime4)
    (K : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  cubicRicciTrilinWithin U K K K x

def preCJet (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) (δ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (D1 δ β α + D1 δ α β - D1 α β δ)

def dPreCJet (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (δ α β σ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (D2 δ β α σ + D2 δ α β σ - D2 α β δ σ)

def etaDiag (γ : Fin 4) : ℝ := fin4Select (-1) 1 1 1 γ

theorem minkowskiMetric_diag_eq_etaDiag (γ : Fin 4) :
    minkowskiMetric γ γ = etaDiag γ := by
  fin_cases γ <;> rfl

theorem preChristoffelWithin_cone_eq_preCJet (K : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (δ α β : Fin 4) :
    preChristoffelWithin SelfSimilarDoubleCone K x δ α β =
      preCJet (jetD1Within K x) δ α β := rfl

theorem dPreChristoffelWithin_cone_eq_dPreCJet (K : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (δ α β σ : Fin 4) :
    dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β σ =
      dPreCJet (jetD2Within K x) δ α β σ := rfl

def quadRicBilinJet
    (PH : Fin 4 → Fin 4 → ℝ) (PD1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (_PD2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (_QH : Fin 4 → Fin 4 → ℝ) (QD1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (QD2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (α β : Fin 4) : ℝ :=
  ∑ γ : Fin 4,
    ((∑ δ : Fin 4,
        (-(etaDiag γ * PH γ δ * etaDiag δ) *
            (dPreCJet QD2 δ α β γ - dPreCJet QD2 δ α γ β) -
          (etaDiag γ * PD1 γ δ γ * etaDiag δ) * preCJet QD1 δ α β +
          (etaDiag γ * PD1 γ δ β * etaDiag δ) * preCJet QD1 δ α γ)) +
      ∑ ρ : Fin 4,
        ((etaDiag γ * preCJet PD1 γ γ ρ) * (etaDiag ρ * preCJet QD1 ρ α β) -
          (etaDiag γ * preCJet PD1 γ β ρ) * (etaDiag ρ * preCJet QD1 ρ α γ)))

theorem quadraticRicciBilinWithin_cone_eq_jet (P Q : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (α β : Fin 4) :
    quadraticRicciBilinWithin SelfSimilarDoubleCone P Q x α β =
      quadRicBilinJet (jetHWithin P x) (jetD1Within P x) (jetD2Within P x)
        (jetHWithin Q x) (jetD1Within Q x) (jetD2Within Q x) α β := by
  simp only [quadraticRicciBilinWithin, quadRicBilinJet, Matrix.of_apply,
    minkowskiMetric_diag_eq_etaDiag, preChristoffelWithin_cone_eq_preCJet,
    dPreChristoffelWithin_cone_eq_dPreCJet, jetHWithin, jetD1Within]

def cubRicJet
    (PH : Fin 4 → Fin 4 → ℝ) (PD1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (PD2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  let ePP (γ δ : Fin 4) : ℝ :=
    ∑ μ : Fin 4, etaDiag γ * PH γ μ * etaDiag μ * PH μ δ * etaDiag δ
  let dePP (γ δ σ : Fin 4) : ℝ :=
    ∑ μ : Fin 4, etaDiag γ * (PD1 γ μ σ * PH μ δ + PH γ μ * PD1 μ δ σ) * etaDiag μ * etaDiag δ
  let g2PP (ρ a b : Fin 4) : ℝ :=
    -∑ δ : Fin 4, etaDiag ρ * PH ρ δ * etaDiag δ * preCJet PD1 δ a b
  ∑ γ : Fin 4,
    ((∑ δ : Fin 4,
        (ePP γ δ * (dPreCJet PD2 δ α β γ - dPreCJet PD2 δ α γ β) +
          dePP γ δ γ * preCJet PD1 δ α β -
          dePP γ δ β * preCJet PD1 δ α γ)) +
      ∑ ρ : Fin 4,
        ((etaDiag γ * preCJet PD1 γ γ ρ) * g2PP ρ α β -
          (etaDiag γ * preCJet PD1 γ β ρ) * g2PP ρ α γ +
          g2PP γ γ ρ * (etaDiag ρ * preCJet PD1 ρ α β) -
          g2PP γ β ρ * (etaDiag ρ * preCJet PD1 ρ α γ)))

theorem cubicRicciWithin_cone_eq_jet (K : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (α β : Fin 4) :
    cubicRicciWithin SelfSimilarDoubleCone K x α β =
      cubRicJet (jetHWithin K x) (jetD1Within K x) (jetD2Within K x) α β := by
  simp only [cubicRicciWithin, cubicRicciTrilinWithin, cubRicJet, Matrix.of_apply,
    minkowskiMetric_diag_eq_etaDiag, preChristoffelWithin_cone_eq_preCJet,
    dPreChristoffelWithin_cone_eq_dPreCJet, jetHWithin, jetD1Within]

theorem spatialRadius_unitRadiusEmbed (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    spatialRadius (unitRadiusEmbed s u φ) = 1 := by
  unfold spatialRadius
  rw [spatialRadiusSq_unitRadiusEmbed s hu φ, Real.sqrt_one]

theorem jetHWithin_fg_cone {x : Spacetime4} (_hx : x ∈ SelfSimilarDoubleCone) (μ ν : Fin 4) :
    jetHWithin fgAxialQuadrupoleWave x μ ν =
      fgQuadrupoleNum μ ν x / (2 * spatialRadius x ^ 5) :=
  fgAxialQuadrupoleWave_eq_num_div x μ ν

theorem jetD1Within_fg_cone {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) (μ ν α : Fin 4) :
    jetD1Within fgAxialQuadrupoleWave x μ ν α =
      fgQuadrupoleFirstDerivNum μ ν α x / (2 * spatialRadius x ^ 7) := by
  unfold jetD1Within
  rw [partialDerivWithin_eq_partialDeriv (uniqueDiffOn_selfSimilarDoubleCone x hx)
    (differentiableAt_fgAxialQuadrupoleWave hx.1 μ ν),
    partialDeriv_fgAxialQuadrupoleWave hx.1 μ ν α]

theorem jetD2Within_fg_cone {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (μ ν α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave x μ ν α β =
      fgQuadrupoleSecondDerivNum μ ν α β x / (2 * spatialRadius x ^ 9) := by
  have heq_cone : Set.EqOn
      (fun z => partialDerivWithin SelfSimilarDoubleCone
        (fun y => fgAxialQuadrupoleWave y μ ν) α z)
      (fun z => fgQuadrupoleFirstDerivNum μ ν α z / (2 * spatialRadius z ^ 7))
      SelfSimilarDoubleCone := fun z hz => jetD1Within_fg_cone hz μ ν α
  unfold jetD2Within
  rw [partialDerivWithin, fderivWithin_congr heq_cone (heq_cone hx), ← partialDerivWithin,
    partialDerivWithin_eq_partialDeriv (uniqueDiffOn_selfSimilarDoubleCone x hx)
      (differentiableAt_div_two_spatialRadius_pow
        (differentiableAt_fgQuadrupoleFirstDerivNum μ ν α x) hx.1 7),
    partialDeriv_div_two_spatialRadius_pow
      (differentiableAt_fgQuadrupoleFirstDerivNum μ ν α x) hx.1 7,
    partialDeriv_fgQuadrupoleFirstDerivNum]
  rfl

abbrev fin4R (a0 a1 a2 a3 : ℝ) : Fin 4 → ℝ := fin4Select a0 a1 a2 a3
abbrev fin4R2 (a0 a1 a2 a3 : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := fin4Select a0 a1 a2 a3
abbrev fin4R3 (a0 a1 a2 a3 : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fin4Select a0 a1 a2 a3
abbrev fin4R4 (a0 a1 a2 a3 : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fin4Select a0 a1 a2 a3

def fgHFast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (-((3 / 2 : ℝ) * s ^ 3 * y2 * u) - (3 / 2 : ℝ) * s * y2 * u) ((3 / 2 : ℝ) * s ^ 3 * y1 * u + (3 / 2 : ℝ) * s * y1 * u) ((0 : ℝ))) (fin4R (-((3 / 2 : ℝ) * s ^ 3 * y2 * u) - (3 / 2 : ℝ) * s * y2 * u) ((9 : ℝ) * s ^ 2 * y1 * y2 * u - (3 : ℝ) * y1 * y2 * u) ((9 : ℝ) * s ^ 2 * y2 ^ 2 * u + (9 / 2 : ℝ) * s ^ 2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 2 * u - (3 : ℝ) * y2 ^ 2 * u - (3 / 2 : ℝ) * u ^ 3 + (3 / 2 : ℝ) * u) ((9 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (3 / 2 : ℝ) * y2 * u ^ 2)) (fin4R ((3 / 2 : ℝ) * s ^ 3 * y1 * u + (3 / 2 : ℝ) * s * y1 * u) ((9 : ℝ) * s ^ 2 * y2 ^ 2 * u + (9 / 2 : ℝ) * s ^ 2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 2 * u - (3 : ℝ) * y2 ^ 2 * u - (3 / 2 : ℝ) * u ^ 3 + (3 / 2 : ℝ) * u) (-((9 : ℝ) * s ^ 2 * y1 * y2 * u) + (3 : ℝ) * y1 * y2 * u) (-((9 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2) + (3 / 2 : ℝ) * y1 * u ^ 2)) (fin4R ((0 : ℝ)) ((9 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (3 / 2 : ℝ) * y2 * u ^ 2) (-((9 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2) + (3 / 2 : ℝ) * y1 * u ^ 2) ((0 : ℝ)))

def fgD1Fast_s0_e10 (s y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 * u) - (3 / 2 : ℝ) * y2 * u

def fgD1Fast_s0_e11 (s y1 y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y1 * y2 * u + (9 / 2 : ℝ) * s * y1 * y2 * u

def fgD1Fast_s0_e12 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u - (3 / 2 : ℝ) * s ^ 3 * u + (9 / 2 : ℝ) * s * y2 ^ 2 * u - (3 / 2 : ℝ) * s * u

def fgD1Fast_s0_e13 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 * u ^ 2 - (3 / 2 : ℝ) * s ^ 3 * y2 + (9 / 2 : ℝ) * s * y2 * u ^ 2 - (3 / 2 : ℝ) * s * y2

def fgD1Fast_s0_e20 (s y1 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * y1 * u + (3 / 2 : ℝ) * y1 * u

def fgD1Fast_s0_e21 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u + (15 / 2 : ℝ) * s ^ 3 * u ^ 3 - (6 : ℝ) * s ^ 3 * u + (9 / 2 : ℝ) * s * y2 ^ 2 * u + (9 / 2 : ℝ) * s * u ^ 3 - (3 : ℝ) * s * u

def fgD1Fast_s0_e22 (s y1 y2 u : ℝ) : ℝ :=
  -((15 / 2 : ℝ) * s ^ 3 * y1 * y2 * u) - (9 / 2 : ℝ) * s * y1 * y2 * u

def fgD1Fast_s0_e23 (s y1 u : ℝ) : ℝ :=
  -((15 / 2 : ℝ) * s ^ 3 * y1 * u ^ 2) + (3 / 2 : ℝ) * s ^ 3 * y1 - (9 / 2 : ℝ) * s * y1 * u ^ 2 + (3 / 2 : ℝ) * s * y1

def fgD1Fast_s0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R (fgD1Fast_s0_e10 s y2 u) (fgD1Fast_s0_e11 s y1 y2 u) (fgD1Fast_s0_e12 s y2 u) (fgD1Fast_s0_e13 s y2 u)) (fin4R (fgD1Fast_s0_e20 s y1 u) (fgD1Fast_s0_e21 s y2 u) (fgD1Fast_s0_e22 s y1 y2 u) (fgD1Fast_s0_e23 s y1 u)) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgD1Fast_s1_e00 (s y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 * u) - (3 / 2 : ℝ) * y2 * u

def fgD1Fast_s1_e01 (s y1 y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y1 * y2 * u + (9 / 2 : ℝ) * s * y1 * y2 * u

def fgD1Fast_s1_e02 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u - (3 / 2 : ℝ) * s ^ 3 * u + (9 / 2 : ℝ) * s * y2 ^ 2 * u - (3 / 2 : ℝ) * s * u

def fgD1Fast_s1_e03 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 * u ^ 2 - (3 / 2 : ℝ) * s ^ 3 * y2 + (9 / 2 : ℝ) * s * y2 * u ^ 2 - (3 / 2 : ℝ) * s * y2

def fgD1Fast_s1_e10 (s y1 y2 u : ℝ) : ℝ :=
  (18 : ℝ) * s * y1 * y2 * u

def fgD1Fast_s1_e11 (s y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s ^ 2 * y2 ^ 3 * u + (45 : ℝ) * s ^ 2 * y2 * u ^ 3 - (36 : ℝ) * s ^ 2 * y2 * u - (9 : ℝ) * y2 ^ 3 * u - (9 : ℝ) * y2 * u ^ 3 + (6 : ℝ) * y2 * u

def fgD1Fast_s1_e12 (s y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u) + (9 : ℝ) * s ^ 2 * y1 * u + (9 : ℝ) * y1 * y2 ^ 2 * u - (3 : ℝ) * y1 * u

def fgD1Fast_s1_e13 (s y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2) + (9 : ℝ) * s ^ 2 * y1 * y2 + (9 : ℝ) * y1 * y2 * u ^ 2 - (3 : ℝ) * y1 * y2

def fgD1Fast_s1_e20 (s y2 u : ℝ) : ℝ :=
  (18 : ℝ) * s * y2 ^ 2 * u + (9 : ℝ) * s * u ^ 3 - (9 : ℝ) * s * u

def fgD1Fast_s1_e21 (s y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u) - (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * y1 * u + (9 : ℝ) * y1 * y2 ^ 2 * u + (9 / 2 : ℝ) * y1 * u ^ 3 - (3 / 2 : ℝ) * y1 * u

def fgD1Fast_s1_e22 (s y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y2 ^ 3 * u) - (45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 + (63 / 2 : ℝ) * s ^ 2 * y2 * u + (9 : ℝ) * y2 ^ 3 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (15 / 2 : ℝ) * y2 * u

def fgD1Fast_s1_e23 (s y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 : ℝ) * s ^ 2 * y2 ^ 2 - (45 / 2 : ℝ) * s ^ 2 * u ^ 4 + (27 : ℝ) * s ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 + (9 : ℝ) * y2 ^ 2 * u ^ 2 - (3 : ℝ) * y2 ^ 2 + (9 / 2 : ℝ) * u ^ 4 - (6 : ℝ) * u ^ 2 + (3 / 2 : ℝ)

def fgD1Fast_s1_e30 (s y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y2 * u ^ 2

def fgD1Fast_s1_e31 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2) + (9 / 2 : ℝ) * y1 * y2 * u ^ 2

def fgD1Fast_s1_e32 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * u ^ 2

def fgD1Fast_s1_e33 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3) + (9 : ℝ) * s ^ 2 * y2 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

def fgD1Fast_s1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD1Fast_s1_e00 s y2 u) (fgD1Fast_s1_e01 s y1 y2 u) (fgD1Fast_s1_e02 s y2 u) (fgD1Fast_s1_e03 s y2 u)) (fin4R (fgD1Fast_s1_e10 s y1 y2 u) (fgD1Fast_s1_e11 s y2 u) (fgD1Fast_s1_e12 s y1 y2 u) (fgD1Fast_s1_e13 s y1 y2 u)) (fin4R (fgD1Fast_s1_e20 s y2 u) (fgD1Fast_s1_e21 s y1 y2 u) (fgD1Fast_s1_e22 s y2 u) (fgD1Fast_s1_e23 s y2 u)) (fin4R (fgD1Fast_s1_e30 s y2 u) (fgD1Fast_s1_e31 s y1 y2 u) (fgD1Fast_s1_e32 s y2 u) (fgD1Fast_s1_e33 s y2 u))


def fgD1Fast_s2_e00 (s y1 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * y1 * u + (3 / 2 : ℝ) * y1 * u

def fgD1Fast_s2_e01 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u + (15 / 2 : ℝ) * s ^ 3 * u ^ 3 - (6 : ℝ) * s ^ 3 * u + (9 / 2 : ℝ) * s * y2 ^ 2 * u + (9 / 2 : ℝ) * s * u ^ 3 - (3 : ℝ) * s * u

def fgD1Fast_s2_e02 (s y1 y2 u : ℝ) : ℝ :=
  -((15 / 2 : ℝ) * s ^ 3 * y1 * y2 * u) - (9 / 2 : ℝ) * s * y1 * y2 * u

def fgD1Fast_s2_e03 (s y1 u : ℝ) : ℝ :=
  -((15 / 2 : ℝ) * s ^ 3 * y1 * u ^ 2) + (3 / 2 : ℝ) * s ^ 3 * y1 - (9 / 2 : ℝ) * s * y1 * u ^ 2 + (3 / 2 : ℝ) * s * y1

def fgD1Fast_s2_e10 (s y2 u : ℝ) : ℝ :=
  (18 : ℝ) * s * y2 ^ 2 * u + (9 : ℝ) * s * u ^ 3 - (9 : ℝ) * s * u

def fgD1Fast_s2_e11 (s y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u) - (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * y1 * u + (9 : ℝ) * y1 * y2 ^ 2 * u + (9 / 2 : ℝ) * y1 * u ^ 3 - (3 / 2 : ℝ) * y1 * u

def fgD1Fast_s2_e12 (s y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y2 ^ 3 * u) - (45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 + (63 / 2 : ℝ) * s ^ 2 * y2 * u + (9 : ℝ) * y2 ^ 3 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (15 / 2 : ℝ) * y2 * u

def fgD1Fast_s2_e13 (s y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 : ℝ) * s ^ 2 * y2 ^ 2 - (45 / 2 : ℝ) * s ^ 2 * u ^ 4 + (27 : ℝ) * s ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 + (9 : ℝ) * y2 ^ 2 * u ^ 2 - (3 : ℝ) * y2 ^ 2 + (9 / 2 : ℝ) * u ^ 4 - (6 : ℝ) * u ^ 2 + (3 / 2 : ℝ)

def fgD1Fast_s2_e20 (s y1 y2 u : ℝ) : ℝ :=
  -((18 : ℝ) * s * y1 * y2 * u)

def fgD1Fast_s2_e21 (s y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s ^ 2 * y2 ^ 3 * u) - (45 : ℝ) * s ^ 2 * y2 * u ^ 3 + (36 : ℝ) * s ^ 2 * y2 * u + (9 : ℝ) * y2 ^ 3 * u + (9 : ℝ) * y2 * u ^ 3 - (6 : ℝ) * y2 * u

def fgD1Fast_s2_e22 (s y1 y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u - (9 : ℝ) * s ^ 2 * y1 * u - (9 : ℝ) * y1 * y2 ^ 2 * u + (3 : ℝ) * y1 * u

def fgD1Fast_s2_e23 (s y1 y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 : ℝ) * s ^ 2 * y1 * y2 - (9 : ℝ) * y1 * y2 * u ^ 2 + (3 : ℝ) * y1 * y2

def fgD1Fast_s2_e30 (s y1 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 * u ^ 2)

def fgD1Fast_s2_e31 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) - (45 / 2 : ℝ) * s ^ 2 * u ^ 4 + (18 : ℝ) * s ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * u ^ 4 - (3 : ℝ) * u ^ 2

def fgD1Fast_s2_e32 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 / 2 : ℝ) * y1 * y2 * u ^ 2

def fgD1Fast_s2_e33 (s y1 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 - (9 : ℝ) * s ^ 2 * y1 * u - (9 / 2 : ℝ) * y1 * u ^ 3 + (3 : ℝ) * y1 * u

def fgD1Fast_s2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD1Fast_s2_e00 s y1 u) (fgD1Fast_s2_e01 s y2 u) (fgD1Fast_s2_e02 s y1 y2 u) (fgD1Fast_s2_e03 s y1 u)) (fin4R (fgD1Fast_s2_e10 s y2 u) (fgD1Fast_s2_e11 s y1 y2 u) (fgD1Fast_s2_e12 s y2 u) (fgD1Fast_s2_e13 s y2 u)) (fin4R (fgD1Fast_s2_e20 s y1 y2 u) (fgD1Fast_s2_e21 s y2 u) (fgD1Fast_s2_e22 s y1 y2 u) (fgD1Fast_s2_e23 s y1 y2 u)) (fin4R (fgD1Fast_s2_e30 s y1 u) (fgD1Fast_s2_e31 s y2 u) (fgD1Fast_s2_e32 s y1 y2 u) (fgD1Fast_s2_e33 s y1 u))


def fgD1Fast_s3_e10 (s y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y2 * u ^ 2

def fgD1Fast_s3_e11 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2) + (9 / 2 : ℝ) * y1 * y2 * u ^ 2

def fgD1Fast_s3_e12 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * u ^ 2

def fgD1Fast_s3_e13 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3) + (9 : ℝ) * s ^ 2 * y2 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

def fgD1Fast_s3_e20 (s y1 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 * u ^ 2)

def fgD1Fast_s3_e21 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) - (45 / 2 : ℝ) * s ^ 2 * u ^ 4 + (18 : ℝ) * s ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * u ^ 4 - (3 : ℝ) * u ^ 2

def fgD1Fast_s3_e22 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 / 2 : ℝ) * y1 * y2 * u ^ 2

def fgD1Fast_s3_e23 (s y1 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 - (9 : ℝ) * s ^ 2 * y1 * u - (9 / 2 : ℝ) * y1 * u ^ 3 + (3 : ℝ) * y1 * u

def fgD1Fast_s3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R (fgD1Fast_s3_e10 s y2 u) (fgD1Fast_s3_e11 s y1 y2 u) (fgD1Fast_s3_e12 s y2 u) (fgD1Fast_s3_e13 s y2 u)) (fin4R (fgD1Fast_s3_e20 s y1 u) (fgD1Fast_s3_e21 s y2 u) (fgD1Fast_s3_e22 s y1 y2 u) (fgD1Fast_s3_e23 s y1 u)) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgD1Fast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fin4R3 (fgD1Fast_s0 s y1 y2 u) (fgD1Fast_s1 s y1 y2 u) (fgD1Fast_s2 s y1 y2 u) (fgD1Fast_s3 s y1 y2 u)

def fgPreCFast_s0_e11 (s y1 y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y1 * y2 * u - (9 / 2 : ℝ) * s * y1 * y2 * u

def fgPreCFast_s0_e12 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u + (15 / 4 : ℝ) * s ^ 3 * u ^ 3 - (15 / 4 : ℝ) * s ^ 3 * u - (9 / 2 : ℝ) * s * y2 ^ 2 * u - (9 / 4 : ℝ) * s * u ^ 3 + (9 / 4 : ℝ) * s * u

def fgPreCFast_s0_e13 (s y2 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * y2 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 * y2 - (9 / 4 : ℝ) * s * y2 * u ^ 2 - (3 / 4 : ℝ) * s * y2

def fgPreCFast_s0_e21 (s y2 u : ℝ) : ℝ :=
  (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u + (15 / 4 : ℝ) * s ^ 3 * u ^ 3 - (15 / 4 : ℝ) * s ^ 3 * u - (9 / 2 : ℝ) * s * y2 ^ 2 * u - (9 / 4 : ℝ) * s * u ^ 3 + (9 / 4 : ℝ) * s * u

def fgPreCFast_s0_e22 (s y1 y2 u : ℝ) : ℝ :=
  -((15 / 2 : ℝ) * s ^ 3 * y1 * y2 * u) + (9 / 2 : ℝ) * s * y1 * y2 * u

def fgPreCFast_s0_e23 (s y1 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * y1 * u ^ 2) + (3 / 4 : ℝ) * s ^ 3 * y1 + (9 / 4 : ℝ) * s * y1 * u ^ 2 + (3 / 4 : ℝ) * s * y1

def fgPreCFast_s0_e31 (s y2 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * y2 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 * y2 - (9 / 4 : ℝ) * s * y2 * u ^ 2 - (3 / 4 : ℝ) * s * y2

def fgPreCFast_s0_e32 (s y1 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * y1 * u ^ 2) + (3 / 4 : ℝ) * s ^ 3 * y1 + (9 / 4 : ℝ) * s * y1 * u ^ 2 + (3 / 4 : ℝ) * s * y1

def fgPreCFast_s0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) (fgPreCFast_s0_e11 s y1 y2 u) (fgPreCFast_s0_e12 s y2 u) (fgPreCFast_s0_e13 s y2 u)) (fin4R ((0 : ℝ)) (fgPreCFast_s0_e21 s y2 u) (fgPreCFast_s0_e22 s y1 y2 u) (fgPreCFast_s0_e23 s y1 u)) (fin4R ((0 : ℝ)) (fgPreCFast_s0_e31 s y2 u) (fgPreCFast_s0_e32 s y1 u) ((0 : ℝ)))


def fgPreCFast_s1_e00 (s y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 * u) - (3 / 2 : ℝ) * y2 * u

def fgPreCFast_s1_e01 (s y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y1 * y2 * u

def fgPreCFast_s1_e02 (s y2 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * u ^ 3) + (9 / 4 : ℝ) * s ^ 3 * u + (9 : ℝ) * s * y2 ^ 2 * u + (9 / 4 : ℝ) * s * u ^ 3 - (15 / 4 : ℝ) * s * u

def fgPreCFast_s1_e03 (s y2 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * y2 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 * y2 + (27 / 4 : ℝ) * s * y2 * u ^ 2 - (3 / 4 : ℝ) * s * y2

def fgPreCFast_s1_e10 (s y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y1 * y2 * u

def fgPreCFast_s1_e11 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u + (45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 - (18 : ℝ) * s ^ 2 * y2 * u - (9 / 2 : ℝ) * y2 ^ 3 * u - (9 / 2 : ℝ) * y2 * u ^ 3 + (3 : ℝ) * y2 * u

def fgPreCFast_s1_e12 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u) + (9 / 2 : ℝ) * s ^ 2 * y1 * u + (9 / 2 : ℝ) * y1 * y2 ^ 2 * u - (3 / 2 : ℝ) * y1 * u

def fgPreCFast_s1_e13 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y1 * y2 + (9 / 2 : ℝ) * y1 * y2 * u ^ 2 - (3 / 2 : ℝ) * y1 * y2

def fgPreCFast_s1_e20 (s y2 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * u ^ 3) + (9 / 4 : ℝ) * s ^ 3 * u + (9 : ℝ) * s * y2 ^ 2 * u + (9 / 4 : ℝ) * s * u ^ 3 - (15 / 4 : ℝ) * s * u

def fgPreCFast_s1_e21 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u) + (9 / 2 : ℝ) * s ^ 2 * y1 * u + (9 / 2 : ℝ) * y1 * y2 ^ 2 * u - (3 / 2 : ℝ) * y1 * u

def fgPreCFast_s1_e22 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u) + (27 / 2 : ℝ) * s ^ 2 * y2 * u + (9 / 2 : ℝ) * y2 ^ 3 * u - (9 / 2 : ℝ) * y2 * u

def fgPreCFast_s1_e23 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 + (27 / 4 : ℝ) * s ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y2 ^ 2 - (9 / 4 : ℝ) * u ^ 2 + (3 / 4 : ℝ)

def fgPreCFast_s1_e30 (s y2 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * y2 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 * y2 + (27 / 4 : ℝ) * s * y2 * u ^ 2 - (3 / 4 : ℝ) * s * y2

def fgPreCFast_s1_e31 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y1 * y2 + (9 / 2 : ℝ) * y1 * y2 * u ^ 2 - (3 / 2 : ℝ) * y1 * y2

def fgPreCFast_s1_e32 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 + (27 / 4 : ℝ) * s ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y2 ^ 2 - (9 / 4 : ℝ) * u ^ 2 + (3 / 4 : ℝ)

def fgPreCFast_s1_e33 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3) + (9 : ℝ) * s ^ 2 * y2 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

def fgPreCFast_s1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgPreCFast_s1_e00 s y2 u) (fgPreCFast_s1_e01 s y1 y2 u) (fgPreCFast_s1_e02 s y2 u) (fgPreCFast_s1_e03 s y2 u)) (fin4R (fgPreCFast_s1_e10 s y1 y2 u) (fgPreCFast_s1_e11 s y2 u) (fgPreCFast_s1_e12 s y1 y2 u) (fgPreCFast_s1_e13 s y1 y2 u)) (fin4R (fgPreCFast_s1_e20 s y2 u) (fgPreCFast_s1_e21 s y1 y2 u) (fgPreCFast_s1_e22 s y2 u) (fgPreCFast_s1_e23 s y2 u)) (fin4R (fgPreCFast_s1_e30 s y2 u) (fgPreCFast_s1_e31 s y1 y2 u) (fgPreCFast_s1_e32 s y2 u) (fgPreCFast_s1_e33 s y2 u))


def fgPreCFast_s2_e00 (s y1 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * y1 * u + (3 / 2 : ℝ) * y1 * u

def fgPreCFast_s2_e01 (s y2 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * u ^ 3 - (9 / 4 : ℝ) * s ^ 3 * u + (9 : ℝ) * s * y2 ^ 2 * u + (27 / 4 : ℝ) * s * u ^ 3 - (21 / 4 : ℝ) * s * u

def fgPreCFast_s2_e02 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 * y2 * u)

def fgPreCFast_s2_e03 (s y1 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * y1 * u ^ 2) + (3 / 4 : ℝ) * s ^ 3 * y1 - (27 / 4 : ℝ) * s * y1 * u ^ 2 + (3 / 4 : ℝ) * s * y1

def fgPreCFast_s2_e10 (s y2 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * u ^ 3 - (9 / 4 : ℝ) * s ^ 3 * u + (9 : ℝ) * s * y2 ^ 2 * u + (27 / 4 : ℝ) * s * u ^ 3 - (21 / 4 : ℝ) * s * u

def fgPreCFast_s2_e11 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u) - (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 + (9 : ℝ) * s ^ 2 * y1 * u + (9 / 2 : ℝ) * y1 * y2 ^ 2 * u + (9 / 2 : ℝ) * y1 * u ^ 3

def fgPreCFast_s2_e12 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u) - (45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 + (18 : ℝ) * s ^ 2 * y2 * u + (9 / 2 : ℝ) * y2 ^ 3 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

def fgPreCFast_s2_e13 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 - (45 / 2 : ℝ) * s ^ 2 * u ^ 4 + (81 / 4 : ℝ) * s ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y2 ^ 2 + (9 / 2 : ℝ) * u ^ 4 - (15 / 4 : ℝ) * u ^ 2 + (3 / 4 : ℝ)

def fgPreCFast_s2_e20 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 * y2 * u)

def fgPreCFast_s2_e21 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u) - (45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 + (18 : ℝ) * s ^ 2 * y2 * u + (9 / 2 : ℝ) * y2 ^ 3 * u + (9 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

def fgPreCFast_s2_e22 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u - (9 / 2 : ℝ) * s ^ 2 * y1 * u - (9 / 2 : ℝ) * y1 * y2 ^ 2 * u + (3 / 2 : ℝ) * y1 * u

def fgPreCFast_s2_e23 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 * y1 * y2 - (9 / 2 : ℝ) * y1 * y2 * u ^ 2 + (3 / 2 : ℝ) * y1 * y2

def fgPreCFast_s2_e30 (s y1 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * y1 * u ^ 2) + (3 / 4 : ℝ) * s ^ 3 * y1 - (27 / 4 : ℝ) * s * y1 * u ^ 2 + (3 / 4 : ℝ) * s * y1

def fgPreCFast_s2_e31 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 - (45 / 2 : ℝ) * s ^ 2 * u ^ 4 + (81 / 4 : ℝ) * s ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y2 ^ 2 + (9 / 2 : ℝ) * u ^ 4 - (15 / 4 : ℝ) * u ^ 2 + (3 / 4 : ℝ)

def fgPreCFast_s2_e32 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 * y1 * y2 - (9 / 2 : ℝ) * y1 * y2 * u ^ 2 + (3 / 2 : ℝ) * y1 * y2

def fgPreCFast_s2_e33 (s y1 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 - (9 : ℝ) * s ^ 2 * y1 * u - (9 / 2 : ℝ) * y1 * u ^ 3 + (3 : ℝ) * y1 * u

def fgPreCFast_s2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgPreCFast_s2_e00 s y1 u) (fgPreCFast_s2_e01 s y2 u) (fgPreCFast_s2_e02 s y1 y2 u) (fgPreCFast_s2_e03 s y1 u)) (fin4R (fgPreCFast_s2_e10 s y2 u) (fgPreCFast_s2_e11 s y1 y2 u) (fgPreCFast_s2_e12 s y2 u) (fgPreCFast_s2_e13 s y2 u)) (fin4R (fgPreCFast_s2_e20 s y1 y2 u) (fgPreCFast_s2_e21 s y2 u) (fgPreCFast_s2_e22 s y1 y2 u) (fgPreCFast_s2_e23 s y1 y2 u)) (fin4R (fgPreCFast_s2_e30 s y1 u) (fgPreCFast_s2_e31 s y2 u) (fgPreCFast_s2_e32 s y1 y2 u) (fgPreCFast_s2_e33 s y1 u))


def fgPreCFast_s3_e01 (s y2 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * y2 * u ^ 2) + (3 / 4 : ℝ) * s ^ 3 * y2 + (9 / 4 : ℝ) * s * y2 * u ^ 2 + (3 / 4 : ℝ) * s * y2

def fgPreCFast_s3_e02 (s y1 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * y1 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 * y1 - (9 / 4 : ℝ) * s * y1 * u ^ 2 - (3 / 4 : ℝ) * s * y1

def fgPreCFast_s3_e10 (s y2 u : ℝ) : ℝ :=
  -((15 / 4 : ℝ) * s ^ 3 * y2 * u ^ 2) + (3 / 4 : ℝ) * s ^ 3 * y2 + (9 / 4 : ℝ) * s * y2 * u ^ 2 + (3 / 4 : ℝ) * s * y2

def fgPreCFast_s3_e11 (s y1 y2 : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y1 * y2) + (3 / 2 : ℝ) * y1 * y2

def fgPreCFast_s3_e12 (s y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 ^ 2) - (9 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 2 + (3 / 2 : ℝ) * y2 ^ 2 + (3 / 4 : ℝ) * u ^ 2 - (3 / 4 : ℝ)

def fgPreCFast_s3_e20 (s y1 u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * s ^ 3 * y1 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 * y1 - (9 / 4 : ℝ) * s * y1 * u ^ 2 - (3 / 4 : ℝ) * s * y1

def fgPreCFast_s3_e21 (s y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 ^ 2) - (9 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 2 + (3 / 2 : ℝ) * y2 ^ 2 + (3 / 4 : ℝ) * u ^ 2 - (3 / 4 : ℝ)

def fgPreCFast_s3_e22 (s y1 y2 : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * y1 * y2 - (3 / 2 : ℝ) * y1 * y2

def fgPreCFast_s3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgPreCFast_s3_e01 s y2 u) (fgPreCFast_s3_e02 s y1 u) ((0 : ℝ))) (fin4R (fgPreCFast_s3_e10 s y2 u) (fgPreCFast_s3_e11 s y1 y2) (fgPreCFast_s3_e12 s y2 u) ((0 : ℝ))) (fin4R (fgPreCFast_s3_e20 s y1 u) (fgPreCFast_s3_e21 s y2 u) (fgPreCFast_s3_e22 s y1 y2) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgPreCFast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fin4R3 (fgPreCFast_s0 s y1 y2 u) (fgPreCFast_s1 s y1 y2 u) (fgPreCFast_s2 s y1 y2 u) (fgPreCFast_s3 s y1 y2 u)

def fgDPreCDiffFast_s00 : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgDPreCDiffFast_s01_e01 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s01_e02 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s01_e03 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s01_e10 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s01_e12 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s01_e13 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s01_e20 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s01_e21 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s01_e23 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (105 / 4 : ℝ) * s ^ 3 * u ^ 4 + (105 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 + (45 / 4 : ℝ) * s * u ^ 4 - (45 / 4 : ℝ) * s * u ^ 2 + (3 : ℝ) * s

def fgDPreCDiffFast_s01_e30 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s01_e31 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s01_e32 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (105 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 - (45 / 4 : ℝ) * s * u ^ 4 + (45 / 4 : ℝ) * s * u ^ 2 - (3 : ℝ) * s

def fgDPreCDiffFast_s01 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s01_e01 s y1 y2 u) (fgDPreCDiffFast_s01_e02 s y2 u) (fgDPreCDiffFast_s01_e03 s y2 u)) (fin4R (fgDPreCDiffFast_s01_e10 s y1 y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s01_e12 s y1 u) (fgDPreCDiffFast_s01_e13 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s01_e20 s y2 u) (fgDPreCDiffFast_s01_e21 s y1 u) ((0 : ℝ)) (fgDPreCDiffFast_s01_e23 s y2 u)) (fin4R (fgDPreCDiffFast_s01_e30 s y2 u) (fgDPreCDiffFast_s01_e31 s y1 y2 u) (fgDPreCDiffFast_s01_e32 s y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s02_e01 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s02_e02 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s02_e03 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s02_e10 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s02_e12 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s02_e13 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (15 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 - (27 / 4 : ℝ) * s * u ^ 2 + (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s02_e20 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s02_e21 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s02_e23 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s02_e30 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s02_e31 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (15 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 + (27 / 4 : ℝ) * s * u ^ 2 - (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s02_e32 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s02 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s02_e01 s y2 u) (fgDPreCDiffFast_s02_e02 s y1 y2 u) (fgDPreCDiffFast_s02_e03 s y1 u)) (fin4R (fgDPreCDiffFast_s02_e10 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s02_e12 s y2 u) (fgDPreCDiffFast_s02_e13 s y2 u)) (fin4R (fgDPreCDiffFast_s02_e20 s y1 y2 u) (fgDPreCDiffFast_s02_e21 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s02_e23 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s02_e30 s y1 u) (fgDPreCDiffFast_s02_e31 s y2 u) (fgDPreCDiffFast_s02_e32 s y1 y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s03_e01 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s03_e02 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s03_e10 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s03_e12 (s u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 + (9 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2 + (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s03_e13 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s03_e20 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s03_e21 (s u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * u ^ 4) + (45 / 2 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * u ^ 4 - (9 / 2 : ℝ) * s * u ^ 2 - (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s03_e23 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s03_e31 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s03_e32 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s03 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s03_e01 s y2 u) (fgDPreCDiffFast_s03_e02 s y1 u) ((0 : ℝ))) (fin4R (fgDPreCDiffFast_s03_e10 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s03_e12 s u) (fgDPreCDiffFast_s03_e13 s y2 u)) (fin4R (fgDPreCDiffFast_s03_e20 s y1 u) (fgDPreCDiffFast_s03_e21 s u) ((0 : ℝ)) (fgDPreCDiffFast_s03_e23 s y1 u)) (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s03_e31 s y2 u) (fgDPreCDiffFast_s03_e32 s y1 u) ((0 : ℝ)))


def fgDPreCDiffFast_s10_e01 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s10_e02 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s10_e03 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s10_e10 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s10_e12 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s10_e13 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s10_e20 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s10_e21 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s10_e23 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (105 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 - (45 / 4 : ℝ) * s * u ^ 4 + (45 / 4 : ℝ) * s * u ^ 2 - (3 : ℝ) * s

def fgDPreCDiffFast_s10_e30 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s10_e31 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s10_e32 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (105 / 4 : ℝ) * s ^ 3 * u ^ 4 + (105 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 + (45 / 4 : ℝ) * s * u ^ 4 - (45 / 4 : ℝ) * s * u ^ 2 + (3 : ℝ) * s

def fgDPreCDiffFast_s10 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s10_e01 s y1 y2 u) (fgDPreCDiffFast_s10_e02 s y2 u) (fgDPreCDiffFast_s10_e03 s y2 u)) (fin4R (fgDPreCDiffFast_s10_e10 s y1 y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s10_e12 s y1 u) (fgDPreCDiffFast_s10_e13 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s10_e20 s y2 u) (fgDPreCDiffFast_s10_e21 s y1 u) ((0 : ℝ)) (fgDPreCDiffFast_s10_e23 s y2 u)) (fin4R (fgDPreCDiffFast_s10_e30 s y2 u) (fgDPreCDiffFast_s10_e31 s y1 y2 u) (fgDPreCDiffFast_s10_e32 s y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s11 : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgDPreCDiffFast_s12_e01 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s12_e02 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s12_e03 (s u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 + (9 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2 + (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s12_e10 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s12_e13 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s12_e20 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s12_e23 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s12_e30 (s u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * u ^ 4) + (45 / 2 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * u ^ 4 - (9 / 2 : ℝ) * s * u ^ 2 - (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s12_e31 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s12_e32 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s12 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s12_e01 s y1 u) (fgDPreCDiffFast_s12_e02 s y2 u) (fgDPreCDiffFast_s12_e03 s u)) (fin4R (fgDPreCDiffFast_s12_e10 s y1 u) ((0 : ℝ)) ((0 : ℝ)) (fgDPreCDiffFast_s12_e13 s y1 u)) (fin4R (fgDPreCDiffFast_s12_e20 s y2 u) ((0 : ℝ)) ((0 : ℝ)) (fgDPreCDiffFast_s12_e23 s y2 u)) (fin4R (fgDPreCDiffFast_s12_e30 s u) (fgDPreCDiffFast_s12_e31 s y1 u) (fgDPreCDiffFast_s12_e32 s y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s13_e01 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s13_e02 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (15 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 - (27 / 4 : ℝ) * s * u ^ 2 + (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s13_e03 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s13_e10 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s13_e12 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s13_e13 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s13_e20 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (15 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 + (27 / 4 : ℝ) * s * u ^ 2 - (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s13_e21 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s13_e23 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s13_e30 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s13_e31 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s13_e32 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s13 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s13_e01 s y1 y2 u) (fgDPreCDiffFast_s13_e02 s y2 u) (fgDPreCDiffFast_s13_e03 s y2 u)) (fin4R (fgDPreCDiffFast_s13_e10 s y1 y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s13_e12 s y1 u) (fgDPreCDiffFast_s13_e13 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s13_e20 s y2 u) (fgDPreCDiffFast_s13_e21 s y1 u) ((0 : ℝ)) (fgDPreCDiffFast_s13_e23 s y2 u)) (fin4R (fgDPreCDiffFast_s13_e30 s y2 u) (fgDPreCDiffFast_s13_e31 s y1 y2 u) (fgDPreCDiffFast_s13_e32 s y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s20_e01 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s20_e02 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s20_e03 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s20_e10 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s20_e12 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s20_e13 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (15 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 + (27 / 4 : ℝ) * s * u ^ 2 - (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s20_e20 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s20_e21 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s20_e23 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s20_e30 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s20_e31 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (15 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 - (27 / 4 : ℝ) * s * u ^ 2 + (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s20_e32 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s20 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s20_e01 s y2 u) (fgDPreCDiffFast_s20_e02 s y1 y2 u) (fgDPreCDiffFast_s20_e03 s y1 u)) (fin4R (fgDPreCDiffFast_s20_e10 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s20_e12 s y2 u) (fgDPreCDiffFast_s20_e13 s y2 u)) (fin4R (fgDPreCDiffFast_s20_e20 s y1 y2 u) (fgDPreCDiffFast_s20_e21 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s20_e23 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s20_e30 s y1 u) (fgDPreCDiffFast_s20_e31 s y2 u) (fgDPreCDiffFast_s20_e32 s y1 y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s21_e01 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s21_e02 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s21_e03 (s u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * u ^ 4) + (45 / 2 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * u ^ 4 - (9 / 2 : ℝ) * s * u ^ 2 - (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s21_e10 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s21_e13 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s21_e20 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s21_e23 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s21_e30 (s u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 + (9 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2 + (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s21_e31 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s21_e32 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s21 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s21_e01 s y1 u) (fgDPreCDiffFast_s21_e02 s y2 u) (fgDPreCDiffFast_s21_e03 s u)) (fin4R (fgDPreCDiffFast_s21_e10 s y1 u) ((0 : ℝ)) ((0 : ℝ)) (fgDPreCDiffFast_s21_e13 s y1 u)) (fin4R (fgDPreCDiffFast_s21_e20 s y2 u) ((0 : ℝ)) ((0 : ℝ)) (fgDPreCDiffFast_s21_e23 s y2 u)) (fin4R (fgDPreCDiffFast_s21_e30 s u) (fgDPreCDiffFast_s21_e31 s y1 u) (fgDPreCDiffFast_s21_e32 s y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s22 : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgDPreCDiffFast_s23_e01 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (105 / 4 : ℝ) * s ^ 3 * u ^ 4 + (105 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 + (45 / 4 : ℝ) * s * u ^ 4 - (45 / 4 : ℝ) * s * u ^ 2 + (3 : ℝ) * s

def fgDPreCDiffFast_s23_e02 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s23_e03 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s23_e10 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (105 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 - (45 / 4 : ℝ) * s * u ^ 4 + (45 / 4 : ℝ) * s * u ^ 2 - (3 : ℝ) * s

def fgDPreCDiffFast_s23_e12 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s23_e13 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s23_e20 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s23_e21 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s23_e23 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s23_e30 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s23_e31 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s23_e32 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s23 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s23_e01 s y2 u) (fgDPreCDiffFast_s23_e02 s y1 y2 u) (fgDPreCDiffFast_s23_e03 s y1 u)) (fin4R (fgDPreCDiffFast_s23_e10 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s23_e12 s y2 u) (fgDPreCDiffFast_s23_e13 s y2 u)) (fin4R (fgDPreCDiffFast_s23_e20 s y1 y2 u) (fgDPreCDiffFast_s23_e21 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s23_e23 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s23_e30 s y1 u) (fgDPreCDiffFast_s23_e31 s y2 u) (fgDPreCDiffFast_s23_e32 s y1 y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s30_e01 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s30_e02 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s30_e10 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s30_e12 (s u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * u ^ 4) + (45 / 2 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * u ^ 4 - (9 / 2 : ℝ) * s * u ^ 2 - (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s30_e13 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s30_e20 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s30_e21 (s u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 + (9 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2 + (3 / 4 : ℝ) * s

def fgDPreCDiffFast_s30_e23 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s30_e31 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s30_e32 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s30 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s30_e01 s y2 u) (fgDPreCDiffFast_s30_e02 s y1 u) ((0 : ℝ))) (fin4R (fgDPreCDiffFast_s30_e10 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s30_e12 s u) (fgDPreCDiffFast_s30_e13 s y2 u)) (fin4R (fgDPreCDiffFast_s30_e20 s y1 u) (fgDPreCDiffFast_s30_e21 s u) ((0 : ℝ)) (fgDPreCDiffFast_s30_e23 s y1 u)) (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s30_e31 s y2 u) (fgDPreCDiffFast_s30_e32 s y1 u) ((0 : ℝ)))


def fgDPreCDiffFast_s31_e01 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s31_e02 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (15 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 / 4 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 + (27 / 4 : ℝ) * s * u ^ 2 - (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s31_e03 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y2 * u - (45 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s31_e10 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s31_e12 (s y1 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y1 + (9 / 4 : ℝ) * y1 * u ^ 2 + (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s31_e13 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s31_e20 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (15 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 / 4 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 - (27 / 4 : ℝ) * s * u ^ 2 + (15 / 4 : ℝ) * s

def fgDPreCDiffFast_s31_e21 (s y1 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y1 - (9 / 4 : ℝ) * y1 * u ^ 2 - (3 / 4 : ℝ) * y1

def fgDPreCDiffFast_s31_e23 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s31_e30 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y2 * u + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

def fgDPreCDiffFast_s31_e31 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s31_e32 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s31 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s31_e01 s y1 y2 u) (fgDPreCDiffFast_s31_e02 s y2 u) (fgDPreCDiffFast_s31_e03 s y2 u)) (fin4R (fgDPreCDiffFast_s31_e10 s y1 y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s31_e12 s y1 u) (fgDPreCDiffFast_s31_e13 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s31_e20 s y2 u) (fgDPreCDiffFast_s31_e21 s y1 u) ((0 : ℝ)) (fgDPreCDiffFast_s31_e23 s y2 u)) (fin4R (fgDPreCDiffFast_s31_e30 s y2 u) (fgDPreCDiffFast_s31_e31 s y1 y2 u) (fgDPreCDiffFast_s31_e32 s y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s32_e01 (s y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 + (105 / 4 : ℝ) * s ^ 3 * u ^ 4 - (105 / 4 : ℝ) * s ^ 3 * u ^ 2 + (3 : ℝ) * s ^ 3 - (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 - (45 / 4 : ℝ) * s * u ^ 4 + (45 / 4 : ℝ) * s * u ^ 2 - (3 : ℝ) * s

def fgDPreCDiffFast_s32_e02 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y1 * y2 + (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 - (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s32_e03 (s y1 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3) + (45 / 4 : ℝ) * s ^ 3 * y1 * u + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s32_e10 (s y2 u : ℝ) : ℝ :=
  -((105 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 4 : ℝ) * s ^ 3 * y2 ^ 2 - (105 / 4 : ℝ) * s ^ 3 * u ^ 4 + (105 / 4 : ℝ) * s ^ 3 * u ^ 2 - (3 : ℝ) * s ^ 3 + (45 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 + (45 / 4 : ℝ) * s * u ^ 4 - (45 / 4 : ℝ) * s * u ^ 2 + (3 : ℝ) * s

def fgDPreCDiffFast_s32_e12 (s y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 2 * y2 + (9 / 4 : ℝ) * y2 * u ^ 2 + (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s32_e13 (s y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 4 : ℝ) * s ^ 2 * u ^ 3 - (45 / 4 : ℝ) * s ^ 2 * u - (9 / 2 : ℝ) * y2 ^ 2 * u - (9 / 4 : ℝ) * u ^ 3 + (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s32_e20 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 4 : ℝ) * s ^ 3 * y1 * y2 - (45 / 4 : ℝ) * s * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2

def fgDPreCDiffFast_s32_e21 (s y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * y2 - (9 / 4 : ℝ) * y2 * u ^ 2 - (3 / 4 : ℝ) * y2

def fgDPreCDiffFast_s32_e23 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s32_e30 (s y1 u : ℝ) : ℝ :=
  (105 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 4 : ℝ) * s ^ 3 * y1 * u - (45 / 4 : ℝ) * s * y1 * u ^ 3 + (9 / 4 : ℝ) * s * y1 * u

def fgDPreCDiffFast_s32_e31 (s y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (45 / 4 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 4 : ℝ) * u ^ 3 - (9 / 4 : ℝ) * u

def fgDPreCDiffFast_s32_e32 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (9 / 2 : ℝ) * y1 * y2 * u

def fgDPreCDiffFast_s32 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (fgDPreCDiffFast_s32_e01 s y2 u) (fgDPreCDiffFast_s32_e02 s y1 y2 u) (fgDPreCDiffFast_s32_e03 s y1 u)) (fin4R (fgDPreCDiffFast_s32_e10 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s32_e12 s y2 u) (fgDPreCDiffFast_s32_e13 s y2 u)) (fin4R (fgDPreCDiffFast_s32_e20 s y1 y2 u) (fgDPreCDiffFast_s32_e21 s y2 u) ((0 : ℝ)) (fgDPreCDiffFast_s32_e23 s y1 y2 u)) (fin4R (fgDPreCDiffFast_s32_e30 s y1 u) (fgDPreCDiffFast_s32_e31 s y2 u) (fgDPreCDiffFast_s32_e32 s y1 y2 u) ((0 : ℝ)))


def fgDPreCDiffFast_s33 : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


def fgDPreCDiffFast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fin4R4 (fin4R3 (fgDPreCDiffFast_s00) (fgDPreCDiffFast_s01 s y1 y2 u) (fgDPreCDiffFast_s02 s y1 y2 u) (fgDPreCDiffFast_s03 s y1 y2 u)) (fin4R3 (fgDPreCDiffFast_s10 s y1 y2 u) (fgDPreCDiffFast_s11) (fgDPreCDiffFast_s12 s y1 y2 u) (fgDPreCDiffFast_s13 s y1 y2 u)) (fin4R3 (fgDPreCDiffFast_s20 s y1 y2 u) (fgDPreCDiffFast_s21 s y1 y2 u) (fgDPreCDiffFast_s22) (fgDPreCDiffFast_s23 s y1 y2 u)) (fin4R3 (fgDPreCDiffFast_s30 s y1 y2 u) (fgDPreCDiffFast_s31 s y1 y2 u) (fgDPreCDiffFast_s32 s y1 y2 u) (fgDPreCDiffFast_s33))

def fgR2Fast_s0_e0 (s u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * u ^ 4 - (297 / 4 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2

def fgR2Fast_s0_e1 (s y1 u : ℝ) : ℝ :=
  -((945 / 8 : ℝ) * s ^ 5 * y1 * u ^ 4) + (297 / 4 : ℝ) * s ^ 5 * y1 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 * y1 + (621 / 4 : ℝ) * s ^ 3 * y1 * u ^ 4 - (189 / 2 : ℝ) * s ^ 3 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 * y1 - (405 / 8 : ℝ) * s * y1 * u ^ 4 + (117 / 4 : ℝ) * s * y1 * u ^ 2 + (9 / 8 : ℝ) * s * y1

def fgR2Fast_s0_e2 (s y2 u : ℝ) : ℝ :=
  -((945 / 8 : ℝ) * s ^ 5 * y2 * u ^ 4) + (297 / 4 : ℝ) * s ^ 5 * y2 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 * y2 + (621 / 4 : ℝ) * s ^ 3 * y2 * u ^ 4 - (189 / 2 : ℝ) * s ^ 3 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 * y2 - (405 / 8 : ℝ) * s * y2 * u ^ 4 + (117 / 4 : ℝ) * s * y2 * u ^ 2 + (9 / 8 : ℝ) * s * y2

def fgR2Fast_s0_e3 (s u : ℝ) : ℝ :=
  -((945 / 8 : ℝ) * s ^ 5 * u ^ 5) + (513 / 4 : ℝ) * s ^ 5 * u ^ 3 - (189 / 8 : ℝ) * s ^ 5 * u + (621 / 4 : ℝ) * s ^ 3 * u ^ 5 - (423 / 2 : ℝ) * s ^ 3 * u ^ 3 + (189 / 4 : ℝ) * s ^ 3 * u - (405 / 8 : ℝ) * s * u ^ 5 + (297 / 4 : ℝ) * s * u ^ 3 - (153 / 8 : ℝ) * s * u

def fgR2Fast_s0 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Fast_s0_e0 s u) (fgR2Fast_s0_e1 s y1 u) (fgR2Fast_s0_e2 s y2 u) (fgR2Fast_s0_e3 s u)


def fgR2Fast_s1_e0 (s y1 u : ℝ) : ℝ :=
  -((945 / 8 : ℝ) * s ^ 5 * y1 * u ^ 4) + (297 / 4 : ℝ) * s ^ 5 * y1 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 * y1 + (621 / 4 : ℝ) * s ^ 3 * y1 * u ^ 4 - (189 / 2 : ℝ) * s ^ 3 * y1 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 * y1 - (405 / 8 : ℝ) * s * y1 * u ^ 4 + (117 / 4 : ℝ) * s * y1 * u ^ 2 + (9 / 8 : ℝ) * s * y1

def fgR2Fast_s1_e1 (s y2 u : ℝ) : ℝ :=
  -((855 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 4) + (45 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2 - (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 - (855 / 8 : ℝ) * s ^ 6 * u ^ 6 + (315 / 2 : ℝ) * s ^ 6 * u ^ 4 - (423 / 8 : ℝ) * s ^ 6 * u ^ 2 + (225 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (279 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 + (225 : ℝ) * s ^ 4 * u ^ 6 - (2295 / 8 : ℝ) * s ^ 4 * u ^ 4 + (135 / 2 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (891 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 - (891 / 8 : ℝ) * s ^ 2 * u ^ 6 + (459 / 4 : ℝ) * s ^ 2 * u ^ 4 - (99 / 8 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (27 / 4 : ℝ) * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * u ^ 6 + (9 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ)

def fgR2Fast_s1_e2 (s y1 y2 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 4 - (45 : ℝ) * s ^ 6 * y1 * y2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 * y1 * y2 - (225 : ℝ) * s ^ 4 * y1 * y2 * u ^ 4 + (279 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 * y1 * y2 + (891 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 * y1 * y2 - (27 / 4 : ℝ) * y1 * y2 * u ^ 4 - (9 / 4 : ℝ) * y1 * y2 * u ^ 2

def fgR2Fast_s1_e3 (s y1 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y1 * u ^ 5 - (405 / 4 : ℝ) * s ^ 6 * y1 * u ^ 3 + (99 / 8 : ℝ) * s ^ 6 * y1 * u - (225 : ℝ) * s ^ 4 * y1 * u ^ 5 + (495 / 2 : ℝ) * s ^ 4 * y1 * u ^ 3 - (117 / 4 : ℝ) * s ^ 4 * y1 * u + (891 / 8 : ℝ) * s ^ 2 * y1 * u ^ 5 - (513 / 4 : ℝ) * s ^ 2 * y1 * u ^ 3 + (99 / 8 : ℝ) * s ^ 2 * y1 * u - (27 / 4 : ℝ) * y1 * u ^ 5 + (9 : ℝ) * y1 * u ^ 3

def fgR2Fast_s1 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Fast_s1_e0 s y1 u) (fgR2Fast_s1_e1 s y2 u) (fgR2Fast_s1_e2 s y1 y2 u) (fgR2Fast_s1_e3 s y1 u)


def fgR2Fast_s2_e0 (s y2 u : ℝ) : ℝ :=
  -((945 / 8 : ℝ) * s ^ 5 * y2 * u ^ 4) + (297 / 4 : ℝ) * s ^ 5 * y2 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 * y2 + (621 / 4 : ℝ) * s ^ 3 * y2 * u ^ 4 - (189 / 2 : ℝ) * s ^ 3 * y2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 * y2 - (405 / 8 : ℝ) * s * y2 * u ^ 4 + (117 / 4 : ℝ) * s * y2 * u ^ 2 + (9 / 8 : ℝ) * s * y2

def fgR2Fast_s2_e1 (s y1 y2 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 4 - (45 : ℝ) * s ^ 6 * y1 * y2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 * y1 * y2 - (225 : ℝ) * s ^ 4 * y1 * y2 * u ^ 4 + (279 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 * y1 * y2 + (891 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 * y1 * y2 - (27 / 4 : ℝ) * y1 * y2 * u ^ 4 - (9 / 4 : ℝ) * y1 * y2 * u ^ 2

def fgR2Fast_s2_e2 (s y2 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 4 - (45 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 + (45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (27 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 8 : ℝ) * s ^ 6 - (225 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 + (279 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 + (63 / 8 : ℝ) * s ^ 4 * u ^ 4 + (63 / 8 : ℝ) * s ^ 4 + (891 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 - (81 / 8 : ℝ) * s ^ 2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * u ^ 2 - (63 / 8 : ℝ) * s ^ 2 - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 2 + (45 / 8 : ℝ) * u ^ 4 - (9 / 2 : ℝ) * u ^ 2 + (9 / 8 : ℝ)

def fgR2Fast_s2_e3 (s y2 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y2 * u ^ 5 - (405 / 4 : ℝ) * s ^ 6 * y2 * u ^ 3 + (99 / 8 : ℝ) * s ^ 6 * y2 * u - (225 : ℝ) * s ^ 4 * y2 * u ^ 5 + (495 / 2 : ℝ) * s ^ 4 * y2 * u ^ 3 - (117 / 4 : ℝ) * s ^ 4 * y2 * u + (891 / 8 : ℝ) * s ^ 2 * y2 * u ^ 5 - (513 / 4 : ℝ) * s ^ 2 * y2 * u ^ 3 + (99 / 8 : ℝ) * s ^ 2 * y2 * u - (27 / 4 : ℝ) * y2 * u ^ 5 + (9 : ℝ) * y2 * u ^ 3

def fgR2Fast_s2 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Fast_s2_e0 s y2 u) (fgR2Fast_s2_e1 s y1 y2 u) (fgR2Fast_s2_e2 s y2 u) (fgR2Fast_s2_e3 s y2 u)


def fgR2Fast_s3_e0 (s u : ℝ) : ℝ :=
  -((945 / 8 : ℝ) * s ^ 5 * u ^ 5) + (513 / 4 : ℝ) * s ^ 5 * u ^ 3 - (189 / 8 : ℝ) * s ^ 5 * u + (621 / 4 : ℝ) * s ^ 3 * u ^ 5 - (423 / 2 : ℝ) * s ^ 3 * u ^ 3 + (189 / 4 : ℝ) * s ^ 3 * u - (405 / 8 : ℝ) * s * u ^ 5 + (297 / 4 : ℝ) * s * u ^ 3 - (153 / 8 : ℝ) * s * u

def fgR2Fast_s3_e1 (s y1 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y1 * u ^ 5 - (405 / 4 : ℝ) * s ^ 6 * y1 * u ^ 3 + (99 / 8 : ℝ) * s ^ 6 * y1 * u - (225 : ℝ) * s ^ 4 * y1 * u ^ 5 + (495 / 2 : ℝ) * s ^ 4 * y1 * u ^ 3 - (117 / 4 : ℝ) * s ^ 4 * y1 * u + (891 / 8 : ℝ) * s ^ 2 * y1 * u ^ 5 - (513 / 4 : ℝ) * s ^ 2 * y1 * u ^ 3 + (99 / 8 : ℝ) * s ^ 2 * y1 * u - (27 / 4 : ℝ) * y1 * u ^ 5 + (9 : ℝ) * y1 * u ^ 3

def fgR2Fast_s3_e2 (s y2 u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * y2 * u ^ 5 - (405 / 4 : ℝ) * s ^ 6 * y2 * u ^ 3 + (99 / 8 : ℝ) * s ^ 6 * y2 * u - (225 : ℝ) * s ^ 4 * y2 * u ^ 5 + (495 / 2 : ℝ) * s ^ 4 * y2 * u ^ 3 - (117 / 4 : ℝ) * s ^ 4 * y2 * u + (891 / 8 : ℝ) * s ^ 2 * y2 * u ^ 5 - (513 / 4 : ℝ) * s ^ 2 * y2 * u ^ 3 + (99 / 8 : ℝ) * s ^ 2 * y2 * u - (27 / 4 : ℝ) * y2 * u ^ 5 + (9 : ℝ) * y2 * u ^ 3

def fgR2Fast_s3_e3 (s u : ℝ) : ℝ :=
  (855 / 8 : ℝ) * s ^ 6 * u ^ 6 - (1215 / 8 : ℝ) * s ^ 6 * u ^ 4 + (369 / 8 : ℝ) * s ^ 6 * u ^ 2 - (9 / 8 : ℝ) * s ^ 6 - (225 : ℝ) * s ^ 4 * u ^ 6 + (3465 / 8 : ℝ) * s ^ 4 * u ^ 4 - (351 / 2 : ℝ) * s ^ 4 * u ^ 2 + (63 / 8 : ℝ) * s ^ 4 + (891 / 8 : ℝ) * s ^ 2 * u ^ 6 - (2025 / 8 : ℝ) * s ^ 2 * u ^ 4 + (981 / 8 : ℝ) * s ^ 2 * u ^ 2 - (63 / 8 : ℝ) * s ^ 2 - (27 / 4 : ℝ) * u ^ 6 + (207 / 8 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ)

def fgR2Fast_s3 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Fast_s3_e0 s u) (fgR2Fast_s3_e1 s y1 u) (fgR2Fast_s3_e2 s y2 u) (fgR2Fast_s3_e3 s u)


def fgR2Fast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fgR2Fast_s0 s y1 y2 u) (fgR2Fast_s1 s y1 y2 u) (fgR2Fast_s2 s y1 y2 u) (fgR2Fast_s3 s y1 y2 u)

def fgR3Fast_s0_e1 (s y2 u : ℝ) : ℝ :=
  (135 / 16 : ℝ) * s ^ 9 * y2 * u ^ 5 - (81 / 16 : ℝ) * s ^ 9 * y2 * u ^ 3 - (459 / 4 : ℝ) * s ^ 7 * y2 * u ^ 5 + (189 / 2 : ℝ) * s ^ 7 * y2 * u ^ 3 + (1161 / 8 : ℝ) * s ^ 5 * y2 * u ^ 5 - (1161 / 8 : ℝ) * s ^ 5 * y2 * u ^ 3 - (243 / 4 : ℝ) * s ^ 3 * y2 * u ^ 5 + (81 : ℝ) * s ^ 3 * y2 * u ^ 3 - (81 / 16 : ℝ) * s * y2 * u ^ 5 + (27 / 16 : ℝ) * s * y2 * u ^ 3

def fgR3Fast_s0_e2 (s y1 u : ℝ) : ℝ :=
  -((135 / 16 : ℝ) * s ^ 9 * y1 * u ^ 5) + (81 / 16 : ℝ) * s ^ 9 * y1 * u ^ 3 + (459 / 4 : ℝ) * s ^ 7 * y1 * u ^ 5 - (189 / 2 : ℝ) * s ^ 7 * y1 * u ^ 3 - (1161 / 8 : ℝ) * s ^ 5 * y1 * u ^ 5 + (1161 / 8 : ℝ) * s ^ 5 * y1 * u ^ 3 + (243 / 4 : ℝ) * s ^ 3 * y1 * u ^ 5 - (81 : ℝ) * s ^ 3 * y1 * u ^ 3 + (81 / 16 : ℝ) * s * y1 * u ^ 5 - (27 / 16 : ℝ) * s * y1 * u ^ 3

def fgR3Fast_s0 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R ((0 : ℝ)) (fgR3Fast_s0_e1 s y2 u) (fgR3Fast_s0_e2 s y1 u) ((0 : ℝ))


def fgR3Fast_s1_e0 (s y2 u : ℝ) : ℝ :=
  (135 / 16 : ℝ) * s ^ 9 * y2 * u ^ 5 - (81 / 16 : ℝ) * s ^ 9 * y2 * u ^ 3 - (459 / 4 : ℝ) * s ^ 7 * y2 * u ^ 5 + (189 / 2 : ℝ) * s ^ 7 * y2 * u ^ 3 + (1161 / 8 : ℝ) * s ^ 5 * y2 * u ^ 5 - (1161 / 8 : ℝ) * s ^ 5 * y2 * u ^ 3 - (243 / 4 : ℝ) * s ^ 3 * y2 * u ^ 5 + (81 : ℝ) * s ^ 3 * y2 * u ^ 3 - (81 / 16 : ℝ) * s * y2 * u ^ 5 + (27 / 16 : ℝ) * s * y2 * u ^ 3

def fgR3Fast_s1_e1 (s y1 y2 u : ℝ) : ℝ :=
  (405 / 8 : ℝ) * s ^ 8 * y1 * y2 * u ^ 5 - (567 / 8 : ℝ) * s ^ 8 * y1 * y2 * u ^ 3 + (81 / 4 : ℝ) * s ^ 6 * y1 * y2 * u ^ 5 + (513 / 4 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 - (135 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (243 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 + (243 / 4 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (27 / 4 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (81 / 8 : ℝ) * y1 * y2 * u ^ 5 + (27 / 8 : ℝ) * y1 * y2 * u ^ 3

def fgR3Fast_s1_e2 (s y2 u : ℝ) : ℝ :=
  (405 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 5 - (567 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 3 + (405 / 16 : ℝ) * s ^ 8 * u ^ 7 - (243 / 4 : ℝ) * s ^ 8 * u ^ 5 + (567 / 16 : ℝ) * s ^ 8 * u ^ 3 + (81 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 5 + (513 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 + (81 / 8 : ℝ) * s ^ 6 * u ^ 7 + (54 : ℝ) * s ^ 6 * u ^ 5 - (513 / 8 : ℝ) * s ^ 6 * u ^ 3 - (135 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (243 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (135 / 4 : ℝ) * s ^ 4 * u ^ 7 - (27 : ℝ) * s ^ 4 * u ^ 5 + (243 / 4 : ℝ) * s ^ 4 * u ^ 3 + (243 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (27 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (243 / 8 : ℝ) * s ^ 2 * u ^ 7 - (27 : ℝ) * s ^ 2 * u ^ 5 - (27 / 8 : ℝ) * s ^ 2 * u ^ 3 - (81 / 8 : ℝ) * y2 ^ 2 * u ^ 5 + (27 / 8 : ℝ) * y2 ^ 2 * u ^ 3 - (81 / 16 : ℝ) * u ^ 7 + (27 / 4 : ℝ) * u ^ 5 - (27 / 16 : ℝ) * u ^ 3

def fgR3Fast_s1_e3 (s y2 u : ℝ) : ℝ :=
  (405 / 16 : ℝ) * s ^ 8 * y2 * u ^ 6 - (729 / 16 : ℝ) * s ^ 8 * y2 * u ^ 4 + (81 / 8 : ℝ) * s ^ 8 * y2 * u ^ 2 + (81 / 8 : ℝ) * s ^ 6 * y2 * u ^ 6 + (243 / 2 : ℝ) * s ^ 6 * y2 * u ^ 4 - (459 / 8 : ℝ) * s ^ 6 * y2 * u ^ 2 - (135 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6 - (1053 / 8 : ℝ) * s ^ 4 * y2 * u ^ 4 + (567 / 8 : ℝ) * s ^ 4 * y2 * u ^ 2 + (243 / 8 : ℝ) * s ^ 2 * y2 * u ^ 6 + (27 : ℝ) * s ^ 2 * y2 * u ^ 4 - (189 / 8 : ℝ) * s ^ 2 * y2 * u ^ 2 - (81 / 16 : ℝ) * y2 * u ^ 6 + (27 / 16 : ℝ) * y2 * u ^ 4

def fgR3Fast_s1 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR3Fast_s1_e0 s y2 u) (fgR3Fast_s1_e1 s y1 y2 u) (fgR3Fast_s1_e2 s y2 u) (fgR3Fast_s1_e3 s y2 u)


def fgR3Fast_s2_e0 (s y1 u : ℝ) : ℝ :=
  -((135 / 16 : ℝ) * s ^ 9 * y1 * u ^ 5) + (81 / 16 : ℝ) * s ^ 9 * y1 * u ^ 3 + (459 / 4 : ℝ) * s ^ 7 * y1 * u ^ 5 - (189 / 2 : ℝ) * s ^ 7 * y1 * u ^ 3 - (1161 / 8 : ℝ) * s ^ 5 * y1 * u ^ 5 + (1161 / 8 : ℝ) * s ^ 5 * y1 * u ^ 3 + (243 / 4 : ℝ) * s ^ 3 * y1 * u ^ 5 - (81 : ℝ) * s ^ 3 * y1 * u ^ 3 + (81 / 16 : ℝ) * s * y1 * u ^ 5 - (27 / 16 : ℝ) * s * y1 * u ^ 3

def fgR3Fast_s2_e1 (s y2 u : ℝ) : ℝ :=
  (405 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 5 - (567 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 3 + (405 / 16 : ℝ) * s ^ 8 * u ^ 7 - (243 / 4 : ℝ) * s ^ 8 * u ^ 5 + (567 / 16 : ℝ) * s ^ 8 * u ^ 3 + (81 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 5 + (513 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 + (81 / 8 : ℝ) * s ^ 6 * u ^ 7 + (54 : ℝ) * s ^ 6 * u ^ 5 - (513 / 8 : ℝ) * s ^ 6 * u ^ 3 - (135 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (243 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (135 / 4 : ℝ) * s ^ 4 * u ^ 7 - (27 : ℝ) * s ^ 4 * u ^ 5 + (243 / 4 : ℝ) * s ^ 4 * u ^ 3 + (243 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (27 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (243 / 8 : ℝ) * s ^ 2 * u ^ 7 - (27 : ℝ) * s ^ 2 * u ^ 5 - (27 / 8 : ℝ) * s ^ 2 * u ^ 3 - (81 / 8 : ℝ) * y2 ^ 2 * u ^ 5 + (27 / 8 : ℝ) * y2 ^ 2 * u ^ 3 - (81 / 16 : ℝ) * u ^ 7 + (27 / 4 : ℝ) * u ^ 5 - (27 / 16 : ℝ) * u ^ 3

def fgR3Fast_s2_e2 (s y1 y2 u : ℝ) : ℝ :=
  -((405 / 8 : ℝ) * s ^ 8 * y1 * y2 * u ^ 5) + (567 / 8 : ℝ) * s ^ 8 * y1 * y2 * u ^ 3 - (81 / 4 : ℝ) * s ^ 6 * y1 * y2 * u ^ 5 - (513 / 4 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 + (135 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 + (243 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (243 / 4 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (27 / 4 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (81 / 8 : ℝ) * y1 * y2 * u ^ 5 - (27 / 8 : ℝ) * y1 * y2 * u ^ 3

def fgR3Fast_s2_e3 (s y1 u : ℝ) : ℝ :=
  -((405 / 16 : ℝ) * s ^ 8 * y1 * u ^ 6) + (729 / 16 : ℝ) * s ^ 8 * y1 * u ^ 4 - (81 / 8 : ℝ) * s ^ 8 * y1 * u ^ 2 - (81 / 8 : ℝ) * s ^ 6 * y1 * u ^ 6 - (243 / 2 : ℝ) * s ^ 6 * y1 * u ^ 4 + (459 / 8 : ℝ) * s ^ 6 * y1 * u ^ 2 + (135 / 4 : ℝ) * s ^ 4 * y1 * u ^ 6 + (1053 / 8 : ℝ) * s ^ 4 * y1 * u ^ 4 - (567 / 8 : ℝ) * s ^ 4 * y1 * u ^ 2 - (243 / 8 : ℝ) * s ^ 2 * y1 * u ^ 6 - (27 : ℝ) * s ^ 2 * y1 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * y1 * u ^ 2 + (81 / 16 : ℝ) * y1 * u ^ 6 - (27 / 16 : ℝ) * y1 * u ^ 4

def fgR3Fast_s2 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR3Fast_s2_e0 s y1 u) (fgR3Fast_s2_e1 s y2 u) (fgR3Fast_s2_e2 s y1 y2 u) (fgR3Fast_s2_e3 s y1 u)


def fgR3Fast_s3_e1 (s y2 u : ℝ) : ℝ :=
  (405 / 16 : ℝ) * s ^ 8 * y2 * u ^ 6 - (729 / 16 : ℝ) * s ^ 8 * y2 * u ^ 4 + (81 / 8 : ℝ) * s ^ 8 * y2 * u ^ 2 + (81 / 8 : ℝ) * s ^ 6 * y2 * u ^ 6 + (243 / 2 : ℝ) * s ^ 6 * y2 * u ^ 4 - (459 / 8 : ℝ) * s ^ 6 * y2 * u ^ 2 - (135 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6 - (1053 / 8 : ℝ) * s ^ 4 * y2 * u ^ 4 + (567 / 8 : ℝ) * s ^ 4 * y2 * u ^ 2 + (243 / 8 : ℝ) * s ^ 2 * y2 * u ^ 6 + (27 : ℝ) * s ^ 2 * y2 * u ^ 4 - (189 / 8 : ℝ) * s ^ 2 * y2 * u ^ 2 - (81 / 16 : ℝ) * y2 * u ^ 6 + (27 / 16 : ℝ) * y2 * u ^ 4

def fgR3Fast_s3_e2 (s y1 u : ℝ) : ℝ :=
  -((405 / 16 : ℝ) * s ^ 8 * y1 * u ^ 6) + (729 / 16 : ℝ) * s ^ 8 * y1 * u ^ 4 - (81 / 8 : ℝ) * s ^ 8 * y1 * u ^ 2 - (81 / 8 : ℝ) * s ^ 6 * y1 * u ^ 6 - (243 / 2 : ℝ) * s ^ 6 * y1 * u ^ 4 + (459 / 8 : ℝ) * s ^ 6 * y1 * u ^ 2 + (135 / 4 : ℝ) * s ^ 4 * y1 * u ^ 6 + (1053 / 8 : ℝ) * s ^ 4 * y1 * u ^ 4 - (567 / 8 : ℝ) * s ^ 4 * y1 * u ^ 2 - (243 / 8 : ℝ) * s ^ 2 * y1 * u ^ 6 - (27 : ℝ) * s ^ 2 * y1 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * y1 * u ^ 2 + (81 / 16 : ℝ) * y1 * u ^ 6 - (27 / 16 : ℝ) * y1 * u ^ 4

def fgR3Fast_s3 (s y1 y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R ((0 : ℝ)) (fgR3Fast_s3_e1 s y2 u) (fgR3Fast_s3_e2 s y1 u) ((0 : ℝ))


def fgR3Fast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fgR3Fast_s0 s y1 y2 u) (fgR3Fast_s1 s y1 y2 u) (fgR3Fast_s2 s y1 y2 u) (fgR3Fast_s3 s y1 y2 u)

theorem eq_of_sub_eq_mul_hsph {A B Q y1 y2 u : ℝ}
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (h : A - B = Q * (y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1)) : A = B := by
  rw [hsph, mul_zero] at h
  linarith

private def fgHCert (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) (-((3 / 2 : ℝ) * s * y2 * u)) ((3 / 2 : ℝ) * s * y1 * u) ((0 : ℝ))) (fin4R (-((3 / 2 : ℝ) * s * y2 * u)) (-((3 : ℝ) * y1 * y2 * u)) (-((9 / 2 : ℝ) * s ^ 2 * u) + (3 / 2 : ℝ) * y1 ^ 2 * u - (3 / 2 : ℝ) * y2 ^ 2 * u + (3 / 2 : ℝ) * u) (-((3 / 2 : ℝ) * y2 * u ^ 2))) (fin4R ((3 / 2 : ℝ) * s * y1 * u) (-((9 / 2 : ℝ) * s ^ 2 * u) + (3 / 2 : ℝ) * y1 ^ 2 * u - (3 / 2 : ℝ) * y2 ^ 2 * u + (3 / 2 : ℝ) * u) ((3 : ℝ) * y1 * y2 * u) ((3 / 2 : ℝ) * y1 * u ^ 2)) (fin4R ((0 : ℝ)) (-((3 / 2 : ℝ) * y2 * u ^ 2)) ((3 / 2 : ℝ) * y1 * u ^ 2) ((0 : ℝ)))

private def fgD1Cert_s0_e10 (s y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 * u) - (3 / 2 : ℝ) * y1 ^ 2 * y2 * u - (3 / 2 : ℝ) * y2 ^ 3 * u - (3 / 2 : ℝ) * y2 * u ^ 3 - (3 / 2 : ℝ) * y2 * u

private def fgD1Cert_s0_e11 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s * y1 * y2 * u

private def fgD1Cert_s0_e12 (s y1 y2 u : ℝ) : ℝ :=
  -((3 / 2 : ℝ) * s ^ 3 * u) - (3 / 2 : ℝ) * s * y1 ^ 2 * u + (3 : ℝ) * s * y2 ^ 2 * u - (3 / 2 : ℝ) * s * u ^ 3 - (3 / 2 : ℝ) * s * u

private def fgD1Cert_s0_e13 (s y1 y2 u : ℝ) : ℝ :=
  -((3 / 2 : ℝ) * s ^ 3 * y2) - (3 / 2 : ℝ) * s * y1 ^ 2 * y2 - (3 / 2 : ℝ) * s * y2 ^ 3 + (3 : ℝ) * s * y2 * u ^ 2 - (3 / 2 : ℝ) * s * y2

private def fgD1Cert_s0_e20 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * y1 * u + (3 / 2 : ℝ) * y1 ^ 3 * u + (3 / 2 : ℝ) * y1 * y2 ^ 2 * u + (3 / 2 : ℝ) * y1 * u ^ 3 + (3 / 2 : ℝ) * y1 * u

private def fgD1Cert_s0_e21 (s y1 y2 u : ℝ) : ℝ :=
  -((6 : ℝ) * s ^ 3 * u) - (3 : ℝ) * s * y1 ^ 2 * u + (3 / 2 : ℝ) * s * y2 ^ 2 * u + (3 / 2 : ℝ) * s * u ^ 3 - (3 : ℝ) * s * u

private def fgD1Cert_s0_e22 (s y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s * y1 * y2 * u)

private def fgD1Cert_s0_e23 (s y1 y2 u : ℝ) : ℝ :=
  (3 / 2 : ℝ) * s ^ 3 * y1 + (3 / 2 : ℝ) * s * y1 ^ 3 + (3 / 2 : ℝ) * s * y1 * y2 ^ 2 - (3 : ℝ) * s * y1 * u ^ 2 + (3 / 2 : ℝ) * s * y1

private def fgD1Cert_s0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R (fgD1Cert_s0_e10 s y1 y2 u) (fgD1Cert_s0_e11 s y1 y2 u) (fgD1Cert_s0_e12 s y1 y2 u) (fgD1Cert_s0_e13 s y1 y2 u)) (fin4R (fgD1Cert_s0_e20 s y1 y2 u) (fgD1Cert_s0_e21 s y1 y2 u) (fgD1Cert_s0_e22 s y1 y2 u) (fgD1Cert_s0_e23 s y1 y2 u)) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


private def fgD1Cert_s1_e00 (s y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y2 * u) - (3 / 2 : ℝ) * y1 ^ 2 * y2 * u - (3 / 2 : ℝ) * y2 ^ 3 * u - (3 / 2 : ℝ) * y2 * u ^ 3 - (3 / 2 : ℝ) * y2 * u

private def fgD1Cert_s1_e01 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s * y1 * y2 * u

private def fgD1Cert_s1_e02 (s y1 y2 u : ℝ) : ℝ :=
  -((3 / 2 : ℝ) * s ^ 3 * u) - (3 / 2 : ℝ) * s * y1 ^ 2 * u + (3 : ℝ) * s * y2 ^ 2 * u - (3 / 2 : ℝ) * s * u ^ 3 - (3 / 2 : ℝ) * s * u

private def fgD1Cert_s1_e03 (s y1 y2 u : ℝ) : ℝ :=
  -((3 / 2 : ℝ) * s ^ 3 * y2) - (3 / 2 : ℝ) * s * y1 ^ 2 * y2 - (3 / 2 : ℝ) * s * y2 ^ 3 + (3 : ℝ) * s * y2 * u ^ 2 - (3 / 2 : ℝ) * s * y2

private def fgD1Cert_s1_e10 (s y1 y2 u : ℝ) : ℝ :=
  (18 : ℝ) * s * y1 * y2 * u

private def fgD1Cert_s1_e11 (s y1 y2 u : ℝ) : ℝ :=
  -((36 : ℝ) * s ^ 2 * y2 * u) + (6 : ℝ) * y1 ^ 2 * y2 * u - (3 : ℝ) * y2 ^ 3 * u - (3 : ℝ) * y2 * u ^ 3 + (6 : ℝ) * y2 * u

private def fgD1Cert_s1_e12 (s y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s ^ 2 * y1 * u - (3 : ℝ) * y1 ^ 3 * u + (6 : ℝ) * y1 * y2 ^ 2 * u - (3 : ℝ) * y1 * u ^ 3 - (3 : ℝ) * y1 * u

private def fgD1Cert_s1_e13 (s y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s ^ 2 * y1 * y2 - (3 : ℝ) * y1 ^ 3 * y2 - (3 : ℝ) * y1 * y2 ^ 3 + (6 : ℝ) * y1 * y2 * u ^ 2 - (3 : ℝ) * y1 * y2

private def fgD1Cert_s1_e20 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 ^ 2 * u) + (9 : ℝ) * s * y2 ^ 2 * u - (9 : ℝ) * s * u

private def fgD1Cert_s1_e21 (s y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 2 * y1 * u - (3 / 2 : ℝ) * y1 ^ 3 * u + (15 / 2 : ℝ) * y1 * y2 ^ 2 * u + (3 : ℝ) * y1 * u ^ 3 - (3 / 2 : ℝ) * y1 * u

private def fgD1Cert_s1_e22 (s y1 y2 u : ℝ) : ℝ :=
  (63 / 2 : ℝ) * s ^ 2 * y2 * u - (15 / 2 : ℝ) * y1 ^ 2 * y2 * u + (3 / 2 : ℝ) * y2 ^ 3 * u - (3 : ℝ) * y2 * u ^ 3 - (15 / 2 : ℝ) * y2 * u

private def fgD1Cert_s1_e23 (s y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y1 ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 + (45 / 2 : ℝ) * s ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 + (3 / 2 : ℝ) * y1 ^ 4 - (3 : ℝ) * y1 ^ 2 * u ^ 2 + (3 / 2 : ℝ) * y1 ^ 2 - (3 / 2 : ℝ) * y2 ^ 4 + (3 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y2 ^ 2 - (9 / 2 : ℝ) * u ^ 2 + (3 / 2 : ℝ)

private def fgD1Cert_s1_e30 (s y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y2 * u ^ 2

private def fgD1Cert_s1_e31 (y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * y1 * y2 * u ^ 2

private def fgD1Cert_s1_e32 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y1 ^ 2 * u ^ 2 + (3 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * u ^ 4 - (3 / 2 : ℝ) * u ^ 2

private def fgD1Cert_s1_e33 (s y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s ^ 2 * y2 * u - (3 : ℝ) * y1 ^ 2 * y2 * u - (3 : ℝ) * y2 ^ 3 * u + (3 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

private def fgD1Cert_s1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD1Cert_s1_e00 s y1 y2 u) (fgD1Cert_s1_e01 s y1 y2 u) (fgD1Cert_s1_e02 s y1 y2 u) (fgD1Cert_s1_e03 s y1 y2 u)) (fin4R (fgD1Cert_s1_e10 s y1 y2 u) (fgD1Cert_s1_e11 s y1 y2 u) (fgD1Cert_s1_e12 s y1 y2 u) (fgD1Cert_s1_e13 s y1 y2 u)) (fin4R (fgD1Cert_s1_e20 s y1 y2 u) (fgD1Cert_s1_e21 s y1 y2 u) (fgD1Cert_s1_e22 s y1 y2 u) (fgD1Cert_s1_e23 s y1 y2 u)) (fin4R (fgD1Cert_s1_e30 s y2 u) (fgD1Cert_s1_e31 y1 y2 u) (fgD1Cert_s1_e32 s y1 y2 u) (fgD1Cert_s1_e33 s y1 y2 u))


private def fgD1Cert_s2_e00 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * y1 * u + (3 / 2 : ℝ) * y1 ^ 3 * u + (3 / 2 : ℝ) * y1 * y2 ^ 2 * u + (3 / 2 : ℝ) * y1 * u ^ 3 + (3 / 2 : ℝ) * y1 * u

private def fgD1Cert_s2_e01 (s y1 y2 u : ℝ) : ℝ :=
  -((6 : ℝ) * s ^ 3 * u) - (3 : ℝ) * s * y1 ^ 2 * u + (3 / 2 : ℝ) * s * y2 ^ 2 * u + (3 / 2 : ℝ) * s * u ^ 3 - (3 : ℝ) * s * u

private def fgD1Cert_s2_e02 (s y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s * y1 * y2 * u)

private def fgD1Cert_s2_e03 (s y1 y2 u : ℝ) : ℝ :=
  (3 / 2 : ℝ) * s ^ 3 * y1 + (3 / 2 : ℝ) * s * y1 ^ 3 + (3 / 2 : ℝ) * s * y1 * y2 ^ 2 - (3 : ℝ) * s * y1 * u ^ 2 + (3 / 2 : ℝ) * s * y1

private def fgD1Cert_s2_e10 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 ^ 2 * u) + (9 : ℝ) * s * y2 ^ 2 * u - (9 : ℝ) * s * u

private def fgD1Cert_s2_e11 (s y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 2 * y1 * u - (3 / 2 : ℝ) * y1 ^ 3 * u + (15 / 2 : ℝ) * y1 * y2 ^ 2 * u + (3 : ℝ) * y1 * u ^ 3 - (3 / 2 : ℝ) * y1 * u

private def fgD1Cert_s2_e12 (s y1 y2 u : ℝ) : ℝ :=
  (63 / 2 : ℝ) * s ^ 2 * y2 * u - (15 / 2 : ℝ) * y1 ^ 2 * y2 * u + (3 / 2 : ℝ) * y2 ^ 3 * u - (3 : ℝ) * y2 * u ^ 3 - (15 / 2 : ℝ) * y2 * u

private def fgD1Cert_s2_e13 (s y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * s ^ 2 * y1 ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 + (45 / 2 : ℝ) * s ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 + (3 / 2 : ℝ) * y1 ^ 4 - (3 : ℝ) * y1 ^ 2 * u ^ 2 + (3 / 2 : ℝ) * y1 ^ 2 - (3 / 2 : ℝ) * y2 ^ 4 + (3 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y2 ^ 2 - (9 / 2 : ℝ) * u ^ 2 + (3 / 2 : ℝ)

private def fgD1Cert_s2_e20 (s y1 y2 u : ℝ) : ℝ :=
  -((18 : ℝ) * s * y1 * y2 * u)

private def fgD1Cert_s2_e21 (s y1 y2 u : ℝ) : ℝ :=
  (36 : ℝ) * s ^ 2 * y2 * u - (6 : ℝ) * y1 ^ 2 * y2 * u + (3 : ℝ) * y2 ^ 3 * u + (3 : ℝ) * y2 * u ^ 3 - (6 : ℝ) * y2 * u

private def fgD1Cert_s2_e22 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s ^ 2 * y1 * u) + (3 : ℝ) * y1 ^ 3 * u - (6 : ℝ) * y1 * y2 ^ 2 * u + (3 : ℝ) * y1 * u ^ 3 + (3 : ℝ) * y1 * u

private def fgD1Cert_s2_e23 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s ^ 2 * y1 * y2) + (3 : ℝ) * y1 ^ 3 * y2 + (3 : ℝ) * y1 * y2 ^ 3 - (6 : ℝ) * y1 * y2 * u ^ 2 + (3 : ℝ) * y1 * y2

private def fgD1Cert_s2_e30 (s y1 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 * u ^ 2)

private def fgD1Cert_s2_e31 (s y1 y2 u : ℝ) : ℝ :=
  (18 : ℝ) * s ^ 2 * u ^ 2 - (3 : ℝ) * y1 ^ 2 * u ^ 2 + (3 / 2 : ℝ) * y2 ^ 2 * u ^ 2 + (3 / 2 : ℝ) * u ^ 4 - (3 : ℝ) * u ^ 2

private def fgD1Cert_s2_e32 (y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * y1 * y2 * u ^ 2)

private def fgD1Cert_s2_e33 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s ^ 2 * y1 * u) + (3 : ℝ) * y1 ^ 3 * u + (3 : ℝ) * y1 * y2 ^ 2 * u - (3 / 2 : ℝ) * y1 * u ^ 3 + (3 : ℝ) * y1 * u

private def fgD1Cert_s2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD1Cert_s2_e00 s y1 y2 u) (fgD1Cert_s2_e01 s y1 y2 u) (fgD1Cert_s2_e02 s y1 y2 u) (fgD1Cert_s2_e03 s y1 y2 u)) (fin4R (fgD1Cert_s2_e10 s y1 y2 u) (fgD1Cert_s2_e11 s y1 y2 u) (fgD1Cert_s2_e12 s y1 y2 u) (fgD1Cert_s2_e13 s y1 y2 u)) (fin4R (fgD1Cert_s2_e20 s y1 y2 u) (fgD1Cert_s2_e21 s y1 y2 u) (fgD1Cert_s2_e22 s y1 y2 u) (fgD1Cert_s2_e23 s y1 y2 u)) (fin4R (fgD1Cert_s2_e30 s y1 u) (fgD1Cert_s2_e31 s y1 y2 u) (fgD1Cert_s2_e32 y1 y2 u) (fgD1Cert_s2_e33 s y1 y2 u))


private def fgD1Cert_s3_e10 (s y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y2 * u ^ 2

private def fgD1Cert_s3_e11 (y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * y1 * y2 * u ^ 2

private def fgD1Cert_s3_e12 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 2 : ℝ) * s ^ 2 * u ^ 2 - (3 / 2 : ℝ) * y1 ^ 2 * u ^ 2 + (3 : ℝ) * y2 ^ 2 * u ^ 2 - (3 / 2 : ℝ) * u ^ 4 - (3 / 2 : ℝ) * u ^ 2

private def fgD1Cert_s3_e13 (s y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s ^ 2 * y2 * u - (3 : ℝ) * y1 ^ 2 * y2 * u - (3 : ℝ) * y2 ^ 3 * u + (3 / 2 : ℝ) * y2 * u ^ 3 - (3 : ℝ) * y2 * u

private def fgD1Cert_s3_e20 (s y1 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y1 * u ^ 2)

private def fgD1Cert_s3_e21 (s y1 y2 u : ℝ) : ℝ :=
  (18 : ℝ) * s ^ 2 * u ^ 2 - (3 : ℝ) * y1 ^ 2 * u ^ 2 + (3 / 2 : ℝ) * y2 ^ 2 * u ^ 2 + (3 / 2 : ℝ) * u ^ 4 - (3 : ℝ) * u ^ 2

private def fgD1Cert_s3_e22 (y1 y2 u : ℝ) : ℝ :=
  -((9 / 2 : ℝ) * y1 * y2 * u ^ 2)

private def fgD1Cert_s3_e23 (s y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s ^ 2 * y1 * u) + (3 : ℝ) * y1 ^ 3 * u + (3 : ℝ) * y1 * y2 ^ 2 * u - (3 / 2 : ℝ) * y1 * u ^ 3 + (3 : ℝ) * y1 * u

private def fgD1Cert_s3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ))) (fin4R (fgD1Cert_s3_e10 s y2 u) (fgD1Cert_s3_e11 y1 y2 u) (fgD1Cert_s3_e12 s y1 y2 u) (fgD1Cert_s3_e13 s y1 y2 u)) (fin4R (fgD1Cert_s3_e20 s y1 u) (fgD1Cert_s3_e21 s y1 y2 u) (fgD1Cert_s3_e22 y1 y2 u) (fgD1Cert_s3_e23 s y1 y2 u)) (fin4R ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)) ((0 : ℝ)))


private def fgD1Cert (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fin4R3 (fgD1Cert_s0 s y1 y2 u) (fgD1Cert_s1 s y1 y2 u) (fgD1Cert_s2 s y1 y2 u) (fgD1Cert_s3 s y1 y2 u)

def fgD2Fast_p01_d00 (s _y1 y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * s * y2 * u)

private def fgD2Cert_p01_d00 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d01 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u + (9 / 2 : ℝ) * y1 * y2 * u

private def fgD2Cert_p01_d01 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d02 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u - (9 / 2 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u - (3 / 2 : ℝ) * u

private def fgD2Cert_p01_d02 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d03 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 2 * y2 + (9 / 2 : ℝ) * y2 * u ^ 2 - (3 / 2 : ℝ) * y2

private def fgD2Cert_p01_d03 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d11 (s _y1 y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * y2 ^ 3 * u + (105 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3 - (45 : ℝ) * s ^ 3 * y2 * u + (45 / 2 : ℝ) * s * y2 ^ 3 * u + (45 / 2 : ℝ) * s * y2 * u ^ 3 - (18 : ℝ) * s * y2 * u

private def fgD2Cert_p01_d11 (s _y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y2 * u) - (45 / 2 : ℝ) * s * y2 * u

def fgD2Fast_p01_d12 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y1 * y2 ^ 2 * u) + (15 / 2 : ℝ) * s ^ 3 * y1 * u - (45 / 2 : ℝ) * s * y1 * y2 ^ 2 * u + (9 / 2 : ℝ) * s * y1 * u

private def fgD2Cert_p01_d12 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d13 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2) + (15 / 2 : ℝ) * s ^ 3 * y1 * y2 - (45 / 2 : ℝ) * s * y1 * y2 * u ^ 2 + (9 / 2 : ℝ) * s * y1 * y2

private def fgD2Cert_p01_d13 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d22 (s _y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y2 ^ 3 * u) + (45 / 2 : ℝ) * s ^ 3 * y2 * u - (45 / 2 : ℝ) * s * y2 ^ 3 * u + (27 / 2 : ℝ) * s * y2 * u

private def fgD2Cert_p01_d22 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d23 (s _y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 + (15 / 2 : ℝ) * s ^ 3 * u ^ 2 - (3 / 2 : ℝ) * s ^ 3 - (45 / 2 : ℝ) * s * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * s * y2 ^ 2 + (9 / 2 : ℝ) * s * u ^ 2 - (3 / 2 : ℝ) * s

private def fgD2Cert_p01_d23 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01_d33 (s _y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3) + (45 / 2 : ℝ) * s ^ 3 * y2 * u - (45 / 2 : ℝ) * s * y2 * u ^ 3 + (27 / 2 : ℝ) * s * y2 * u

private def fgD2Cert_p01_d33 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p01 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p01_d00 s y1 y2 u) (fgD2Fast_p01_d01 s y1 y2 u) (fgD2Fast_p01_d02 s y1 y2 u) (fgD2Fast_p01_d03 s y1 y2 u)) (fin4R (fgD2Fast_p01_d01 s y1 y2 u) (fgD2Fast_p01_d11 s y1 y2 u) (fgD2Fast_p01_d12 s y1 y2 u) (fgD2Fast_p01_d13 s y1 y2 u)) (fin4R (fgD2Fast_p01_d02 s y1 y2 u) (fgD2Fast_p01_d12 s y1 y2 u) (fgD2Fast_p01_d22 s y1 y2 u) (fgD2Fast_p01_d23 s y1 y2 u)) (fin4R (fgD2Fast_p01_d03 s y1 y2 u) (fgD2Fast_p01_d13 s y1 y2 u) (fgD2Fast_p01_d23 s y1 y2 u) (fgD2Fast_p01_d33 s y1 y2 u))

private def fgD2Cert_p01 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p01_d00 s y1 y2 u) (fgD2Cert_p01_d01 s y1 y2 u) (fgD2Cert_p01_d02 s y1 y2 u) (fgD2Cert_p01_d03 s y1 y2 u)) (fin4R (fgD2Cert_p01_d01 s y1 y2 u) (fgD2Cert_p01_d11 s y1 y2 u) (fgD2Cert_p01_d12 s y1 y2 u) (fgD2Cert_p01_d13 s y1 y2 u)) (fin4R (fgD2Cert_p01_d02 s y1 y2 u) (fgD2Cert_p01_d12 s y1 y2 u) (fgD2Cert_p01_d22 s y1 y2 u) (fgD2Cert_p01_d23 s y1 y2 u)) (fin4R (fgD2Cert_p01_d03 s y1 y2 u) (fgD2Cert_p01_d13 s y1 y2 u) (fgD2Cert_p01_d23 s y1 y2 u) (fgD2Cert_p01_d33 s y1 y2 u))

def fgD2Fast_p02_d00 (s y1 _y2 u : ℝ) : ℝ :=
  (9 : ℝ) * s * y1 * u

private def fgD2Cert_p02_d00 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p02_d01 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 / 2 : ℝ) * s ^ 2 * u ^ 3 - (18 : ℝ) * s ^ 2 * u + (9 / 2 : ℝ) * y2 ^ 2 * u + (9 / 2 : ℝ) * u ^ 3 - (3 : ℝ) * u

private def fgD2Cert_p02_d01 (s _y1 _y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * u) - (9 / 2 : ℝ) * u

def fgD2Fast_p02_d02 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) - (9 / 2 : ℝ) * y1 * y2 * u

private def fgD2Cert_p02_d02 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p02_d03 (s y1 _y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2) + (9 / 2 : ℝ) * s ^ 2 * y1 - (9 / 2 : ℝ) * y1 * u ^ 2 + (3 / 2 : ℝ) * y1

private def fgD2Cert_p02_d03 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p02_d11 (s y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y1 * y2 ^ 2 * u) - (105 / 2 : ℝ) * s ^ 3 * y1 * u ^ 3 + (30 : ℝ) * s ^ 3 * y1 * u - (45 / 2 : ℝ) * s * y1 * y2 ^ 2 * u - (45 / 2 : ℝ) * s * y1 * u ^ 3 + (9 : ℝ) * s * y1 * u

private def fgD2Cert_p02_d11 (s y1 _y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * y1 * u + (45 / 2 : ℝ) * s * y1 * u

def fgD2Fast_p02_d12 (s _y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y2 ^ 3 * u) - (105 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3 + (45 : ℝ) * s ^ 3 * y2 * u - (45 / 2 : ℝ) * s * y2 ^ 3 * u - (45 / 2 : ℝ) * s * y2 * u ^ 3 + (18 : ℝ) * s * y2 * u

private def fgD2Cert_p02_d12 (s _y1 y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * y2 * u + (45 / 2 : ℝ) * s * y2 * u

def fgD2Fast_p02_d13 (s _y1 y2 u : ℝ) : ℝ :=
  -((105 / 2 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (15 / 2 : ℝ) * s ^ 3 * y2 ^ 2 - (105 / 2 : ℝ) * s ^ 3 * u ^ 4 + (105 / 2 : ℝ) * s ^ 3 * u ^ 2 - (6 : ℝ) * s ^ 3 - (45 / 2 : ℝ) * s * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * s * y2 ^ 2 - (45 / 2 : ℝ) * s * u ^ 4 + (45 / 2 : ℝ) * s * u ^ 2 - (3 : ℝ) * s

private def fgD2Cert_p02_d13 (s _y1 _y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * u ^ 2 - (15 / 2 : ℝ) * s ^ 3 + (45 / 2 : ℝ) * s * u ^ 2 - (9 / 2 : ℝ) * s

def fgD2Fast_p02_d22 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * y1 * y2 ^ 2 * u - (15 / 2 : ℝ) * s ^ 3 * y1 * u + (45 / 2 : ℝ) * s * y1 * y2 ^ 2 * u - (9 / 2 : ℝ) * s * y1 * u

private def fgD2Cert_p02_d22 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p02_d23 (s y1 y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (15 / 2 : ℝ) * s ^ 3 * y1 * y2 + (45 / 2 : ℝ) * s * y1 * y2 * u ^ 2 - (9 / 2 : ℝ) * s * y1 * y2

private def fgD2Cert_p02_d23 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p02_d33 (s y1 _y2 u : ℝ) : ℝ :=
  (105 / 2 : ℝ) * s ^ 3 * y1 * u ^ 3 - (45 / 2 : ℝ) * s ^ 3 * y1 * u + (45 / 2 : ℝ) * s * y1 * u ^ 3 - (27 / 2 : ℝ) * s * y1 * u

private def fgD2Cert_p02_d33 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p02 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p02_d00 s y1 y2 u) (fgD2Fast_p02_d01 s y1 y2 u) (fgD2Fast_p02_d02 s y1 y2 u) (fgD2Fast_p02_d03 s y1 y2 u)) (fin4R (fgD2Fast_p02_d01 s y1 y2 u) (fgD2Fast_p02_d11 s y1 y2 u) (fgD2Fast_p02_d12 s y1 y2 u) (fgD2Fast_p02_d13 s y1 y2 u)) (fin4R (fgD2Fast_p02_d02 s y1 y2 u) (fgD2Fast_p02_d12 s y1 y2 u) (fgD2Fast_p02_d22 s y1 y2 u) (fgD2Fast_p02_d23 s y1 y2 u)) (fin4R (fgD2Fast_p02_d03 s y1 y2 u) (fgD2Fast_p02_d13 s y1 y2 u) (fgD2Fast_p02_d23 s y1 y2 u) (fgD2Fast_p02_d33 s y1 y2 u))

private def fgD2Cert_p02 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p02_d00 s y1 y2 u) (fgD2Cert_p02_d01 s y1 y2 u) (fgD2Cert_p02_d02 s y1 y2 u) (fgD2Cert_p02_d03 s y1 y2 u)) (fin4R (fgD2Cert_p02_d01 s y1 y2 u) (fgD2Cert_p02_d11 s y1 y2 u) (fgD2Cert_p02_d12 s y1 y2 u) (fgD2Cert_p02_d13 s y1 y2 u)) (fin4R (fgD2Cert_p02_d02 s y1 y2 u) (fgD2Cert_p02_d12 s y1 y2 u) (fgD2Cert_p02_d22 s y1 y2 u) (fgD2Cert_p02_d23 s y1 y2 u)) (fin4R (fgD2Cert_p02_d03 s y1 y2 u) (fgD2Cert_p02_d13 s y1 y2 u) (fgD2Cert_p02_d23 s y1 y2 u) (fgD2Cert_p02_d33 s y1 y2 u))

def fgD2Fast_p11_d00 (_s y1 y2 u : ℝ) : ℝ :=
  (18 : ℝ) * y1 * y2 * u

private def fgD2Cert_p11_d00 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p11_d01 (s _y1 y2 u : ℝ) : ℝ :=
  (90 : ℝ) * s * y2 ^ 3 * u + (90 : ℝ) * s * y2 * u ^ 3 - (72 : ℝ) * s * y2 * u

private def fgD2Cert_p11_d01 (s _y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y2 * u)

def fgD2Fast_p11_d02 (s y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y1 * y2 ^ 2 * u) + (18 : ℝ) * s * y1 * u

private def fgD2Cert_p11_d02 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p11_d03 (s y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y1 * y2 * u ^ 2) + (18 : ℝ) * s * y1 * y2

private def fgD2Cert_p11_d03 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p11_d11 (s y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y1 * y2 ^ 3 * u) - (315 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (180 : ℝ) * s ^ 2 * y1 * y2 * u + (45 : ℝ) * y1 * y2 ^ 3 * u + (45 : ℝ) * y1 * y2 * u ^ 3 - (18 : ℝ) * y1 * y2 * u

private def fgD2Cert_p11_d11 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 * u - (45 : ℝ) * y1 * y2 * u

def fgD2Fast_p11_d12 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y2 ^ 4 * u) - (315 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (315 : ℝ) * s ^ 2 * y2 ^ 2 * u + (45 : ℝ) * s ^ 2 * u ^ 3 - (36 : ℝ) * s ^ 2 * u + (45 : ℝ) * y2 ^ 4 * u + (45 : ℝ) * y2 ^ 2 * u ^ 3 - (45 : ℝ) * y2 ^ 2 * u - (9 : ℝ) * u ^ 3 + (6 : ℝ) * u

private def fgD2Cert_p11_d12 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 ^ 2 * u - (45 : ℝ) * s ^ 2 * u - (45 : ℝ) * y2 ^ 2 * u + (9 : ℝ) * u

def fgD2Fast_p11_d13 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2) + (45 : ℝ) * s ^ 2 * y2 ^ 3 - (315 : ℝ) * s ^ 2 * y2 * u ^ 4 + (315 : ℝ) * s ^ 2 * y2 * u ^ 2 - (36 : ℝ) * s ^ 2 * y2 + (45 : ℝ) * y2 ^ 3 * u ^ 2 - (9 : ℝ) * y2 ^ 3 + (45 : ℝ) * y2 * u ^ 4 - (45 : ℝ) * y2 * u ^ 2 + (6 : ℝ) * y2

private def fgD2Cert_p11_d13 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 * u ^ 2 - (45 : ℝ) * s ^ 2 * y2 - (45 : ℝ) * y2 * u ^ 2 + (9 : ℝ) * y2

def fgD2Fast_p11_d22 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 ^ 3 * u - (135 : ℝ) * s ^ 2 * y1 * y2 * u - (45 : ℝ) * y1 * y2 ^ 3 * u + (27 : ℝ) * y1 * y2 * u

private def fgD2Cert_p11_d22 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p11_d23 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 - (45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 - (45 : ℝ) * s ^ 2 * y1 * u ^ 2 + (9 : ℝ) * s ^ 2 * y1 - (45 : ℝ) * y1 * y2 ^ 2 * u ^ 2 + (9 : ℝ) * y1 * y2 ^ 2 + (9 : ℝ) * y1 * u ^ 2 - (3 : ℝ) * y1

private def fgD2Cert_p11_d23 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p11_d33 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (135 : ℝ) * s ^ 2 * y1 * y2 * u - (45 : ℝ) * y1 * y2 * u ^ 3 + (27 : ℝ) * y1 * y2 * u

private def fgD2Cert_p11_d33 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p11 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p11_d00 s y1 y2 u) (fgD2Fast_p11_d01 s y1 y2 u) (fgD2Fast_p11_d02 s y1 y2 u) (fgD2Fast_p11_d03 s y1 y2 u)) (fin4R (fgD2Fast_p11_d01 s y1 y2 u) (fgD2Fast_p11_d11 s y1 y2 u) (fgD2Fast_p11_d12 s y1 y2 u) (fgD2Fast_p11_d13 s y1 y2 u)) (fin4R (fgD2Fast_p11_d02 s y1 y2 u) (fgD2Fast_p11_d12 s y1 y2 u) (fgD2Fast_p11_d22 s y1 y2 u) (fgD2Fast_p11_d23 s y1 y2 u)) (fin4R (fgD2Fast_p11_d03 s y1 y2 u) (fgD2Fast_p11_d13 s y1 y2 u) (fgD2Fast_p11_d23 s y1 y2 u) (fgD2Fast_p11_d33 s y1 y2 u))

private def fgD2Cert_p11 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p11_d00 s y1 y2 u) (fgD2Cert_p11_d01 s y1 y2 u) (fgD2Cert_p11_d02 s y1 y2 u) (fgD2Cert_p11_d03 s y1 y2 u)) (fin4R (fgD2Cert_p11_d01 s y1 y2 u) (fgD2Cert_p11_d11 s y1 y2 u) (fgD2Cert_p11_d12 s y1 y2 u) (fgD2Cert_p11_d13 s y1 y2 u)) (fin4R (fgD2Cert_p11_d02 s y1 y2 u) (fgD2Cert_p11_d12 s y1 y2 u) (fgD2Cert_p11_d22 s y1 y2 u) (fgD2Cert_p11_d23 s y1 y2 u)) (fin4R (fgD2Cert_p11_d03 s y1 y2 u) (fgD2Cert_p11_d13 s y1 y2 u) (fgD2Cert_p11_d23 s y1 y2 u) (fgD2Cert_p11_d33 s y1 y2 u))

def fgD2Fast_p12_d00 (_s _y1 y2 u : ℝ) : ℝ :=
  (18 : ℝ) * y2 ^ 2 * u + (9 : ℝ) * u ^ 3 - (9 : ℝ) * u

private def fgD2Cert_p12_d00 (_s _y1 _y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * u)

def fgD2Fast_p12_d01 (s y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y1 * y2 ^ 2 * u) - (45 : ℝ) * s * y1 * u ^ 3 + (27 : ℝ) * s * y1 * u

private def fgD2Cert_p12_d01 (s y1 _y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s * y1 * u

def fgD2Fast_p12_d02 (s _y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y2 ^ 3 * u) - (45 : ℝ) * s * y2 * u ^ 3 + (63 : ℝ) * s * y2 * u

private def fgD2Cert_p12_d02 (s _y1 y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s * y2 * u

def fgD2Fast_p12_d03 (s _y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y2 ^ 2 * u ^ 2) + (18 : ℝ) * s * y2 ^ 2 - (45 : ℝ) * s * u ^ 4 + (54 : ℝ) * s * u ^ 2 - (9 : ℝ) * s

private def fgD2Cert_p12_d03 (s _y1 _y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s * u ^ 2 - (9 : ℝ) * s

def fgD2Fast_p12_d11 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y2 ^ 4 * u) - (945 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (675 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u - (315 / 2 : ℝ) * s ^ 2 * u ^ 5 + (405 / 2 : ℝ) * s ^ 2 * u ^ 3 - (54 : ℝ) * s ^ 2 * u + (45 : ℝ) * y2 ^ 4 * u + (135 / 2 : ℝ) * y2 ^ 2 * u ^ 3 - (81 / 2 : ℝ) * y2 ^ 2 * u + (45 / 2 : ℝ) * u ^ 5 - (45 / 2 : ℝ) * u ^ 3 + (3 : ℝ) * u

private def fgD2Cert_p12_d11 (s y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 ^ 2 * u) + (315 : ℝ) * s ^ 2 * y2 ^ 2 * u + (315 / 2 : ℝ) * s ^ 2 * u ^ 3 - (45 : ℝ) * s ^ 2 * u + (45 / 2 : ℝ) * y1 ^ 2 * u - (45 : ℝ) * y2 ^ 2 * u - (45 / 2 : ℝ) * u ^ 3

def fgD2Fast_p12_d12 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 ^ 3 * u + (315 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (315 / 2 : ℝ) * s ^ 2 * y1 * y2 * u - (45 : ℝ) * y1 * y2 ^ 3 * u - (45 / 2 : ℝ) * y1 * y2 * u ^ 3 + (45 / 2 : ℝ) * y1 * y2 * u

private def fgD2Cert_p12_d12 (s y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 * y2 * u) + (45 / 2 : ℝ) * y1 * y2 * u

def fgD2Fast_p12_d13 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 - (45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 + (315 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 - (135 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y1 - (45 : ℝ) * y1 * y2 ^ 2 * u ^ 2 + (9 : ℝ) * y1 * y2 ^ 2 - (45 / 2 : ℝ) * y1 * u ^ 4 + (18 : ℝ) * y1 * u ^ 2 - (3 / 2 : ℝ) * y1

private def fgD2Cert_p12_d13 (s y1 _y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2) + (45 / 2 : ℝ) * s ^ 2 * y1 + (45 / 2 : ℝ) * y1 * u ^ 2 - (9 / 2 : ℝ) * y1

def fgD2Fast_p12_d22 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 ^ 4 * u + (315 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (585 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u - (45 / 2 : ℝ) * s ^ 2 * u ^ 3 + (63 / 2 : ℝ) * s ^ 2 * u - (45 : ℝ) * y2 ^ 4 * u - (45 / 2 : ℝ) * y2 ^ 2 * u ^ 3 + (99 / 2 : ℝ) * y2 ^ 2 * u + (9 / 2 : ℝ) * u ^ 3 - (15 / 2 : ℝ) * u

private def fgD2Cert_p12_d22 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u) + (45 / 2 : ℝ) * s ^ 2 * u + (45 / 2 : ℝ) * y2 ^ 2 * u - (9 / 2 : ℝ) * u

def fgD2Fast_p12_d23 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (45 : ℝ) * s ^ 2 * y2 ^ 3 + (315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 - (225 : ℝ) * s ^ 2 * y2 * u ^ 2 + (63 / 2 : ℝ) * s ^ 2 * y2 - (45 : ℝ) * y2 ^ 3 * u ^ 2 + (9 : ℝ) * y2 ^ 3 - (45 / 2 : ℝ) * y2 * u ^ 4 + (36 : ℝ) * y2 * u ^ 2 - (15 / 2 : ℝ) * y2

private def fgD2Cert_p12_d23 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2) + (45 / 2 : ℝ) * s ^ 2 * y2 + (45 / 2 : ℝ) * y2 * u ^ 2 - (9 / 2 : ℝ) * y2

def fgD2Fast_p12_d33 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (135 : ℝ) * s ^ 2 * y2 ^ 2 * u + (315 / 2 : ℝ) * s ^ 2 * u ^ 5 - (225 : ℝ) * s ^ 2 * u ^ 3 + (135 / 2 : ℝ) * s ^ 2 * u - (45 : ℝ) * y2 ^ 2 * u ^ 3 + (27 : ℝ) * y2 ^ 2 * u - (45 / 2 : ℝ) * u ^ 5 + (36 : ℝ) * u ^ 3 - (27 / 2 : ℝ) * u

private def fgD2Cert_p12_d33 (s _y1 _y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * u ^ 3) + (135 / 2 : ℝ) * s ^ 2 * u + (45 / 2 : ℝ) * u ^ 3 - (27 / 2 : ℝ) * u

def fgD2Fast_p12 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p12_d00 s y1 y2 u) (fgD2Fast_p12_d01 s y1 y2 u) (fgD2Fast_p12_d02 s y1 y2 u) (fgD2Fast_p12_d03 s y1 y2 u)) (fin4R (fgD2Fast_p12_d01 s y1 y2 u) (fgD2Fast_p12_d11 s y1 y2 u) (fgD2Fast_p12_d12 s y1 y2 u) (fgD2Fast_p12_d13 s y1 y2 u)) (fin4R (fgD2Fast_p12_d02 s y1 y2 u) (fgD2Fast_p12_d12 s y1 y2 u) (fgD2Fast_p12_d22 s y1 y2 u) (fgD2Fast_p12_d23 s y1 y2 u)) (fin4R (fgD2Fast_p12_d03 s y1 y2 u) (fgD2Fast_p12_d13 s y1 y2 u) (fgD2Fast_p12_d23 s y1 y2 u) (fgD2Fast_p12_d33 s y1 y2 u))

private def fgD2Cert_p12 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p12_d00 s y1 y2 u) (fgD2Cert_p12_d01 s y1 y2 u) (fgD2Cert_p12_d02 s y1 y2 u) (fgD2Cert_p12_d03 s y1 y2 u)) (fin4R (fgD2Cert_p12_d01 s y1 y2 u) (fgD2Cert_p12_d11 s y1 y2 u) (fgD2Cert_p12_d12 s y1 y2 u) (fgD2Cert_p12_d13 s y1 y2 u)) (fin4R (fgD2Cert_p12_d02 s y1 y2 u) (fgD2Cert_p12_d12 s y1 y2 u) (fgD2Cert_p12_d22 s y1 y2 u) (fgD2Cert_p12_d23 s y1 y2 u)) (fin4R (fgD2Cert_p12_d03 s y1 y2 u) (fgD2Cert_p12_d13 s y1 y2 u) (fgD2Cert_p12_d23 s y1 y2 u) (fgD2Cert_p12_d33 s y1 y2 u))

def fgD2Fast_p13_d00 (_s _y1 y2 u : ℝ) : ℝ :=
  (9 : ℝ) * y2 * u ^ 2

private def fgD2Cert_p13_d00 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d01 (s y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s * y1 * y2 * u ^ 2)

private def fgD2Cert_p13_d01 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d02 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s * y2 ^ 2 * u ^ 2) + (9 : ℝ) * s * u ^ 2

private def fgD2Cert_p13_d02 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d03 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s * y2 * u ^ 3) + (18 : ℝ) * s * y2 * u

private def fgD2Cert_p13_d03 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d11 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2) - (315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 + (135 : ℝ) * s ^ 2 * y2 * u ^ 2 + (45 / 2 : ℝ) * y2 ^ 3 * u ^ 2 + (45 / 2 : ℝ) * y2 * u ^ 4 - (18 : ℝ) * y2 * u ^ 2

private def fgD2Cert_p13_d11 (s _y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (45 / 2 : ℝ) * y2 * u ^ 2

def fgD2Fast_p13_d12 (s y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 - (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 - (45 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y1 * u ^ 2

private def fgD2Cert_p13_d12 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d13 (s y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (45 : ℝ) * s ^ 2 * y1 * y2 * u - (45 / 2 : ℝ) * y1 * y2 * u ^ 3 + (9 : ℝ) * y1 * y2 * u

private def fgD2Cert_p13_d13 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d22 (s _y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (135 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (45 / 2 : ℝ) * y2 ^ 3 * u ^ 2 + (27 / 2 : ℝ) * y2 * u ^ 2

private def fgD2Cert_p13_d22 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d23 (s _y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (45 : ℝ) * s ^ 2 * y2 ^ 2 * u - (45 / 2 : ℝ) * s ^ 2 * u ^ 3 + (9 : ℝ) * s ^ 2 * u - (45 / 2 : ℝ) * y2 ^ 2 * u ^ 3 + (9 : ℝ) * y2 ^ 2 * u + (9 / 2 : ℝ) * u ^ 3 - (3 : ℝ) * u

private def fgD2Cert_p13_d23 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13_d33 (s _y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 - (225 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (9 : ℝ) * s ^ 2 * y2 - (45 / 2 : ℝ) * y2 * u ^ 4 + (45 / 2 : ℝ) * y2 * u ^ 2 - (3 : ℝ) * y2

private def fgD2Cert_p13_d33 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p13 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p13_d00 s y1 y2 u) (fgD2Fast_p13_d01 s y1 y2 u) (fgD2Fast_p13_d02 s y1 y2 u) (fgD2Fast_p13_d03 s y1 y2 u)) (fin4R (fgD2Fast_p13_d01 s y1 y2 u) (fgD2Fast_p13_d11 s y1 y2 u) (fgD2Fast_p13_d12 s y1 y2 u) (fgD2Fast_p13_d13 s y1 y2 u)) (fin4R (fgD2Fast_p13_d02 s y1 y2 u) (fgD2Fast_p13_d12 s y1 y2 u) (fgD2Fast_p13_d22 s y1 y2 u) (fgD2Fast_p13_d23 s y1 y2 u)) (fin4R (fgD2Fast_p13_d03 s y1 y2 u) (fgD2Fast_p13_d13 s y1 y2 u) (fgD2Fast_p13_d23 s y1 y2 u) (fgD2Fast_p13_d33 s y1 y2 u))

private def fgD2Cert_p13 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p13_d00 s y1 y2 u) (fgD2Cert_p13_d01 s y1 y2 u) (fgD2Cert_p13_d02 s y1 y2 u) (fgD2Cert_p13_d03 s y1 y2 u)) (fin4R (fgD2Cert_p13_d01 s y1 y2 u) (fgD2Cert_p13_d11 s y1 y2 u) (fgD2Cert_p13_d12 s y1 y2 u) (fgD2Cert_p13_d13 s y1 y2 u)) (fin4R (fgD2Cert_p13_d02 s y1 y2 u) (fgD2Cert_p13_d12 s y1 y2 u) (fgD2Cert_p13_d22 s y1 y2 u) (fgD2Cert_p13_d23 s y1 y2 u)) (fin4R (fgD2Cert_p13_d03 s y1 y2 u) (fgD2Cert_p13_d13 s y1 y2 u) (fgD2Cert_p13_d23 s y1 y2 u) (fgD2Cert_p13_d33 s y1 y2 u))

def fgD2Fast_p22_d00 (_s y1 y2 u : ℝ) : ℝ :=
  -((18 : ℝ) * y1 * y2 * u)

private def fgD2Cert_p22_d00 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p22_d01 (s _y1 y2 u : ℝ) : ℝ :=
  -((90 : ℝ) * s * y2 ^ 3 * u) - (90 : ℝ) * s * y2 * u ^ 3 + (72 : ℝ) * s * y2 * u

private def fgD2Cert_p22_d01 (s _y1 y2 u : ℝ) : ℝ :=
  (90 : ℝ) * s * y2 * u

def fgD2Fast_p22_d02 (s y1 y2 u : ℝ) : ℝ :=
  (90 : ℝ) * s * y1 * y2 ^ 2 * u - (18 : ℝ) * s * y1 * u

private def fgD2Cert_p22_d02 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p22_d03 (s y1 y2 u : ℝ) : ℝ :=
  (90 : ℝ) * s * y1 * y2 * u ^ 2 - (18 : ℝ) * s * y1 * y2

private def fgD2Cert_p22_d03 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p22_d11 (s y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y1 * y2 ^ 3 * u + (315 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (180 : ℝ) * s ^ 2 * y1 * y2 * u - (45 : ℝ) * y1 * y2 ^ 3 * u - (45 : ℝ) * y1 * y2 * u ^ 3 + (18 : ℝ) * y1 * y2 * u

private def fgD2Cert_p22_d11 (s y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y1 * y2 * u) + (45 : ℝ) * y1 * y2 * u

def fgD2Fast_p22_d12 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 ^ 4 * u + (315 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (315 : ℝ) * s ^ 2 * y2 ^ 2 * u - (45 : ℝ) * s ^ 2 * u ^ 3 + (36 : ℝ) * s ^ 2 * u - (45 : ℝ) * y2 ^ 4 * u - (45 : ℝ) * y2 ^ 2 * u ^ 3 + (45 : ℝ) * y2 ^ 2 * u + (9 : ℝ) * u ^ 3 - (6 : ℝ) * u

private def fgD2Cert_p22_d12 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y2 ^ 2 * u) + (45 : ℝ) * s ^ 2 * u + (45 : ℝ) * y2 ^ 2 * u - (9 : ℝ) * u

def fgD2Fast_p22_d13 (s _y1 y2 u : ℝ) : ℝ :=
  (315 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (45 : ℝ) * s ^ 2 * y2 ^ 3 + (315 : ℝ) * s ^ 2 * y2 * u ^ 4 - (315 : ℝ) * s ^ 2 * y2 * u ^ 2 + (36 : ℝ) * s ^ 2 * y2 - (45 : ℝ) * y2 ^ 3 * u ^ 2 + (9 : ℝ) * y2 ^ 3 - (45 : ℝ) * y2 * u ^ 4 + (45 : ℝ) * y2 * u ^ 2 - (6 : ℝ) * y2

private def fgD2Cert_p22_d13 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y2 * u ^ 2) + (45 : ℝ) * s ^ 2 * y2 + (45 : ℝ) * y2 * u ^ 2 - (9 : ℝ) * y2

def fgD2Fast_p22_d22 (s y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y1 * y2 ^ 3 * u) + (135 : ℝ) * s ^ 2 * y1 * y2 * u + (45 : ℝ) * y1 * y2 ^ 3 * u - (27 : ℝ) * y1 * y2 * u

private def fgD2Cert_p22_d22 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p22_d23 (s y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2) + (45 : ℝ) * s ^ 2 * y1 * y2 ^ 2 + (45 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 : ℝ) * s ^ 2 * y1 + (45 : ℝ) * y1 * y2 ^ 2 * u ^ 2 - (9 : ℝ) * y1 * y2 ^ 2 - (9 : ℝ) * y1 * u ^ 2 + (3 : ℝ) * y1

private def fgD2Cert_p22_d23 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p22_d33 (s y1 y2 u : ℝ) : ℝ :=
  -((315 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3) + (135 : ℝ) * s ^ 2 * y1 * y2 * u + (45 : ℝ) * y1 * y2 * u ^ 3 - (27 : ℝ) * y1 * y2 * u

private def fgD2Cert_p22_d33 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p22 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p22_d00 s y1 y2 u) (fgD2Fast_p22_d01 s y1 y2 u) (fgD2Fast_p22_d02 s y1 y2 u) (fgD2Fast_p22_d03 s y1 y2 u)) (fin4R (fgD2Fast_p22_d01 s y1 y2 u) (fgD2Fast_p22_d11 s y1 y2 u) (fgD2Fast_p22_d12 s y1 y2 u) (fgD2Fast_p22_d13 s y1 y2 u)) (fin4R (fgD2Fast_p22_d02 s y1 y2 u) (fgD2Fast_p22_d12 s y1 y2 u) (fgD2Fast_p22_d22 s y1 y2 u) (fgD2Fast_p22_d23 s y1 y2 u)) (fin4R (fgD2Fast_p22_d03 s y1 y2 u) (fgD2Fast_p22_d13 s y1 y2 u) (fgD2Fast_p22_d23 s y1 y2 u) (fgD2Fast_p22_d33 s y1 y2 u))

private def fgD2Cert_p22 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p22_d00 s y1 y2 u) (fgD2Cert_p22_d01 s y1 y2 u) (fgD2Cert_p22_d02 s y1 y2 u) (fgD2Cert_p22_d03 s y1 y2 u)) (fin4R (fgD2Cert_p22_d01 s y1 y2 u) (fgD2Cert_p22_d11 s y1 y2 u) (fgD2Cert_p22_d12 s y1 y2 u) (fgD2Cert_p22_d13 s y1 y2 u)) (fin4R (fgD2Cert_p22_d02 s y1 y2 u) (fgD2Cert_p22_d12 s y1 y2 u) (fgD2Cert_p22_d22 s y1 y2 u) (fgD2Cert_p22_d23 s y1 y2 u)) (fin4R (fgD2Cert_p22_d03 s y1 y2 u) (fgD2Cert_p22_d13 s y1 y2 u) (fgD2Cert_p22_d23 s y1 y2 u) (fgD2Cert_p22_d33 s y1 y2 u))

def fgD2Fast_p23_d00 (_s y1 _y2 u : ℝ) : ℝ :=
  -((9 : ℝ) * y1 * u ^ 2)

private def fgD2Cert_p23_d00 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p23_d01 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 : ℝ) * s * y2 ^ 2 * u ^ 2) - (45 : ℝ) * s * u ^ 4 + (36 : ℝ) * s * u ^ 2

private def fgD2Cert_p23_d01 (s _y1 _y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s * u ^ 2

def fgD2Fast_p23_d02 (s y1 y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s * y1 * y2 * u ^ 2

private def fgD2Cert_p23_d02 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p23_d03 (s y1 _y2 u : ℝ) : ℝ :=
  (45 : ℝ) * s * y1 * u ^ 3 - (18 : ℝ) * s * y1 * u

private def fgD2Cert_p23_d03 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p23_d11 (s y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 + (315 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 - (90 : ℝ) * s ^ 2 * y1 * u ^ 2 - (45 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 - (45 / 2 : ℝ) * y1 * u ^ 4 + (9 : ℝ) * y1 * u ^ 2

private def fgD2Cert_p23_d11 (s y1 _y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2) + (45 / 2 : ℝ) * y1 * u ^ 2

def fgD2Fast_p23_d12 (s _y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 - (135 : ℝ) * s ^ 2 * y2 * u ^ 2 - (45 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (45 / 2 : ℝ) * y2 * u ^ 4 + (18 : ℝ) * y2 * u ^ 2

private def fgD2Cert_p23_d12 (s _y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2) + (45 / 2 : ℝ) * y2 * u ^ 2

def fgD2Fast_p23_d13 (s _y1 y2 u : ℝ) : ℝ :=
  (315 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (45 : ℝ) * s ^ 2 * y2 ^ 2 * u + (315 / 2 : ℝ) * s ^ 2 * u ^ 5 - (180 : ℝ) * s ^ 2 * u ^ 3 + (36 : ℝ) * s ^ 2 * u - (45 / 2 : ℝ) * y2 ^ 2 * u ^ 3 + (9 : ℝ) * y2 ^ 2 * u - (45 / 2 : ℝ) * u ^ 5 + (27 : ℝ) * u ^ 3 - (6 : ℝ) * u

private def fgD2Cert_p23_d13 (s _y1 _y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * u ^ 3) + (45 : ℝ) * s ^ 2 * u + (45 / 2 : ℝ) * u ^ 3 - (9 : ℝ) * u

def fgD2Fast_p23_d22 (s y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2) + (45 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 + (45 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 - (9 / 2 : ℝ) * y1 * u ^ 2

private def fgD2Cert_p23_d22 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p23_d23 (s y1 y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3) + (45 : ℝ) * s ^ 2 * y1 * y2 * u + (45 / 2 : ℝ) * y1 * y2 * u ^ 3 - (9 : ℝ) * y1 * y2 * u

private def fgD2Cert_p23_d23 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p23_d33 (s y1 _y2 u : ℝ) : ℝ :=
  -((315 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4) + (225 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 - (9 : ℝ) * s ^ 2 * y1 + (45 / 2 : ℝ) * y1 * u ^ 4 - (45 / 2 : ℝ) * y1 * u ^ 2 + (3 : ℝ) * y1

private def fgD2Cert_p23_d33 (_s _y1 _y2 _u : ℝ) : ℝ :=
  (0 : ℝ)

def fgD2Fast_p23 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Fast_p23_d00 s y1 y2 u) (fgD2Fast_p23_d01 s y1 y2 u) (fgD2Fast_p23_d02 s y1 y2 u) (fgD2Fast_p23_d03 s y1 y2 u)) (fin4R (fgD2Fast_p23_d01 s y1 y2 u) (fgD2Fast_p23_d11 s y1 y2 u) (fgD2Fast_p23_d12 s y1 y2 u) (fgD2Fast_p23_d13 s y1 y2 u)) (fin4R (fgD2Fast_p23_d02 s y1 y2 u) (fgD2Fast_p23_d12 s y1 y2 u) (fgD2Fast_p23_d22 s y1 y2 u) (fgD2Fast_p23_d23 s y1 y2 u)) (fin4R (fgD2Fast_p23_d03 s y1 y2 u) (fgD2Fast_p23_d13 s y1 y2 u) (fgD2Fast_p23_d23 s y1 y2 u) (fgD2Fast_p23_d33 s y1 y2 u))

private def fgD2Cert_p23 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fin4R (fgD2Cert_p23_d00 s y1 y2 u) (fgD2Cert_p23_d01 s y1 y2 u) (fgD2Cert_p23_d02 s y1 y2 u) (fgD2Cert_p23_d03 s y1 y2 u)) (fin4R (fgD2Cert_p23_d01 s y1 y2 u) (fgD2Cert_p23_d11 s y1 y2 u) (fgD2Cert_p23_d12 s y1 y2 u) (fgD2Cert_p23_d13 s y1 y2 u)) (fin4R (fgD2Cert_p23_d02 s y1 y2 u) (fgD2Cert_p23_d12 s y1 y2 u) (fgD2Cert_p23_d22 s y1 y2 u) (fgD2Cert_p23_d23 s y1 y2 u)) (fin4R (fgD2Cert_p23_d03 s y1 y2 u) (fgD2Cert_p23_d13 s y1 y2 u) (fgD2Cert_p23_d23 s y1 y2 u) (fgD2Cert_p23_d33 s y1 y2 u))

def fgD2Fast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fin4R4 (fin4R3 (fin4R2 (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0)) (fgD2Fast_p01 s y1 y2 u) (fgD2Fast_p02 s y1 y2 u) (fin4R2 (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0))) (fin4R3 (fgD2Fast_p01 s y1 y2 u) (fgD2Fast_p11 s y1 y2 u) (fgD2Fast_p12 s y1 y2 u) (fgD2Fast_p13 s y1 y2 u)) (fin4R3 (fgD2Fast_p02 s y1 y2 u) (fgD2Fast_p12 s y1 y2 u) (fgD2Fast_p22 s y1 y2 u) (fgD2Fast_p23 s y1 y2 u)) (fin4R3 (fin4R2 (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0)) (fgD2Fast_p13 s y1 y2 u) (fgD2Fast_p23 s y1 y2 u) (fin4R2 (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0) (fin4R 0 0 0 0)))

private def fgR2Cert_s0_e0 (s y2 u : ℝ) : ℝ :=
  (225 / 8 : ℝ) * s ^ 6 * u ^ 4 - (45 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 - (405 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 - (135 / 2 : ℝ) * s ^ 4 * u ^ 4 + (45 / 2 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 + (378 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 + (837 / 8 : ℝ) * s ^ 2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 - (27 : ℝ) * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * u ^ 4 - (9 : ℝ) * u ^ 2

private def fgR2Cert_s0_e2 (s y2 u : ℝ) : ℝ :=
  -((1755 / 4 : ℝ) * s ^ 5 * y2 * u ^ 4) + (405 / 2 : ℝ) * s ^ 5 * y2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * y2 - (405 : ℝ) * s ^ 3 * y2 ^ 3 * u ^ 2 + (135 : ℝ) * s ^ 3 * y2 * u ^ 4 - (9 / 2 : ℝ) * s ^ 3 * y2 + (81 : ℝ) * s * y2 ^ 3 * u ^ 2 - (81 / 4 : ℝ) * s * y2 * u ^ 4 + (27 / 2 : ℝ) * s * y2 * u ^ 2 + (9 / 4 : ℝ) * s * y2

private def fgR2Cert_s0_e3 (s y2 u : ℝ) : ℝ :=
  (945 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 3 - (135 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u + (135 / 4 : ℝ) * s ^ 5 * u ^ 5 - (27 / 4 : ℝ) * s ^ 5 * u - (765 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 3 + (225 : ℝ) * s ^ 3 * y2 ^ 2 * u - (225 : ℝ) * s ^ 3 * u ^ 5 + (90 : ℝ) * s ^ 3 * u ^ 3 - (9 : ℝ) * s ^ 3 * u + (297 / 2 : ℝ) * s * y2 ^ 2 * u ^ 3 - (135 / 2 : ℝ) * s * y2 ^ 2 * u + (189 / 4 : ℝ) * s * u ^ 5 - (9 / 4 : ℝ) * s * u

private def fgR2Cert_s0 (s y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Cert_s0_e0 s y2 u) ((0 : ℝ)) (fgR2Cert_s0_e2 s y2 u) (fgR2Cert_s0_e3 s y2 u)


private def fgR2Cert_s1_e1 (s y2 u : ℝ) : ℝ :=
  -((225 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2) + (315 / 4 : ℝ) * s ^ 6 * u ^ 4 - (135 / 4 : ℝ) * s ^ 6 * u ^ 2 + (2025 / 2 : ℝ) * s ^ 4 * y2 ^ 4 * u ^ 2 + (6075 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (945 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 + (2025 / 4 : ℝ) * s ^ 4 * u ^ 6 - (2655 / 4 : ℝ) * s ^ 4 * u ^ 4 + (351 / 2 : ℝ) * s ^ 4 * u ^ 2 - (405 : ℝ) * s ^ 2 * y2 ^ 4 * u ^ 2 - (1215 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (1215 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (27 : ℝ) * s ^ 2 * y2 ^ 2 - (405 / 2 : ℝ) * s ^ 2 * u ^ 6 + (837 / 4 : ℝ) * s ^ 2 * u ^ 4 - (135 / 4 : ℝ) * s ^ 2 * u ^ 2 + (81 / 2 : ℝ) * y2 ^ 4 * u ^ 2 + (243 / 4 : ℝ) * y2 ^ 2 * u ^ 4 - (81 / 2 : ℝ) * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 + (81 / 4 : ℝ) * u ^ 6 - (81 / 4 : ℝ) * u ^ 4

private def fgR2Cert_s1 (s y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R ((0 : ℝ)) (fgR2Cert_s1_e1 s y2 u) ((0 : ℝ)) ((0 : ℝ))


private def fgR2Cert_s2_e0 (s y2 u : ℝ) : ℝ :=
  -((1755 / 4 : ℝ) * s ^ 5 * y2 * u ^ 4) + (405 / 2 : ℝ) * s ^ 5 * y2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * y2 - (405 : ℝ) * s ^ 3 * y2 ^ 3 * u ^ 2 + (135 : ℝ) * s ^ 3 * y2 * u ^ 4 - (9 / 2 : ℝ) * s ^ 3 * y2 + (81 : ℝ) * s * y2 ^ 3 * u ^ 2 - (81 / 4 : ℝ) * s * y2 * u ^ 4 + (27 / 2 : ℝ) * s * y2 * u ^ 2 + (9 / 4 : ℝ) * s * y2

private def fgR2Cert_s2_e2 (s y2 u : ℝ) : ℝ :=
  -((225 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2) - (225 / 8 : ℝ) * s ^ 6 * u ^ 4 + (45 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 8 : ℝ) * s ^ 6 + (2025 / 2 : ℝ) * s ^ 4 * y2 ^ 4 * u ^ 2 + (2025 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (675 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 + (135 / 4 : ℝ) * s ^ 4 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * u ^ 2 - (9 / 4 : ℝ) * s ^ 4 - (405 : ℝ) * s ^ 2 * y2 ^ 4 * u ^ 2 - (405 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (459 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (27 : ℝ) * s ^ 2 * y2 ^ 2 - (81 / 8 : ℝ) * s ^ 2 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * u ^ 2 - (9 / 8 : ℝ) * s ^ 2 + (81 / 2 : ℝ) * y2 ^ 4 * u ^ 2 + (81 / 4 : ℝ) * y2 ^ 2 * u ^ 4 - (27 : ℝ) * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2

private def fgR2Cert_s2_e3 (s y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 6 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 6 * y2 * u + (2025 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 3 - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u + (2025 / 4 : ℝ) * s ^ 4 * y2 * u ^ 5 - (495 / 4 : ℝ) * s ^ 4 * y2 * u ^ 3 + (99 / 4 : ℝ) * s ^ 4 * y2 * u - (405 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 3 + (108 : ℝ) * s ^ 2 * y2 ^ 3 * u - (405 / 2 : ℝ) * s ^ 2 * y2 * u ^ 5 - (135 / 4 : ℝ) * s ^ 2 * y2 * u + (81 / 2 : ℝ) * y2 ^ 3 * u ^ 3 - (27 / 2 : ℝ) * y2 ^ 3 * u + (81 / 4 : ℝ) * y2 * u ^ 5 - (27 / 4 : ℝ) * y2 * u ^ 3 + (27 / 4 : ℝ) * y2 * u

private def fgR2Cert_s2 (s y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Cert_s2_e0 s y2 u) ((0 : ℝ)) (fgR2Cert_s2_e2 s y2 u) (fgR2Cert_s2_e3 s y2 u)


private def fgR2Cert_s3_e0 (s y2 u : ℝ) : ℝ :=
  (945 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 3 - (135 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u + (135 / 4 : ℝ) * s ^ 5 * u ^ 5 - (27 / 4 : ℝ) * s ^ 5 * u - (765 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 3 + (225 : ℝ) * s ^ 3 * y2 ^ 2 * u - (225 : ℝ) * s ^ 3 * u ^ 5 + (90 : ℝ) * s ^ 3 * u ^ 3 - (9 : ℝ) * s ^ 3 * u + (297 / 2 : ℝ) * s * y2 ^ 2 * u ^ 3 - (135 / 2 : ℝ) * s * y2 ^ 2 * u + (189 / 4 : ℝ) * s * u ^ 5 - (9 / 4 : ℝ) * s * u

private def fgR2Cert_s3_e2 (s y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 6 * y2 * u ^ 3) + (45 / 4 : ℝ) * s ^ 6 * y2 * u + (2025 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 3 - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u + (2025 / 4 : ℝ) * s ^ 4 * y2 * u ^ 5 - (495 / 4 : ℝ) * s ^ 4 * y2 * u ^ 3 + (99 / 4 : ℝ) * s ^ 4 * y2 * u - (405 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 3 + (108 : ℝ) * s ^ 2 * y2 ^ 3 * u - (405 / 2 : ℝ) * s ^ 2 * y2 * u ^ 5 - (135 / 4 : ℝ) * s ^ 2 * y2 * u + (81 / 2 : ℝ) * y2 ^ 3 * u ^ 3 - (27 / 2 : ℝ) * y2 ^ 3 * u + (81 / 4 : ℝ) * y2 * u ^ 5 - (27 / 4 : ℝ) * y2 * u ^ 3 + (27 / 4 : ℝ) * y2 * u

private def fgR2Cert_s3_e3 (s y2 u : ℝ) : ℝ :=
  -((855 / 8 : ℝ) * s ^ 6 * u ^ 4) + (45 : ℝ) * s ^ 6 * u ^ 2 - (9 / 8 : ℝ) * s ^ 6 + (2025 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (810 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 + (2025 / 4 : ℝ) * s ^ 4 * u ^ 6 - (1125 / 4 : ℝ) * s ^ 4 * u ^ 4 + (45 : ℝ) * s ^ 4 * u ^ 2 - (9 / 4 : ℝ) * s ^ 4 - (405 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (432 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (27 : ℝ) * s ^ 2 * y2 ^ 2 - (405 / 2 : ℝ) * s ^ 2 * u ^ 6 + (729 / 8 : ℝ) * s ^ 2 * u ^ 4 - (9 / 8 : ℝ) * s ^ 2 + (81 / 2 : ℝ) * y2 ^ 2 * u ^ 4 - (54 : ℝ) * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * y2 ^ 2 + (81 / 4 : ℝ) * u ^ 6 - (27 / 2 : ℝ) * u ^ 4

private def fgR2Cert_s3 (s y2 u : ℝ) : Fin 4 → ℝ :=
  fin4R (fgR2Cert_s3_e0 s y2 u) ((0 : ℝ)) (fgR2Cert_s3_e2 s y2 u) (fgR2Cert_s3_e3 s y2 u)


private def fgR2Cert (s _y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fin4R2 (fgR2Cert_s0 s y2 u) (fgR2Cert_s1 s y2 u) (fgR2Cert_s2 s y2 u) (fgR2Cert_s3 s y2 u)

theorem jetHWithin_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (μ ν : Fin 4) :
    jetHWithin fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) μ ν =
      fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ ν := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetHWithin_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph (Q := fgHCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ ν)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases μ <;> fin_cases ν <;>
    (dsimp only [fgQuadrupoleNum, fgWaveFactor1Num, fgPolyA, fgPolyB, azimCoord,
       spatialRadiusSq, fgHFast, fgHCert,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     ring)

theorem jetD1Within_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (μ ν α : Fin 4) :
    jetD1Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) μ ν α =
      fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ ν α := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD1Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph (Q := fgD1Cert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ ν α)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases μ <;> fin_cases ν <;> fin_cases α <;>
    (dsimp only [fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv1, fgQuadrupoleNum,
       fgWaveFactor1NumDeriv1, fgWaveFactor1Num, azimCoord, azimuthalKillingDeriv1,
       spatialCoord, spatialCoordDeriv1, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       spatialRadiusSq, fgD1Fast, fgD1Fast_s0, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s1, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s2, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s3, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgD1Cert, fgD1Cert_s0, fgD1Cert_s0_e10, fgD1Cert_s0_e11, fgD1Cert_s0_e12, fgD1Cert_s0_e13, fgD1Cert_s0_e20, fgD1Cert_s0_e21, fgD1Cert_s0_e22, fgD1Cert_s0_e23, fgD1Cert_s1, fgD1Cert_s1_e00, fgD1Cert_s1_e01, fgD1Cert_s1_e02, fgD1Cert_s1_e03, fgD1Cert_s1_e10, fgD1Cert_s1_e11, fgD1Cert_s1_e12, fgD1Cert_s1_e13, fgD1Cert_s1_e20, fgD1Cert_s1_e21, fgD1Cert_s1_e22, fgD1Cert_s1_e23, fgD1Cert_s1_e30, fgD1Cert_s1_e31, fgD1Cert_s1_e32, fgD1Cert_s1_e33, fgD1Cert_s2, fgD1Cert_s2_e00, fgD1Cert_s2_e01, fgD1Cert_s2_e02, fgD1Cert_s2_e03, fgD1Cert_s2_e10, fgD1Cert_s2_e11, fgD1Cert_s2_e12, fgD1Cert_s2_e13, fgD1Cert_s2_e20, fgD1Cert_s2_e21, fgD1Cert_s2_e22, fgD1Cert_s2_e23, fgD1Cert_s2_e30, fgD1Cert_s2_e31, fgD1Cert_s2_e32, fgD1Cert_s2_e33, fgD1Cert_s3, fgD1Cert_s3_e10, fgD1Cert_s3_e11, fgD1Cert_s3_e12, fgD1Cert_s3_e13, fgD1Cert_s3_e20, fgD1Cert_s3_e21, fgD1Cert_s3_e22, fgD1Cert_s3_e23,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     ring)

theorem preCJet_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (δ α β : Fin 4) :
    preCJet (jetD1Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) δ α β =
      fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ α β := by
  have hd1 := jetD1Within_fg_unitRadius hs hu φ
  unfold preCJet
  rw [hd1, hd1, hd1]
  have hcheck :
      ((1 / 2 : ℝ) * (fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ β α +
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ α β -
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β δ)) -
      fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ α β = 0 := by
    fin_cases δ <;> fin_cases α <;> fin_cases β <;>
      (dsimp only [fgD1Fast, fgD1Fast_s0, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s1, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s2, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s3, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgPreCFast, fgPreCFast_s0, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s1, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s2, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s3, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22,
         fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
       ring)
  linarith

private lemma jetD2Within_fg_p00 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 0 0 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 0 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p01 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 0 1 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 1 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p01 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p01_d00, fgD2Fast_p01_d01, fgD2Fast_p01_d02, fgD2Fast_p01_d03, fgD2Fast_p01_d11, fgD2Fast_p01_d12, fgD2Fast_p01_d13, fgD2Fast_p01_d22, fgD2Fast_p01_d23, fgD2Fast_p01_d33, fgD2Fast_p01, fgD2Cert_p01_d00, fgD2Cert_p01_d01, fgD2Cert_p01_d02, fgD2Cert_p01_d03, fgD2Cert_p01_d11, fgD2Cert_p01_d12, fgD2Cert_p01_d13, fgD2Cert_p01_d22, fgD2Cert_p01_d23, fgD2Cert_p01_d33, fgD2Cert_p01,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p02 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 0 2 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 2 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p02 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p02_d00, fgD2Fast_p02_d01, fgD2Fast_p02_d02, fgD2Fast_p02_d03, fgD2Fast_p02_d11, fgD2Fast_p02_d12, fgD2Fast_p02_d13, fgD2Fast_p02_d22, fgD2Fast_p02_d23, fgD2Fast_p02_d33, fgD2Fast_p02, fgD2Cert_p02_d00, fgD2Cert_p02_d01, fgD2Cert_p02_d02, fgD2Cert_p02_d03, fgD2Cert_p02_d11, fgD2Cert_p02_d12, fgD2Cert_p02_d13, fgD2Cert_p02_d22, fgD2Cert_p02_d23, fgD2Cert_p02_d33, fgD2Cert_p02,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p03 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 0 3 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 3 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p10 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 1 0 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 0 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p01 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p01_d00, fgD2Fast_p01_d01, fgD2Fast_p01_d02, fgD2Fast_p01_d03, fgD2Fast_p01_d11, fgD2Fast_p01_d12, fgD2Fast_p01_d13, fgD2Fast_p01_d22, fgD2Fast_p01_d23, fgD2Fast_p01_d33, fgD2Fast_p01, fgD2Cert_p01_d00, fgD2Cert_p01_d01, fgD2Cert_p01_d02, fgD2Cert_p01_d03, fgD2Cert_p01_d11, fgD2Cert_p01_d12, fgD2Cert_p01_d13, fgD2Cert_p01_d22, fgD2Cert_p01_d23, fgD2Cert_p01_d33, fgD2Cert_p01,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p11 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 1 1 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 1 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p11 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p11_d00, fgD2Fast_p11_d01, fgD2Fast_p11_d02, fgD2Fast_p11_d03, fgD2Fast_p11_d11, fgD2Fast_p11_d12, fgD2Fast_p11_d13, fgD2Fast_p11_d22, fgD2Fast_p11_d23, fgD2Fast_p11_d33, fgD2Fast_p11, fgD2Cert_p11_d00, fgD2Cert_p11_d01, fgD2Cert_p11_d02, fgD2Cert_p11_d03, fgD2Cert_p11_d11, fgD2Cert_p11_d12, fgD2Cert_p11_d13, fgD2Cert_p11_d22, fgD2Cert_p11_d23, fgD2Cert_p11_d33, fgD2Cert_p11,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p12 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 1 2 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 2 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p12 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p12_d00, fgD2Fast_p12_d01, fgD2Fast_p12_d02, fgD2Fast_p12_d03, fgD2Fast_p12_d11, fgD2Fast_p12_d12, fgD2Fast_p12_d13, fgD2Fast_p12_d22, fgD2Fast_p12_d23, fgD2Fast_p12_d33, fgD2Fast_p12, fgD2Cert_p12_d00, fgD2Cert_p12_d01, fgD2Cert_p12_d02, fgD2Cert_p12_d03, fgD2Cert_p12_d11, fgD2Cert_p12_d12, fgD2Cert_p12_d13, fgD2Cert_p12_d22, fgD2Cert_p12_d23, fgD2Cert_p12_d33, fgD2Cert_p12,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p13 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 1 3 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 3 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p13 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p13_d00, fgD2Fast_p13_d01, fgD2Fast_p13_d02, fgD2Fast_p13_d03, fgD2Fast_p13_d11, fgD2Fast_p13_d12, fgD2Fast_p13_d13, fgD2Fast_p13_d22, fgD2Fast_p13_d23, fgD2Fast_p13_d33, fgD2Fast_p13, fgD2Cert_p13_d00, fgD2Cert_p13_d01, fgD2Cert_p13_d02, fgD2Cert_p13_d03, fgD2Cert_p13_d11, fgD2Cert_p13_d12, fgD2Cert_p13_d13, fgD2Cert_p13_d22, fgD2Cert_p13_d23, fgD2Cert_p13_d33, fgD2Cert_p13,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p20 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 2 0 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 0 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p02 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p02_d00, fgD2Fast_p02_d01, fgD2Fast_p02_d02, fgD2Fast_p02_d03, fgD2Fast_p02_d11, fgD2Fast_p02_d12, fgD2Fast_p02_d13, fgD2Fast_p02_d22, fgD2Fast_p02_d23, fgD2Fast_p02_d33, fgD2Fast_p02, fgD2Cert_p02_d00, fgD2Cert_p02_d01, fgD2Cert_p02_d02, fgD2Cert_p02_d03, fgD2Cert_p02_d11, fgD2Cert_p02_d12, fgD2Cert_p02_d13, fgD2Cert_p02_d22, fgD2Cert_p02_d23, fgD2Cert_p02_d33, fgD2Cert_p02,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p21 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 2 1 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 1 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p12 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p12_d00, fgD2Fast_p12_d01, fgD2Fast_p12_d02, fgD2Fast_p12_d03, fgD2Fast_p12_d11, fgD2Fast_p12_d12, fgD2Fast_p12_d13, fgD2Fast_p12_d22, fgD2Fast_p12_d23, fgD2Fast_p12_d33, fgD2Fast_p12, fgD2Cert_p12_d00, fgD2Cert_p12_d01, fgD2Cert_p12_d02, fgD2Cert_p12_d03, fgD2Cert_p12_d11, fgD2Cert_p12_d12, fgD2Cert_p12_d13, fgD2Cert_p12_d22, fgD2Cert_p12_d23, fgD2Cert_p12_d33, fgD2Cert_p12,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p22 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 2 2 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 2 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p22 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p22_d00, fgD2Fast_p22_d01, fgD2Fast_p22_d02, fgD2Fast_p22_d03, fgD2Fast_p22_d11, fgD2Fast_p22_d12, fgD2Fast_p22_d13, fgD2Fast_p22_d22, fgD2Fast_p22_d23, fgD2Fast_p22_d33, fgD2Fast_p22, fgD2Cert_p22_d00, fgD2Cert_p22_d01, fgD2Cert_p22_d02, fgD2Cert_p22_d03, fgD2Cert_p22_d11, fgD2Cert_p22_d12, fgD2Cert_p22_d13, fgD2Cert_p22_d22, fgD2Cert_p22_d23, fgD2Cert_p22_d33, fgD2Cert_p22,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p23 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 2 3 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 3 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p23 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p23_d00, fgD2Fast_p23_d01, fgD2Fast_p23_d02, fgD2Fast_p23_d03, fgD2Fast_p23_d11, fgD2Fast_p23_d12, fgD2Fast_p23_d13, fgD2Fast_p23_d22, fgD2Fast_p23_d23, fgD2Fast_p23_d33, fgD2Fast_p23, fgD2Cert_p23_d00, fgD2Cert_p23_d01, fgD2Cert_p23_d02, fgD2Cert_p23_d03, fgD2Cert_p23_d11, fgD2Cert_p23_d12, fgD2Cert_p23_d13, fgD2Cert_p23_d22, fgD2Cert_p23_d23, fgD2Cert_p23_d33, fgD2Cert_p23,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p30 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 3 0 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 0 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p31 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 3 1 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 1 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p13 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p13_d00, fgD2Fast_p13_d01, fgD2Fast_p13_d02, fgD2Fast_p13_d03, fgD2Fast_p13_d11, fgD2Fast_p13_d12, fgD2Fast_p13_d13, fgD2Fast_p13_d22, fgD2Fast_p13_d23, fgD2Fast_p13_d33, fgD2Fast_p13, fgD2Cert_p13_d00, fgD2Cert_p13_d01, fgD2Cert_p13_d02, fgD2Cert_p13_d03, fgD2Cert_p13_d11, fgD2Cert_p13_d12, fgD2Cert_p13_d13, fgD2Cert_p13_d22, fgD2Cert_p13_d23, fgD2Cert_p13_d33, fgD2Cert_p13,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p32 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 3 2 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 2 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgD2Cert_p23 s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  have h0 : unitRadiusEmbed s u φ 0 = s := rfl
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast, fgD2Fast_p23_d00, fgD2Fast_p23_d01, fgD2Fast_p23_d02, fgD2Fast_p23_d03, fgD2Fast_p23_d11, fgD2Fast_p23_d12, fgD2Fast_p23_d13, fgD2Fast_p23_d22, fgD2Fast_p23_d23, fgD2Fast_p23_d33, fgD2Fast_p23, fgD2Cert_p23_d00, fgD2Cert_p23_d01, fgD2Cert_p23_d02, fgD2Cert_p23_d03, fgD2Cert_p23_d11, fgD2Cert_p23_d12, fgD2Cert_p23_d13, fgD2Cert_p23_d22, fgD2Cert_p23_d23, fgD2Cert_p23_d33, fgD2Cert_p23,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     try rw [h0]
     try rw [h3]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

private lemma jetD2Within_fg_p33 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 3 3 α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 3 α β := by
  have hx := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  rw [jetD2Within_fg_cone hx, spatialRadius_unitRadiusEmbed s hu φ]
  fin_cases α <;> fin_cases β <;>
    (dsimp only [fgQuadrupoleSecondDerivNum, fgQuadrupoleFirstDerivNumDeriv1,
       fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1,
       fgQuadrupoleNum, fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB,
       fgD2Fast,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     simp only [spatialRadiusSq_unitRadiusEmbed s hu φ]
     ring)

theorem jetD2Within_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (μ ν α β : Fin 4) :
    jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) μ ν α β =
      fgD2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ ν α β := by
  fin_cases μ <;> fin_cases ν
  · exact jetD2Within_fg_p00 hs hu φ α β
  · exact jetD2Within_fg_p01 hs hu φ α β
  · exact jetD2Within_fg_p02 hs hu φ α β
  · exact jetD2Within_fg_p03 hs hu φ α β
  · exact jetD2Within_fg_p10 hs hu φ α β
  · exact jetD2Within_fg_p11 hs hu φ α β
  · exact jetD2Within_fg_p12 hs hu φ α β
  · exact jetD2Within_fg_p13 hs hu φ α β
  · exact jetD2Within_fg_p20 hs hu φ α β
  · exact jetD2Within_fg_p21 hs hu φ α β
  · exact jetD2Within_fg_p22 hs hu φ α β
  · exact jetD2Within_fg_p23 hs hu φ α β
  · exact jetD2Within_fg_p30 hs hu φ α β
  · exact jetD2Within_fg_p31 hs hu φ α β
  · exact jetD2Within_fg_p32 hs hu φ α β
  · exact jetD2Within_fg_p33 hs hu φ α β

private lemma dPreCJet_diff_fg_row0 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β γ : Fin 4) :
    dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 0 α β γ -
      dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 0 α γ β =
      fgDPreCDiffFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 α β γ := by
  have hd2 := jetD2Within_fg_unitRadius hs hu φ
  unfold dPreCJet
  simp only [hd2]
  fin_cases α <;> fin_cases β <;> fin_cases γ <;>
    (dsimp only [fgD2Fast, fgD2Fast_p01_d00, fgD2Fast_p01_d01, fgD2Fast_p01_d02, fgD2Fast_p01_d03, fgD2Fast_p01_d11, fgD2Fast_p01_d12, fgD2Fast_p01_d13, fgD2Fast_p01_d22, fgD2Fast_p01_d23, fgD2Fast_p01_d33, fgD2Fast_p01, fgD2Fast_p02_d00, fgD2Fast_p02_d01, fgD2Fast_p02_d02, fgD2Fast_p02_d03, fgD2Fast_p02_d11, fgD2Fast_p02_d12, fgD2Fast_p02_d13, fgD2Fast_p02_d22, fgD2Fast_p02_d23, fgD2Fast_p02_d33, fgD2Fast_p02, fgD2Fast_p11_d00, fgD2Fast_p11_d01, fgD2Fast_p11_d02, fgD2Fast_p11_d03, fgD2Fast_p11_d11, fgD2Fast_p11_d12, fgD2Fast_p11_d13, fgD2Fast_p11_d22, fgD2Fast_p11_d23, fgD2Fast_p11_d33, fgD2Fast_p11, fgD2Fast_p12_d00, fgD2Fast_p12_d01, fgD2Fast_p12_d02, fgD2Fast_p12_d03, fgD2Fast_p12_d11, fgD2Fast_p12_d12, fgD2Fast_p12_d13, fgD2Fast_p12_d22, fgD2Fast_p12_d23, fgD2Fast_p12_d33, fgD2Fast_p12, fgD2Fast_p13_d00, fgD2Fast_p13_d01, fgD2Fast_p13_d02, fgD2Fast_p13_d03, fgD2Fast_p13_d11, fgD2Fast_p13_d12, fgD2Fast_p13_d13, fgD2Fast_p13_d22, fgD2Fast_p13_d23, fgD2Fast_p13_d33, fgD2Fast_p13, fgD2Fast_p22_d00, fgD2Fast_p22_d01, fgD2Fast_p22_d02, fgD2Fast_p22_d03, fgD2Fast_p22_d11, fgD2Fast_p22_d12, fgD2Fast_p22_d13, fgD2Fast_p22_d22, fgD2Fast_p22_d23, fgD2Fast_p22_d33, fgD2Fast_p22, fgD2Fast_p23_d00, fgD2Fast_p23_d01, fgD2Fast_p23_d02, fgD2Fast_p23_d03, fgD2Fast_p23_d11, fgD2Fast_p23_d12, fgD2Fast_p23_d13, fgD2Fast_p23_d22, fgD2Fast_p23_d23, fgD2Fast_p23_d33, fgD2Fast_p23, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma dPreCJet_diff_fg_row1 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β γ : Fin 4) :
    dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 1 α β γ -
      dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 1 α γ β =
      fgDPreCDiffFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 α β γ := by
  have hd2 := jetD2Within_fg_unitRadius hs hu φ
  unfold dPreCJet
  simp only [hd2]
  fin_cases α <;> fin_cases β <;> fin_cases γ <;>
    (dsimp only [fgD2Fast, fgD2Fast_p01_d00, fgD2Fast_p01_d01, fgD2Fast_p01_d02, fgD2Fast_p01_d03, fgD2Fast_p01_d11, fgD2Fast_p01_d12, fgD2Fast_p01_d13, fgD2Fast_p01_d22, fgD2Fast_p01_d23, fgD2Fast_p01_d33, fgD2Fast_p01, fgD2Fast_p02_d00, fgD2Fast_p02_d01, fgD2Fast_p02_d02, fgD2Fast_p02_d03, fgD2Fast_p02_d11, fgD2Fast_p02_d12, fgD2Fast_p02_d13, fgD2Fast_p02_d22, fgD2Fast_p02_d23, fgD2Fast_p02_d33, fgD2Fast_p02, fgD2Fast_p11_d00, fgD2Fast_p11_d01, fgD2Fast_p11_d02, fgD2Fast_p11_d03, fgD2Fast_p11_d11, fgD2Fast_p11_d12, fgD2Fast_p11_d13, fgD2Fast_p11_d22, fgD2Fast_p11_d23, fgD2Fast_p11_d33, fgD2Fast_p11, fgD2Fast_p12_d00, fgD2Fast_p12_d01, fgD2Fast_p12_d02, fgD2Fast_p12_d03, fgD2Fast_p12_d11, fgD2Fast_p12_d12, fgD2Fast_p12_d13, fgD2Fast_p12_d22, fgD2Fast_p12_d23, fgD2Fast_p12_d33, fgD2Fast_p12, fgD2Fast_p13_d00, fgD2Fast_p13_d01, fgD2Fast_p13_d02, fgD2Fast_p13_d03, fgD2Fast_p13_d11, fgD2Fast_p13_d12, fgD2Fast_p13_d13, fgD2Fast_p13_d22, fgD2Fast_p13_d23, fgD2Fast_p13_d33, fgD2Fast_p13, fgD2Fast_p22_d00, fgD2Fast_p22_d01, fgD2Fast_p22_d02, fgD2Fast_p22_d03, fgD2Fast_p22_d11, fgD2Fast_p22_d12, fgD2Fast_p22_d13, fgD2Fast_p22_d22, fgD2Fast_p22_d23, fgD2Fast_p22_d33, fgD2Fast_p22, fgD2Fast_p23_d00, fgD2Fast_p23_d01, fgD2Fast_p23_d02, fgD2Fast_p23_d03, fgD2Fast_p23_d11, fgD2Fast_p23_d12, fgD2Fast_p23_d13, fgD2Fast_p23_d22, fgD2Fast_p23_d23, fgD2Fast_p23_d33, fgD2Fast_p23, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma dPreCJet_diff_fg_row2 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β γ : Fin 4) :
    dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 2 α β γ -
      dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 2 α γ β =
      fgDPreCDiffFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 α β γ := by
  have hd2 := jetD2Within_fg_unitRadius hs hu φ
  unfold dPreCJet
  simp only [hd2]
  fin_cases α <;> fin_cases β <;> fin_cases γ <;>
    (dsimp only [fgD2Fast, fgD2Fast_p01_d00, fgD2Fast_p01_d01, fgD2Fast_p01_d02, fgD2Fast_p01_d03, fgD2Fast_p01_d11, fgD2Fast_p01_d12, fgD2Fast_p01_d13, fgD2Fast_p01_d22, fgD2Fast_p01_d23, fgD2Fast_p01_d33, fgD2Fast_p01, fgD2Fast_p02_d00, fgD2Fast_p02_d01, fgD2Fast_p02_d02, fgD2Fast_p02_d03, fgD2Fast_p02_d11, fgD2Fast_p02_d12, fgD2Fast_p02_d13, fgD2Fast_p02_d22, fgD2Fast_p02_d23, fgD2Fast_p02_d33, fgD2Fast_p02, fgD2Fast_p11_d00, fgD2Fast_p11_d01, fgD2Fast_p11_d02, fgD2Fast_p11_d03, fgD2Fast_p11_d11, fgD2Fast_p11_d12, fgD2Fast_p11_d13, fgD2Fast_p11_d22, fgD2Fast_p11_d23, fgD2Fast_p11_d33, fgD2Fast_p11, fgD2Fast_p12_d00, fgD2Fast_p12_d01, fgD2Fast_p12_d02, fgD2Fast_p12_d03, fgD2Fast_p12_d11, fgD2Fast_p12_d12, fgD2Fast_p12_d13, fgD2Fast_p12_d22, fgD2Fast_p12_d23, fgD2Fast_p12_d33, fgD2Fast_p12, fgD2Fast_p13_d00, fgD2Fast_p13_d01, fgD2Fast_p13_d02, fgD2Fast_p13_d03, fgD2Fast_p13_d11, fgD2Fast_p13_d12, fgD2Fast_p13_d13, fgD2Fast_p13_d22, fgD2Fast_p13_d23, fgD2Fast_p13_d33, fgD2Fast_p13, fgD2Fast_p22_d00, fgD2Fast_p22_d01, fgD2Fast_p22_d02, fgD2Fast_p22_d03, fgD2Fast_p22_d11, fgD2Fast_p22_d12, fgD2Fast_p22_d13, fgD2Fast_p22_d22, fgD2Fast_p22_d23, fgD2Fast_p22_d33, fgD2Fast_p22, fgD2Fast_p23_d00, fgD2Fast_p23_d01, fgD2Fast_p23_d02, fgD2Fast_p23_d03, fgD2Fast_p23_d11, fgD2Fast_p23_d12, fgD2Fast_p23_d13, fgD2Fast_p23_d22, fgD2Fast_p23_d23, fgD2Fast_p23_d33, fgD2Fast_p23, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma dPreCJet_diff_fg_row3 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β γ : Fin 4) :
    dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 3 α β γ -
      dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) 3 α γ β =
      fgDPreCDiffFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 α β γ := by
  have hd2 := jetD2Within_fg_unitRadius hs hu φ
  unfold dPreCJet
  simp only [hd2]
  fin_cases α <;> fin_cases β <;> fin_cases γ <;>
    (dsimp only [fgD2Fast, fgD2Fast_p01_d00, fgD2Fast_p01_d01, fgD2Fast_p01_d02, fgD2Fast_p01_d03, fgD2Fast_p01_d11, fgD2Fast_p01_d12, fgD2Fast_p01_d13, fgD2Fast_p01_d22, fgD2Fast_p01_d23, fgD2Fast_p01_d33, fgD2Fast_p01, fgD2Fast_p02_d00, fgD2Fast_p02_d01, fgD2Fast_p02_d02, fgD2Fast_p02_d03, fgD2Fast_p02_d11, fgD2Fast_p02_d12, fgD2Fast_p02_d13, fgD2Fast_p02_d22, fgD2Fast_p02_d23, fgD2Fast_p02_d33, fgD2Fast_p02, fgD2Fast_p11_d00, fgD2Fast_p11_d01, fgD2Fast_p11_d02, fgD2Fast_p11_d03, fgD2Fast_p11_d11, fgD2Fast_p11_d12, fgD2Fast_p11_d13, fgD2Fast_p11_d22, fgD2Fast_p11_d23, fgD2Fast_p11_d33, fgD2Fast_p11, fgD2Fast_p12_d00, fgD2Fast_p12_d01, fgD2Fast_p12_d02, fgD2Fast_p12_d03, fgD2Fast_p12_d11, fgD2Fast_p12_d12, fgD2Fast_p12_d13, fgD2Fast_p12_d22, fgD2Fast_p12_d23, fgD2Fast_p12_d33, fgD2Fast_p12, fgD2Fast_p13_d00, fgD2Fast_p13_d01, fgD2Fast_p13_d02, fgD2Fast_p13_d03, fgD2Fast_p13_d11, fgD2Fast_p13_d12, fgD2Fast_p13_d13, fgD2Fast_p13_d22, fgD2Fast_p13_d23, fgD2Fast_p13_d33, fgD2Fast_p13, fgD2Fast_p22_d00, fgD2Fast_p22_d01, fgD2Fast_p22_d02, fgD2Fast_p22_d03, fgD2Fast_p22_d11, fgD2Fast_p22_d12, fgD2Fast_p22_d13, fgD2Fast_p22_d22, fgD2Fast_p22_d23, fgD2Fast_p22_d33, fgD2Fast_p22, fgD2Fast_p23_d00, fgD2Fast_p23_d01, fgD2Fast_p23_d02, fgD2Fast_p23_d03, fgD2Fast_p23_d11, fgD2Fast_p23_d12, fgD2Fast_p23_d13, fgD2Fast_p23_d22, fgD2Fast_p23_d23, fgD2Fast_p23_d33, fgD2Fast_p23, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

theorem dPreCJet_diff_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (δ α β γ : Fin 4) :
    dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) δ α β γ -
      dPreCJet (jetD2Within fgAxialQuadrupoleWave (unitRadiusEmbed s u φ)) δ α γ β =
      fgDPreCDiffFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ α β γ := by
  fin_cases δ
  · exact dPreCJet_diff_fg_row0 hs hu φ α β γ
  · exact dPreCJet_diff_fg_row1 hs hu φ α β γ
  · exact dPreCJet_diff_fg_row2 hs hu φ α β γ
  · exact dPreCJet_diff_fg_row3 hs hu φ α β γ

theorem quadraticRicci_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    quadraticRicciBilinWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) α β =
      fgR2Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β := by
  rw [quadraticRicciBilinWithin_cone_eq_jet]
  unfold quadRicBilinJet
  simp only [jetHWithin_fg_unitRadius hs hu φ, jetD1Within_fg_unitRadius hs hu φ,
    preCJet_fg_unitRadius hs hu φ, dPreCJet_diff_fg_unitRadius hs hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgR2Cert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases α <;> fin_cases β <;>
    (dsimp only [etaDiag, fgHFast, fgD1Fast, fgD1Fast_s0, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s1, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s2, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s3, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgPreCFast, fgPreCFast_s0, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s1, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s2, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s3, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s33,
       fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, fgR2Cert, fgR2Cert_s0, fgR2Cert_s0_e0, fgR2Cert_s0_e2, fgR2Cert_s0_e3, fgR2Cert_s1, fgR2Cert_s1_e1, fgR2Cert_s2, fgR2Cert_s2_e0, fgR2Cert_s2_e2, fgR2Cert_s2_e3, fgR2Cert_s3, fgR2Cert_s3_e0, fgR2Cert_s3_e2, fgR2Cert_s3_e3,
       fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

end

end TruthMines.SelfSimilarVacuumTwist
