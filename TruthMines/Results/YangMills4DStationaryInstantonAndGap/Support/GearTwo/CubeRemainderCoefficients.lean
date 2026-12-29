/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeLinks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact finite coefficients for the tree-gauge conjugation remainder

These are the polynomials obtained from the verified 48 conjugation
words. Their all-unit coefficient totals are exact. The estimates that
transport these finite coefficients to the nonlinear group remainder
are separate analytic obligations and are not asserted here.
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

def cubeFaceAmplitude (g : Fin 6 → ℝ) (v : CubeVertex) (isFar : Bool) (i : Fin 3) : ℝ :=
  g (baseFaceIndex v isFar i)

/-- The word-length weighted coefficient in the conjugation error, with
each of the genuine five generator amplitudes retained. -/
def cubeConjRemainder (g : Fin 6 → ℝ) (v : CubeVertex) (isFar : Bool) (i : Fin 3) : ℝ :=
  2 * ((cubeConjugator v isFar i).map (fun p => g p.1.castSucc)).sum *
    cubeFaceAmplitude g v isFar i

def cubeCrossRemainder (g : Fin 6 → ℝ) (v : CubeVertex) (i j : Fin 3) : ℝ :=
  cubeConjRemainder g v false i * cubeFaceAmplitude g v false j +
    cubeFaceAmplitude g v false i * cubeConjRemainder g v false j

def cubeCrPolynomial (g : Fin 6 → ℝ) : ℝ :=
  ∑ v : CubeVertex,
    let A := cubeFaceAmplitude g v false 0
    let B := cubeFaceAmplitude g v false 1
    let C := cubeFaceAmplitude g v false 2
    let da := cubeCrossRemainder g v 1 2
    let db := cubeCrossRemainder g v 2 0
    let dc := cubeCrossRemainder g v 0 1
    (1/2:ℝ)*((da*C*A+B*C*db)+(db*A*B+C*A*dc)+(dc*B*C+A*B*da))

def tripleRemainder (τ gx dx gy dy gz dz : ℝ) : ℝ :=
  τ^3*gx*gy*gz + (1/2:ℝ)*τ^2*(gx^2*(gy+gz)+gz^2*(gy+gx)+gy^2*(gx+gz)) +
    (dx*gz+gx*dz)+(dx*gy+gx*dy)+(dy*gz+gy*dz)

/-- Squared remainder coefficient polynomial, in the exact near/far
ordering of the group Bianchi cycle. -/
def cubeDbPolynomial (τ : ℝ) (g : Fin 6 → ℝ) : ℝ :=
  ∑ v : CubeVertex,
    let p := cubeFaceAmplitude g v
    let d := cubeConjRemainder g v
    (1/8:ℝ)*(tripleRemainder τ (p false 2) (d false 2) (p true 1) (d true 1) (p false 0) (d false 0) +
      tripleRemainder τ (p true 0) (d true 0) (p false 1) (d false 1) (p true 2) (d true 2))^2

/-- The cubic-cross coefficient total is exactly 24, hence its
normalization by the 24 unit face-pair terms is one. -/
theorem cube_cr_unit_coefficient : cubeCrPolynomial (fun _ => 1)=24 := by
  norm_num [cubeCrPolynomial,cubeCrossRemainder,cubeConjRemainder,cubeFaceAmplitude,
    cubeConjugator,cubeWordTable,vertexNumber,Fintype.sum_prod_type,Fintype.sum_bool,List.getD]

/-- The squared remainder has the exact unit coefficient total
used in the rational cube envelope. -/
theorem cube_db_unit_coefficient (τ : ℝ) :
    cubeDbPolynomial τ (fun _ => 1) / 24 =
      τ^6/6+τ^5+3*τ^4/2+2*τ^3+6*τ^2+8 := by
  norm_num [cubeDbPolynomial,tripleRemainder,cubeConjRemainder,cubeFaceAmplitude,
    cubeConjugator,cubeWordTable,vertexNumber,Fintype.sum_prod_type,Fintype.sum_bool,List.getD]
  ring

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
