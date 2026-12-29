/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeWalsh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact odd remainder and even quadratic term for six cube faces

The cubic imaginary term and cosine-loss terms are expanded in the
actual four odd Walsh characters. Orthogonality holds for arbitrary
opposite-face differences, not just their zero-sum limit.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

local infixl:75 " ⨯c " => crossProduct
local infixl:70 " ⬝c " => dotProduct

def tripleImag (u v w : ColorVector) : ColorVector :=
  (-(u⬝c v)) • w + (u⬝c w) • v - (v⬝c w) • u

theorem tripleImag_sq (u v w : ColorVector) :
    colorSq (tripleImag u v w)+((u⨯c v)⬝c w)^2 =
      colorSq u*colorSq v*colorSq w := by
  simp [tripleImag,colorSq,dotProduct,Fin.sum_univ_three,cross_apply]
  ring

def cosLoss (u v : ℝ) : ℝ := -u-v+u*v

/-- The entire non-quadratic vector remainder from the actual two
oriented three-face products in the Bianchi relation. -/
def cubeGamma (v : CubeVertex) (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) : ColorVector :=
  let A := faceA v M D; let A' := faceAp v M D
  let B := faceB v M D; let B' := faceBp v M D
  let C := faceC v M D; let C' := faceCp v M D
  let sA := Sa 0-eps v.1*Sd 0; let sA' := Sa 0+eps v.1*Sd 0
  let sB := Sa 1-eps v.2.1*Sd 1; let sB' := Sa 1+eps v.2.1*Sd 1
  let sC := Sa 2-eps v.2.2*Sd 2; let sC' := Sa 2+eps v.2.2*Sd 2
  (cosLoss sC sB') • A - (cosLoss sC sA) • B' + (cosLoss sB' sA) • C -
    ((cosLoss sA' sB) • C' - (cosLoss sA' sC') • B + (cosLoss sB sC') • A') +
    (C⬝c B') • A - (C⬝c A) • B' + (B'⬝c A) • C -
    ((A'⬝c B) • C' - (A'⬝c C') • B + (B⬝c C') • A')

def cubeGammaCoefficients (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    Fin 4 → ColorVector :=
  ![(-2:ℝ) • tripleImag (D 0) (-M 1) (M 2) + (2*Sd 1*Sd 2) • D 0 -
      (2*(1-Sa 0)*Sd 2) • M 1 - (2*(1-Sa 0)*Sd 1) • M 2,
    (-2:ℝ) • tripleImag (M 0) (D 1) (M 2) - (2*Sd 0*Sd 2) • D 1 +
      (2*(1-Sa 1)*Sd 2) • M 0 + (2*(1-Sa 1)*Sd 0) • M 2,
    (-2:ℝ) • tripleImag (M 0) (-M 1) (D 2) + (2*Sd 0*Sd 1) • D 2 -
      (2*(1-Sa 2)*Sd 1) • M 0 - (2*(1-Sa 2)*Sd 0) • M 1,
    (-2:ℝ) • tripleImag (D 0) (D 1) (D 2) +
      (2*(Sa 1+Sa 2-Sa 1*Sa 2)) • D 0 +
      (2*(Sa 0+Sa 2-Sa 0*Sa 2)) • D 1 +
      (2*(Sa 0+Sa 1-Sa 0*Sa 1)) • D 2]

private theorem gamma_walsh_000 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (false,false,false) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (false,false,false) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_001 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (false,false,true) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (false,false,true) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_010 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (false,true,false) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (false,true,false) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_011 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (false,true,true) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (false,true,true) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_100 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (true,false,false) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (true,false,false) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_101 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (true,false,true) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (true,false,true) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_110 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (true,true,false) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (true,true,false) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

private theorem gamma_walsh_111 (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma (true,true,true) M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) (true,true,true) := by
  ext i
  fin_cases i <;>
    simp [cubeGamma,cubeGammaCoefficients,tripleImag,cosLoss,oddWalsh,oddCharacter,
      faceA,faceAp,faceB,faceBp,faceC,faceCp,eps,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

/-- The four explicit odd coefficients are exact for all real input
vectors and scalars. -/
theorem cubeGamma_walsh (v : CubeVertex) (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    cubeGamma v M D Sa Sd = oddWalsh (cubeGammaCoefficients M D Sa Sd) v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c

  · exact gamma_walsh_000 M D Sa Sd

  · exact gamma_walsh_001 M D Sa Sd

  · exact gamma_walsh_010 M D Sa Sd

  · exact gamma_walsh_011 M D Sa Sd

  · exact gamma_walsh_100 M D Sa Sd

  · exact gamma_walsh_101 M D Sa Sd

  · exact gamma_walsh_110 M D Sa Sd

  · exact gamma_walsh_111 M D Sa Sd

/-- The actual explicit cosine/cubic correction is exactly orthogonal
to the quadratic face expression on the eight vertices. -/
theorem cube_gamma_even_orthogonal (M D : Fin 3 → ColorVector) (Sa Sd : Fin 3 → ℝ) :
    (∑ v : CubeVertex, cubeBeta2 v M D ⬝c cubeGamma v M D Sa Sd)=0 := by
  simp_rw [cubeBeta2_walsh,cubeGamma_walsh]
  exact walsh_even_odd_vector _ _

private def betaOnlySOS (M D : Fin 3 → ColorVector) : ℝ :=
  4*((M 0⬝c M 1)^2+(M 1⬝c M 2)^2+(M 2⬝c M 0)^2) +
  4*(colorSq (M 0)*(colorSq (D 1)+colorSq (D 2))+
    colorSq (M 1)*(colorSq (D 0)+colorSq (D 2))+
    colorSq (M 2)*(colorSq (D 0)+colorSq (D 1))) +
  4*(colorSq (D 0)*colorSq (D 1)+colorSq (D 1)*colorSq (D 2)+(D 2⬝c D 0)^2)

private theorem betaOnlySOS_nonneg (M D : Fin 3 → ColorVector) : 0≤betaOnlySOS M D := by
  unfold betaOnlySOS
  have h0 := colorSq_nonneg (M 0)
  have h1 := colorSq_nonneg (M 1)
  have h2 := colorSq_nonneg (M 2)
  have h3 := colorSq_nonneg (D 0)
  have h4 := colorSq_nonneg (D 1)
  have h5 := colorSq_nonneg (D 2)
  positivity

/-- The stronger squared-quadratic bound, without a cross-term
cancellation assumption. -/
theorem cube_beta_only_half_bound (M D : Fin 3 → ColorVector) (hD : sumDifferences D=0) :
    (1/8:ℝ)*(∑ v : CubeVertex,colorSq (cubeBeta2 v M D)) ≤ cubeDen M D/2 := by
  have h : cubeDen M D/2 -
      (1/8:ℝ)*(∑ v : CubeVertex,colorSq (cubeBeta2 v M D)) = betaOnlySOS M D := by
    rw [cubeDen_closed]
    simp_rw [cubeBeta2_walsh]
    rw [evenWalsh_parseval]
    simp [cubeWalshCoefficients,hD,Fin.sum_univ_four,betaOnlySOS,colorSq,
      smul_dotProduct,dotProduct_smul,cross_dot_cross,smul_eq_mul]
    rw [dotProduct_comm (D 0) (D 2),dotProduct_comm (M 1) (M 0),
      dotProduct_comm (M 2) (M 1),dotProduct_comm (M 0) (M 2)]
    ring
  linarith [betaOnlySOS_nonneg M D]

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
