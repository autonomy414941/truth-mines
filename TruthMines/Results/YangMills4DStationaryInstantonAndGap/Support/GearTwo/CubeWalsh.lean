/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.BalancedCornerGram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Eight-vertex Walsh cancellation in the linearized six-face cube

The vector cross products and scalar products are the actual real
three-dimensional ones. The identity is a statement about the six
oriented face vectors before the nonlinear link-conjugation remainders
are estimated. In particular the sharp linearized constant established
here is not by itself an all-amplitude SU(2) cube estimate.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

abbrev CubeVertex := Bool × Bool × Bool

def eps (b : Bool) : ℝ := if b then 1 else -1

def evenCharacter (v : CubeVertex) (i : Fin 4) : ℝ :=
  ![1,eps v.1*eps v.2.1,eps v.2.1*eps v.2.2,eps v.2.2*eps v.1] i

def oddCharacter (v : CubeVertex) (i : Fin 4) : ℝ :=
  ![eps v.1,eps v.2.1,eps v.2.2,eps v.1*eps v.2.1*eps v.2.2] i

theorem walsh_even_odd_char (i j : Fin 4) :
    (∑ v : CubeVertex, evenCharacter v i * oddCharacter v j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,evenCharacter,oddCharacter,eps]

theorem walsh_even_char_orthogonal (i j : Fin 4) :
    (∑ v : CubeVertex, evenCharacter v i * evenCharacter v j) =
      if i = j then 8 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,evenCharacter,eps]

def evenWalsh (A : Fin 4 → ColorVector) (v : CubeVertex) : ColorVector :=
  fun i => ∑ a : Fin 4, evenCharacter v a * A a i

def oddWalsh (B : Fin 4 → ColorVector) (v : CubeVertex) : ColorVector :=
  fun i => ∑ b : Fin 4, oddCharacter v b * B b i

/-- Every even Walsh vector field is orthogonal to every odd Walsh field. -/
theorem walsh_even_odd_vector (A B : Fin 4 → ColorVector) :
    (∑ v : CubeVertex, dotProduct (evenWalsh A v) (oddWalsh B v)) = 0 := by
  simp only [dotProduct,evenWalsh,oddWalsh,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  calc
    _ = (∑ v : CubeVertex, evenCharacter v b * oddCharacter v a) *
        (A b i * B a i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    _ = 0 := by rw [walsh_even_odd_char,zero_mul]

def colorSq (v : ColorVector) : ℝ := dotProduct v v

theorem colorSq_nonneg (v : ColorVector) : 0 ≤ colorSq v := by
  unfold colorSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem evenWalsh_scalar_parseval (A : Fin 4 → ℝ) :
    (∑ v : CubeVertex, (∑ a : Fin 4, evenCharacter v a * A a)^2) =
      8*∑ a : Fin 4, (A a)^2 := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_four,evenCharacter,eps]
  ring

/-- Parseval with the unnormalized sum over all eight vertices. -/
theorem evenWalsh_parseval (A : Fin 4 → ColorVector) :
    (∑ v : CubeVertex, colorSq (evenWalsh A v)) = 8*∑ a : Fin 4, colorSq (A a) := by
  simp only [colorSq,dotProduct,evenWalsh,← pow_two]
  rw [Finset.sum_comm]
  simp_rw [evenWalsh_scalar_parseval]
  rw [← Finset.mul_sum, Finset.sum_comm]

def faceA (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  (eps v.2.1*eps v.2.2) • (M 0 - eps v.1 • D 0)

def faceAp (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  (eps v.2.1*eps v.2.2) • (M 0 + eps v.1 • D 0)

def faceB (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  (eps v.2.2*eps v.1) • (M 1 - eps v.2.1 • D 1)

def faceBp (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  (eps v.2.2*eps v.1) • (M 1 + eps v.2.1 • D 1)

def faceC (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  (eps v.1*eps v.2.1) • (M 2 - eps v.2.2 • D 2)

def faceCp (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  (eps v.1*eps v.2.1) • (M 2 + eps v.2.2 • D 2)

local infixl:75 " ⨯c " => crossProduct
local infixl:70 " ⬝c " => dotProduct

def cubeBeta2 (v : CubeVertex) (M D : Fin 3 → ColorVector) : ColorVector :=
  let A := faceA v M D; let A' := faceAp v M D
  let B := faceB v M D; let B' := faceBp v M D
  let C := faceC v M D; let C' := faceCp v M D
  (C ⨯c A - C ⨯c B' - B' ⨯c A) - (A' ⨯c C' - A' ⨯c B - B ⨯c C')

def sumDifferences (D : Fin 3 → ColorVector) : ColorVector := D 0 + D 1 + D 2

def cubeWalshCoefficients (M D : Fin 3 → ColorVector) : Fin 4 → ColorVector :=
  ![(-2:ℝ) • (D 2 ⨯c D 0 + ((2:ℝ) • D 0 + D 1) ⨯c sumDifferences D),
    (2:ℝ) • (M 0 ⨯c M 1), (2:ℝ) • (M 1 ⨯c M 2), (2:ℝ) • (M 2 ⨯c M 0)]

theorem cubeBeta2_walsh (v : CubeVertex) (M D : Fin 3 → ColorVector) :
    cubeBeta2 v M D = evenWalsh (cubeWalshCoefficients M D) v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext i <;> fin_cases i <;>
    simp [cubeBeta2,faceA,faceAp,faceB,faceBp,faceC,faceCp,evenWalsh,evenCharacter,
      cubeWalshCoefficients,eps,sumDifferences,cross_apply,Fin.sum_univ_four] <;> ring

def cubeDen (M D : Fin 3 → ColorVector) : ℝ :=
  ∑ v : CubeVertex, (colorSq (faceA v M D)*colorSq (faceB v M D) +
    colorSq (faceB v M D)*colorSq (faceC v M D) +
    colorSq (faceC v M D)*colorSq (faceA v M D))

def cubeCrossTerm (v : CubeVertex) (M D : Fin 3 → ColorVector) : ℝ :=
  let A := faceA v M D; let B := faceB v M D; let C := faceC v M D
  let a := B ⨯c C; let b := C ⨯c A; let c := A ⨯c B
  a ⬝c b+b ⬝c c+c ⬝c a

def cubeNum (M D : Fin 3 → ColorVector) : ℝ :=
  ∑ v : CubeVertex, ((1/8:ℝ)*colorSq (cubeBeta2 v M D) -
    (1/2:ℝ)*cubeCrossTerm v M D)

theorem cubeNum_walsh_split (M D : Fin 3 → ColorVector) :
    cubeNum M D = (∑ i : Fin 4,colorSq (cubeWalshCoefficients M D i)) -
      (∑ v : CubeVertex, cubeCrossTerm v M D)/2 := by
  unfold cubeNum
  simp_rw [cubeBeta2_walsh]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,evenWalsh_parseval]
  ring

def cubeGramSOS (M D : Fin 3 → ColorVector) : ℝ :=
  4*((M 0 ⬝c M 1)^2+(M 1 ⬝c M 2)^2+(M 2 ⬝c M 0)^2) +
  8*colorSq (D 2 ⨯c D 0) +
  4*(colorSq (D 0)*colorSq (D 1)+colorSq (D 1)*colorSq (D 2)+colorSq (D 2)*colorSq (D 0)) +
  2*(colorSq (M 2 ⨯c (D 1-D 0)) + colorSq (M 0 ⨯c (D 2-D 1)) +
     colorSq (M 1 ⨯c (D 0-D 2))) +
  2*(colorSq (M 2 ⨯c D 1)+colorSq (M 2 ⨯c D 0)+colorSq (M 0 ⨯c D 2)+
     colorSq (M 0 ⨯c D 1)+colorSq (M 1 ⨯c D 0)+colorSq (M 1 ⨯c D 2)) +
  4*((M 2 ⬝c D 1)^2+(M 2 ⬝c D 0)^2+(M 0 ⬝c D 2)^2+
     (M 0 ⬝c D 1)^2+(M 1 ⬝c D 0)^2+(M 1 ⬝c D 2)^2)

def cubeD0 (D : Fin 3 → ColorVector) : ColorVector :=
  -(D 0 ⨯c sumDifferences D)

def cubeD1 (D : Fin 3 → ColorVector) : ColorVector :=
  D 1 ⨯c sumDifferences D

theorem cubeDen_closed (M D : Fin 3 → ColorVector) :
    cubeDen M D =
      8*((colorSq (M 0)+colorSq (D 0))*(colorSq (M 1)+colorSq (D 1))+
         (colorSq (M 1)+colorSq (D 1))*(colorSq (M 2)+colorSq (D 2))+
         (colorSq (M 2)+colorSq (D 2))*(colorSq (M 0)+colorSq (D 0))) := by
  simp [cubeDen,faceA,faceB,faceC,eps,Fintype.sum_prod_type,
    colorSq,sub_dotProduct,dotProduct_sub]
  ring

/-- Exact six-term sum-of-squares decomposition, including the two
explicit remainder squares when the opposite-face differences do not sum
to zero. -/
theorem cube_sos_identity (M D : Fin 3 → ColorVector) :
    cubeDen M D/2-cubeNum M D =
      cubeGramSOS M D -
      (3*colorSq ((2:ℝ) • cubeD0 D-cubeD1 D)+colorSq (cubeD1 D)) := by
  rw [cubeDen_closed,cubeNum_walsh_split]
  simp [cubeCrossTerm,cubeGramSOS,cubeD0,cubeD1,cubeWalshCoefficients,
    faceA,faceB,faceC,eps,sumDifferences,Fintype.sum_prod_type,
    colorSq,Fin.sum_univ_four,smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_add,
    sub_dotProduct,dotProduct_sub,neg_dotProduct,dotProduct_neg,cross_dot_cross,smul_eq_mul]
  simp only [dotProduct,Fin.sum_univ_three]
  ring

theorem cubeGramSOS_nonneg (M D : Fin 3 → ColorVector) : 0 ≤ cubeGramSOS M D := by
  unfold cubeGramSOS
  have hn (x y : ColorVector) : 0 ≤ colorSq x * colorSq y :=
    mul_nonneg (colorSq_nonneg _) (colorSq_nonneg _)
  have h0 := colorSq_nonneg (D 2 ⨯c D 0)
  have h1 := colorSq_nonneg (M 2 ⨯c (D 1-D 0))
  have h2 := colorSq_nonneg (M 0 ⨯c (D 2-D 1))
  have h3 := colorSq_nonneg (M 1 ⨯c (D 0-D 2))
  have h4 := colorSq_nonneg (M 2 ⨯c D 1)
  have h5 := colorSq_nonneg (M 2 ⨯c D 0)
  have h6 := colorSq_nonneg (M 0 ⨯c D 2)
  have h7 := colorSq_nonneg (M 0 ⨯c D 1)
  have h8 := colorSq_nonneg (M 1 ⨯c D 0)
  have h9 := colorSq_nonneg (M 1 ⨯c D 2)
  nlinarith [sq_nonneg (M 0 ⬝c M 1),sq_nonneg (M 1 ⬝c M 2),sq_nonneg (M 2 ⬝c M 0),
    sq_nonneg (M 2 ⬝c D 1),sq_nonneg (M 2 ⬝c D 0),sq_nonneg (M 0 ⬝c D 2),
    sq_nonneg (M 0 ⬝c D 1),sq_nonneg (M 1 ⬝c D 0),sq_nonneg (M 1 ⬝c D 2),
    hn (D 0) (D 1),hn (D 1) (D 2),hn (D 2) (D 0)]

/-- The sharp quantitative linearized cube estimate for zero sum of
opposite-face differences. -/
theorem cube_half_bound (M D : Fin 3 → ColorVector) (hD : sumDifferences D = 0) :
    cubeNum M D ≤ cubeDen M D/2 := by
  have h := cube_sos_identity M D
  have h0 : cubeD0 D = 0 := by simp [cubeD0,hD]
  have h1 : cubeD1 D = 0 := by simp [cubeD1,hD]
  rw [h0,h1] at h
  simp [colorSq] at h
  linarith [cubeGramSOS_nonneg M D]

/-- Sharpness in the exact linearized algebra: constant orthogonal face
pairs attain the factor one half with positive denominator. -/
theorem cube_half_linearized_witness :
    ∃ M D : Fin 3 → ColorVector, sumDifferences D = 0 ∧
      0 < cubeDen M D ∧ cubeNum M D = cubeDen M D/2 := by
  let M : Fin 3 → ColorVector := ![![1,0,0],![0,1,0],![0,0,0]]
  let D : Fin 3 → ColorVector := fun _ => 0
  refine ⟨M,D,by simp [D,sumDifferences],?_,?_⟩
  · rw [cubeDen_closed]
    norm_num [M,D,colorSq,dotProduct,Fin.sum_univ_three]
  · have h := cube_sos_identity M D
    norm_num [M,D,cubeGramSOS,cubeD0,cubeD1,sumDifferences,colorSq,dotProduct,
      Fin.sum_univ_three,cross_apply] at h
    linarith

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
