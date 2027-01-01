/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedGaussianSquares
public import TruthMines.Results.YangMills4DMassGap.FreeCurvatureCycles
public import Mathlib.Data.Matrix.Block

/-! # From native Gaussian connected quadratic moments to the free curvature cycles.
All cross-covariances are literal given inputs. Self-covariances are
not used by the connected cycles at distinct insertions. The free
Gaussian witness is not an interacting continuum-limit estimate. -/

@[expose] public section
set_option autoImplicit false

open Finset Matrix
open scoped BigOperators
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability

namespace TruthMines.Results.YangMills4DMassGap
noncomputable section

private def tuple3Equiv (α : Type*) : (Fin 3→α) ≃ α×α×α where
  toFun f := (f 0,f 1,f 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a,b,c⟩; rfl

private def tuple4Equiv (α : Type*) : (Fin 4→α) ≃ α×α×α×α where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a,b,c,d⟩; rfl

private theorem trace3_sum {α : Type*} [Fintype α]
    (A B C : Matrix α α ℂ) :
    (∑ f : Fin 3→α,A (f 0) (f 1)*B (f 1) (f 2)*C (f 2) (f 0)) =
      Matrix.trace (A*B*C) := by
  classical
  calc
    _ = ∑ p : α×α×α,A p.1 p.2.1*B p.2.1 p.2.2*C p.2.2 p.1 :=
      Fintype.sum_equiv (tuple3Equiv α) _ _ (fun _=>rfl)
    _ = _ := by
      rw [mul_assoc]
      simp [Fintype.sum_prod_type,Matrix.trace,Matrix.mul_apply,Finset.mul_sum,mul_assoc]

private theorem trace4_sum {α : Type*} [Fintype α]
    (A B C D : Matrix α α ℂ) :
    (∑ f : Fin 4→α,A (f 0) (f 1)*B (f 1) (f 2)*C (f 2) (f 3)*D (f 3) (f 0)) =
      Matrix.trace (A*B*C*D) := by
  classical
  calc
    _ = ∑ p : α×α×α×α,A p.1 p.2.1*B p.2.1 p.2.2.1*C p.2.2.1 p.2.2.2*D p.2.2.2 p.1 :=
      Fintype.sum_equiv (tuple4Equiv α) _ _ (fun _=>rfl)
    _ = _ := by
      simp [Fintype.sum_prod_type,Matrix.trace,mul_assoc,Matrix.mul_apply,Finset.mul_sum]

private theorem trace4_sum_order {α : Type*} [Fintype α]
    (σ : Equiv.Perm (Fin 4)) (A B C D : Matrix α α ℂ) :
    (∑ f : Fin 4→α,A (f (σ 0)) (f (σ 1))*B (f (σ 1)) (f (σ 2))*
      C (f (σ 2)) (f (σ 3))*D (f (σ 3)) (f (σ 0))) = Matrix.trace (A*B*C*D) := by
  classical
  let e : (Fin 4→α) ≃ (Fin 4→α) :=
    { toFun := fun f=>f∘σ
      invFun := fun f=>f∘σ.symm
      left_inv := fun f=>by funext i; simp
      right_inv := fun f=>by funext i; simp }
  calc
    _ = ∑ f : Fin 4→α,A (f 0) (f 1)*B (f 1) (f 2)*C (f 2) (f 3)*D (f 3) (f 0) :=
      Fintype.sum_equiv e _ _ (fun _=>rfl)
    _ = _ := trace4_sum A B C D

abbrev ColoredPlane := Fin 6 × Fin 3

def colorBlocks (A : PlaneMatrix) : Matrix ColoredPlane ColoredPlane ℂ :=
  Matrix.blockDiagonal (fun _ : Fin 3=>A.map Complex.ofRealHom)

def freeColorCovariance (x : FourVector) : Matrix ColoredPlane ColoredPlane ℂ :=
  colorBlocks (freeCurvatureCovariance x)

private theorem colorBlocks_mul (A B : PlaneMatrix) :
    colorBlocks (A*B)=colorBlocks A*colorBlocks B := by
  unfold colorBlocks
  rw [← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  exact Matrix.map_mul

private theorem colorBlocks_trace (A : PlaneMatrix) :
    Matrix.trace (colorBlocks A)=3*Complex.ofReal (Matrix.trace A) := by
  rw [colorBlocks,Matrix.trace_blockDiagonal]
  simp [Matrix.trace, ← Complex.ofReal_sum]

private theorem freeCovariance_even (x : FourVector) :
    freeCurvatureCovariance (-x)=freeCurvatureCovariance x := by
  ext i j
  simp [freeCurvatureCovariance,curvatureNumerator,freeInversionNumerator,
    freeDistanceSq,neg_mul,mul_neg]

private theorem freeCovariance_transpose (x : FourVector) :
    (freeCurvatureCovariance x).transpose=freeCurvatureCovariance x := by
  ext i j
  simp only [Matrix.transpose_apply,freeCurvatureCovariance,Matrix.smul_apply,
    smul_eq_mul,curvatureNumerator,freeInversionNumerator,eq_comm]
  ring

private theorem freeCycle_reverse (A B C D : FourVector) :
    Matrix.trace (freeCurvatureCovariance A*freeCurvatureCovariance B*
      freeCurvatureCovariance C*freeCurvatureCovariance D) =
    Matrix.trace (freeCurvatureCovariance D*freeCurvatureCovariance C*
      freeCurvatureCovariance B*freeCurvatureCovariance A) := by
  rw [←Matrix.trace_transpose (freeCurvatureCovariance A*freeCurvatureCovariance B*
      freeCurvatureCovariance C*freeCurvatureCovariance D), Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_mul]
  simp [freeCovariance_transpose,mul_assoc]

private theorem freeConnectedCycle4_unoriented (x : Fin 4→FourVector) :
    freeConnectedCycle4 x=
      let C i j:=freeCurvatureCovariance (x i-x j)
      48*(Matrix.trace (C 0 1*C 1 2*C 2 3*C 3 0)+
        Matrix.trace (C 0 1*C 1 3*C 3 2*C 2 0)+
        Matrix.trace (C 0 2*C 2 1*C 1 3*C 3 0)) := by
  dsimp only [freeConnectedCycle4]
  have he (i j : Fin 4) :
      freeCurvatureCovariance (x j-x i)=freeCurvatureCovariance (x i-x j) := by
    rw [← neg_sub]
    exact freeCovariance_even _
  rw [freeCycle_reverse (x 0-x 2) (x 2-x 3) (x 3-x 1) (x 1-x 0),
    freeCycle_reverse (x 0-x 3) (x 3-x 1) (x 1-x 2) (x 2-x 0),
    freeCycle_reverse (x 0-x 3) (x 3-x 2) (x 2-x 1) (x 1-x 0)]
  simp only [he 0 1,he 0 2,he 0 3,he 1 2,he 1 3,he 2 3]
  ring

variable {γ : Type*} [Fintype γ]

/-- The actual complex Gaussian polynomials have the three independent
color blocks of the physical curvature covariance across insertions. -/
def HasFreeCurvatureCrossCovariance {n : ℕ}
    (x : Fin n→FourVector) (g : Fin n→ColoredPlane→GaussianLinear γ) : Prop :=
  ∀ i j,i≠j→∀ p q,(g i p).covariance (g j q)=freeColorCovariance (x i-x j) p q

theorem free_gaussian_quadratic_cumulant3 (x : Fin 3→FourVector)
    (g : Fin 3→ColoredPlane→GaussianLinear γ) (hg : HasFreeCurvatureCrossCovariance x g) :
    classicalCumulant expectation (fun i=>∑ p : ColoredPlane,(g i p).polynomial^2) univ=0 := by
  classical
  rw [classicalCumulant_sum_family expectation (fun _=>ColoredPlane) (fun i p=>(g i p).polynomial^2)]
  simp_rw [gaussianSquare_cumulant3, hg 0 1 (by decide),hg 1 2 (by decide),hg 2 0 (by decide)]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have he := trace3_sum (freeColorCovariance (x 0-x 1))
    (freeColorCovariance (x 1-x 2)) (freeColorCovariance (x 2-x 0))
  rw [show (∑ f : Fin 3→ColoredPlane,freeColorCovariance (x 0-x 1) (f 0) (f 1)*
      (freeColorCovariance (x 1-x 2) (f 1) (f 2)*freeColorCovariance (x 2-x 0) (f 2) (f 0))) =
      Matrix.trace (freeColorCovariance (x 0-x 1)*freeColorCovariance (x 1-x 2)*
        freeColorCovariance (x 2-x 0)) by simpa only [mul_assoc] using he]
  simp only [freeColorCovariance,←colorBlocks_mul,colorBlocks_trace]
  rw [trace_hodge_odd_product _ _ _ (hodge_freeCurvatureCovariance_anticommute _)
    (hodge_freeCurvatureCovariance_anticommute _) (hodge_freeCurvatureCovariance_anticommute _)]
  simp

theorem free_gaussian_quadratic_cumulant4 (x : Fin 4→FourVector)
    (g : Fin 4→ColoredPlane→GaussianLinear γ) (hg : HasFreeCurvatureCrossCovariance x g) :
    classicalCumulant expectation (fun i=>∑ p : ColoredPlane,(g i p).polynomial^2) univ=
      (freeConnectedCycle4 x:ℂ) := by
  classical
  rw [classicalCumulant_sum_family expectation (fun _=>ColoredPlane) (fun i p=>(g i p).polynomial^2)]
  simp_rw [gaussianSquare_cumulant4,
    hg 0 1 (by decide),hg 1 2 (by decide),hg 2 3 (by decide),hg 3 0 (by decide),
    hg 1 3 (by decide),hg 3 2 (by decide),hg 2 0 (by decide),
    hg 0 2 (by decide),hg 2 1 (by decide)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
  rw [trace4_sum]
  have hb := trace4_sum_order (Equiv.swap 2 3)
    (freeColorCovariance (x 0-x 1)) (freeColorCovariance (x 1-x 3))
    (freeColorCovariance (x 3-x 2)) (freeColorCovariance (x 2-x 0))
  have hc := trace4_sum_order (Equiv.swap 1 2)
    (freeColorCovariance (x 0-x 2)) (freeColorCovariance (x 2-x 1))
    (freeColorCovariance (x 1-x 3)) (freeColorCovariance (x 3-x 0))
  norm_num [Equiv.swap_apply_def] at hb hc
  rw [hb,hc]
  simp only [freeColorCovariance,←colorBlocks_mul,colorBlocks_trace,
    freeConnectedCycle4_unoriented,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

theorem free_gaussian_collinear_four (r : ℝ) (hr : 0<r)
    (g : Fin 4→ColoredPlane→GaussianLinear γ)
    (hg : HasFreeCurvatureCrossCovariance (fun i=>timeLine ((i.val:ℝ)*r)) g) :
    classicalCumulant expectation (fun i=>∑ p : ColoredPlane,(g i p).polynomial^2) univ =
      (169/(36*Real.pi^8*r^16):ℝ) := by
  rw [free_gaussian_quadratic_cumulant4 _ _ hg,freeConnectedCycle4_collinear r hr]

end
end TruthMines.Results.YangMills4DMassGap