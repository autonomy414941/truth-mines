/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationRicciReduced
import Mathlib.Tactic
/-! Pointwise change of Killing coframe in the exact block Ricci
formulas. No differentiation of the coframe is omitted: the two
transformed jets are inputs, computed by the caller. -/
@[expose] public noncomputable section
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

def gramCongruence (B M : OrbitMatrix) : OrbitMatrix := Bᵀ*M*B

theorem gram_mul_inverse_mul (B C K X Y : OrbitMatrix) (hBC : B*C=1) :
    gramCongruence B X*(C*K*Cᵀ)*gramCongruence B Y =
      gramCongruence B (X*K*Y) := by
  have hT : Cᵀ*Bᵀ=1 := by rw [←Matrix.transpose_mul,hBC,Matrix.transpose_one]
  unfold gramCongruence
  calc
    _ = Bᵀ*X*(B*C)*K*(Cᵀ*Bᵀ)*Y*B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hBC,hT]; simp [Matrix.mul_assoc]

theorem gram_trace_inverse (B C K X : OrbitMatrix) (hBC : B*C=1) :
    ((C*K*Cᵀ)*gramCongruence B X).trace=(K*X).trace := by
  have hT : Cᵀ*Bᵀ=1 := by rw [←Matrix.transpose_mul,hBC,Matrix.transpose_one]
  have E : (C*K*Cᵀ)*gramCongruence B X=C*(K*X)*B := by
    unfold gramCongruence
    calc
      _ = C*K*(Cᵀ*Bᵀ)*X*B := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT,mul_one]; simp only [Matrix.mul_assoc]
  rw [E,Matrix.trace_mul_comm,←Matrix.mul_assoc,hBC,one_mul]

theorem gram_trace_inverse_pair (B C K X Y : OrbitMatrix) (hBC : B*C=1) :
    ((C*K*Cᵀ)*gramCongruence B X*(C*K*Cᵀ)*gramCongruence B Y).trace =
      (K*X*K*Y).trace := by
  calc
    _ = ((C*K*Cᵀ)*(gramCongruence B X*(C*K*Cᵀ)*gramCongruence B Y)).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [gram_mul_inverse_mul B C K X Y hBC,gram_trace_inverse B C K (X*K*Y) hBC]
      simp only [Matrix.mul_assoc]

theorem gram_congruence_sub (B X Y : OrbitMatrix) :
    gramCongruence B (X-Y)=gramCongruence B X-gramCongruence B Y := by
  simp [gramCongruence,Matrix.mul_sub,Matrix.sub_mul]
theorem gram_congruence_add (B X Y : OrbitMatrix) :
    gramCongruence B (X+Y)=gramCongruence B X+gramCongruence B Y := by
  simp [gramCongruence,Matrix.mul_add,Matrix.add_mul]
theorem gram_congruence_smul (B X : OrbitMatrix) (c : ℝ) :
    gramCongruence B (c • X)=c • gramCongruence B X := by
  simp [gramCongruence]

theorem gram_covHess (B iq : OrbitMatrix) (dq M : OrbitSlot→OrbitMatrix)
    (N : OrbitSlot→OrbitSlot→OrbitMatrix) (i j : OrbitSlot) :
    covHess iq dq (fun a=>gramCongruence B (M a))
      (fun a b=>gramCongruence B (N a b)) i j =
      gramCongruence B (covHess iq dq M N i j) := by
  simp [covHess,Fin.sum_univ_two,gram_congruence_sub,gram_congruence_add,gram_congruence_smul]

def horizontalFrame (s : ScalarJet) (kx ky : ℝ) (K : OrbitMatrix) (M : OrbitSlot→OrbitMatrix)
    (N : OrbitSlot→OrbitSlot→OrbitMatrix) (i j : OrbitSlot) :=
  let iq := conformalInv s.v kx ky
  let dq := jetFirst (conformalQJet s kx ky)
  conformalBaseRicci s kx ky i j -
    (K*covHess iq dq M N j i).trace/2 + (K*M j*K*M i).trace/4

def cyclicFrame (s : ScalarJet) (kx ky : ℝ) (K : OrbitMatrix) (M : OrbitSlot→OrbitMatrix)
    (N : OrbitSlot→OrbitSlot→OrbitMatrix) : OrbitMatrix :=
  let iq := conformalInv s.v kx ky
  ∑ k : OrbitSlot, iq k k • ((-(1/2:ℝ)) • N k k -
    ((K*M k).trace/4) • M k + (1/2:ℝ) • (M k*K*M k))

theorem reducedHorizontal_frame (s : ScalarJet) (kx ky : ℝ)
    (B C K : OrbitMatrix) (G : JetMatrix) (M : OrbitSlot→OrbitMatrix)
    (N : OrbitSlot→OrbitSlot→OrbitMatrix) (hBC : B*C=1)
    (hM : jetFirst G=fun k=>gramCongruence B (M k))
    (hN : jetSecond G=fun k l=>gramCongruence B (N k l)) (i j : OrbitSlot) :
    reducedHorizontal s kx ky (C*K*Cᵀ) G i j=horizontalFrame s kx ky K M N i j := by
  unfold reducedHorizontal horizontalFrame
  dsimp only
  rw [hM,hN,gram_covHess,gram_trace_inverse B C K _ hBC,gram_trace_inverse_pair B C K _ _ hBC]

theorem reducedCyclic_frame (s : ScalarJet) (kx ky : ℝ)
    (B C K : OrbitMatrix) (G : JetMatrix) (M : OrbitSlot→OrbitMatrix)
    (N : OrbitSlot→OrbitSlot→OrbitMatrix) (hBC : B*C=1)
    (hM : jetFirst G=fun k=>gramCongruence B (M k))
    (hN : jetSecond G=fun k l=>gramCongruence B (N k l)) (i j : OrbitSlot) :
    reducedCyclic s kx ky (C*K*Cᵀ) G i j=
      gramCongruence B (cyclicFrame s kx ky K M N) i j := by
  unfold reducedCyclic cyclicFrame
  simp only [hM,hN,gram_trace_inverse B C K _ hBC,gram_mul_inverse_mul B C K _ _ hBC,
    Fin.sum_univ_two,gram_congruence_add,gram_congruence_sub,gram_congruence_smul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
