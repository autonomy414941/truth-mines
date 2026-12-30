/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingTensorDerivative5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def frameDirectional5 (B : Sym2Field5) (f : Vec5→ℝ) (x : Vec5) (j : Fin 5) : ℝ :=
  ∑ a : Fin 5,B x a j*pderiv5 a f x

def movingFrameConnection5 (g B : Sym2Field5) (x : Vec5) (j : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (B x)⁻¹*(∑ a : Fin 5,B x a j • nativeFrameCovDeriv5 g B x a)

lemma movingFrameConnection_coord5 (g B : Sym2Field5) (x : Vec5) (j k l : Fin 5) :
    movingFrameConnection5 g B x j k l=
      ∑ a : Fin 5,B x a j*movingCoordinateConnection5 g B x a k l := by
  unfold movingFrameConnection5 movingCoordinateConnection5
  rw [Finset.mul_sum]
  simp_rw [Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

def movingFrameCovDerivative5 {n : ℕ} (g B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (k : Fin 5) (i : Fin (n+1)→Fin 5) : ℝ :=
  covariantSlot (fun a b=>movingFrameConnection5 g B x (i 0) a b)
    (fun k j=>frameDirectional5 B (fun z=>t z k j) x (i 0)) (t x) k (Fin.tail i)

lemma frameTensor_derivative_slot5 {n : ℕ} (g : Sym2Field5)
    (B : Matrix (Fin 5) (Fin 5) ℝ) (T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ)
    (x : Vec5) (j k : Fin 5) (i : Fin n→Fin 5) :
    frameTensor B (nativeTensorDerivative5 g T x) k (Fin.cons j i)=
      ∑ a : Fin 5,B a j*frameTensor B (coordinateCovariant basisVec5 g T x a) k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp_rw [sum_fin_cons (f:=fun z : Fin (n+1)→Fin 5=>lowerWeight (fun a b=>B a b) (Fin.cons j i) z* nativeTensorDerivative5 g T x _ z),
    lowerWeight_cons,Fin.cons_zero,Fin.tail_cons,nativeTensorDerivative5,Fin.cons_zero,Fin.tail_cons]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _=>?_
  refine Finset.sum_congr rfl fun s _=>?_
  exact Finset.sum_congr rfl fun r _=>by ring

lemma covariantSlot_weighted_sum5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {α : Type*} [Fintype α]
    (w : α→ℝ) (C : α→ι→ι→ℝ)
    (D : α→ι→(κ→ι)→ℝ) (t : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) :
    covariantSlot (fun p q=>∑ a,w a*C a p q) (fun p j=>∑ a,w a*D a p j) t k i=
      ∑ a,w a*covariantSlot (C a) (D a) t k i := by
  have hU : (∑ p : ι,(∑ a : α,w a*C a k p)*t p i)=
      ∑ a : α,w a*(∑ p : ι,C a k p*t p i) := by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun p _=>by ring
  have hL : (∑ j : κ,∑ p : ι,(∑ a : α,w a*C a p (i j))*t k (Function.update i j p))=
      ∑ a : α,w a*(∑ j : κ,∑ p : ι,C a p (i j)*t k (Function.update i j p)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    calc
      _ = ∑ j : κ,∑ a : α,∑ p : ι,(w a*C a p (i j))*t k (Function.update i j p) := by
        exact Finset.sum_congr rfl fun j _=>Finset.sum_comm
      _ = ∑ a : α,∑ j : κ,∑ p : ι,(w a*C a p (i j))*t k (Function.update i j p) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun p _=>by ring
  unfold covariantSlot
  rw [hU,hL]
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- Exact tensor covariant differentiation in the genuine moving
frame, with the additional derivative index transformed as a lower
tensor slot. This is valid without any coordinate-frame assumption. -/
theorem movingFrameCovDerivative_eq5 {n : ℕ}
    {U : Set Vec5} (hu : IsOpen U) (g : Sym2Field5)
    {B : Sym2Field5} {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) (hdB : ∀ z∈U,(B z).det≠0)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    {x : Vec5} (hx : x∈U) (k : Fin 5) (i : Fin (n+1)→Fin 5) :
    movingFrameCovDerivative5 g B (fun z=>frameTensor (B z) (T z)) x k i=
      frameTensor (B x) (nativeTensorDerivative5 g T x) k i := by
  rw [←Fin.cons_self_tail i]
  let t:=fun z=>frameTensor (B z) (T z)
  unfold movingFrameCovDerivative5
  simp only [Fin.cons_zero,Fin.tail_cons,frameDirectional5,movingFrameConnection_coord5]
  rw [covariantSlot_weighted_sum5 (fun a=>B x a (i 0)) (fun a p q=>movingCoordinateConnection5 g B x a p q)
    (fun a p j=>pderiv5 a (fun z=>frameTensor (B z) (T z) p j) x)]
  rw [frameTensor_derivative_slot5]
  refine Finset.sum_congr rfl fun a _=>?_
  congr 1
  exact congrFun (congrFun (movingCoordinateCovDerivative_eq5 hu g hB hdB hT hx a) k) (Fin.tail i)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
