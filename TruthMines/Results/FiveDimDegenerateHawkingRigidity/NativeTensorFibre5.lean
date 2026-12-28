/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryTensorRotation5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveLowerOrder5
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TensorPull5 IKFive

abbrev NativeTensorIndex5 (n : ℕ) := Fin 5×(Fin n→Fin 5)
abbrev NativeTensorFibre5 (n : ℕ) := EuclideanSpace ℝ (NativeTensorIndex5 n)

def packNativeTensor5 {n : ℕ} (T : Fin 5→(Fin n→Fin 5)→ℝ) : NativeTensorFibre5 n :=
  (WithLp.equiv 2 (NativeTensorIndex5 n→ℝ)).symm (fun p=>T p.1 p.2)

def unpackNativeTensor5 {n : ℕ} (v : NativeTensorFibre5 n) : Fin 5→(Fin n→Fin 5)→ℝ :=
  fun k i=>v (k,i)

lemma packNativeTensor_apply5 {n : ℕ} (T : Fin 5→(Fin n→Fin 5)→ℝ) (p : NativeTensorIndex5 n) :
    packNativeTensor5 T p=T p.1 p.2 := rfl

lemma unpackNativeTensor_pack5 {n : ℕ} (T : Fin 5→(Fin n→Fin 5)→ℝ) :
    unpackNativeTensor5 (packNativeTensor5 T)=T := rfl

lemma nativeTensorFibre_inner5 {n : ℕ} (u v : NativeTensorFibre5 n) :
    ⟪u,v⟫_ℝ=∑ k : Fin 5,∑ i : Fin n→Fin 5,u (k,i)*v (k,i) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp [mul_comm]

lemma lowerWeight_transpose_orthogonal5 {n : ℕ} (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : R.transpose*R=1) (j l : Fin n→Fin 5) :
    (∑ i : Fin n→Fin 5,lowerWeight (fun a b=>R.transpose a b) i j*
      lowerWeight (fun a b=>R.transpose a b) i l)=(if j=l then 1 else 0) := by
  unfold lowerWeight
  simp only [Matrix.transpose_apply,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun t : Fin n=>fun s : Fin 5=>R s (j t)*R s (l t))]
  have he (t : Fin n) : (∑ s : Fin 5,R s (j t)*R s (l t))=(1:Matrix (Fin 5) (Fin 5) ℝ) (j t) (l t) :=
    congrFun (congrFun hR (j t)) (l t)
  simp_rw [he]
  have h:=lowerWeight_one (i:=l) (j:=j) (ι:=Fin 5) (κ:=Fin n)
  exact h

def nativeTensorRotationMatrix5 (n : ℕ) (a b : ℝ) :
    Matrix (NativeTensorIndex5 n) (NativeTensorIndex5 n) ℝ :=
  fun p q=>rotT2Matrix5 a b p.1 q.1*
    lowerWeight (fun j l=>rotT2Matrix5 (-a) (-b) j l) p.2 q.2

lemma nativeTensorRotationMatrix_orthogonal5 (n : ℕ) (a b : ℝ) :
    (nativeTensorRotationMatrix5 n a b).transpose*nativeTensorRotationMatrix5 n a b=1 := by
  let R:=rotT2Matrix5 a b
  have hR : R.transpose*R=1 := by
    unfold R
    rw [rotT2Matrix5_transpose_neg5,←rotT2Matrix5_add,neg_add_cancel,neg_add_cancel,rotT2Matrix5_zero]
  ext p q
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [nativeTensorRotationMatrix5,Matrix.transpose_apply]
  change (∑ k : Fin 5,∑ i : Fin n→Fin 5,
    (R k p.1*lowerWeight (fun j l=>rotT2Matrix5 (-a) (-b) j l) i p.2)*
      (R k q.1*lowerWeight (fun j l=>rotT2Matrix5 (-a) (-b) j l) i q.2))=_
  have hT : rotT2Matrix5 (-a) (-b)=R.transpose := (rotT2Matrix5_transpose_neg5 a b).symm
  rw [hT]
  calc
    _ = (∑ k : Fin 5,R k p.1*R k q.1)*(∑ i : Fin n→Fin 5,
      lowerWeight (fun j l=>R.transpose j l) i p.2*lowerWeight (fun j l=>R.transpose j l) i q.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by ring
    _ = _ := by
      rw [show (∑ k : Fin 5,R k p.1*R k q.1)=(1:Matrix (Fin 5) (Fin 5) ℝ) p.1 q.1
        from congrFun (congrFun hR p.1) q.1,lowerWeight_transpose_orthogonal5 R hR,Matrix.one_apply,Matrix.one_apply]
      by_cases h : p.1=q.1 <;> by_cases h' : p.2=q.2 <;> simp [h,h',Prod.ext_iff]

lemma nativeTensorRotationMatrix_apply5 {n : ℕ} (a b : ℝ) (T : Fin 5→(Fin n→Fin 5)→ℝ) :
    nativeTensorRotationMatrix5 n a b *ᵥ (fun p=>T p.1 p.2)=
      fun p=>nativeTensorRotation5 a b T p.1 p.2 := by
  funext p
  unfold Matrix.mulVec dotProduct nativeTensorRotationMatrix5 nativeTensorRotation5 vectorPush lowerPull
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>by ring

lemma nativeTensorRotation_inner5 {n : ℕ} (a b : ℝ) (T U : Fin 5→(Fin n→Fin 5)→ℝ) :
    (∑ k : Fin 5,∑ i : Fin n→Fin 5,nativeTensorRotation5 a b T k i*nativeTensorRotation5 a b U k i)=
      ∑ k : Fin 5,∑ i : Fin n→Fin 5,T k i*U k i := by
  let M:=nativeTensorRotationMatrix5 n a b
  let t : NativeTensorIndex5 n→ℝ:=fun p=>T p.1 p.2
  let u : NativeTensorIndex5 n→ℝ:=fun p=>U p.1 p.2
  have hT : M *ᵥ t=fun p=>nativeTensorRotation5 a b T p.1 p.2 := nativeTensorRotationMatrix_apply5 a b T
  have hU : M *ᵥ u=fun p=>nativeTensorRotation5 a b U p.1 p.2 := nativeTensorRotationMatrix_apply5 a b U
  have he : (M *ᵥ t) ⬝ᵥ (M *ᵥ u)=t ⬝ᵥ u := by
    calc
      _ = t ⬝ᵥ (M.transpose *ᵥ (M *ᵥ u)) := by
        rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,dotProduct_comm]
      _ = _ := by
        rw [Matrix.mulVec_mulVec,show M.transpose*M=1 from nativeTensorRotationMatrix_orthogonal5 n a b,Matrix.one_mulVec]
  rw [hT,hU] at he
  unfold dotProduct at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  exact he


lemma frameSlotAction_smul5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ)
    (r : ℝ) (T : Fin 5→(Fin n→Fin 5)→ℝ) (k : Fin 5) (i : Fin n→Fin 5) :
    frameSlotAction5 C (fun p j=>r*T p j) k i=r*frameSlotAction5 C T k i := by
  unfold frameSlotAction5
  simp only [mul_sub,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun s _=>by ring
  · exact Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun s _=>by ring

def nativeTensorSlotLinear5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ) :
    NativeTensorFibre5 n→ₗ[ℝ]NativeTensorFibre5 n where
  toFun v:=packNativeTensor5 (frameSlotAction5 C (unpackNativeTensor5 v))
  map_add' u v:=by
    ext p
    change frameSlotAction5 C (fun k i=>u (k,i)+v (k,i)) p.1 p.2=_
    exact frameSlotAction_add5 C (unpackNativeTensor5 u) (unpackNativeTensor5 v) p.1 p.2
  map_smul' r v:=by
    ext p
    change frameSlotAction5 C (fun k i=>r*v (k,i)) p.1 p.2=_
    exact frameSlotAction_smul5 C r (unpackNativeTensor5 v) p.1 p.2

def nativeTensorSlotCLM5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ) :
    NativeTensorFibre5 n→L[ℝ]NativeTensorFibre5 n :=
  (nativeTensorSlotLinear5 C).toContinuousLinearMap

lemma nativeTensorSlotCLM_apply5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ)
    (v : NativeTensorFibre5 n) (p : NativeTensorIndex5 n) :
    nativeTensorSlotCLM5 C v p=frameSlotAction5 C (unpackNativeTensor5 v) p.1 p.2 := rfl

lemma nativeTensorSlotCLM_rotation_skew5 {n : ℕ} (a b : ℝ) (u v : NativeTensorFibre5 n) :
    ⟪nativeTensorSlotCLM5 (nativeRotationGenerator5 a b) u,v⟫_ℝ+
      ⟪u,nativeTensorSlotCLM5 (nativeRotationGenerator5 a b) v⟫_ℝ=0 := by
  let T:=unpackNativeTensor5 u
  let U:=unpackNativeTensor5 v
  have h0 (W : Fin 5→(Fin n→Fin 5)→ℝ) : nativeTensorRotation5 0 0 W=W := by
    unfold nativeTensorRotation5
    simp only [neg_zero,rotT2Matrix5_zero,lowerPull_one,vectorPush_one]
  have h:=HasDerivAt.fun_sum (u:=(Finset.univ : Finset (Fin 5))) fun k _=>
    HasDerivAt.fun_sum (u:=(Finset.univ : Finset (Fin n→Fin 5))) fun i _=>
      (nativeTensorRotation_hasDeriv5 a b T k i).fun_mul (nativeTensorRotation_hasDeriv5 a b U k i)
  simp only [zero_mul,h0] at h
  have he : (fun s : ℝ=>∑ k : Fin 5,∑ i : Fin n→Fin 5,nativeTensorRotation5 (s*a) (s*b) T k i*
      nativeTensorRotation5 (s*a) (s*b) U k i)=fun _=>∑ k : Fin 5,∑ i : Fin n→Fin 5,T k i*U k i :=
    funext fun s=>nativeTensorRotation_inner5 (s*a) (s*b) T U
  rw [he] at h
  have hz := h.unique (hasDerivAt_const (0:ℝ) _)
  simp only [nativeTensorFibre_inner5,nativeTensorSlotCLM_apply5,←Finset.sum_add_distrib]
  exact hz

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

