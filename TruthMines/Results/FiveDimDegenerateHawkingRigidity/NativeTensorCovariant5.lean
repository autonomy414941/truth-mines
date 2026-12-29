/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorPullAlgebra5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def vectorPush (J : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) : ℝ :=
  ∑ s,J k s*T s i

def lowerPull (J : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) : ℝ :=
  ∑ j,lowerWeight J i j*T k j

/-- One covariant differentiation of a rank (1,|κ|) tensor at a point. -/
def covariantSlot (C : ι→ι→ℝ) (dT T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) : ℝ :=
  dT k i+(∑ s,C k s*T s i)-
    ∑ t : κ,∑ s,C s (i t)*T k (Function.update i t s)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma source_connection_upper
    (J dJ C A : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (k : ι) (i : κ→ι) :
    (∑ s,J k s*(∑ b,C s b*T b i))=
      (∑ b,dJ k b*T b i)+(∑ s,A k s*vectorPush J T s i) := by
  unfold vectorPush
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s b=>J k s*(C s b*T b i)),
    Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s b=>A k s*(J s b*T b i))]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [hJ,sub_mul,Finset.sum_mul,Finset.sum_mul]
  have he₁ : (∑ s,J k s*(C s b*T b i))=∑ s,J k s*C s b*T b i :=
    Finset.sum_congr rfl fun s _=>by ring
  have he₂ : (∑ s,A k s*(J s b*T b i))=∑ s,A k s*J s b*T b i :=
    Finset.sum_congr rfl fun s _=>by ring
  rw [he₁,he₂]
  ring

omit [DecidableEq ι] in
lemma source_connection_lower
    (J C : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) :
    (∑ s,J k s*(∑ t : κ,∑ b,C b (i t)*T s (Function.update i t b)))=
      ∑ t : κ,∑ b,C b (i t)*vectorPush J T k (Function.update i t b) := by
  unfold vectorPush
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _=>?_
  exact Finset.sum_congr rfl fun s _=>by ring

omit [DecidableEq ι] in
lemma source_covariant_contract
    (J dJ C A : ι→ι→ℝ) (T dT : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (k : ι) (i : κ→ι) :
    (∑ s,J k s*covariantSlot C dT T s i)=
      (∑ s,(dJ k s*T s i+J k s*dT s i))+
      (∑ s,A k s*vectorPush J T s i)-
      ∑ t : κ,∑ b,C b (i t)*vectorPush J T k (Function.update i t b) := by
  unfold covariantSlot
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [source_connection_upper J dJ C A T hJ,source_connection_lower J C T]
  ring

omit [DecidableEq ι] in
lemma target_connection_upper
    (J A : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) :
    (∑ s,A k s*lowerPull J T s i)=
      ∑ j,lowerWeight J i j*(∑ s,A k s*T s j) := by
  unfold lowerPull
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring

omit [DecidableEq ι] in
lemma derivative_weight_terms
    (J dJ C A : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (k : ι) (i : κ→ι) (t : κ) :
    (∑ j,omitWeight J i j t*dJ (j t) (i t)*T k j)=
      (∑ s,C s (i t)*lowerPull J T k (Function.update i t s))-
      ∑ j,lowerWeight J i j*(∑ s,A s (j t)*T k (Function.update j t s)) := by
  simp_rw [hJ,mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · unfold lowerPull
    rw [←lowerWeight_slot_source J i (T k) C t]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring
  · calc
      _ = (∑ j,∑ s,omitWeight J i j t*J s (i t)*A (j t) s*T k j) :=
        Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring
      _ = _ := by rw [lowerWeight_slot_exchange J i (T k) A t]; simp_rw [Finset.mul_sum]

omit [DecidableEq ι] in
/-- Algebraic cancellation of all Hessian-of-coordinate-map terms.
Both source and target covariant derivatives use their true
connection matrices. The derivative of each lower-slot weight is
the ordinary Leibniz product rule. -/
theorem covariant_contract_eq
    (J dJ C A : ι→ι→ℝ) (T U dT dU : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (hT : ∀ k i,vectorPush J T k i=lowerPull J U k i)
    (hD : ∀ k i,(∑ s,(dJ k s*T s i+J k s*dT s i))=
      (∑ j, lowerWeight J i j*dU k j)+
      ∑ t : κ,∑ j,omitWeight J i j t*dJ (j t) (i t)*U k j)
    (k : ι) (i : κ→ι) :
    (∑ s,J k s*covariantSlot C dT T s i)=
      ∑ j,lowerWeight J i j*covariantSlot A dU U k j := by
  rw [source_covariant_contract J dJ C A T dT hJ,hD]
  simp_rw [hT,derivative_weight_terms J dJ C A U hJ]
  rw [Finset.sum_sub_distrib,target_connection_upper J A U]
  unfold covariantSlot
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have he :
      (∑ t : κ,∑ j,lowerWeight J i j*(∑ s,A s (j t)*U k (Function.update j t s)))=
        ∑ j,lowerWeight J i j*(∑ t : κ,∑ s,A s (j t)*U k (Function.update j t s)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5
