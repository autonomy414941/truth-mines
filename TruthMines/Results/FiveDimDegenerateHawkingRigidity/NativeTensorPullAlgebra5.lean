/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace TensorPull5

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lower-index tensor pullback coefficient; the upper output index
is transported separately by the actual coordinate Jacobian. -/
def lowerWeight (J : ι→ι→ℝ) (i j : κ→ι) : ℝ := ∏ t, J (j t) (i t)

def omitWeight (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) : ℝ :=
  ∏ v ∈ Finset.univ.erase t,J (j v) (i v)

omit [Fintype ι] [DecidableEq ι] in
lemma lowerWeight_update_right (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) (s : ι) :
    lowerWeight J i (Function.update j t s)=J s (i t)*omitWeight J i j t := by
  unfold lowerWeight omitWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun v hv=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

omit [Fintype ι] [DecidableEq ι] in
lemma lowerWeight_update_left (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) (s : ι) :
    lowerWeight J (Function.update i t s) j=J (j t) s*omitWeight J i j t := by
  unfold lowerWeight omitWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun v hv=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

omit [Fintype ι] [DecidableEq ι] in
lemma omitWeight_update_right (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) (s : ι) :
    omitWeight J i (Function.update j t s) t=omitWeight J i j t := by
  unfold omitWeight
  exact Finset.prod_congr rfl fun v hv=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

/-- Exchanging the distinguished lower slot and one summation index
is an involutive reindexing. This avoids any dimension-dependent
expansion of the tensor covariant derivative. -/
def exchangeSlot (t : κ) : ((κ→ι)×ι) ≃ ((κ→ι)×ι) where
  toFun p := (Function.update p.1 t p.2,p.1 t)
  invFun p := (Function.update p.1 t p.2,p.1 t)
  left_inv p := by
    apply Prod.ext
    · funext v
      by_cases hv : v=t
      · subst v; simp
      · simp [Function.update_of_ne hv]
    · simp
  right_inv p := by
    apply Prod.ext
    · funext v
      by_cases hv : v=t
      · subst v; simp
      · simp [Function.update_of_ne hv]
    · simp

omit [DecidableEq ι] in
lemma lowerWeight_slot_exchange (J : ι→ι→ℝ) (i : κ→ι) (T : (κ→ι)→ℝ)
    (A : ι→ι→ℝ) (t : κ) :
    (∑ j,∑ s,omitWeight J i j t*J s (i t)*A (j t) s*T j)=
      ∑ j, lowerWeight J i j*(∑ s,A s (j t)*T (Function.update j t s)) := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (exchangeSlot t)
  intro p
  rcases p with ⟨j,s⟩
  change omitWeight J i j t*J s (i t)*A (j t) s*T j=
    lowerWeight J i (Function.update j t s)*
      (A (j t) (Function.update j t s t)*T (Function.update (Function.update j t s) t (j t)))
  rw [lowerWeight_update_right,Function.update_self]
  have hj : Function.update (Function.update j t s) t (j t)=j := by
    funext v; by_cases hv : v=t
    · subst v; simp
    · simp [Function.update_of_ne hv]
  rw [hj]
  ring

omit [DecidableEq ι] in
lemma lowerWeight_slot_source (J : ι→ι→ℝ) (i : κ→ι) (T : (κ→ι)→ℝ)
    (A : ι→ι→ℝ) (t : κ) :
    (∑ j,∑ s,omitWeight J i j t*J (j t) s*A s (i t)*T j)=
      ∑ s,A s (i t)*(∑ j,lowerWeight J (Function.update i t s) j*T j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _=>?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [lowerWeight_update_left]; ring

end TensorPull5

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
