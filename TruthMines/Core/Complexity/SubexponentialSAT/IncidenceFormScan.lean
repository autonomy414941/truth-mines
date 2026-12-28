module

public import TruthMines.Core.Complexity.SubexponentialSAT.ResidueArithmetic

/-! Rewrite all placed-form lookups as sums over the actual occupied
incidences. A polynomial rectangular scan over addresses implements
these sums; it does not enumerate unused exponential-size label
assignments or require a runtime arbitrary inverse of the placement. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ} {S : Type} [CommRing S]
variable (F : ClauseIncidenceSystem V E I)
variable (L : IncidenceLayout F.variableOf F.clauseOf Q B α)

omit [Fintype V] [Fintype E] in
theorem ringPlacedBasis_incidenceSum (R : ℕ) (i : I) (v : V) :
    ringPlacedBasis (S:=S) F L R i v=
      ∑ j∈univ.filter (fun j : I => L.copy j=L.copy i ∧ F.variableOf j=v),
        (integerDeformation R (L.label i) (L.label j)).map (Int.castRingHom S) := by
  classical
  unfold ringPlacedBasis placedBasisBit
  push_cast
  simp only [map_sum,Finset.sum_mul,Finset.sum_filter]
  -- The first finite sum is over all labels; interchange it with
  -- the occupied-incidence sum, then select the unique address label.
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases hc : L.copy j=L.copy i
  · by_cases hv : F.variableOf j=v
    · simp only [hc,hv,true_and,ite_true]
      rw [Finset.sum_eq_single (L.label j)]
      · simp
      · intro y hy hne
        simp [Ne.symm hne]
      · simp
    · simp [hc,hv]
  · simp [hc]

omit [Fintype V] [Fintype E] in
theorem ringLocalForm_incidenceSum (R : ℕ) (t : Fin Q) (x : V→Bool) (i : I) :
    ringLocalForm (S:=S) F L R t x i=
      ∑ j∈univ.filter (fun j : I => L.copy j=L.copy i ∧
        (L.label j t).1=L.factorSchedule (F.clauseOf i) t),
        (integerLocalCoefficient R (L.label i) (L.label j) t : S) *
          (if x (F.variableOf j) then 1 else 0) := by
  classical
  unfold ringLocalForm placedBit
  push_cast
  simp only [Finset.mul_sum,Finset.sum_filter]
  -- Move the occupied-incidence sum outside the fixed label sum.
  rw [show (∑ y : ArrayLabel (Fin Q) α,
      if (y t).1=L.factorSchedule (F.clauseOf i) t then
        ∑ j : I, (integerLocalCoefficient R (L.label i) y t : S) *
          (if L.copy j=L.copy i ∧ L.label j=y then (if x (F.variableOf j) then 1 else 0) else 0)
      else 0) =
      ∑ y : ArrayLabel (Fin Q) α, ∑ j : I,
        if (y t).1=L.factorSchedule (F.clauseOf i) t then
          (integerLocalCoefficient R (L.label i) y t : S) *
            (if L.copy j=L.copy i ∧ L.label j=y then (if x (F.variableOf j) then 1 else 0) else 0)
        else 0 from by
    apply sum_congr rfl
    intro y hy
    split <;> simp_all]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases hc : L.copy j=L.copy i
  · by_cases hy : (L.label j t).1=L.factorSchedule (F.clauseOf i) t
    · rw [Finset.sum_eq_single (L.label j)]
      · simp [hc,hy]
      · intro a ha hne
        simp [hc,Ne.symm hne]
      · simp
    · simp only [hc,hy, true_and,ite_false]
      apply Finset.sum_eq_zero
      intro a ha
      by_cases he : L.label j=a
      · subst a; simp [hy]
      · simp [he]
  · simp [hc]

omit [Fintype V] [Fintype E] in
theorem ringCorrection_incidenceCoeff_succ (R : ℕ) (t : Fin Q) (i : I) (v : V) (h : ℕ) :
    (ringCorrection (S:=S) F L R t i v).coeff (h+1)=
      ∑ j∈univ.filter (fun j : I => L.copy j=L.copy i ∧ F.variableOf j=v),
        (((integerDeformation R (L.label i) (L.label j)).taylor ((t.val : ℤ)+1)).coeff (h+1) : S) := by
  unfold ringCorrection
  rw [coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero,ringPlacedBasis_incidenceSum]
  rw [map_sum,Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  rw [← show (Int.castRingHom S) ((t.val : ℤ)+1)=(t.val : S)+1 from by simp,← Polynomial.map_taylor,Polynomial.coeff_map]
  rfl

omit [Fintype V] [Fintype E] in
theorem ringCorrection_coeff_zero (R : ℕ) (t : Fin Q) (i : I) (v : V) :
    (ringCorrection (S:=S) F L R t i v).coeff 0=0 := by
  simp [ringCorrection,Polynomial.taylor_coeff_zero]

omit [Fintype V] [Fintype E] in
theorem ringGroupedShift_incidenceCoeff_succ (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g→Bool)
    (y : α→GroupMeasurements α Q B R) (i : I) (h : ℕ) :
    (ringGroupedShift (S:=S) F L R t U g x y i).coeff (h+1)=
      ∑ j∈univ.filter (fun j : I => L.copy j=L.copy i ∧ F.variableOf j∈U),
        (((integerDeformation R (L.label i) (L.label j)).taylor ((t.val : ℤ)+1)).coeff (h+1) : S) := by
  unfold ringGroupedShift
  rw [coeff_add,coeff_C,ite_eq_right (by omega),zero_add,Polynomial.finsetSum_coeff]
  simp_rw [ringCorrection_incidenceCoeff_succ,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases hc : L.copy j=L.copy i
  · by_cases hv : F.variableOf j∈U
    · rw [Finset.sum_eq_single (F.variableOf j)]
      · simp [hc,hv]
      · intro v hV hne
        simp [hc,Ne.symm hne]
      · simp [hv]
    · simp only [hc,hv,true_and,ite_false]
      apply Finset.sum_eq_zero
      intro v hv'
      have hne : F.variableOf j≠v := fun he => hv (he ▸ hv')
      simp [hne]
  · simp [hc]

end TruthMines.Core.Complexity.SubexponentialSAT
