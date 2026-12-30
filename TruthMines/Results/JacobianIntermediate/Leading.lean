module

public import TruthMines.Results.JacobianIntermediate.Place
public import TruthMines.Results.JacobianIntermediate.Form

/-!
# The leading polynomial in the base variable, fixed before choosing a chart
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

/-- Among the coefficients of largest P-degree m, k is the last index. -/
structure Leading (A : ℕ → Polynomial K) (d m k : ℕ) : Prop where
  degree : ∀ i ≤ d, (A i).natDegree≤m
  le : k≤d
  nonzero : (A k).coeff m≠0
  last : ∀ i ≤ d, (A i).coeff m≠0 → i≤k

theorem leading_exists (h : form P A d F G≠0) : ∃ m k, Leading A d m k := by
  classical
  let s := (Finset.range (d+1)).filter fun i => A i≠0
  have hs (i : ℕ) : i∈s ↔ i≤d ∧ A i≠0 := by
    simp only [s,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  have hne : s.Nonempty := by
    by_contra hn
    apply h
    apply Finset.sum_eq_zero
    intro i hi
    have hz : A i=0 := by
      by_contra e
      exact hn ⟨i,(hs i).mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hi),e⟩⟩
    rw [hz,map_zero,zero_mul,zero_mul]
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup s hne (fun i => (A i).natDegree)
  obtain ⟨hj',ha⟩ := (hs j).mp hj
  have hc : (A j).coeff (A j).natDegree≠0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr ha
  obtain ⟨_,k,_,hk,_,hn,hl⟩ := extremes (A:=fun i => (A i).coeff (A j).natDegree)
    (d:=d) ⟨j,hj',hc⟩
  refine ⟨_,_,⟨?_,hk,hn,fun i hi hi' => (hl i hi hi').2⟩⟩
  intro i hi
  by_cases e : A i=0
  · rw [e,Polynomial.natDegree_zero];exact Nat.zero_le _
  rw [← he]
  exact Finset.le_sup (f:=fun i => (A i).natDegree) ((hs i).mpr ⟨hi,e⟩)

def residueForm (A : ℕ → Polynomial K) (d m : ℕ) (I J : Polynomial K) :=
  binary (fun i => Polynomial.C ((A i).coeff m)) d I J

theorem Leading.value (h : Leading A d m k) (W : Place K) {I J : Polynomial K}
    (hi : I≠0) (hj : J≠0) (hw : W.val J<W.val I) :
    residueForm A d m I J≠0 ∧
    W.val (residueForm A d m I J)=score d k (W.val I) (W.val J) := by
  refine W.dominant hi hj h.le (Polynomial.C_ne_zero.mpr h.nonzero)
    (fun i _ _ => W.const _) ?_
  intro i hi' ha he
  exact score_up hw (lt_of_le_of_ne (h.last i hi' (Polynomial.C_ne_zero.mp ha)) he) h.le

end
end TruthMines.JacobianIntermediate
