module

public import TruthMines.Results.JacobianConsecutive.Polynomial
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/-!
# A common bound for the degrees of dependence relations
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- An overestimate for the dimension of polynomials of degree at most n. -/
def boxSize (n : ℕ) := (n+1)*(n+1)

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

theorem box_relation (R : ℕ → LaurentPolyY K)
    (hr : ∀ i, Regular (R i)) (hb : ∀ i, Bound 1 1 n (R i)) :
    ∃ a : ℕ → K, (∃ i ≤ boxSize n, a i ≠ 0) ∧
      ∑ i ∈ Finset.range (boxSize n+1), C (a i)*R i = 0 := by
  let A := Fin (n+1) × Fin (n+1)
  let V : Fin (boxSize n+1) → A → K :=
    fun i p => (R i.val).coeff ((p.1.val:ℤ),p.2.val)
  have hd : ¬LinearIndependent K V := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at hh
    simp only [A,Fintype.card_prod,Fintype.card_fin,boxSize] at hh
    omega
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  let a : ℕ → K := fun j => if hj : j < boxSize n+1 then c ⟨j,hj⟩ else 0
  have he (j : Fin (boxSize n+1)) : a j.val=c j := by unfold a;rw [dite_eq_left j.isLt]
  refine ⟨a,⟨i.val,by omega,by rw [he];exact hi⟩,?_⟩
  rw [← Fin.sum_univ_eq_sum_range (fun j => C (a j)*R j)]
  apply ext_coeff
  intro x y
  rw [coeff_sum,coeff_zero]
  simp_rw [coeff_C_mul,he]
  by_cases hp : 0 ≤ x ∧ x ≤ n ∧ y ≤ n
  · obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
    have h := congrFun hc (⟨⟨l,by omega⟩,⟨y,by omega⟩⟩ : A)
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,V] using h
  apply Finset.sum_eq_zero
  intro j _
  have ht : (x,y) ∉ (R j.val).coeff.support := by
    intro hs
    have hh : 0 ≤ x := reg_iff.mp (hr j.val) _ hs
    have hw : 1*x+1*(y:ℤ) ≤ n := hb j.val _ hs
    omega
  rw [Finsupp.notMem_support_iff.mp ht,mul_zero]

theorem fiber_relation (h : ∀ i : ℕ, ∃ R : LaurentPolyY K,
    T ∣ F^i-R ∧ Regular R ∧ Bound 1 1 n R) :
    ∃ a : ℕ → K, (∃ i ≤ boxSize n, a i ≠ 0) ∧ T ∣ val (boxSize n) a F := by
  choose R hR using h
  obtain ⟨a,ha,h₀⟩ := box_relation R (fun i => (hR i).2.1) (fun i => (hR i).2.2)
  refine ⟨a,ha,?_⟩
  rw [val,← sub_zero (∑ i ∈ Finset.range (boxSize n+1), C (a i)*F^i),← h₀,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (hR i).1 _

end
end TruthMines.JacobianConsecutive
