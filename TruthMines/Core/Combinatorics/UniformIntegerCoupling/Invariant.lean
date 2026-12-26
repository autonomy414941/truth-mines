module

public import TruthMines.Core.Combinatorics.UniformIntegerCoupling.Widths

/-! A product of differences with prescribed degrees and two vanishing derivatives. -/

@[expose] public section


open Finset Module MvPolynomial

namespace TruthMines.Core.Combinatorics.UniformIntegerCoupling
noncomputable section

variable {I : Type} [Fintype I]

structure Balanced (D : ℕ) (h : I → ℕ) (P : Poly I) : Prop where
  ne : P ≠ 0
  inside : Inside h P
  total : ∀ e ∈ P.support, ∑ i, e i = D
  lower : ∑ i, pderiv i P = 0
  upper : ∑ i, raiseOp h i P = 0

private theorem multiply {D E : ℕ} {h g : I → ℕ} {P Q : Poly I}
    (hp : Balanced D h P) (hq : Balanced E g Q) :
    Balanced (D+E) (h+g) (P*Q) := by
  classical
  refine ⟨mul_ne_zero hp.ne hq.ne,?_,?_,?_,?_⟩
  · intro e he i
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul P Q he)
    exact Nat.add_le_add (hp.inside a ha i) (hq.inside b hb i)
  · intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul P Q he)
    simp only [Finsupp.add_apply,sum_add_distrib,hp.total a ha,hq.total b hb]
  · simp only [pderiv_mul,sum_add_distrib,← sum_mul,← mul_sum,hp.lower,hq.lower]
    simp
  · have he (i : I) : raiseOp (h+g) i (P*Q) = raiseOp h i P * Q + P * raiseOp g i Q := by
      simp only [raiseOp,Pi.add_apply,Nat.cast_add,map_add,pderiv_mul]
      ring
    simp only [he,sum_add_distrib,← sum_mul,← mul_sum,hp.upper,hq.upper]
    simp

private theorem edge [DecidableEq I] (i j : I) (hne : i ≠ j) :
    Balanced 1 (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) (X i - X j) := by
  have he (e) (he : e ∈ (X i - X j : Poly I).support) :
      e = Finsupp.single i 1 ∨ e = Finsupp.single j 1 := by
    by_contra! h
    rw [mem_support_iff,coeff_sub,X,X,coeff_monomial,coeff_monomial] at he
    simp [Ne.symm h.1,Ne.symm h.2] at he
  refine ⟨sub_ne_zero.mpr (X_injective.ne hne),?_,?_,?_,?_⟩
  · intro e hm k
    rcases he e hm with rfl|rfl <;> simp [Finsupp.single_apply,eq_comm]
  · intro e hm
    rcases he e hm with rfl|rfl <;> simp [Finsupp.single_apply]
  · simp [map_sub,pderiv_X,Pi.single_apply,sum_sub_distrib]
  · let h (k : I) := (if k = i then 1 else 0) + (if k = j then 1 else 0)
    have ht (k : I) : raiseOp h k (X i - X j) =
        (if k = j then X i * X j else 0) - (if k = i then X i * X j else 0) := by
      by_cases ki : k = i
      · subst k
        simp [raiseOp,h,hne,Ne.symm hne,pderiv_X]
      by_cases kj : k = j
      · subst k
        simp [raiseOp,h,hne,Ne.symm hne,pderiv_X,mul_comm]
      simp [raiseOp,h,ki,kj,Ne.symm ki,Ne.symm kj,pderiv_X]
    change ∑ k, raiseOp h k (X i - X j) = 0
    simp [ht,sum_sub_distrib]

theorem balanced_exists {D : ℕ} (hm : 2 ≤ Fintype.card I) {h : I → ℕ}
    (hw : Widths D h) : ∃ P : Poly I, Balanced D h P := by
  classical
  induction D generalizing h with
  | zero =>
    have hz (i) : h i = 0 := Nat.eq_zero_of_le_zero (hw.1 i)
    refine ⟨1,one_ne_zero,?_,?_,?_,?_⟩
    · intro e he i
      simp at he
      simp [he]
    · intro e he
      simp at he
      simp [he]
    · simp
    · simp [raiseOp,hz]
  | succ D ih =>
    obtain ⟨g,i,j,hij,hg,he⟩ := remove_edge hm hw
    obtain ⟨P,hP⟩ := ih hg
    have hh : h = g + fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      ext k
      rw [he,Pi.add_apply,add_assoc]
    rw [hh]
    exact ⟨_,multiply hP (edge i j hij)⟩

end
end TruthMines.Core.Combinatorics.UniformIntegerCoupling
