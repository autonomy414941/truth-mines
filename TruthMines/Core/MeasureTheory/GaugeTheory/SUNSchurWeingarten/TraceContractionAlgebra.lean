/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Algebra of genuine permutation trace contractions

Relabeling, adjoints, disjoint products and cyclic multiplication are
exact identities for the ordinary matrix trace network.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
open Matrix Equiv Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
variable [DecidableEq I] [DecidableEq K] [DecidableEq J]

theorem permTrace_relabel (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (e : I≃K) :
    permTrace M σ=permTrace (M∘e.symm) (e.permCongr σ) := by
  unfold permTrace
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl J))
  intro x
  apply Fintype.prod_equiv e
  intro t
  simp [Equiv.permCongr,Equiv.equivCongr,Equiv.arrowCongr_apply]

theorem permTrace_sum (M : I→Matrix J J ℂ) (L : K→Matrix J J ℂ)
    (σ : Equiv.Perm I) (τ : Equiv.Perm K) :
    permTrace (Sum.elim M L) (Equiv.sumCongr σ τ)=permTrace M σ*permTrace L τ := by
  unfold permTrace
  have he :
      (∑ x : I⊕K→J, ∏ t : I⊕K, Sum.elim M L t (x t) (x ((Equiv.sumCongr σ τ) t))) =
      ∑ v : (I→J)×(K→J), (∏ t, M t (v.1 t) (v.1 (σ t)))*
        (∏ t, L t (v.2 t) (v.2 (τ t))) := by
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I K J)
    intro x
    rw [Fintype.prod_sum_type]
    rfl
  rw [he,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem star_permTrace (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) :
    star (permTrace M σ)=permTrace (fun t => (M (σ.symm t))ᴴ) σ⁻¹ := by
  unfold permTrace
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_prod]
  apply Fintype.prod_equiv σ
  intro t
  change star (M t (x t) (x (σ t)))=(M (σ.symm (σ t)))ᴴ (x (σ t)) (x (σ⁻¹ (σ t)))
  rw [Matrix.conjTranspose_apply]
  simp

/-- Moving an intermediate factor along every trace cycle is legitimate
even when there are multiple disjoint cycles. -/
theorem permTrace_swapProduct (M L : I→Matrix J J ℂ) (σ : Equiv.Perm I) :
    permTrace (fun t => M t*L t) σ=permTrace (fun t => L (σ.symm t)*M t) σ := by
  unfold permTrace
  simp_rw [Matrix.mul_apply,Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl J))
  intro y
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.prod_mul_distrib]
  have hA :
      (∏ t, M t (x t) (y t))=
        ∏ t, M t (x t) ((Equiv.arrowCongr σ (Equiv.refl J)) y (σ t)) := by
    apply Finset.prod_congr rfl
    intro t _
    simp [Equiv.arrowCongr_apply]
  have hB :
      (∏ t, L t (y t) (x (σ t)))=
        ∏ t, L (σ.symm t) ((Equiv.arrowCongr σ (Equiv.refl J)) y t) (x t) := by
    apply Fintype.prod_equiv σ
    intro t
    simp [Equiv.arrowCongr_apply]
  rw [hA,hB,mul_comm]


/-- Relabel the complement of the last index by the preceding finite type. -/
def eraseLastEquiv (n : ℕ) : Rem (Fin.last n)≃Fin n where
  toFun x := ⟨x.val.val,by
    have h := x.property
    have h' : x.val.val≠n := fun he => h (Fin.ext he)
    omega⟩
  invFun t := ⟨t.castSucc,fun h => by
    have hh := congrArg Fin.val h
    exact (ne_of_lt t.isLt) hh⟩
  left_inv x := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv t := by apply Fin.ext; rfl

theorem eraseLastEquiv_symm_val (n : ℕ) (t : Fin n) :
    ((eraseLastEquiv n).symm t).val=t.castSucc := rfl

private theorem rotate_last_pred (n : ℕ) :
    (finRotate (n+2)).symm (Fin.last (n+1))=(Fin.last n).castSucc := by
  apply (finRotate (n+2)).injective
  rw [Equiv.apply_symm_apply]
  have h := finRotate_of_lt (n:=n+1) (k:=n) (Nat.lt_succ_self n)
  exact h.symm

private theorem erase_rotate_last (n : ℕ) :
    (eraseLastEquiv (n+1)).permCongr
      (erasePerm (finRotate (n+2)) (Fin.last (n+1)))=finRotate (n+1) := by
  apply Equiv.ext
  intro t
  apply Fin.ext
  change ((erasePerm (finRotate (n+2)) (Fin.last (n+1))
    ((eraseLastEquiv (n+1)).symm t)).val.val)=(finRotate (n+1) t).val
  by_cases h : t=Fin.last n
  · subst t
    have hn : finRotate (n+2) (Fin.last (n+1))≠Fin.last (n+1) := by
      rw [finRotate_last]
      intro hh
      have hval := congrArg Fin.val hh
      simp at hval
    have he : ((eraseLastEquiv (n+1)).symm (Fin.last n))=
        predRem (finRotate (n+2)) (Fin.last (n+1)) hn := by
      apply Subtype.ext
      rw [eraseLastEquiv_symm_val]
      exact (rotate_last_pred n).symm
    rw [he,erasePerm_pred]
    change (finRotate (n+2) (Fin.last (n+1))).val=(finRotate (n+1) (Fin.last n)).val
    rw [finRotate_last,finRotate_last]
    rfl
  · have hp : ((eraseLastEquiv (n+1)).symm t).val≠
      (finRotate (n+2)).symm (Fin.last (n+1)) := by
      rw [eraseLastEquiv_symm_val,rotate_last_pred]
      exact fun he => h (Fin.castSucc_injective _ he)
    rw [erasePerm_of_ne_pred _ _ _ hp,eraseLastEquiv_symm_val]
    have ht : t.val<n := by
      have ht' : t.val≠n := fun he => h (Fin.ext he)
      omega
    have h₁ := finRotate_of_lt (n:=n+1) (k:=t.val) (Nat.lt_trans ht (Nat.lt_succ_self n))
    have h₂ := finRotate_of_lt (n:=n) (k:=t.val) ht
    exact (congrArg Fin.val h₁).trans (congrArg Fin.val h₂).symm

private theorem ofFn_splice_last_prod (n : ℕ) (M : Fin (n+2)→Matrix J J ℂ)
    (h : finRotate (n+2) (Fin.last (n+1))≠Fin.last (n+1)) :
    (List.ofFn (spliceMatrices M (finRotate (n+2)) (Fin.last (n+1)) h ∘
      (eraseLastEquiv (n+1)).symm)).prod=(List.ofFn M).prod := by
  let f := spliceMatrices M (finRotate (n+2)) (Fin.last (n+1)) h ∘
      (eraseLastEquiv (n+1)).symm
  have hf (t : Fin (n+1)) : f t =
      if t=Fin.last n then M t.castSucc*M (Fin.last (n+1)) else M t.castSucc := by
    have he : (eraseLastEquiv (n+1)).symm t =
        predRem (finRotate (n+2)) (Fin.last (n+1)) h ↔ t=Fin.last n := by
      constructor
      · intro ht
        apply Fin.castSucc_injective (n+1)
        have hh := congrArg Subtype.val ht
        change t.castSucc=(finRotate (n+2)).symm (Fin.last (n+1)) at hh
        rw [rotate_last_pred] at hh
        exact hh
      · rintro rfl
        apply Subtype.ext
        rw [eraseLastEquiv_symm_val]
        exact (rotate_last_pred n).symm
    unfold f
    change spliceMatrices M (finRotate (n+2)) (Fin.last (n+1)) h ((eraseLastEquiv (n+1)).symm t)=_
    unfold spliceMatrices
    by_cases ht : t=Fin.last n
    · rw [if_pos ht,if_pos (he.mpr ht),eraseLastEquiv_symm_val]
    · rw [if_neg ht,if_neg (fun hh => ht (he.mp hh)),eraseLastEquiv_symm_val]
  change (List.ofFn f).prod=_
  rw [List.ofFn_succ',List.ofFn_succ' M,List.concat_eq_append,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one,List.ofFn_succ',List.concat_eq_append,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one]
  have he : (fun t : Fin n => f t.castSucc) = fun t => M t.castSucc.castSucc := by
    funext t
    rw [hf,if_neg]
    exact fun h => (Fin.castSucc_ne_last t) h
  rw [he,hf,if_pos rfl,List.concat_eq_append,List.prod_append,List.prod_cons,List.prod_nil,mul_one,mul_assoc]

/-- For cyclic wiring the tensor contraction is exactly the ordinary
trace of the ordered matrix product (positive length). -/
theorem permTrace_finRotate (n : ℕ) (M : Fin (n+1)→Matrix J J ℂ) :
    permTrace M (finRotate (n+1))=(List.ofFn M).prod.trace := by
  induction n with
  | zero =>
    rw [finRotate_one,permTrace_fixed M (Equiv.refl _) 0 rfl]
    have hm : IsEmpty (Rem (0:Fin 1)) := ⟨fun t => t.property (Subsingleton.elim _ _)⟩
    let := hm
    simp [permTrace,List.ofFn_succ,List.ofFn_zero]
  | succ n ih =>
    have h : finRotate (n+2) (Fin.last (n+1))≠Fin.last (n+1) := by
      rw [finRotate_last]
      intro hh
      have hval := congrArg Fin.val hh
      simp at hval
    rw [permTrace_nonfixed M (finRotate (n+2)) (Fin.last (n+1)) h,
      permTrace_relabel _ _ (eraseLastEquiv (n+1)),erase_rotate_last,
      ih,ofFn_splice_last_prod n M h]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
