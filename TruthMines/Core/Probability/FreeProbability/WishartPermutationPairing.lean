/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartExpectation
public import TruthMines.Core.Probability.FreeProbability.GUESecondOrderLimit

/-! # Bijection of opposite Wishart pairings and genuine permutations -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
variable {α : Type*} [Fintype α] [LinearOrder α]

def doubleSide : α⊕α→Bool := Sum.elim (fun _=>false) (fun _=>true)

def doubleBoundary (δ : Perm α) : Perm (α⊕α) where
  toFun := Sum.elim Sum.inr (Sum.inl ∘ δ)
  invFun := Sum.elim (Sum.inr ∘ δ.symm) Sum.inl
  left_inv i := by cases i <;> simp
  right_inv i := by cases i <;> simp

@[simp] theorem doubleBoundary_row (δ : Perm α) (i : α) :
    doubleBoundary δ (.inl i)=.inr i := rfl
@[simp] theorem doubleBoundary_col (δ : Perm α) (i : α) :
    doubleBoundary δ (.inr i)=.inl (δ i) := rfl

theorem doubleBoundary_alternating (δ : Perm α) : AlternatingCycle (doubleBoundary δ) doubleSide :=
  fun i=>by cases i <;> rfl

def permutationPairInvolution (σ : Perm α) : PairInvolution (α⊕α) :=
  ⟨{ toFun := Sum.elim (Sum.inr ∘ σ.symm) (Sum.inl ∘ σ)
     invFun := Sum.elim (Sum.inr ∘ σ.symm) (Sum.inl ∘ σ)
     left_inv := fun i=>by cases i <;> simp
     right_inv := fun i=>by cases i <;> simp },
    fun i=>by cases i <;> simp,
    fun i=>by cases i <;> simp⟩

def permutationPairing (σ : Perm α) : FullPairing (α⊕α) := fromInvolution (permutationPairInvolution σ)

@[simp] theorem permutationPairing_row (σ : Perm α) (i : α) :
    pairingPerm (permutationPairing σ) (.inl i)=.inr (σ.symm i) :=
  fromInvolution_partner _ _
@[simp] theorem permutationPairing_col (σ : Perm α) (i : α) :
    pairingPerm (permutationPairing σ) (.inr i)=.inl (σ i) :=
  fromInvolution_partner _ _

theorem permutationPairing_opposite (σ : Perm α) : OppositePairs (permutationPairing σ) doubleSide := by
  intro i
  cases i <;> simp [doubleSide]

theorem opposite_col_exists (P : FullPairing (α⊕α)) (h : OppositePairs P doubleSide) (i : α) :
    ∃ j : α,pairingPerm P (.inr i)=.inl j := by
  have hi := h (.inr i)
  cases he : pairingPerm P (.inr i) with
  | inl j => exact ⟨j,rfl⟩
  | inr j => simp [he,doubleSide] at hi

theorem opposite_row_exists (P : FullPairing (α⊕α)) (h : OppositePairs P doubleSide) (i : α) :
    ∃ j : α,pairingPerm P (.inl i)=.inr j := by
  have hi := h (.inl i)
  cases he : pairingPerm P (.inl i) with
  | inl j => simp [he,doubleSide] at hi
  | inr j => exact ⟨j,rfl⟩

def pairingPermutation (P : FullPairing (α⊕α)) (h : OppositePairs P doubleSide) : Perm α where
  toFun i := (opposite_col_exists P h i).choose
  invFun i := (opposite_row_exists P h i).choose
  left_inv i := by
    apply Sum.inr_injective (α:=α)
    rw [← (opposite_row_exists P h _).choose_spec,←(opposite_col_exists P h i).choose_spec,pairingPerm_sq]
  right_inv i := by
    apply Sum.inl_injective (β:=α)
    rw [← (opposite_col_exists P h _).choose_spec,←(opposite_row_exists P h i).choose_spec,pairingPerm_sq]

theorem pairingPermutation_col (P : FullPairing (α⊕α)) (h : OppositePairs P doubleSide) (i : α) :
    pairingPerm P (.inr i)=.inl (pairingPermutation P h i) :=
  (opposite_col_exists P h i).choose_spec

theorem pairingPermutation_row (P : FullPairing (α⊕α)) (h : OppositePairs P doubleSide) (i : α) :
    pairingPerm P (.inl i)=.inr ((pairingPermutation P h).symm i) :=
  (opposite_row_exists P h i).choose_spec

def oppositePairingEquiv : Perm α ≃ {P : FullPairing (α⊕α) // OppositePairs P doubleSide} where
  toFun σ := ⟨permutationPairing σ,permutationPairing_opposite σ⟩
  invFun P := pairingPermutation P.val P.property
  left_inv σ := by
    apply Equiv.ext
    intro i
    apply Sum.inl_injective (β:=α)
    rw [← pairingPermutation_col,permutationPairing_col]
  right_inv P := by
    apply Subtype.ext
    apply pairingEquivInvolution.injective
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change pairingPerm (permutationPairing (pairingPermutation P.val P.property)) i=pairingPerm P.val i
    cases i
    · rw [permutationPairing_row,← pairingPermutation_row]
    · rw [permutationPairing_col,← pairingPermutation_col]

theorem double_pairing_comp (δ σ : Perm α) :
    doubleBoundary δ * pairingPerm (permutationPairing σ)=Equiv.sumCongr (δ*σ⁻¹) σ := by
  apply Equiv.ext
  intro i
  cases i <;> simp [Equiv.Perm.mul_apply]

theorem sameCycle_sumCongr_row_iff (σ τ : Perm α) (i j : α) :
    Perm.SameCycle (Equiv.sumCongr σ τ) (.inl i) (.inl j) ↔ σ.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    rw [sumCongr_pow_inl] at hk
    exact ⟨k,by rw [zpow_natCast]; exact Sum.inl.inj hk⟩
  · exact sameCycle_sumCongr_inl

theorem sameCycle_sumCongr_col_iff (σ τ : Perm α) (i j : α) :
    Perm.SameCycle (Equiv.sumCongr σ τ) (.inr i) (.inr j) ↔ τ.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    rw [sumCongr_pow_inr] at hk
    exact ⟨k,by rw [zpow_natCast]; exact Sum.inr.inj hk⟩
  · exact sameCycle_sumCongr_inr

def permutationPairing_rowEquiv (δ σ : Perm α) :
    BoundaryVertex (δ*σ⁻¹) ≃ RowCycles (permutationPairing σ) (doubleBoundary δ) doubleSide
      (doubleBoundary_alternating δ) (permutationPairing_opposite σ) := by
  let g := fun i : α=> (⟨cycleVertex (permutationPairing σ) (doubleBoundary δ) (.inl i),rfl⟩ :
    RowCycles (permutationPairing σ) (doubleBoundary δ) doubleSide
      (doubleBoundary_alternating δ) (permutationPairing_opposite σ))
  let q : BoundaryVertex (δ*σ⁻¹)→_ := Quotient.lift g (fun i j h=>by
    apply Subtype.ext
    apply Quotient.sound
    change (doubleBoundary δ * pairingPerm (permutationPairing σ)).SameCycle (.inl i) (.inl j)
    rw [double_pairing_comp]
    exact sameCycle_sumCongr_inl h)
  refine Equiv.ofBijective q ⟨?_,?_⟩
  · intro i j
    refine Quotient.inductionOn₂ i j ?_
    intro a b hab
    apply Quotient.sound
    have he : (doubleBoundary δ * pairingPerm (permutationPairing σ)).SameCycle (.inl a) (.inl b) :=
      Quotient.exact (congrArg Subtype.val hab)
    rw [double_pairing_comp] at he
    exact (sameCycle_sumCongr_row_iff (δ*σ⁻¹) σ a b).mp he
  · rintro ⟨v,hv⟩
    revert hv
    refine Quotient.inductionOn v ?_
    intro i hi
    cases i with
    | inl a => exact ⟨boundaryVertex _ a,rfl⟩
    | inr a => contradiction

def permutationPairing_colEquiv (δ σ : Perm α) :
    BoundaryVertex σ ≃ ColCycles (permutationPairing σ) (doubleBoundary δ) doubleSide
      (doubleBoundary_alternating δ) (permutationPairing_opposite σ) := by
  let g := fun i : α=> (⟨cycleVertex (permutationPairing σ) (doubleBoundary δ) (.inr i),rfl⟩ :
    ColCycles (permutationPairing σ) (doubleBoundary δ) doubleSide
      (doubleBoundary_alternating δ) (permutationPairing_opposite σ))
  let q : BoundaryVertex σ→_ := Quotient.lift g (fun i j h=>by
    apply Subtype.ext
    apply Quotient.sound
    change (doubleBoundary δ * pairingPerm (permutationPairing σ)).SameCycle (.inr i) (.inr j)
    rw [double_pairing_comp]
    exact sameCycle_sumCongr_inr h)
  refine Equiv.ofBijective q ⟨?_,?_⟩
  · intro i j
    refine Quotient.inductionOn₂ i j ?_
    intro a b hab
    apply Quotient.sound
    have he : (doubleBoundary δ * pairingPerm (permutationPairing σ)).SameCycle (.inr a) (.inr b) :=
      Quotient.exact (congrArg Subtype.val hab)
    rw [double_pairing_comp] at he
    exact (sameCycle_sumCongr_col_iff (δ*σ⁻¹) σ a b).mp he
  · rintro ⟨v,hv⟩
    revert hv
    refine Quotient.inductionOn v ?_
    intro i hi
    cases i with
    | inl a => contradiction
    | inr a => exact ⟨boundaryVertex _ a,rfl⟩

theorem permutationPairing_cardCycles (δ σ : Perm α) :
    Nat.card (PairCycleVertex (permutationPairing σ) (doubleBoundary δ)) =
      Nat.card (BoundaryVertex (δ*σ⁻¹)) + Nat.card (BoundaryVertex σ) := by
  rw [Nat.card_congr (permutationPairing_rowEquiv δ σ),
    Nat.card_congr (permutationPairing_colEquiv δ σ)]
  exact (cycle_card_row_col (permutationPairing σ) (doubleBoundary δ) doubleSide
    (doubleBoundary_alternating δ) (permutationPairing_opposite σ)).symm

def doubleProject : α⊕α→α := Sum.elim id id

def PermConnected (δ σ : Perm α) : Prop :=
  ∀ i j,Relation.EqvGen (fun a b=>b=δ a ∨ b=σ a) i j

theorem permutationPairing_connected (δ σ : Perm α) :
    WickConnected (permutationPairing σ) (doubleBoundary δ) ↔ PermConnected δ σ := by
  constructor
  · intro h i j
    let R := Relation.EqvGen (fun a b : α=>b=δ a ∨ b=σ a)
    have H (a b : α⊕α) (hab : Relation.EqvGen
        (fun i j=>j=doubleBoundary δ i ∨ j=pairingPerm (permutationPairing σ) i) a b) :
        R (doubleProject a) (doubleProject b) := by
      induction hab with
      | rel a b h =>
        rcases h with rfl|rfl
        · cases a with
          | inl a => exact Relation.EqvGen.refl _
          | inr a => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · cases a with
          | inl a =>
            rw [permutationPairing_row]
            exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (σ.apply_symm_apply a).symm))
          | inr a =>
            rw [permutationPairing_col]
            exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact H (.inl i) (.inl j) (h _ _)
  · intro h i j
    let R := Relation.EqvGen (fun a b : α⊕α=>b=doubleBoundary δ a ∨ b=pairingPerm (permutationPairing σ) a)
    have rowOf (a : α⊕α) : R (.inl (doubleProject a)) a := by
      cases a
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    have H (a b : α) (hab : Relation.EqvGen (fun i j=>j=δ i ∨ j=σ i) a b) :
        R (.inl a) (.inl b) := by
      induction hab with
      | rel a b h =>
        rcases h with rfl|rfl
        · exact Relation.EqvGen.trans _ (.inr a) _
            (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))
        · exact Relation.EqvGen.trans _ (.inr a) _
            (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inr (permutationPairing_col σ a).symm))
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (rowOf i))
      (Relation.EqvGen.trans _ _ _ (H _ _ (h _ _)) (rowOf j))

theorem doubleBoundary_sq (δ : Perm α) :
    (doubleBoundary δ)^2=Equiv.sumCongr δ δ := by
  rw [pow_two]
  apply Equiv.ext
  intro i
  rw [Perm.mul_apply]
  cases i <;> rfl

theorem doubleBoundary_sameCycle (δ : Perm α) (i j : α⊕α) :
    (doubleBoundary δ).SameCycle i j ↔ δ.SameCycle (doubleProject i) (doubleProject j) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    have H (a : α⊕α) : δ.SameCycle (doubleProject a) (doubleProject (doubleBoundary δ a)) := by
      cases a
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1,by simp [doubleProject]⟩
    have hp (k : ℕ) : δ.SameCycle (doubleProject i) (doubleProject (((doubleBoundary δ)^k) i)) := by
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        rw [pow_succ',Perm.mul_apply]
        exact ih.trans (H _)
    rw [← hk]
    exact hp k
  · intro h
    have rowOf (a : α⊕α) : (doubleBoundary δ).SameCycle (.inl (doubleProject a)) a := by
      cases a
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1,by simp [doubleProject]⟩
    have H (a b : α) (hab : δ.SameCycle a b) : (doubleBoundary δ).SameCycle (.inl a) (.inl b) := by
      obtain ⟨k,hk⟩ := hab.exists_nat_pow_eq
      exact ⟨(2*k:ℕ),by rw [zpow_natCast,pow_mul,doubleBoundary_sq,sumCongr_pow_inl,hk]⟩
    exact (rowOf i).symm.trans ((H _ _ h).trans (rowOf j))

end TruthMines.Core.Probability.GaussianWick.Wishart
