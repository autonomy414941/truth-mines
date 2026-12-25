/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEModel
public import TruthMines.Core.Probability.FreeProbability.GUETwoTrace
/-! # Actual complex Gaussian Wick expansion on oriented boundary cycles. Coordinates belong to a disjoint union of row and column sets; compatible contractions identify row and column variables along the cycles of the boundary permutation times the pairing involution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick.Wishart
variable {β : Type*} [LinearOrder β] [Fintype β]

def side {N M : ℕ} : Fin N ⊕ Fin M→Bool :=
  Sum.elim (fun _=>false) (fun _=>true)

abbrev Assignments (N M : ℕ) (f : β→Bool) :=
  {x : β→Fin N⊕Fin M // ∀ i,side (x i)=f i}

instance (N M : ℕ) (f : β→Bool) : Fintype (Assignments N M f) := Fintype.ofFinite _

theorem side_false_exists {N M : ℕ} (x : Fin N⊕Fin M) (h : side x=false) :
    ∃ a : Fin N,x=Sum.inl a := by
  cases x with
  | inl a => exact ⟨a,rfl⟩
  | inr b => contradiction

theorem side_true_exists {N M : ℕ} (x : Fin N⊕Fin M) (h : side x=true) :
    ∃ b : Fin M,x=Sum.inr b := by
  cases x with
  | inl a => contradiction
  | inr b => exact ⟨b,rfl⟩

def row {N M : ℕ} {f : β→Bool} (x : Assignments N M f) (i : β) (hi : f i=false) : Fin N :=
  (side_false_exists (x.val i) ((x.property i).trans hi)).choose

def col {N M : ℕ} {f : β→Bool} (x : Assignments N M f) (i : β) (hi : f i=true) : Fin M :=
  (side_true_exists (x.val i) ((x.property i).trans hi)).choose

theorem row_spec {N M : ℕ} {f : β→Bool} (x : Assignments N M f) (i : β) (hi : f i=false) :
    x.val i=Sum.inl (row x i hi) :=
  (side_false_exists (x.val i) ((x.property i).trans hi)).choose_spec

theorem col_spec {N M : ℕ} {f : β→Bool} (x : Assignments N M f) (i : β) (hi : f i=true) :
    x.val i=Sum.inr (col x i hi) :=
  (side_true_exists (x.val i) ((x.property i).trans hi)).choose_spec

theorem row_eq_iff {N M : ℕ} {f : β→Bool} (x : Assignments N M f) {i j : β}
    (hi : f i=false) (hj : f j=false) :
    row x i hi=row x j hj ↔ x.val i=x.val j := by
  rw [row_spec x i hi,row_spec x j hj,Sum.inl.injEq]

theorem col_eq_iff {N M : ℕ} {f : β→Bool} (x : Assignments N M f) {i j : β}
    (hi : f i=true) (hj : f j=true) :
    col x i hi=col x j hj ↔ x.val i=x.val j := by
  rw [col_spec x i hi,col_spec x j hj,Sum.inr.injEq]

def OppositePairs (P : FullPairing β) (f : β→Bool) : Prop :=
  ∀ i,f (pairingPerm P i)=!(f i)

instance (P : FullPairing β) (f : β→Bool) : Decidable (OppositePairs P f) :=
  inferInstanceAs (Decidable (∀ i,f (pairingPerm P i)=!(f i)))

def AlternatingCycle (γ : Equiv.Perm β) (f : β→Bool) : Prop :=
  ∀ i,f (γ i)=!(f i)

theorem cycle_side_preserves (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) (i : β) :
    f ((γ*pairingPerm P) i)=f i := by rw [Equiv.Perm.mul_apply,hγ,hp,Bool.not_not]

theorem fixed_sameCycle {γ : Equiv.Perm β} {C : Type*} (x : β→C)
    (hx : ∀ i,x i=x (γ i)) {i j : β} (h : γ.SameCycle i j) : x i=x j := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,← hx]
    exact ih

def cycleSide (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :
    PairCycleVertex P γ→Bool :=
  Quotient.lift f (fun _ _ h=>fixed_sameCycle f (fun i=>(cycle_side_preserves P γ f hγ hp i).symm) h)

theorem cycleSide_vertex (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) (i : β) :
    cycleSide P γ f hγ hp (cycleVertex P γ i)=f i := rfl

abbrev FixedAssignment (N M : ℕ) (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool) :=
  {x : Assignments N M f // ∀ i,x.val i=x.val ((γ*pairingPerm P) i)}

instance (N M : ℕ) (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool) :
    Fintype (FixedAssignment N M P γ f) := Fintype.ofFinite _

abbrev CycleLabeling (N M : ℕ) (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :=
  (q : PairCycleVertex P γ)→{x : Fin N⊕Fin M // side x=cycleSide P γ f hγ hp q}

def fixedAssignmentEquiv (N M : ℕ) (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :
    FixedAssignment N M P γ f ≃ CycleLabeling N M P γ f hγ hp where
  toFun x q := ⟨Quotient.lift x.val.val (fun _ _ h=>fixed_sameCycle x.val.val x.property h) q,by
    refine Quotient.inductionOn q ?_
    exact x.val.property⟩
  invFun l := ⟨⟨fun i=>(l (cycleVertex P γ i)).val,fun i=>(l (cycleVertex P γ i)).property⟩,by
    intro i
    have h : cycleVertex P γ i=cycleVertex P γ ((γ*pairingPerm P) i) :=
      Quotient.sound (show (γ*pairingPerm P).SameCycle i ((γ*pairingPerm P) i) from ⟨1,by simp⟩)
    change (l (cycleVertex P γ i)).val=(l (cycleVertex P γ ((γ*pairingPerm P) i))).val
    rw [← h]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rfl
  right_inv l := by
    funext q
    apply Subtype.ext
    refine Quotient.inductionOn q ?_
    intro i
    rfl

def sideEquivFalse (N M : ℕ) : {x : Fin N⊕Fin M // side x=false} ≃ Fin N where
  toFun x := (side_false_exists x.val x.property).choose
  invFun a := ⟨.inl a,rfl⟩
  left_inv x := Subtype.ext (side_false_exists x.val x.property).choose_spec.symm
  right_inv a := (Sum.inl.inj (side_false_exists (Sum.inl a : Fin N⊕Fin M) rfl).choose_spec).symm

def sideEquivTrue (N M : ℕ) : {x : Fin N⊕Fin M // side x=true} ≃ Fin M where
  toFun x := (side_true_exists x.val x.property).choose
  invFun b := ⟨.inr b,rfl⟩
  left_inv x := Subtype.ext (side_true_exists x.val x.property).choose_spec.symm
  right_inv b := (Sum.inr.inj (side_true_exists (Sum.inr b : Fin N⊕Fin M) rfl).choose_spec).symm

abbrev RowCycles (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :=
  {q : PairCycleVertex P γ // cycleSide P γ f hγ hp q=false}

abbrev ColCycles (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :=
  {q : PairCycleVertex P γ // cycleSide P γ f hγ hp q=true}

theorem fixedAssignment_card (N M : ℕ) (P : FullPairing β) (γ : Equiv.Perm β) (f : β→Bool)
    (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :
    Fintype.card (FixedAssignment N M P γ f)=
      N^(Nat.card (RowCycles P γ f hγ hp))*M^(Nat.card (ColCycles P γ f hγ hp)) := by
  classical
  haveI : Fintype (PairCycleVertex P γ) := Fintype.ofFinite _
  haveI (q : PairCycleVertex P γ) : Fintype {x : Fin N⊕Fin M // side x=cycleSide P γ f hγ hp q} :=
    Fintype.ofFinite _
  have hcard (b : Bool) :
      Nat.card {x : Fin N⊕Fin M // side x=b}=if b then M else N := by
    cases b
    · rw [Nat.card_congr (sideEquivFalse N M),Nat.card_fin]
      rfl
    · rw [Nat.card_congr (sideEquivTrue N M),Nat.card_fin]
      rfl
  rw [Fintype.card_congr (fixedAssignmentEquiv N M P γ f hγ hp),Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card,hcard]
  have he : ∀ q : PairCycleVertex P γ,
      (if cycleSide P γ f hγ hp q then M else N)=
        (if cycleSide P γ f hγ hp q=false then N else 1)*
          (if cycleSide P γ f hγ hp q=true then M else 1) := by
    intro q
    cases cycleSide P γ f hγ hp q <;> simp
  simp_rw [he]
  rw [prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const]
  congr 1
  · rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype] <;> simp [RowCycles]
  · rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype] <;> simp [ColCycles]


section Linear
variable {C : Type*} [Fintype C] [DecidableEq C]

def directLinear (i : C) : GaussianLinear C where
  direct j := if j=i then 1 else 0
  conjugate _ := 0

def conjugateLinear (i : C) : GaussianLinear C where
  direct _ := 0
  conjugate j := if j=i then 1 else 0

theorem directLinear_realize (i : C) (z : C→ℂ) :
    realize (directLinear i).polynomial z=z i := by
  simp [realize,GaussianLinear.polynomial,directLinear,map_sum,map_add,map_mul,gaussianValues,
    ite_mul,sum_ite_eq',ite_true]

theorem conjugateLinear_realize (i : C) (z : C→ℂ) :
    realize (conjugateLinear i).polynomial z=star (z i) := by
  simp [realize,GaussianLinear.polynomial,conjugateLinear,map_sum,map_add,map_mul,gaussianValues,
    ite_mul,sum_ite_eq',ite_true]

@[simp] theorem directLinear_covariance (i j : C) :
    (directLinear i).covariance (directLinear j)=0 := by simp [GaussianLinear.covariance,directLinear]

@[simp] theorem conjugateLinear_covariance (i j : C) :
    (conjugateLinear i).covariance (conjugateLinear j)=0 := by simp [GaussianLinear.covariance,conjugateLinear]

theorem direct_conjugate_covariance (i j : C) :
    (directLinear i).covariance (conjugateLinear j)=if i=j then 1 else 0 := by
  simp [GaussianLinear.covariance,directLinear,conjugateLinear,sum_ite_eq',eq_comm]

theorem conjugate_direct_covariance (i j : C) :
    (conjugateLinear i).covariance (directLinear j)=if i=j then 1 else 0 := by
  rw [GaussianLinear.covariance_symm,direct_conjugate_covariance]
  simp [eq_comm]

end Linear

def edgeCoordinate {N M : ℕ} (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (x : Assignments N M f) (i : β) : Fin N×Fin M :=
  if hi : f i=false then
    (row x i hi,col x (γ i) (by rw [hγ,hi];rfl))
  else
    (row x (γ i) (by rw [hγ]; cases h : f i <;> simp_all),col x i (by cases h : f i <;> simp_all))

theorem edgeCoordinate_eq_iff {N M : ℕ} (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (x : Assignments N M f) {i j : β} (hij : f i≠f j) :
    edgeCoordinate γ hγ x i=edgeCoordinate γ hγ x j ↔
      x.val i=x.val (γ j) ∧ x.val (γ i)=x.val j := by
  by_cases hi : f i=false
  · have hj : f j≠false := fun h=>hij (hi.trans h.symm)
    unfold edgeCoordinate
    rw [dite_eq_left hi,dite_eq_right hj,Prod.mk.injEq,row_eq_iff,col_eq_iff]
  · have hj : f j=false := by
      cases h₁ : f i <;> cases h₂ : f j <;> simp_all
    unfold edgeCoordinate
    rw [dite_eq_right hi,dite_eq_left hj,Prod.mk.injEq,row_eq_iff,col_eq_iff]
    exact and_comm

def wishLinear {N M : ℕ} (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (x : Assignments N M f) (i : β) : GaussianLinear (Fin N×Fin M) :=
  if f i then conjugateLinear (edgeCoordinate γ hγ x i) else directLinear (edgeCoordinate γ hγ x i)

theorem wishLinear_realize {N M : ℕ} (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (x : Assignments N M f) (i : β) (z : Fin N×Fin M→ℂ) :
    realize (wishLinear γ hγ x i).polynomial z=
      if f i then star (z (edgeCoordinate γ hγ x i)) else z (edgeCoordinate γ hγ x i) := by
  unfold wishLinear
  cases h : f i <;> simp [h,directLinear_realize,conjugateLinear_realize]

theorem wishLinear_covariance {N M : ℕ} (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (x : Assignments N M f) (i j : β) :
    (wishLinear γ hγ x i).covariance (wishLinear γ hγ x j)=
      if f i≠f j ∧ x.val i=x.val (γ j) ∧ x.val (γ i)=x.val j then 1 else 0 := by
  unfold wishLinear
  cases hi : f i <;> cases hj : f j
  · simp [hi,hj]
  · simp [hi,hj,direct_conjugate_covariance,edgeCoordinate_eq_iff γ hγ x (by simp [hi,hj] : f i≠f j)]
  · simp [hi,hj,conjugate_direct_covariance,edgeCoordinate_eq_iff γ hγ x (by simp [hi,hj] : f i≠f j)]
  · simp [hi,hj]

theorem wishPairingWeight {N M : ℕ} (P : FullPairing β) (γ : Equiv.Perm β) {f : β→Bool}
    (hγ : AlternatingCycle γ f) (x : Assignments N M f) :
    pairingWeight (wishLinear γ hγ x) P=
      if OppositePairs P f ∧ (∀ i,x.val i=x.val ((γ*pairingPerm P) i)) then 1 else 0 := by
  classical
  by_cases h : OppositePairs P f ∧ ∀ i,x.val i=x.val ((γ*pairingPerm P) i)
  · rw [ite_eq_left h,← prod_const_one]
    apply prod_congr rfl
    intro B hB
    obtain ⟨i,hi⟩ := P.val.nonempty_of_mem_parts hB
    rw [← P.val.part_eq_of_mem hB hi,pair_part,← pairingPerm_apply,blockCovariance_pair,wishLinear_covariance]
    have hfix (j : β) : x.val j=x.val (γ (pairingPerm P j)) := h.2 j
    have hs : f i≠f (pairingPerm P i) := by
      rw [h.1 i]
      cases f i <;> decide
    have hback := hfix (pairingPerm P i)
    rw [pairingPerm_sq] at hback
    exact ite_eq_left ⟨hs,hfix i,hback.symm⟩
  · rw [ite_eq_right h]
    have he : ∃ i, ¬(f i≠f (pairingPerm P i) ∧ x.val i=x.val (γ (pairingPerm P i))) := by
      by_contra! hn
      apply h
      refine ⟨?_,fun i=>(hn i).2⟩
      intro i
      have hi := (hn i).1
      cases h₁ : f i <;> cases h₂ : f (pairingPerm P i) <;>
        rw [h₂] at hi <;> first | contradiction | decide
    obtain ⟨i,hi⟩ := he
    apply prod_eq_zero (P.val.part_mem.mpr (mem_univ i))
    rw [pair_part,← pairingPerm_apply,blockCovariance_pair,wishLinear_covariance]
    exact ite_eq_right (fun h=>hi ⟨h.1,h.2.1⟩)

def wishTracePolynomial (N M : ℕ) (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f) :
    GPoly (Fin N×Fin M) :=
  ∑ x : Assignments N M f,∏ i : β,(wishLinear γ hγ x i).polynomial

def wishTraceRaw (N M : ℕ) (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (z : Fin N×Fin M→ℂ) : ℂ :=
  ∑ x : Assignments N M f,∏ i : β,
    if f i then star (z (edgeCoordinate γ hγ x i)) else z (edgeCoordinate γ hγ x i)

theorem wishTracePolynomial_realize (N M : ℕ) (γ : Equiv.Perm β) {f : β→Bool} (hγ : AlternatingCycle γ f)
    (z : Fin N×Fin M→ℂ) : realize (wishTracePolynomial N M γ hγ) z=wishTraceRaw N M γ hγ z := by
  unfold realize wishTracePolynomial wishTraceRaw
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_prod]
  exact prod_congr rfl (fun i _=>wishLinear_realize γ hγ x i z)

def wishPairTerm (N M : ℕ) (P : FullPairing β) (γ : Equiv.Perm β) {f : β→Bool}
    (hγ : AlternatingCycle γ f) : ℂ := by
  classical
  exact if hp : OppositePairs P f then
    (N:ℂ)^Nat.card (RowCycles P γ f hγ hp)*(M:ℂ)^Nat.card (ColCycles P γ f hγ hp) else 0

theorem sum_wishPairingWeight (N M : ℕ) (P : FullPairing β) (γ : Perm β) {f : β→Bool}
    (hγ : AlternatingCycle γ f) :
    (∑ x : Assignments N M f,pairingWeight (wishLinear γ hγ x) P)=wishPairTerm N M P γ hγ := by
  classical
  simp_rw [wishPairingWeight]
  unfold wishPairTerm
  by_cases hp : OppositePairs P f
  · simp only [hp,true_and,dite_eq_left]
    rw [← Finset.sum_filter,Finset.sum_subtype
      (p:=fun x : Assignments N M f=>∀ i,x.val i=x.val ((γ*pairingPerm P) i))
      _ (by intro x; simp only [mem_filter,mem_univ,true_and])]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast fixedAssignment_card N M P γ f hγ hp
  · simp [hp]

theorem expectation_wishTraceRaw (N M : ℕ) (γ : Equiv.Perm β) {f : β→Bool}
    (hγ : AlternatingCycle γ f) :
    (∫ z,wishTraceRaw N M γ hγ z ∂iidComplexGaussian (Fin N×Fin M))=
      ∑ P : FullPairing β,wishPairTerm N M P γ hγ := by
  classical
  simp_rw [← wishTracePolynomial_realize]
  change expectation (wishTracePolynomial N M γ hγ)=_
  unfold wishTracePolynomial
  rw [map_sum]
  simp_rw [gaussian_wick]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  exact sum_wishPairingWeight N M P γ hγ

end TruthMines.Core.Probability.GaussianWick.Wishart
