/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartExpectation
public import Mathlib.Probability.Moments.Variance

/-! # Connected two-boundary Wishart pairings and variance

Disconnected pairings factor exactly; a pairing between the two boundaries
has at most as many row and column cycles as there are Wick pairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]

def assignmentsSumEquiv (N M : ℕ) (f : α→Bool) (g : β→Bool) :
    Assignments N M (Sum.elim f g) ≃ Assignments N M f × Assignments N M g where
  toFun x := ⟨⟨fun i=>x.val (.inl i),fun i=>x.property (.inl i)⟩,
    ⟨fun j=>x.val (.inr j),fun j=>x.property (.inr j)⟩⟩
  invFun y := ⟨Sum.elim y.1.val y.2.val,fun i=>by
    cases i with
    | inl i => exact y.1.property i
    | inr j => exact y.2.property j⟩
  left_inv x := Subtype.ext (funext (fun i=>by cases i <;> rfl))
  right_inv y := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem alternating_sum {σ : Perm α} {τ : Perm β} {f : α→Bool} {g : β→Bool}
    (hf : AlternatingCycle σ f) (hg : AlternatingCycle τ g) :
    AlternatingCycle (Equiv.sumCongr σ τ) (Sum.elim f g) := by
  intro i
  cases i with
  | inl i => exact hf i
  | inr j => exact hg j

theorem wishTraceRaw_sum (N M : ℕ) (σ : Perm α) (τ : Perm β) {f : α→Bool} {g : β→Bool}
    (hf : AlternatingCycle σ f) (hg : AlternatingCycle τ g) (z : Fin N×Fin M→ℂ) :
    wishTraceRaw N M (Equiv.sumCongr σ τ) (alternating_sum hf hg) z=
      wishTraceRaw N M σ hf z*wishTraceRaw N M τ hg z := by
  classical
  unfold wishTraceRaw
  calc
    _ = ∑ xy : Assignments N M f × Assignments N M g,
        (∏ i,if f i then star (z (edgeCoordinate σ hf xy.1 i)) else z (edgeCoordinate σ hf xy.1 i))*
        (∏ i,if g i then star (z (edgeCoordinate τ hg xy.2 i)) else z (edgeCoordinate τ hg xy.2 i)) := by
      apply Fintype.sum_equiv (assignmentsSumEquiv N M f g)
      intro x
      rw [Fintype.prod_sum_type]
      congr 1
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_mul]
      simp_rw [mul_sum]

theorem opposite_sumPairing (P : FullPairing α) (Q : FullPairing β) (f : α→Bool) (g : β→Bool) :
    OppositePairs (sumPairing P Q) (Sum.elim f g) ↔ OppositePairs P f ∧ OppositePairs Q g := by
  unfold OppositePairs
  rw [sumPairing_perm]
  constructor
  · intro h
    exact ⟨fun i=>h (.inl i),fun j=>h (.inr j)⟩
  · rintro ⟨h₁,h₂⟩ i
    cases i with
    | inl i => exact h₁ i
    | inr j => exact h₂ j

def fixedAssignmentSumEquiv (N M : ℕ) (P : FullPairing α) (Q : FullPairing β)
    (σ : Perm α) (τ : Perm β) (f : α→Bool) (g : β→Bool) :
    FixedAssignment N M (sumPairing P Q) (Equiv.sumCongr σ τ) (Sum.elim f g) ≃
      FixedAssignment N M P σ f × FixedAssignment N M Q τ g where
  toFun x := ⟨⟨(assignmentsSumEquiv N M f g x.val).1,fun i=>by
      have harg : (Equiv.sumCongr σ τ * pairingPerm (sumPairing P Q)) (.inl i)=
          Sum.inl ((σ*pairingPerm P) i) := by rw [Equiv.Perm.mul_apply,sumPairing_perm]; rfl
      exact (x.property (.inl i)).trans (congrArg x.val.val harg)⟩,
    ⟨(assignmentsSumEquiv N M f g x.val).2,fun j=>by
      have harg : (Equiv.sumCongr σ τ * pairingPerm (sumPairing P Q)) (.inr j)=
          Sum.inr ((τ*pairingPerm Q) j) := by rw [Equiv.Perm.mul_apply,sumPairing_perm]; rfl
      exact (x.property (.inr j)).trans (congrArg x.val.val harg)⟩⟩
  invFun y := ⟨(assignmentsSumEquiv N M f g).symm (y.1.val,y.2.val),fun i=>by
    rw [Equiv.Perm.mul_apply,sumPairing_perm]
    cases i with
    | inl i => exact y.1.property i
    | inr j => exact y.2.property j⟩
  left_inv x := Subtype.ext ((assignmentsSumEquiv N M f g).symm_apply_apply x.val)
  right_inv y := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem wishPairTerm_card (N M : ℕ) (P : FullPairing α) (σ : Perm α) {f : α→Bool}
    (hf : AlternatingCycle σ f) (hp : OppositePairs P f) :
    wishPairTerm N M P σ hf=(Fintype.card (FixedAssignment N M P σ f):ℂ) := by
  unfold wishPairTerm
  rw [dite_eq_left hp]
  exact_mod_cast (fixedAssignment_card N M P σ f hf hp).symm

theorem sumPairing_wishPairTerm (N M : ℕ) (P : FullPairing α) (Q : FullPairing β)
    (σ : Perm α) (τ : Perm β) {f : α→Bool} {g : β→Bool}
    (hf : AlternatingCycle σ f) (hg : AlternatingCycle τ g) :
    wishPairTerm N M (sumPairing P Q) (Equiv.sumCongr σ τ) (alternating_sum hf hg)=
      wishPairTerm N M P σ hf*wishPairTerm N M Q τ hg := by
  classical
  by_cases hp : OppositePairs P f <;> by_cases hq : OppositePairs Q g
  · have he := (opposite_sumPairing P Q f g).mpr ⟨hp,hq⟩
    rw [wishPairTerm_card N M _ _ (alternating_sum hf hg) he,wishPairTerm_card N M P σ hf hp,wishPairTerm_card N M Q τ hg hq,
      Fintype.card_congr (fixedAssignmentSumEquiv N M P Q σ τ f g),Fintype.card_prod,Nat.cast_mul]
  · have he : ¬OppositePairs (sumPairing P Q) (Sum.elim f g) :=
      fun h=>hq ((opposite_sumPairing P Q f g).mp h).2
    simp [wishPairTerm,hq,he]
  · have he : ¬OppositePairs (sumPairing P Q) (Sum.elim f g) :=
      fun h=>hp ((opposite_sumPairing P Q f g).mp h).1
    simp [wishPairTerm,hp,he]
  · have he : ¬OppositePairs (sumPairing P Q) (Sum.elim f g) :=
      fun h=>hp ((opposite_sumPairing P Q f g).mp h).1
    simp [wishPairTerm,hp,hq,he]

local instance (P : FullPairing (α⊕β)) : Decidable (CrossesSum P) := Classical.propDecidable _

theorem wishTraceRaw_covariance (N M : ℕ) (σ : Perm α) (τ : Perm β) {f : α→Bool} {g : β→Bool}
    (hf : AlternatingCycle σ f) (hg : AlternatingCycle τ g) :
    (∫ z,wishTraceRaw N M σ hf z*wishTraceRaw N M τ hg z ∂iidComplexGaussian (Fin N×Fin M)) -
    (∫ z,wishTraceRaw N M σ hf z ∂iidComplexGaussian (Fin N×Fin M))*
    (∫ z,wishTraceRaw N M τ hg z ∂iidComplexGaussian (Fin N×Fin M)) =
      ∑ P : FullPairing (α⊕β),if CrossesSum P then
        wishPairTerm N M P (Equiv.sumCongr σ τ) (alternating_sum hf hg) else 0 := by
  classical
  simp_rw [← wishTraceRaw_sum N M σ τ hf hg,expectation_wishTraceRaw]
  let S : Finset (FullPairing (α⊕β)) :=
    (univ : Finset (FullPairing α×FullPairing β)).image (fun q=>sumPairing q.1 q.2)
  have hS (P : FullPairing (α⊕β)) : P∈S ↔ ¬CrossesSum P := by
    constructor
    · intro h
      obtain ⟨⟨P,Q⟩,_,rfl⟩ := mem_image.mp h
      exact sumPairing_no_cross P Q
    · intro h
      obtain ⟨A,B,rfl⟩ := not_cross_implies_sumPairing P h
      exact mem_image.mpr ⟨(A,B),mem_univ _,rfl⟩
  have hsumS : (∑ P∈S,wishPairTerm N M P (Equiv.sumCongr σ τ) (alternating_sum hf hg))=
      (∑ P,wishPairTerm N M P σ hf)*(∑ Q,wishPairTerm N M Q τ hg) := by
    rw [Finset.sum_image (fun _ _ _ _ h=>sumPairing_injective h)]
    have he : (∑ q : FullPairing α × FullPairing β,
        wishPairTerm N M (sumPairing q.1 q.2) (Equiv.sumCongr σ τ) (alternating_sum hf hg))=
          ∑ q : FullPairing α × FullPairing β,wishPairTerm N M q.1 σ hf*wishPairTerm N M q.2 τ hg := by
      apply sum_congr rfl
      intro q _
      exact sumPairing_wishPairTerm N M q.1 q.2 σ τ hf hg
    rw [he,Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← sum_mul]
  have htotal := sum_sdiff (f:=fun P=>wishPairTerm N M P (Equiv.sumCongr σ τ) (alternating_sum hf hg))
    (subset_univ S)
  rw [← hsumS,← htotal,add_sub_cancel_right]
  rw [← Finset.sum_filter]
  congr 1
  ext P
  simp [hS]

end TruthMines.Core.Probability.GaussianWick.Wishart
