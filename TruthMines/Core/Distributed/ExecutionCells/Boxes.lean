module

public import TruthMines.Core.Distributed.ExecutionCells.Diagonal

/-!
# An obstruction with all processes present

A cell specifies a nonempty finite set of possible private inputs at
each process. A face removes one possibility at a process. Empty factors
give zero. In dimension at most k, at most k processes have more than
one possible input, even on a face with a newly fixed input.

Suppose a mod-two assignment of output chains respects these boundaries,
and has odd augmentation at each vertex. If each term uses only labels
present in the cell, some term uses more than k labels. We prove this
by joining the input coordinates to a common diagonal one at a time,
then counting the coefficient of a simplex on this diagonal.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells

open Finset Function

variable {P X : Type}

abbrev Box (P X : Type) := P → Finset X

def Filled (K : Finset P) (B : Box P X) : Prop := ∀ i ∈ K, (B i).Nonempty

def weight (K : Finset P) (B : Box P X) : ℕ := ∑ i ∈ K, ((B i).card - 1)

def unitTerm [DecidableEq X] (d : ℕ) (R : Finset X) : ZMod 2 :=
  if d = 0 ∧ R = ∅ then 1 else 0

variable [DecidableEq P] [DecidableEq X]

def boxFaces (K : Finset P) (B : Box P X) (f : Box P X → ZMod 2) : ZMod 2 :=
  ∑ i ∈ K, ∑ x ∈ B i, f (update B i ((B i).erase x))

variable {D : Type}

/-- The face relation up to dimension k is enough. Empty factors are
excluded from the support condition's conclusion, so their chains vanish. -/
structure BoxLabeling [Fintype P] [DecidableEq D] [Fintype D]
    (k : ℕ) (f : Box P D → Chain D) : Prop where
  support : ∀ {B O}, f B O ≠ 0 →
    Filled univ B ∧ O.card ≤ k ∧ ∀ x ∈ O, ∃ i, x ∈ B i
  faces : ∀ B R, Filled univ B → weight univ B ≤ k →
    boundary (f B) R = unitTerm (weight univ B) R +
      boxFaces univ B (fun C => f C R)

namespace BoxLabeling

variable [LinearOrder D] [Fintype D]

/-- The extra factor U collects the coordinates already joined. -/
private structure Partial (k : ℕ) (K : Finset P) (f : Finset D → Box P D → Chain D) : Prop where
  support : ∀ {U B O}, f U B O ≠ 0 →
    U.Nonempty ∧ Filled K B ∧ O.card ≤ k ∧ ∀ x ∈ O, x ∈ U ∨ ∃ i ∈ K, x ∈ B i
  faces : ∀ U B R, U.Nonempty → Filled K B → U.card - 1 + weight K B ≤ k →
    boundary (f U B) R = unitTerm (U.card - 1 + weight K B) R +
      (∑ x ∈ U, f (U.erase x) B R) + boxFaces K B (fun C => f U C R)

variable {k : ℕ} {K : Finset P} {f : Finset D → Box P D → Chain D}

private def join (i : P) (f : Finset D → Box P D → Chain D)
    (U : Finset D) (B : Box P D) (R : Finset D) : ZMod 2 :=
  ∑ v ∈ U, f (Split.lo U v) (update B i (Split.hi U v)) R

omit [Fintype D] in
private theorem join_weight {i : P} (hi : i ∉ K) (B : Box P D) {U : Finset D}
    {v : D} (hv : v ∈ U) :
    (Split.lo U v).card - 1 + weight (insert i K) (update B i (Split.hi U v)) =
      U.card - 1 + weight K B := by
  have hc : weight K (update B i (Split.hi U v)) = weight K B := by
    refine sum_congr rfl fun j hj => ?_
    have he : j ≠ i := fun e => hi (e ▸ hj)
    rw [update_of_ne he]
  unfold weight at *
  rw [sum_insert hi, update_self, hc]
  have hl := card_pos.mpr (show (Split.lo U v).Nonempty from ⟨v, Split.left hv⟩)
  have hr := card_pos.mpr (show (Split.hi U v).Nonempty from ⟨v, Split.right hv⟩)
  have := Split.size hv
  omega

omit [Fintype D] in
private theorem sum_unit (U : Finset D) (hu : U.Nonempty) (w : ℕ) (R : Finset D) :
    (∑ _ ∈ U, unitTerm (U.card - 1 + w) R) = unitTerm (U.card - 1 + w) R := by
  by_cases e : U.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp e
    simp
  · have := card_pos.mpr hu
    simp [unitTerm, show U.card - 1 ≠ 0 by omega]

omit [Fintype D] in
private theorem join_rest {i : P} (hi : i ∉ K) (U : Finset D) (B : Box P D) (R : Finset D) :
    (∑ v ∈ U, boxFaces K (update B i (Split.hi U v)) (fun C => f (Split.lo U v) C R)) =
      boxFaces K B (fun C => join i f U C R) := by
  unfold boxFaces join
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have he : j ≠ i := fun e => hi (e ▸ hj)
  rw [sum_comm (s := B j)]
  refine sum_congr rfl fun v _ => ?_
  simp only [update_of_ne he, update_comm he]

private theorem Partial.joined {i : P} (hi : i ∉ K) (h : Partial k (insert i K) f) :
    Partial k K (join i f) := by
  constructor
  · intro U B O hne
    obtain ⟨v,hv,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨_,hb,hc,hs⟩ := h.support hn
    refine ⟨⟨v,hv⟩, ?_, hc, fun x hx => ?_⟩
    · intro j hj
      have he : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [update_of_ne he] using hb j (mem_insert_of_mem hj)
    · rcases hs x hx with ha | ⟨j,hj,hx⟩
      · exact .inl (Split.lo_sub U v ha)
      by_cases e : j = i
      · subst j
        rw [update_self] at hx
        exact .inl (Split.hi_sub U v hx)
      · rw [update_of_ne e] at hx
        exact .inr ⟨j,(mem_insert.mp hj).resolve_left e,hx⟩
  · intro U B R hu hb hk
    have e (v : D) (hv : v ∈ U) :
        boundary (f (Split.lo U v) (update B i (Split.hi U v))) R =
        unitTerm (U.card - 1 + weight K B) R +
        ((∑ x ∈ Split.lo U v, f ((Split.lo U v).erase x) (update B i (Split.hi U v)) R) +
        (∑ x ∈ Split.hi U v, f (Split.lo U v) (update B i ((Split.hi U v).erase x)) R)) +
        boxFaces K (update B i (Split.hi U v)) (fun C => f (Split.lo U v) C R) := by
      have he := join_weight hi B hv
      have ha : Filled (insert i K) (update B i (Split.hi U v)) := by
        intro j hj
        by_cases ep : j = i
        · subst j
          rw [update_self]
          exact ⟨v,Split.right hv⟩
        · rw [update_of_ne ep]
          exact hb j ((mem_insert.mp hj).resolve_left ep)
      rw [h.faces _ _ _ ⟨v,Split.left hv⟩ ha (he ▸ hk), he]
      unfold boxFaces
      rw [sum_insert hi, update_self, ← add_assoc, add_assoc (unitTerm _ _)]
      simp only [update_idem]
    have hl : f ∅ (update B i U) R = 0 := by
      by_contra hn
      exact not_nonempty_empty (h.support hn).1
    have hr : f U (update B i ∅) R = 0 := by
      by_contra hn
      have h' := (h.support hn).2.1 i (mem_insert_self _ _)
      rw [update_self] at h'
      exact not_nonempty_empty h'
    have hsplit := Split.boundary (fun L H => f L (update B i H) R) U hl hr
    change (∑ a ∈ univ \ R, ∑ v ∈ U,
        f (Split.lo U v) (update B i (Split.hi U v)) (insert a R)) = _
    unfold boundary at e
    rw [sum_comm, sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_unit U hu,
      hsplit, join_rest hi]
    rfl

private theorem Partial.all (h : Partial k K f) :
    ∃ g : Finset D → Box P D → Chain D, Partial k ∅ g := by
  induction K using Finset.induction_on generalizing f with
  | empty => exact ⟨f,h⟩
  | @insert i K hi ih => exact ih (h.joined hi)

private theorem Partial.diagonal (h : Partial k ∅ f) (B : Box P D) (U : Finset D)
    (hu : U.Nonempty) (hk : U.card ≤ k + 1) : f U B U = 1 := by
  obtain ⟨p,hp⟩ := hu
  let R := U.erase p
  have hn : p ∉ R := notMem_erase p U
  have hr : R.card + 1 = U.card := card_erase_add_one hp
  have hsub {T O : Finset D} (he : f T B O ≠ 0) : O ⊆ T := by
    intro x hx
    exact ((h.support he).2.2.2 x hx).resolve_right (by simp)
  have he := h.faces U B R ⟨p,hp⟩ (by simp [Filled]) (by simp only [weight, sum_empty]; omega)
  simp only [weight, boxFaces, sum_empty, add_zero, boundary] at he
  rw [sum_eq_single_of_mem p (mem_sdiff.mpr ⟨mem_univ _,hn⟩),
    show insert p R = U from insert_erase hp, sum_eq_single_of_mem p hp] at he
  · refine he.trans ?_
    change unitTerm _ R + f R B R = _
    by_cases h0 : R = ∅
    · have h' : f R B R = 0 := by
        by_contra hb
        exact nonempty_iff_ne_empty.mp (h.support hb).1 h0
      have := card_eq_zero.mpr h0
      rw [h']
      simp [unitTerm, h0, show U.card = 1 by omega]
    · simp only [unitTerm, h0, and_false, ite_false, zero_add]
      exact h.diagonal B R (nonempty_iff_ne_empty.mpr h0) (by omega)
  · intro j hj hjp
    by_contra hb
    exact notMem_erase j U (hsub hb (mem_erase.mpr ⟨hjp,hj⟩))
  · intro j hj hjp
    by_contra hb
    exact (mem_sdiff.mp hj).2 (mem_erase.mpr ⟨hjp,hsub hb (mem_insert_self _ _)⟩)
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hp

private theorem Partial.limit (h : Partial k K f) (U : Finset D) (hu : U.card = k + 1) :
    False := by
  obtain ⟨g,hg⟩ := h.all
  have hd := hg.diagonal (fun _ => ∅) U (card_pos.mp (by omega)) hu.le
  have hc := (hg.support (by rw [hd]; decide : g U (fun _ => ∅) U ≠ 0)).2.2.1
  omega

variable [Fintype P]

private def beginJoin (f : Box P D → Chain D) (U : Finset D) (B : Box P D)
    (R : Finset D) : ZMod 2 := if U.card = 1 then f B R else 0

private theorem start {g : Box P D → Chain D} (h : BoxLabeling k g) :
    Partial k univ (beginJoin g) := by
  constructor
  · intro U B O he
    unfold beginJoin at he
    split at he
    · rename_i hu
      obtain ⟨hf,hc,hs⟩ := h.support he
      refine ⟨card_pos.mp (by omega), hf, hc, fun x hx => .inr ?_⟩
      obtain ⟨j,hj⟩ := hs x hx
      exact ⟨j,mem_univ _,hj⟩
    · exact False.elim (he rfl)
  · intro U B R hu hb hk
    have e : (∑ x ∈ U, beginJoin g (U.erase x) B R) = 0 := by
      by_cases h2 : U.card = 2
      · have hx : ∀ x ∈ U, beginJoin g (U.erase x) B R = g B R := by
          intro x hx
          simp [beginJoin, card_erase_of_mem hx, h2]
        rw [sum_congr rfl hx, sum_const, h2]
        exact (by decide : ∀ a : ZMod 2, (2 : ℕ) • a = 0) _
      · refine sum_eq_zero fun x hx => ?_
        have := card_erase_add_one hx
        simp [beginJoin, show (U.erase x).card ≠ 1 by omega]
    rw [e, add_zero]
    by_cases he : U.card = 1
    · simpa only [boundary, boxFaces, beginJoin, he, ite_true, Nat.sub_self, zero_add]
        using h.faces B R hb (by omega)
    · have := card_pos.mpr hu
      simp [beginJoin, he, boundary, boxFaces, unitTerm, show U.card - 1 ≠ 0 by omega]

/-- Every possible input label may be used. The output bound must be
at least the number of labels, provided the face relation holds through
dimension k. -/
theorem bound {g : Box P D → Chain D} (h : BoxLabeling k g) : Fintype.card D ≤ k := by
  by_contra! hlt
  obtain ⟨U, _,hu⟩ := exists_subset_card_eq (s := (univ : Finset D))
    (show k + 1 ≤ (univ : Finset D).card by rw [card_univ]; omega)
  exact (start h).limit U hu

end BoxLabeling

end TruthMines.Core.Distributed.ExecutionCells
