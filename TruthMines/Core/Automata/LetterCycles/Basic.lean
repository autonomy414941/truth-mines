module

public import TruthMines.Core.Automata.LetterCycles.Definitions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite cycles, entrance, and single-cycle compression

Every finite nonempty closed set contains a minimal cycle. On a
cycle, the first cardinality-many turns enumerate every state
exactly once. A closed set meeting every closed component attracts
all states within the number of states. A single-cycle rotation
then gives a compression whenever the two subset sizes force a
collision by the averaging argument.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.LetterCycles

variable {Q α : Type*} {A : Automaton Q α}
    {c : α} {X Y : Finset Q}

lemma turn_zero (A : Automaton Q α) (c : α) (x : Q) : turn A c x 0 = x := rfl

lemma turn_add (A : Automaton Q α) (c : α) (x : Q) (i j : ℕ) :
    turn A c x (i+j) = turn A c (turn A c x i) j := by
  simp only [turn,List.replicate_add,Automaton.eval_append]

lemma turn_succ (A : Automaton Q α) (c : α) (x : Q) (i : ℕ) :
    turn A c x (i+1) = A.step (turn A c x i) c := by rw [turn_add]; rfl

lemma Closed.turn_mem (H : Closed A c X) {x : Q} (hx : x ∈ X) (i : ℕ) :
    turn A c x i ∈ X := by
  induction i with
  | zero => rw [turn_zero]; exact hx
  | succ i ih => rw [turn_succ]; exact H.step _ ih

variable [DecidableEq Q]

lemma Closed.union (H : Closed A c X) (G : Closed A c Y) : Closed A c (X ∪ Y) := by
  refine ⟨H.nonempty.mono subset_union_left,fun x hx => ?_⟩
  exact mem_union.mpr ((mem_union.mp hx).imp (H.step x) (G.step x))

private lemma closed_repeat (A : Automaton Q α) (c : α) (x : Q) (d : ℕ)
    (h : turn A c x d ∈ (range d).image (turn A c x)) :
    Closed A c ((range d).image (turn A c x)) := by
  refine ⟨⟨_,h⟩,?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  rw [← turn_succ]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (mem_range.mp hi)) with e|e
  · rwa [show i+1=d from e]
  exact Finset.mem_image.mpr ⟨i+1,mem_range.mpr e,rfl⟩

lemma Cycle.cover (H : Cycle A c X) {x : Q} (hx : x ∈ X) :
    (range #X).image (turn A c x) = X := by
  have hsub (d) : (range d).image (turn A c x) ⊆ X := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact H.turn_mem hx i
  have hs : ∀ d ≤ #X, d ≤ #((range d).image (turn A c x)) := by
    intro d
    induction d with
    | zero => exact fun _ => Nat.zero_le _
    | succ d ih =>
      intro hd
      by_cases h : turn A c x d ∈ (range d).image (turn A c x)
      · have he := H.minimal _ (hsub d) (closed_repeat A c x d h)
        have hh := card_image_le (s := range d) (f := turn A c x)
        rw [he,card_range] at hh
        omega
      rw [range_add_one,image_insert,card_insert_of_notMem h]
      exact Nat.succ_le_succ (ih (by omega))
  exact eq_of_subset_of_card_le (hsub _) (hs _ le_rfl)

lemma Cycle.sum_turn {R : Type*} [AddCommMonoid R] (H : Cycle A c X)
    {x : Q} (hx : x ∈ X) (f : Q → R) :
    ∑ i ∈ range #X, f (turn A c x i) = ∑ y ∈ X, f y := by
  have hi : Set.InjOn (turn A c x) ↑(range #X) := by
    apply card_image_iff.mp
    rw [H.cover hx,card_range]
  exact (sum_image hi).symm.trans (congrArg (fun S : Finset Q => ∑ y ∈ S, f y) (H.cover hx))

omit [DecidableEq Q] in
lemma extract_cycle (H : Closed A c X) : ∃ Y ⊆ X, Cycle A c Y := by
  classical
  let S := X.powerset.filter (Closed A c)
  have he : S.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),H⟩⟩
  obtain ⟨Y,hy,hm⟩ := S.exists_min_image card he
  obtain ⟨hsub,hc⟩ := mem_filter.mp hy
  have hsub' := mem_powerset.mp hsub
  refine ⟨Y,hsub',hc,fun Z hz he => eq_of_subset_of_card_le hz (hm _ ?_)⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (hz.trans hsub'),he⟩

variable [Fintype Q]

lemma enters (H : Closed A c X) (h : ∀ Y, Closed A c Y → Disjoint X Y → False)
    (x : Q) : turn A c x (Fintype.card Q) ∈ X := by
  let n := Fintype.card Q
  by_contra hn
  have hout (i : ℕ) (hi : i ≤ n) : turn A c x i ∉ X := by
    intro he
    have hu := H.turn_mem he (n-i)
    rw [← turn_add,Nat.add_sub_of_le hi] at hu
    exact hn hu
  have hc : #((range (n+1)).image (turn A c x)) < #(range (n+1)) := by
    rw [card_range]
    exact lt_of_le_of_lt (card_le_univ _) (Nat.lt_succ_self _)
  obtain ⟨i,hi,j,hj,hij,e⟩ := exists_ne_map_eq_of_card_image_lt hc
  have hd (d) (hd : d ≤ n) : Disjoint X ((range d).image (turn A c x)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy'
    exact hout _ ((mem_range.mp hk).le.trans hd) hy
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact h _ (closed_repeat A c x j (Finset.mem_image.mpr ⟨i,mem_range.mpr hl,e⟩))
      (hd j (by omega))
  · exact h _ (closed_repeat A c x i (Finset.mem_image.mpr ⟨j,mem_range.mpr hl,e.symm⟩))
      (hd i (by omega))

variable {S : Finset Q}

lemma rotate (H : Cycle A c X) {w : List α} {y : Q}
    (h : #X < #(S ∩ X) * #(X ∩ A.preimage {y} w)) :
    ∃ z, z.length ≤ Fintype.card Q + w.length ∧ #(A.image S z) < #S := by
  let T := S ∩ X
  let F := A.preimage {y} w
  let R (i : ℕ) := T.filter (fun x => turn A c x i ∈ F)
  have he : ∑ i ∈ range #X, #(R i) = #T * #(X ∩ F) := by
    have hc (i : ℕ) : #(R i) = ∑ x ∈ T, if turn A c x i ∈ F then (1:ℕ) else 0 := by
      rw [← sum_filter]; simp [R]
    simp_rw [hc]
    rw [sum_comm]
    have hb (x) (hx : x ∈ T) :
        (∑ i ∈ range #X, if turn A c x i ∈ F then (1:ℕ) else 0) = #(X ∩ F) := by
      have hh := H.sum_turn (mem_inter.mp hx).2 (fun z => if z ∈ F then (1:ℕ) else 0)
      rw [hh,← sum_filter,filter_mem_eq_inter]
      simp
    rw [sum_congr rfl hb,sum_const,nsmul_eq_mul,Nat.cast_id]
  have hw : ∃ i ∈ range #X, 1 < #(R i) := by
    by_contra! hle
    have hh := sum_le_sum hle
    rw [he,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    exact h.not_ge hh
  obtain ⟨i,hi,hu⟩ := hw
  refine ⟨List.replicate i c ++ w,?_,?_⟩
  · rw [List.length_append,List.length_replicate]
    exact Nat.add_le_add_right ((mem_range.mp hi).le.trans (card_le_univ _)) _
  by_contra! hle
  have hinj := card_image_iff.mp (le_antisymm (A.card_image_le S _) hle)
  apply hu.not_ge
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hz',hz''⟩ := mem_filter.mp hz
  have he₁ := mem_singleton.mp (A.mem_preimage.mp hx'')
  have he₂ := mem_singleton.mp (A.mem_preimage.mp hz'')
  apply hinj (mem_inter.mp hx').1 (mem_inter.mp hz').1
  simp only [Automaton.eval_append]
  exact he₁.trans he₂.symm

end TruthMines.Core.Automata.LetterCycles
