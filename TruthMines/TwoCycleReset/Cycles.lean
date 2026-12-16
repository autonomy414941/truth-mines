import TruthMines.CernyCubicResetBound.AutomataAndCorank

/-!
# Letters with at most two cycles

For a map on a finite state set, having at most two directed cycles
is equivalent to having no three disjoint nonempty forward-invariant
sets. We use the latter formulation, which passes directly to a sink
component. In particular there is no restriction on the trees feeding
the cycles or on the number of states on either cycle.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.TwoCycleReset

variable {Q α : Type*} {A : Automaton Q α}
    {c : α} {X Y : Finset Q}

/-- A nonempty set closed under a particular letter. -/
structure Closed (A : Automaton Q α) (c : α) (X : Finset Q) : Prop where
  nonempty : X.Nonempty
  step : ∀ x ∈ X, A.step x c ∈ X

/-- A directed cycle, specified by its vertex set. -/
structure Cycle (A : Automaton Q α) (c : α) (X : Finset Q) : Prop extends Closed A c X where
  minimal : ∀ Y ⊆ X, Closed A c Y → Y = X

/-- Every nonempty forward-invariant set contains a cycle, so three
disjoint such sets are precisely the obstruction to this condition. -/
def AtMostTwoCycles (A : Automaton Q α) (c : α) : Prop :=
  ∀ X Y Z : Finset Q, Closed A c X → Closed A c Y → Closed A c Z →
    Disjoint X Y → Disjoint X Z → Disjoint Y Z → False

def turn (A : Automaton Q α) (c : α) (x : Q) (t : ℕ) :=
  A.eval x (List.replicate t c)

lemma turn_zero (A : Automaton Q α) (c : α) (x : Q) : turn A c x 0 = x := rfl

lemma turn_add (A : Automaton Q α) (c : α) (x : Q) (i j : ℕ) :
    turn A c x (i+j) = turn A c (turn A c x i) j := by
  simp only [turn,List.replicate_add,Automaton.eval_append]

lemma turn_succ (A : Automaton Q α) (c : α) (x : Q) (i : ℕ) :
    turn A c x (i+1) = A.step (turn A c x i) c := by rw [turn_add]; rfl

lemma Closed.turn_mem (H : Closed A c X) {x : Q} (hx : x ∈ X) (i : ℕ) :
    turn A c x i ∈ X := by
  induction i with
  | zero => exact hx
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
private lemma extract_cycle (H : Closed A c X) : ∃ Y ⊆ X, Cycle A c Y := by
  classical
  let S := X.powerset.filter (Closed A c)
  have he : S.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),H⟩⟩
  obtain ⟨Y,hy,hm⟩ := S.exists_min_image card he
  obtain ⟨hsub,hc⟩ := mem_filter.mp hy
  have hsub' := mem_powerset.mp hsub
  refine ⟨Y,hsub',hc,fun Z hz he => eq_of_subset_of_card_le hz (hm _ ?_)⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (hz.trans hsub'),he⟩

variable [Fintype Q]

private lemma enters (H : Closed A c X) (h : ∀ Y, Closed A c Y → Disjoint X Y → False)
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

theorem AtMostTwoCycles.split [Nonempty Q] (H : AtMostTwoCycles A c) :
    (∃ X, Cycle A c X ∧ ∀ x, turn A c x (Fintype.card Q) ∈ X) ∨
    (∃ X Y, Cycle A c X ∧ Cycle A c Y ∧ Disjoint X Y ∧
      ∀ x, turn A c x (Fintype.card Q) ∈ X ∪ Y) := by
  obtain ⟨X,_,hx⟩ := extract_cycle (A := A) (c := c) (X := univ)
    ⟨univ_nonempty,fun _ _ => mem_univ _⟩
  by_cases h : ∃ Z, Closed A c Z ∧ Disjoint X Z
  · obtain ⟨Z,hz,hd⟩ := h
    obtain ⟨Y,hsub,hy⟩ := extract_cycle hz
    have hd' := hd.mono_right hsub
    refine Or.inr ⟨X,Y,hx,hy,hd',enters (hx.union hy.toClosed) ?_⟩
    exact fun W hw hdw => H _ _ _ hx.toClosed hy.toClosed hw hd'
      (hdw.mono_left subset_union_left) (hdw.mono_left subset_union_right)
  exact Or.inl ⟨X,hx,enters hx.toClosed (fun Z hz hd => h ⟨Z,hz,hd⟩)⟩

lemma AtMostTwoCycles.sink (H : AtMostTwoCycles A c) : AtMostTwoCycles A.sinkAutomaton c := by
  let f : A.SinkState → Q := Subtype.val
  have hl (S : Finset A.SinkState) (hS : Closed A.sinkAutomaton c S) :
      Closed A c (S.image f) := by
    refine ⟨hS.nonempty.image _,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,hS.step y hy,rfl⟩
  have hd (S T : Finset A.SinkState) (h : Disjoint S T) :
      Disjoint (S.image f) (T.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz'
    have : y = x := Subtype.ext he
    subst y
    exact disjoint_left.mp h hx hy
  exact fun X Y Z hx hy hz hxy hxz hyz =>
    H _ _ _ (hl _ hx) (hl _ hy) (hl _ hz) (hd _ _ hxy) (hd _ _ hxz) (hd _ _ hyz)

end TruthMines.TwoCycleReset
