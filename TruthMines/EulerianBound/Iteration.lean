import TruthMines.EulerianBound.Charging

/-!
# Global charge bound

Start with a collision under one letter. Extend until the whole set
is reached. Different extensions charge disjoint layers by cardinality,
and neither the empty nor the full set can be charged.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℕ} {S T : Finset Q}

private noncomputable def remaining (A : Automaton Q α) (L : ℕ) (S : Finset Q) :=
  (family A L).filter (fun R => #S ≤ #R ∧ #R < Fintype.card Q)

private lemma pay (A : Automaton Q α) (L : ℕ) (ht : #S < #T) :
    #((family A L).filter (fun R => #R = #S)) + #(remaining A L T) ≤
      #(remaining A L S) := by
  let F := (family A L).filter (fun R => #R = #S)
  have he : Disjoint F (remaining A L T) := by
    refine disjoint_left.mpr ?_
    intro R hh hr
    have := (mem_filter.mp hh).2
    have := (mem_filter.mp hr).2.1
    omega
  rw [← card_union_of_disjoint he]
  apply card_le_card
  intro R hr
  rcases mem_union.mp hr with h|h
  · obtain ⟨hf,hc⟩ := mem_filter.mp h
    have := card_le_univ T
    exact mem_filter.mpr ⟨hf,by omega⟩
  obtain ⟨hf,hc,hc'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hf,by omega⟩

private lemma budget (hs : A.IsSynchronizing) (hl : 0 < #S) (hL : L < Fintype.card Q) :
    #(remaining A L S) + 2 ≤ 2 ^ (Fintype.card Q - L) := by
  have he : Disjoint (remaining A L S) ({∅,univ} : Finset (Finset Q)) := by
    refine disjoint_left.mpr ?_
    intro R hr hh
    have := (mem_filter.mp hr).2
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl <;> simp only [card_empty,card_univ] at this <;> omega
  have hn : (∅ : Finset Q) ≠ univ := by
    intro hh
    have := congrArg Finset.card hh
    simp only [card_empty,card_univ] at this
    omega
  have hsub : remaining A L S ∪ {∅,univ} ⊆ family A L := by
    intro R hr
    rcases mem_union.mp hr with h|h
    · exact (mem_filter.mp h).1
    apply mem_family.mpr
    intro w _
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rw [show A.preimage ∅ w = ∅ by ext; simp]
    rw [show A.preimage univ w = univ by ext; simp]
  have hc := (card_le_card hsub).trans (family_bound hs hL)
  rwa [card_union_of_disjoint he,card_pair hn] at hc

private lemma collision (hs : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q) :
    ∃ (a : α) (z : Q), 2 ≤ #(A.preimage {z} [a]) := by
  by_contra! h
  have hi (a : α) : Function.Injective (fun x => A.step x a) := by
    intro x y he
    by_contra hne
    have hsub : ({x,y} : Finset Q) ⊆ A.preimage {A.step y a} [a] := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl <;> simp [he]
    have := (card_le_card hsub).trans_lt (h a _)
    rw [card_pair hne] at this
    omega
  have hw (w : List α) : Function.Injective (fun x => A.eval x w) := by
    induction w with
    | nil => exact Function.injective_id
    | cons a w ih => exact ih.comp (hi a)
  obtain ⟨w,z,he⟩ := hs
  obtain ⟨x,y,hne⟩ := Fintype.one_lt_card_iff.mp hn
  exact hne (hw w ((he x).trans (he y).symm))

variable [Fintype α] {p : α → ℝ}

private lemma finish (h : Balanced A p) (hs : A.IsSynchronizing) (hL : 1 ≤ L)
    (S : Finset Q) (hl : 0 < #S) :
    ∃ w : List α, A.preimage S w = univ ∧
      w.length ≤ (Fintype.card Q-#S)*L + #(remaining A L S) := by
  have hc := card_le_univ S
  rcases hc.eq_or_lt with he|hr
  · exact ⟨[],by rw [eq_univ_of_card S he]; ext; simp,by simp⟩
  obtain ⟨u,hg,hu⟩ := extend h hs hL hl hr
  obtain ⟨w,hw,hl'⟩ := finish h hs hL (A.preimage S u) (by omega)
  refine ⟨w++u,by rw [pull_append,hw],?_⟩
  have := pay A L hg
  have := card_le_univ (A.preimage S u)
  have hh := Nat.mul_le_mul_right L
    (by omega : (Fintype.card Q-#(A.preimage S u))+1 ≤ Fintype.card Q-#S)
  rw [Nat.add_mul,one_mul] at hh
  rw [List.length_append]
  omega
termination_by Fintype.card Q - #S
decreasing_by have := card_le_univ (A.preimage S u); omega

theorem delay_bound (h : Balanced A p) (hs : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q)
    (hL : 1 ≤ L) (hl : L < Fintype.card Q) :
    A.resetThreshold + 1 ≤ (Fintype.card Q-2)*L + 2^(Fintype.card Q-L) := by
  obtain ⟨a,z,hz⟩ := collision hs hn
  let : Nonempty Q := ⟨z⟩
  have hh : 0 < #(A.preimage {z} [a]) := by omega
  obtain ⟨w,he,hw⟩ := finish h hs hL _ hh
  have hr : A.IsResetWord (w++[a]) := by
    refine ⟨z,fun x => ?_⟩
    have hx : x ∈ A.preimage {z} (w++[a]) := by rw [pull_append,he]; simp
    exact mem_singleton.mp (A.mem_preimage.mp hx)
  have hb := A.resetThreshold_le_of_isResetWord hr
  have := budget hs hh hl
  have := Nat.mul_le_mul_right L (Nat.sub_le_sub_left hz (Fintype.card Q))
  rw [List.length_append,List.length_singleton] at hb
  omega

end TruthMines.EulerianBound
