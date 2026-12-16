import TruthMines.CernyCubicResetBound.MergeGraphsAndBlockCap

/-!
# Growing a large independent set at a cost proportional to its defect

Hajnal's inequality gives a common intersection of size at least
`n - 2m` for maximum independent sets of size `n - m`. Szykuła's
avoid-or-compress lemma therefore limits the time that all short
images of a set can remain maximum independent sets. Iteration down
to the defect of a test word costs a difference of squares.
-/

open Finset TruthMines.CernyCubicResetBound
open scoped Classical

namespace TruthMines.DenseCompression

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {S : Finset Q} {m t T : ℕ}

lemma shift (hs : A.IsMergeIndependent T S) {w : List α} (hw : w.length + t ≤ T) :
    #(A.image S w) = S.card ∧ A.IsMergeIndependent t (A.image S w) := by
  constructor
  · apply card_image_of_injOn
    intro x hx y hy he
    exact of_not_not fun h => hs x hx y hy (A.mem_mergeNeighbors.mpr ⟨h, w, by omega, he⟩)
  · intro x hx y hy h
    obtain ⟨a, ha, rfl⟩ := A.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := A.mem_image.mp hy
    obtain ⟨hne, u, hu, he⟩ := A.mem_mergeNeighbors.mp h
    exact hs a ha b hb (A.mem_mergeNeighbors.mpr ⟨fun h => hne (by rw [h]),
      w ++ u, by rw [List.length_append]; omega, by simpa using he⟩)

lemma independent_fits (hs : A.IsMergeIndependent T S) {w : List α} (hw : w.length ≤ T) :
    S.card ≤ #(A.image univ w) :=
  (shift (t := 0) hs hw).1.ge.trans (card_le_card (A.image_subset_image (subset_univ _) w))

/-- Hajnal's intersection bound. Minimize the intersection `I`, keeping a
set `U` compatible with all of it. Intersecting with any further maximum
independent set loses at most as many points as the union gains. -/
private lemma common (hs : A.IsMergeIndependent t S)
    (hmax : ∀ X, A.IsMergeIndependent t X → X.card ≤ S.card) :
    ∃ I : Finset Q, 2*S.card ≤ I.card + Fintype.card Q ∧
      ∀ X, A.IsMergeIndependent t X → X.card = S.card → I ⊆ X := by
  let F : Finset (Finset Q) := univ.filter fun I =>
    I ⊆ S ∧ ∃ U : Finset Q, 2*S.card ≤ I.card + U.card ∧
      ∀ x ∈ I, ∀ y ∈ U, y ∉ A.mergeNeighbors t x
  have hm : S ∈ F := mem_filter.mpr ⟨mem_univ _, Subset.rfl, S, by omega, hs⟩
  obtain ⟨I, hi, hmin⟩ := exists_min_image F card ⟨S, hm⟩
  obtain ⟨his, U, hu, hc⟩ := (mem_filter.mp hi).2
  refine ⟨I, hu.trans (Nat.add_le_add_left (card_le_univ U) _), ?_⟩
  intro X hx he
  have hd : A.IsMergeIndependent t ((I \ X) ∪ (X ∩ U)) := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hs a (his (mem_sdiff.mp ha).1) b (his (mem_sdiff.mp hb).1) hab
    · exact hc a (mem_sdiff.mp ha).1 b (mem_inter.mp hb).2 hab
    · exact hc b (mem_sdiff.mp hb).1 a (mem_inter.mp ha).2
        (A.mem_mergeNeighbors_symm.mp hab)
    · exact hx a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 hab
  have hcard := hmax _ hd
  rw [card_union_of_disjoint (show Disjoint (I \ X) (X ∩ U) from
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').1)] at hcard
  have hf : I ∩ X ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, inter_subset_left.trans his, X ∪ U, ?_, ?_⟩
    · have := card_sdiff_add_card_inter I X
      have := card_union_add_card_inter X U
      omega
    · intro a ha b hb
      rcases mem_union.mp hb with hb | hb
      · exact hx _ (mem_inter.mp ha).2 _ hb
      · exact hc _ (mem_inter.mp ha).1 _ hb
  exact (eq_of_subset_of_card_le inter_subset_left (hmin _ hf)).symm.subset.trans
    inter_subset_right

lemma grow (hsync : A.IsSynchronizing) (hm : S.card + m = Fintype.card Q)
    (hn : 2*m+2 ≤ Fintype.card Q) (hs : A.IsMergeIndependent T S)
    (ht : t + (2*m+1) ≤ T) :
    ∃ U : Finset Q, U.card = S.card + 1 ∧ A.IsMergeIndependent t U := by
  by_contra hno
  have hmax (X : Finset Q) (hx : A.IsMergeIndependent t X) : X.card ≤ S.card := by
    by_contra! h
    obtain ⟨U, hu, he⟩ := exists_subset_card_eq h
    exact hno ⟨U, he, fun x a y b => hx x (hu a) y (hu b)⟩
  obtain ⟨I, hi, hc⟩ := common (A.isMergeIndependent_mono (by omega : t ≤ T) hs) hmax
  obtain ⟨B, hb, he⟩ := exists_subset_card_eq
    (show Fintype.card Q - (2*m+1) ≤ I.card by omega)
  have hsub : B ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hb.trans (hc S (A.isMergeIndependent_mono (by omega) hs) rfl),
      fun h => by rw [h] at he; omega⟩
  obtain ⟨w, hw, hw'⟩ := A.exists_avoiding_or_compressing_word hsync
    (card_pos.mp (show 0 < B.card by omega)) hsub
  obtain ⟨heq, hind⟩ := shift (t := t) (w := w) hs (by omega)
  exact hw'.elim (fun h => h (hb.trans (hc _ hind heq))) (by omega)

/-- A test word of defect `d` bounds the time for a set missing `m`
states to survive. The bound is uniform over all such sets. -/
theorem rank_budget (hsync : A.IsSynchronizing) (hs : A.IsMergeIndependent T S)
    (hm : S.card + m = Fintype.card Q) (hn : 2*m+2 ≤ Fintype.card Q)
    {d : ℕ} (v : List α) (hd : #(A.image univ v) + d = Fintype.card Q) (hle : d ≤ m) :
    T + d^2 < v.length + (m+1)^2 := by
  induction m using Nat.strong_induction_on generalizing T S with
  | h m ih =>
    by_contra! h
    have hsq : (m+1)^2 = m^2 + (2*m+1) := by ring
    have hle' := Nat.pow_le_pow_left hle 2
    let t := T - (2*m+1)
    have ht : t + (2*m+1) = T := by unfold t; omega
    obtain ⟨U, hu, hi⟩ := grow hsync hm hn hs ht.le
    rcases eq_or_lt_of_le hle with he | hlt
    · subst d
      have := independent_fits hi (show v.length ≤ t by omega)
      omega
    · have := ih (m-1) (by omega) hi (by omega) (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      omega

end TruthMines.DenseCompression
