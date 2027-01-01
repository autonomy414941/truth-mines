module

public import TruthMines.Core.Automata.SubsetReset.Basic
public import TruthMines.Core.Automata.SubsetReset.NoTriple
public import TruthMines.Core.Automata.Krylov
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Avoiding a fast subset before the first triple

If the time bound excludes triple fibers, a fast subset and its
short preimages have at most two points. Steer a doubled output
to omit its merge neighbors, then use the existing Krylov
short-word stabilization to obtain a short avoiding word.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Core.Automata.SubsetReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {F : Finset Q} {t T B : ℕ}

lemma FiberBound.card_le (h : FiberBound A T B) (hs : A.IsSynchronizing) (ht : time A F ≤ T) :
    F.card ≤ B := by
  obtain ⟨w, x, hw, he⟩ := realize hs F
  refine le_trans (card_le_card ?_) (h w (hw.le.trans ht) x)
  exact fun z hz => mem_filter.mpr ⟨mem_univ _, he _ hz⟩

/-- All neighbors of a prescribed state can be omitted at once. -/
lemma omit_neighbors (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T) (ht : t + Fintype.card Q ≤ T)
    (x : Q) :
    ∃ v : List α, v.length ≤ Fintype.card Q ∧
      ∀ y ∈ A.mergeNeighbors t x, y ∉ A.image univ v := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu, _, hu'⟩ := A.exists_word_maxCorankAtLength hs 1
  obtain ⟨p, hp⟩ := exists_doubled hs hn (by decide : 1 ≤ 1) hu'
  obtain ⟨w, hw, hw'⟩ := A.exists_word_le_pred_card hc p x
  have d := hp.append w
  rw [hw'] at d
  have hlen : (u ++ w).length ≤ Fintype.card Q := by rw [List.length_append]; omega
  exact ⟨_, hlen, fun _ hy hy' => h.no_third d (by omega) hy' (A.mem_mergeNeighbors.mp hy)⟩

/-- Every fast cell has a short avoiding word under the no-triple hypothesis. -/
lemma avoid_cell (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T) (ht : B + 2 * Fintype.card Q ≤ T)
    (hF : time A F ≤ B) :
    ∃ w : List α, w.length ≤ 2 * Fintype.card Q ∧ A.preimage F w = ∅ := by
  classical
  by_contra! hno
  let t := B + Fintype.card Q
  let p (x : Q) : ℚ := if A.mergeDeg t x = 0 then 2 else 1
  have iso (w : List α) (hw : w.length ≤ Fintype.card Q) (x : Q)
      (he : A.preimage F w = {x}) : A.mergeDeg t x = 0 := by
    apply card_eq_zero.mpr
    by_contra hne
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv, ho⟩ := omit_neighbors hs hc hn h (show t + Fintype.card Q ≤ T by
      unfold t; omega) y
    apply (hno (v ++ w) (by rw [List.length_append]; omega)).ne_empty
    rw [Automaton.preimage_append, he]
    apply eq_empty_of_forall_notMem
    intro z hz
    exact ho x (A.mem_mergeNeighbors_symm.mp hy)
      (A.mem_image.mpr ⟨z, mem_univ _, mem_singleton.mp (A.mem_preimage.mp hz)⟩)
  have short (w : List α) (hw : w.length ≤ Fintype.card Q) :
      ∑ z ∈ A.preimage F w, p z = 2 := by
    have htime : time A (A.preimage F w) ≤ t :=
      (time_pull hs _ _).trans (Nat.add_le_add hF hw)
    have hsize := FiberBound.card_le (B := 2) h hs (htime.trans (by unfold t; omega))
    have hpos := card_pos.mpr (hno w (by omega))
    rcases (show (A.preimage F w).card = 1 ∨ (A.preimage F w).card = 2 by omega) with h1 | h2
    · obtain ⟨x, he⟩ := card_eq_one.mp h1
      simp [he, p, iso w hw x he]
    · obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp h2
      have hy : y ∈ A.mergeNeighbors t x :=
        A.mem_mergeNeighbors.mpr (edge hs htime (by simp [he]) (by simp [he]) hxy)
      have hx := A.mem_mergeNeighbors_symm.mp hy
      have px : A.mergeDeg t x ≠ 0 := (card_pos.mpr ⟨y, hy⟩).ne'
      have py : A.mergeDeg t y ≠ 0 := (card_pos.mpr ⟨x, hx⟩).ne'
      simp [he, hxy, p, px, py]
      norm_num
  obtain ⟨a, ha⟩ : F.Nonempty :=
    by simpa using hno [] (Nat.zero_le _)
  obtain ⟨u, b, hu⟩ := hs
  obtain ⟨v, hv⟩ := hc b a
  have he := A.sum_preimage_eq_of_short p F short (u ++ v)
  have hu' : A.preimage F (u ++ v) = univ := by ext; simp [hu, hv, ha]
  rw [hu'] at he
  have hp : (Fintype.card Q : ℚ) ≤ ∑ x, p x := by
    simpa using sum_le_sum (s := univ) (f := fun _ => (1 : ℚ)) (g := p)
      (fun x _ => by unfold p; split <;> norm_num)
  have h3 : 3 ≤ (Fintype.card Q : ℚ) := by exact_mod_cast hn
  linarith

end TruthMines.Core.Automata.SubsetReset
