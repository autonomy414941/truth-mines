module

public import TruthMines.Core.Automata.MergeGraph
public import TruthMines.Core.Combinatorics.FiniteRelationCounting

/-!
# Reachable merge pairs and simultaneous stabilization

If a pair in a seed set has not merged within a given time, the merge graph
restricted to pairs occurring in common images of that set acquires both
orientations of a fresh edge at every earlier step. A bounded monotone family
of containers also has a common stabilization step, with the sharper
activation-count estimate when every nonempty container has more than a
fixed number of elements.

These are the common counting inputs to the reachable-pair upper bounds.
-/

@[expose] public section

open TruthMines.Core.Automata Finset
open TruthMines.Core.Combinatorics.FiniteRelationCounting
open scoped Classical

namespace TruthMines.Core.Automata.ReachablePairs

section Stabilization

variable {Q I : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- Once a set becomes nonempty it has more than `q` points, so only
the last `n-q` increases (including activation) need to be counted. -/
lemma simultaneous_step_above {q : ℕ} (J : Finset I) (U : ℕ → I → Finset Q)
    (hmono : ∀ i j, U i j ⊆ U (i + 1) j)
    (hlarge : ∀ i j, j ∈ J → (U i j).Nonempty → q < #(U i j))
    {P : ℕ} (hP : J.card * (Fintype.card Q - q) < P) :
    ∃ i < P, ∀ j ∈ J, U (i+1) j = U i j := by
  let f := fun i => ∑ j ∈ J, (#(U i j) - q)
  have hinc (i : ℕ) (j : I) : #(U i j) - q ≤ #(U (i+1) j) - q :=
    Nat.sub_le_sub_right (card_le_card (hmono i j)) _
  have hle (i : ℕ) : f i ≤ f (i+1) := sum_le_sum fun j _ => hinc i j
  have hcap (i : ℕ) : f i ≤ J.card * (Fintype.card Q - q) := by
    simpa [f] using (sum_le_sum fun j (_ : j ∈ J) =>
      Nat.sub_le_sub_right (card_le_univ (U i j)) q)
  obtain ⟨i, hi, hd⟩ := exists_calm_step hle hcap (by omega : 1 ≤ P) 0 1
  simp only [zero_add, mul_one, Nat.div_eq_of_lt hP] at hd
  have heq : f i = f (i+1) := by have := hle i; omega
  have hcard := (sum_eq_sum_iff_of_le (s := J) (fun j _ => hinc i j)).mp heq
  refine ⟨i, hi, fun j hj => (eq_of_subset_of_card_le (hmono i j) ?_).symm⟩
  have := hcard j hj
  by_contra! h
  have := hlarge (i+1) j hj (card_pos.mp (by omega))
  omega

omit [DecidableEq Q] in
/-- A common unchanged step of finitely many increasing finite sets. -/
lemma simultaneous_step (J : Finset I) (U : ℕ → I → Finset Q)
    (hmono : ∀ i j, U i j ⊆ U (i + 1) j)
    {P : ℕ} (hP : J.card * Fintype.card Q < P) :
    ∃ i < P, ∀ j ∈ J, U (i+1) j = U i j := by
  exact simultaneous_step_above (q := 0) J U hmono (fun _ _ _ h => card_pos.mpr h) hP

end Stabilization

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {R : Finset Q} {t : ℕ}

/-- A distinct pair merging within time `t` whose endpoints occur together
in a common image of `R` under a word of arbitrary length. -/
def Reachable (A : Automaton Q α) (R : Finset Q) (t : ℕ) (x y : Q) : Prop :=
  A.AreMergedWithin t x y ∧ ∃ w, x ∈ A.image R w ∧ y ∈ A.image R w

lemma Reachable.symm {x y : Q} (h : Reachable A R t x y) : Reachable A R t y x := by
  obtain ⟨he, w, hx, hy⟩ := h
  exact ⟨A.areMergedWithin_symm he, w, hy, hx⟩

private lemma new_edge (hsync : A.IsSynchronizing)
    {x y : Q} (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y)
    (hlate : ¬ A.AreMergedWithin t x y) :
    ∃ a b, Reachable A R (t+1) a b ∧ ¬ A.AreMergedWithin t a b := by
  by_contra hn
  have shorten (w : List α) (u : List α) (a b : Q)
      (ha : a ∈ A.image R u) (hb : b ∈ A.image R u) (hab : a ≠ b)
      (he : A.eval a w = A.eval b w) : A.AreMergedWithin t a b := by
    induction w generalizing a b u with
    | nil => exact absurd he hab
    | cons c w ih =>
      by_contra hlong
      apply hn
      refine ⟨a, b, ⟨⟨hab, ?_⟩, u, ha, hb⟩, hlong⟩
      by_cases hstep : A.step a c = A.step b c
      · exact ⟨[c], by simp, hstep⟩
      have next (z : Q) (hz : z ∈ A.image R u) : A.step z c ∈ A.image R (u ++ [c]) := by
        rw [A.image_append]
        exact A.mem_image.mpr ⟨z, hz, rfl⟩
      obtain ⟨v, hv, heq⟩ :=
        (ih (u ++ [c]) _ _ (next a ha) (next b hb) hstep he).2
      exact ⟨c :: v, by simp [hv], heq⟩
  obtain ⟨w, _, hw⟩ := hsync
  exact hlate (shorten w [] x y (by simpa) (by simpa) hne ((hw x).trans (hw y).symm))

variable [Fintype Q]

/-- Every earlier time contributes two oriented reachable merge edges if a
pair in the seed has not yet merged. -/
lemma reachable_lower (hsync : A.IsSynchronizing)
    {x y : Q} (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y)
    (hlate : ¬ A.AreMergedWithin t x y) :
    2*t ≤ #(Rel.interedges (Reachable A R t) univ univ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hle : ¬ A.AreMergedWithin t x y :=
      fun h => hlate (A.areMergedWithin_mono (Nat.le_succ t) h)
    obtain ⟨a, b, hab, hold⟩ := new_edge hsync hx hy hne hle
    let S := Rel.interedges (Reachable A R t) univ univ
    have h₁ : (a, b) ∉ S := fun h => hold (Rel.mk_mem_interedges_iff.mp h).2.2.1
    have h₂ : (b, a) ∉ insert (a, b) S := by
      intro h
      rcases mem_insert.mp h with he | h
      · exact hab.1.1 (congrArg Prod.snd he)
      · exact hold (A.areMergedWithin_symm (Rel.mk_mem_interedges_iff.mp h).2.2.1)
    have hsub : insert (b, a) (insert (a, b) S) ⊆ Rel.interedges (Reachable A R (t+1)) univ univ := by
      refine insert_subset_iff.mpr ⟨Rel.mk_mem_interedges_iff.mpr ⟨mem_univ _, mem_univ _, hab.symm⟩,
        insert_subset_iff.mpr ⟨Rel.mk_mem_interedges_iff.mpr ⟨mem_univ _, mem_univ _, hab⟩, ?_⟩⟩
      exact interedges_mono_rel (fun _ _ h => ⟨A.areMergedWithin_mono (Nat.le_succ t) h.1, h.2⟩)
        (subset_refl _) (subset_refl _)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem h₂, card_insert_of_notMem h₁] at hc
    have : 2*t ≤ S.card := ih hle
    omega

/-- Merging two destinations combines the whole of both fibers. -/
lemma merged_fiber_count {w v : List α} {x y : Q} (hne : x ≠ y)
    (he : A.eval x v = A.eval y v) :
    #{q | A.eval q w = x} + #{q | A.eval q w = y} ≤
      #{q | A.eval q (w ++ v) = A.eval x v} := by
  have hd : Disjoint (univ.filter fun q => A.eval q w = x)
      (univ.filter fun q => A.eval q w = y) :=
    disjoint_left.mpr fun _ hx hy => hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro q hq
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [A.eval_append]
  rcases mem_union.mp hq with h | h
  · rw [(mem_filter.mp h).2]
  · rw [(mem_filter.mp h).2, he]

end TruthMines.Core.Automata.ReachablePairs
