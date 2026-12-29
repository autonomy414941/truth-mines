module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting

/-!
# Agreement on a dense part of the complementary edges

Pair the inputs of each two-element fiber of a fixed word, fixing the singletons.
Two edges are complementary if swapping both endpoints with their mates sends
one edge to the other. We study sets which meet almost every fiber and have small
internal degree. In the high minimum-degree part of the complementary edges, a
single disagreement between two such sets forces many disagreements in the
opposite direction. In particular, agreement is transitive even though a set may
omit some fibers.
-/

@[expose] public section

open Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.TripleRendezvous

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Vertices in fibers completely missed by `X`. -/
def missed (m : Q → Q) (X : Finset Q) : Finset Q :=
  univ.filter fun x => x ∉ X ∧ m x ∉ X

@[simp] lemma mem_missed {m : Q → Q} {X : Finset Q} {x : Q} :
    x ∈ missed m X ↔ x ∉ X ∧ m x ∉ X := by simp [missed]

/-- Bounds on the missing fibers and internal degrees of a set. -/
structure Sparse (E : Q → Q → Prop) (m : Q → Q) (e : ℕ) (X : Finset Q) : Prop where
  miss : #(missed m X) ≤ e
  deg : ∀ x ∈ X, #(bipartiteAbove E X x) ≤ e

/-- Edges that are still present after exchanging both endpoints with their mates. -/
def complementary (G : Q → Q → Prop) (m : Q → Q) (x y : Q) : Prop :=
  G x y ∧ G (m x) (m y)

/-- Every vertex in `C` has at least `2h` complementary neighbors in `C`. -/
structure Core (E : Q → Q → Prop) (m : Q → Q) (C : Finset Q) (e h : ℕ) : Prop where
  invol : Function.Involutive m
  symm : ∀ ⦃x y⦄, E x y → E y x
  small : 5 * e < h
  rich : ∀ x ∈ C, 2 * h ≤ #(bipartiteAbove (complementary E m) C x)

/-- A disagreement at `x` means that `X` contains `x` while `Y` contains its mate. -/
def disagreements (m : Q → Q) (C X Y : Finset Q) : Finset Q :=
  C.filter fun x => x ∈ X ∧ m x ∈ Y

omit [Fintype Q] in
@[simp] lemma mem_disagreements {m : Q → Q} {C X Y : Finset Q} {x : Q} :
    x ∈ disagreements m C X Y ↔ x ∈ C ∧ x ∈ X ∧ m x ∈ Y := by
  simp [disagreements]

def Agree (m : Q → Q) (C X Y : Finset Q) : Prop :=
  ∀ x ∈ C, x ∈ X → m x ∉ Y

variable {E : Q → Q → Prop} {m : Q → Q} {C X Y Z : Finset Q} {e h : ℕ}

lemma Sparse.mono (hx : Sparse E m e X) {F : Q → Q → Prop}
    (hsub : ∀ x y, F x y → E x y) : Sparse F m e X := by
  refine ⟨hx.miss, fun x hxx => le_trans (card_le_card ?_) (hx.deg x hxx)⟩
  intro y hy
  exact (mem_bipartiteAbove _).mpr ⟨((mem_bipartiteAbove _).mp hy).1, hsub _ _ ((mem_bipartiteAbove _).mp hy).2⟩

private lemma Sparse.exception_count (hx : Sparse E m e X) {x : Q} (hx' : x ∈ X) :
    #(missed m X ∪ bipartiteAbove E X x) ≤ 2 * e := by
  have := card_union_le (missed m X) (bipartiteAbove E X x)
  have := this.trans (Nat.add_le_add hx.miss (hx.deg _ hx'))
  omega

private lemma Sparse.mate_mem (_hx : Sparse E m e X) {x y : Q} (he : E x y)
    (hy : y ∉ missed m X ∪ bipartiteAbove E X x) : m y ∈ X := by
  simp only [mem_union, mem_missed, mem_bipartiteAbove] at hy
  tauto

namespace Core

/-- A chosen mate forces many actual neighbors of the unchosen vertex. -/
lemma many_neighbors (hc : Core E m C e h) (hx : Sparse E m e X)
    {x : Q} (hxc : x ∈ C) (hxm : m x ∈ X) : h ≤ #(bipartiteAbove E X x) := by
  let B := missed m X ∪ bipartiteAbove E X (m x)
  have hsub : bipartiteAbove (complementary E m) C x ⊆ bipartiteAbove E X x ∪ B.image m := by
    intro y hy
    obtain ⟨_, hxy, hm⟩ := (mem_bipartiteAbove _).mp hy
    by_cases hmem : m y ∈ B
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨m y, hmem, hc.invol y⟩))
    · have hmy := hx.mate_mem hm hmem
      rw [hc.invol y] at hmy
      exact mem_union.mpr (.inl ((mem_bipartiteAbove _).mpr ⟨hmy, hxy⟩))
  have hs := (hc.rich x hxc).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hB : #(B.image m) ≤ 2 * e := card_image_le.trans (hx.exception_count hxm)
  have := hc.small
  omega

/-- Even one disagreement forces at least `h` with the reversed orientation. -/
lemma reverse_count (hc : Core E m C e h) (hx : Sparse E m e X) (hy : Sparse E m e Y)
    (hne : ¬ Agree m C X Y) : h ≤ #(disagreements m C Y X) := by
  unfold Agree at hne
  push Not at hne
  obtain ⟨x, hxc, hxx, hxy⟩ := hne
  let B := missed m X ∪ bipartiteAbove E X x
  let B' := missed m Y ∪ bipartiteAbove E Y (m x)
  have hsub : bipartiteAbove (complementary E m) C x ⊆
      disagreements m C Y X ∪ (B ∪ B'.image m) := by
    intro y h
    obtain ⟨hyc, he, hm⟩ := (mem_bipartiteAbove _).mp h
    by_cases hmem : y ∈ B
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl hmem)))
    by_cases hmem' : m y ∈ B'
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr
        (mem_image.mpr ⟨m y, hmem', hc.invol y⟩))))
    have hmy := hy.mate_mem hm hmem'
    rw [hc.invol y] at hmy
    exact mem_union.mpr (.inl (mem_disagreements.mpr ⟨hyc, hmy, hx.mate_mem he hmem⟩))
  have hs := (hc.rich x hxc).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hB := (card_union_le B (B'.image m)).trans
    (Nat.add_le_add (hx.exception_count hxx) (card_image_le.trans (hy.exception_count hxy)))
  have := hc.small
  omega

lemma agree_self (hc : Core E m C e h) (hx : Sparse E m e X) : Agree m C X X := by
  intro x hxc hxx hxm
  have := (hc.many_neighbors hx hxc hxm).trans (hx.deg x hxx)
  have := hc.small
  omega

lemma agree_symm (hc : Core E m C e h) (hx : Sparse E m e X) (hy : Sparse E m e Y)
    (hag : Agree m C X Y) : Agree m C Y X := by
  by_contra hn
  have he : disagreements m C X Y = ∅ := by
    ext x
    simp only [mem_disagreements, notMem_empty, iff_false]
    exact fun h => hag x h.1 h.2.1 h.2.2
  have := hc.reverse_count hy hx hn
  rw [he, card_empty] at this
  have := hc.small
  omega

lemma agree_trans (hc : Core E m C e h) (hx : Sparse E m e X)
    (hy : Sparse E m e Y) (hz : Sparse E m e Z)
    (hxy : Agree m C X Y) (hyz : Agree m C Y Z) : Agree m C X Z := by
  by_contra hn
  have hsub : disagreements m C Z X ⊆ missed m Y := by
    intro x h
    obtain ⟨hxc, hxz, hxx⟩ := mem_disagreements.mp h
    exact mem_missed.mpr ⟨fun hxy' => hc.agree_symm hx hy hxy x hxc hxy' hxx,
      hc.agree_symm hy hz hyz x hxc hxz⟩
  have := (hc.reverse_count hx hz hn).trans ((card_le_card hsub).trans hy.miss)
  have := hc.small
  omega

lemma agree_of_cross (hc : Core E m C e h) (hx : Sparse E m e X) (hy : Sparse E m e Y)
    (hs : #(Rel.interedges E X Y) < h ^ 2) : Agree m C X Y := by
  by_contra hn
  have hsub : disagreements m C Y X ⊆ Y := fun _ h => (mem_disagreements.mp h).2.1
  have hd : ∀ y ∈ disagreements m C Y X, h ≤ #(bipartiteAbove E X y) :=
    fun _ h => hc.many_neighbors hx (mem_disagreements.mp h).1 (mem_disagreements.mp h).2.2
  have hu := (Nat.mul_le_mul_right h (hc.reverse_count hx hy hn)).trans
    (count_ge_of_degree hsub hd)
  have : Std.Symm E := ⟨fun _ _ he => hc.symm he⟩
  rw [Rel.card_interedges_comm (r := E), ← pow_two] at hu
  omega

end Core

end TruthMines.Results.TripleRendezvous
