module

public import TruthMines.LogBipartisation.Repair

/-!
# Passing from ordinary edge deletions to a binary assignment
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.LogBipartisation

open SimpleGraph

variable {V W : Type*}

/-- On each finite vertex set, delete at most the prescribed number of
edges to get a bipartite graph. Edges here are unordered pairs. -/
def DeletionBound (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ X : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f X.card ∧
    ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2

private lemma directed_count {i : W → V} (hi : Function.Injective i) (A : Arcs W)
    (E : Finset (Sym2 V)) (h : ∀ a ∈ A, s(i a.1, i a.2) ∈ E) :
    A.card ≤ 2 * E.card := by
  choose p hp using (show ∀ e : Sym2 V, ∃ z : V × V, s(z.1,z.2) = e from
    Sym2.mk_surjective)
  let g := fun a : W × W => (i a.1, i a.2)
  have hg : Function.Injective g := fun _ _ he =>
    Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  have sub : A.image g ⊆ E.image p ∪ E.image (Prod.swap ∘ p) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    let e := s(i a.1, i a.2)
    rcases Sym2.eq_iff.mp (hp e) with h' | h'
    · exact mem_union_left _ (mem_image.mpr ⟨e, h a ha, Prod.ext h'.1 h'.2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, h a ha, Prod.ext h'.2 h'.1⟩)
  rw [← card_image_of_injective A hg, two_mul]
  exact (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

variable {G : SimpleGraph V}

theorem finite_coloring [Fintype W] (H : SimpleGraph W) (i : W → V)
    (hi : Function.Injective i) (he : ∀ ⦃u v⦄, H.Adj u v → G.Adj (i u) (i v))
    (h : DeletionBound G (fun n => Nat.log 2 n / 16384)) :
    H.Colorable 3 := by
  let A : Arcs W := univ.filter (fun a => H.Adj a.1 a.2)
  have mem : ∀ u v, (u,v) ∈ A ↔ H.Adj u v := by simp [A]
  have hs : SymmetricArcs A := fun u v hu => (mem v u).mpr ((mem u v).mp hu).symm
  have hb : Budget A := by
    intro X
    obtain ⟨E, hE, ⟨c⟩⟩ := h (X.image i)
    rw [card_image_of_injective X hi] at hE
    change E.card ≤ Nat.log 2 X.card / 16384 at hE
    let j := fun (x : W) (hx : x ∈ X) =>
      (⟨i x, mem_image_of_mem i hx⟩ : ↥(X.image i : Set V))
    let b := fun x => if hx : x ∈ X then decide (c (j x hx) = 1) else false
    have pay : (wrong (inside A X) b).card ≤ 2 * E.card := by
      apply directed_count hi
      rintro ⟨x, y⟩ e
      obtain ⟨e, hc⟩ := mem_wrong.mp e
      obtain ⟨e, hx, hy⟩ := mem_inside.mp e
      change x ∈ X at hx
      change y ∈ X at hy
      by_contra hn
      have adj : ((G.deleteEdges (E : Set (Sym2 V))).induce (X.image i : Set V)).Adj
          (j x hx) (j y hy) :=
        induce_adj.mpr (deleteEdges_adj.mpr ⟨he ((mem x y).mp e), hn⟩)
      have neq := c.valid adj
      simp only [b, dite_eq_left hx, dite_eq_left hy, decide_eq_decide] at hc
      omega
    exact ⟨b, by omega⟩
  obtain ⟨d, hd, _⟩ := repair hs hb (fun _ => false)
  exact ⟨Coloring.mk d (fun {x y} hxy => hd ((mem x y).mpr hxy))⟩

end TruthMines.LogBipartisation
