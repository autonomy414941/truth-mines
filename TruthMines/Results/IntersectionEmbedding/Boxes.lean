module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Monochromatic boxes

The three parts use the same ambient type, but embeddings and intersections
will always be taken separately in each part.
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Function Finset

/-- A labeled copy of a complete tripartite hypergraph. -/
abbrev Box (A P : Type) := Fin 3 → (A ↪ P)

abbrev Coloring (P : Type) := P → P → P → Bool

/-- Distinct boxes share at most one vertex in each part. -/
def Clean {I A P : Type} (b : I → Box A P) : Prop :=
  ∀ (i j : I) (t : Fin 3) (a a' d d' : A),
    b i t a = b j t a' → b i t d = b j t d' → a ≠ d → i = j

private theorem monochrome (A D : Type) [Finite A] [Finite D] :
    ∃ n : ℕ, ∀ c : Fin n → D, ∃ (e : A ↪ Fin n) (d : D), ∀ a, c (e a) = d := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite D
  refine ⟨Fintype.card D * Fintype.card A + 1, fun c => ?_⟩
  obtain ⟨d, h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c
    (n := Fintype.card A) (by simp)
  let s := univ.filter fun i => c i = d
  have hc : Fintype.card A ≤ Fintype.card s := by
    rw [Fintype.card_coe]
    exact h.le
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hc
  exact ⟨⟨fun a => (e a).val, Subtype.val_injective.comp e.injective⟩, d,
    fun a => (mem_filter.mp (e a).property).2⟩

/-- Iterated pigeonhole principle, coloring the last part by entire slices. -/
theorem exists_box (A : Type) [Finite A] :
    ∃ P : Type, Finite P ∧ ∀ c : Coloring P,
      ∃ (b : Box A P) (d : Bool), ∀ x y z, c (b 0 x) (b 1 y) (b 2 z) = d := by
  obtain ⟨n, hn⟩ := monochrome A Bool
  obtain ⟨m, hm⟩ := monochrome A (Fin n → Bool)
  obtain ⟨k, hk⟩ := monochrome A (Fin m → Fin n → Bool)
  refine ⟨Fin n ⊕ Fin m ⊕ Fin k, inferInstance, fun c => ?_⟩
  obtain ⟨z, g, hg⟩ := hk fun l j i => c (.inl i) (.inr (.inl j)) (.inr (.inr l))
  obtain ⟨y, f, hf⟩ := hm g
  obtain ⟨x, d, hd⟩ := hn f
  let u : A ↪ Fin n ⊕ Fin m ⊕ Fin k := ⟨fun a => .inl (x a),
    fun _ _ h => x.injective (Sum.inl.inj h)⟩
  let v : A ↪ Fin n ⊕ Fin m ⊕ Fin k := ⟨fun a => .inr (.inl (y a)),
    fun _ _ h => y.injective (Sum.inl.inj (Sum.inr.inj h))⟩
  let w : A ↪ Fin n ⊕ Fin m ⊕ Fin k := ⟨fun a => .inr (.inr (z a)),
    fun _ _ h => z.injective (Sum.inr.inj (Sum.inr.inj h))⟩
  refine ⟨![u, v, w], d, fun a b e => ?_⟩
  exact (congrFun (congrFun (hg e) (y b)) (x a)).trans
    ((congrFun (hf b) (x a)).trans (hd a))

end TruthMines.Results.IntersectionEmbedding
