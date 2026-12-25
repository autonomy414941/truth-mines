module

public import TruthMines.Results.LogBipartisation.LocalBudget
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

/-!
# The logarithmic threshold forcing three colors

Compactness gives the result for arbitrary vertex types. If the bound
starts only at large orders, finitely many edge deletions suffice.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A logarithmic local edge deletion bound forces three-colorability. -/
theorem colorable_three_proof
    (h : DeletionBound G (fun n => Nat.log 2 n / 16384)) : G.Colorable 3 := by
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro H hH
  letI := hH.fintype
  exact (finite_coloring H.coe Subtype.val Subtype.val_injective
    (fun {_ _} he => H.adj_sub he) h).some

private def pairs (X : Finset V) : Finset (Sym2 V) :=
  (X ×ˢ X).image (Function.uncurry Sym2.mk)

private lemma mem_pairs {X : Finset V} {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    s(u,v) ∈ pairs X :=
  mem_image.mpr ⟨(u,v), mem_product.mpr ⟨hu, hv⟩, rfl⟩

private def Clears (G : SimpleGraph V) (X : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2

private lemma clears_pairs (G : SimpleGraph V) (X : Finset V) : Clears G X (pairs X) := by
  refine ⟨Coloring.mk (fun _ => 0) ?_⟩
  intro u v e
  exact ((deleteEdges_adj.mp (induce_adj.mp e)).2 (mem_pairs u.2 v.2)).elim

private lemma restrict_clearing {X Y : Finset V} {E : Finset (Sym2 V)}
    (h : Clears G (X ∪ Y) E) :
    Clears G X (E ∩ pairs X) ∧
      Clears (G.deleteEdges (pairs X : Set (Sym2 V))) Y (E \ pairs X) := by
  obtain ⟨c⟩ := h
  constructor
  · let i := fun x : (X : Set V) =>
      (⟨x.1, mem_union_left Y x.2⟩ : ↥((X ∪ Y : Finset V) : Set V))
    refine ⟨Coloring.mk (fun x => c (i x)) ?_⟩
    intro x y he
    obtain ⟨he, hn⟩ := deleteEdges_adj.mp (induce_adj.mp he)
    exact c.valid (induce_adj.mpr (deleteEdges_adj.mpr
      ⟨he, fun h => hn (mem_inter.mpr ⟨h, mem_pairs x.2 y.2⟩)⟩))
  · let i := fun y : (Y : Set V) =>
      (⟨y.1, mem_union_right X y.2⟩ : ↥((X ∪ Y : Finset V) : Set V))
    refine ⟨Coloring.mk (fun y => c (i y)) ?_⟩
    intro x y e
    obtain ⟨e, hn⟩ := deleteEdges_adj.mp (induce_adj.mp e)
    obtain ⟨e, hn'⟩ := deleteEdges_adj.mp e
    exact c.valid (induce_adj.mpr (deleteEdges_adj.mpr
      ⟨e, fun h => hn (mem_sdiff.mpr ⟨h, hn'⟩)⟩))

private lemma more_obstructions {N : ℕ}
    (h : ∀ X : Finset V, N ≤ X.card → ∃ E : Finset (Sym2 V),
      E.card ≤ Nat.log 2 X.card / 16384 ∧ Clears G X E)
    (hbad : ¬∃ F : Finset (Sym2 V), (G.deleteEdges (F : Set (Sym2 V))).Colorable 3)
    (k : ℕ) :
    ∃ X : Finset V, X.card ≤ k*N ∧ ∀ E, Clears G X E → k ≤ E.card := by
  induction k with
  | zero => exact ⟨∅, by simp, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨X, hx, hr⟩ := ih
    let H := G.deleteEdges (pairs X : Set (Sym2 V))
    have no : ¬DeletionBound H (fun n => Nat.log 2 n / 16384) :=
      fun hb => hbad ⟨pairs X, colorable_three_proof hb⟩
    unfold DeletionBound at no
    push Not at no
    obtain ⟨Y, hy⟩ := no
    have small : Y.card < N := by
      by_contra! hN
      obtain ⟨E, hE, ⟨c⟩⟩ := h Y hN
      apply hy E hE
      refine ⟨Coloring.mk (fun v => c v) ?_⟩
      intro x y he
      obtain ⟨he, hn⟩ := deleteEdges_adj.mp (induce_adj.mp he)
      exact c.valid (induce_adj.mpr (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp he).1, hn⟩))
    refine ⟨X ∪ Y, (card_union_le ..).trans ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hx small.le
    intro E he
    obtain ⟨h₁, h₂⟩ := restrict_clearing he
    have h₃ := hr _ h₁
    have h₄ : 0 < (E \ pairs X).card := by
      by_contra! hzero
      exact hy _ (hzero.trans (Nat.zero_le _)) h₂
    have := card_sdiff_add_card_inter E (pairs X)
    omega

/-- If the logarithmic bound holds from some order on, finitely many
edge deletions make the graph three-colorable. -/
theorem eventually_colorable_three_proof (N : ℕ)
    (h : ∀ X : Finset V, N ≤ X.card → ∃ E : Finset (Sym2 V),
      E.card ≤ Nat.log 2 X.card / 16384 ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2) :
    ∃ F : Finset (Sym2 V), (G.deleteEdges (F : Set (Sym2 V))).Colorable 3 := by
  by_contra hn
  let k := 2^N * 2^N
  obtain ⟨X, hx, hr⟩ := more_obstructions h hn k
  have large : N ≤ X.card := by
    by_contra! hs
    have hs' := hs.trans Nat.lt_two_pow_self
    have hh := (hr _ (clears_pairs G X)).trans (card_image_le (s := X ×ˢ X))
    rw [card_product] at hh
    exact (not_lt.mpr hh) (Nat.mul_lt_mul_of_lt_of_lt hs' hs')
  obtain ⟨E, he, hc⟩ := h X large
  have hk : X.card ≤ 2^(N+N+N) := by
    rw [pow_add, pow_add]
    exact hx.trans (Nat.mul_le_mul_left k Nat.lt_two_pow_self.le)
  have := Nat.log_mono_right (b := 2) hk
  rw [Nat.log_pow (by decide)] at this
  have hnk : N < k := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have := hr E hc
  omega

end TruthMines.Results.LogBipartisation
