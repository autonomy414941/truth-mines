module

public import TruthMines.Core.Automata.MergeGraph
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

/-!
# Uncrossing rectangles of slowly merging pairs

The two sides need not be disjoint. They may also coincide. We include
the diagonal in the slow relation. Maximizing a slightly convex function
of the two cardinalities makes an overlap of translates quantitatively
large, without iterating intersections of cliques.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open scoped Classical

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α}
  {R X Y U V : Finset Q} {t s K : ℕ}

/-- The complement of the graph of distinct pairs merging by time `t`. -/
def Slow (A : Automaton Q α) (t : ℕ) (x y : Q) : Prop := ¬ A.AreMergedWithin t x y

omit [DecidableEq Q] in
lemma Slow.symm {x y : Q} (h : Slow A t x y) : Slow A t y x :=
  fun hh => h (A.areMergedWithin_symm hh)

/-- All off-diagonal pairs across the two sides are slow. -/
structure Rectangle (A : Automaton Q α) (R : Finset Q) (t : ℕ) (X Y : Finset Q) : Prop where
  left : X ⊆ R
  right : Y ⊆ R
  xl : X.Nonempty
  yr : Y.Nonempty
  cross : ∀ x ∈ X, ∀ y ∈ Y, Slow A t x y

omit [DecidableEq Q] in
lemma Rectangle.swap (h : Rectangle A R t X Y) : Rectangle A R t Y X :=
  ⟨h.right,h.left,h.yr,h.xl,fun y hy x hx => (h.cross x hx y hy).symm⟩

omit [DecidableEq Q] in
lemma Rectangle.mono (h : Rectangle A R t X Y) (hle : s ≤ t) : Rectangle A R s X Y :=
  ⟨h.left,h.right,h.xl,h.yr,fun x hx y hy e => h.cross x hx y hy (A.areMergedWithin_mono hle e)⟩

lemma Rectangle.shift (h : Rectangle A R t X Y) {w : List α} (hw : w.length + s ≤ t)
    (hr : A.image R w ⊆ R) : Rectangle A R s (A.image X w) (A.image Y w) := by
  refine ⟨(A.image_subset_image h.left _).trans hr, (A.image_subset_image h.right _).trans hr,
    A.image_nonempty h.xl w, A.image_nonempty h.yr w, ?_⟩
  intro x hx y hy hfast
  obtain ⟨p,hp,rfl⟩ := A.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := A.mem_image.mp hy
  obtain ⟨hne,u,hu,he⟩ := hfast
  exact h.cross p hp q hq ⟨fun h => hne (by rw [h]), w ++ u, by rw [List.length_append]; omega,
    by simpa using he⟩

lemma Rectangle.combine (h : Rectangle A R t X Y) (g : Rectangle A R t U V)
    (hxu : (X ∩ U).Nonempty) : Rectangle A R t (X ∩ U) (Y ∪ V) := by
  refine ⟨inter_subset_left.trans h.left, union_subset h.right g.right, hxu,
    h.yr.mono subset_union_left, ?_⟩
  intro x hx y hy
  obtain ⟨hx,hu⟩ := mem_inter.mp hx
  rcases mem_union.mp hy with hy | hv
  · exact h.cross x hx y hy
  · exact g.cross x hu y hv

omit [DecidableEq Q] in
lemma Rectangle.right_le (h : Rectangle A R t X Y) {D : ℕ}
    (hd : ∀ x ∈ R, #(bipartiteAbove (Slow A t) R x) ≤ D) : Y.card ≤ D := by
  obtain ⟨x,hx⟩ := h.xl
  exact (card_le_card (show Y ⊆ bipartiteAbove (Slow A t) R x from
    fun y hy => (mem_bipartiteAbove _).mpr ⟨h.right hy,h.cross x hx y hy⟩)).trans (hd x (h.left hx))

/-- The linear term rewards total size. The quadratic term controls
the cost of uncrossing two different rectangles. -/
def score (K a b : ℕ) := K*(a+b) + a^2 + b^2

private lemma union_gain (X U : Finset Q) :
    #(X ∩ U)^2 + #(X ∪ U)^2 =
      X.card^2 + U.card^2 + 2 * #(X \ U) * #(U \ X) := by
  have h := card_union_add_card_inter X U
  have h₁ := card_sdiff_add_card_inter X U
  have h₂ := card_sdiff_add_card_inter U X
  rw [inter_comm U X] at h₂
  rw [show #(X ∪ U) = #(X \ U) + #(U \ X) + #(X ∩ U) by omega]
  rw [← h₁, ← h₂]
  ring

/-- Two rectangles near the maximum must almost coincide if both
intersections are nonempty. -/
lemma uncross (f : Rectangle A R t X Y) (g : Rectangle A R t U V)
    (hxu : (X ∩ U).Nonempty) (hyv : (Y ∩ V).Nonempty)
    {L δ : ℕ} (hmax : ∀ X Y, Rectangle A R t X Y → score K X.card Y.card ≤ L)
    (hf : L ≤ score K X.card Y.card + δ) (hg : L ≤ score K U.card V.card + δ) :
    #(X \ U) * #(U \ X) ≤ δ := by
  have h₁ := hmax _ _ (f.combine g hxu)
  have h₂ := hmax _ _ (f.swap.combine g.swap hyv).swap
  have h₃ := congrArg (K * ·) (card_union_add_card_inter X U)
  have h₄ := congrArg (K * ·) (card_union_add_card_inter Y V)
  unfold score at *
  linarith only [h₁,h₂,h₃,h₄,hf,hg,union_gain X U,union_gain Y V,
    Nat.zero_le (#(Y \ V) * #(V \ Y))]

/-- Maximum score at a given horizon. -/
noncomputable def peak (A : Automaton Q α) (R : Finset Q) (K t : ℕ) :=
  ((R.powerset ×ˢ R.powerset).filter (fun z => Rectangle A R t z.1 z.2)).sup
    (fun z => score K z.1.card z.2.card)

omit [DecidableEq Q] in
lemma Rectangle.le_peak (h : Rectangle A R t X Y) :
    score K X.card Y.card ≤ peak A R K t := by
  exact le_sup (f := fun z : Finset Q × Finset Q => score K z.1.card z.2.card)
    (show (X,Y) ∈ (R.powerset ×ˢ R.powerset).filter (fun z => Rectangle A R t z.1 z.2)
      from mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr h.left,mem_powerset.mpr h.right⟩,h⟩)

omit [DecidableEq Q] in
lemma peak_le {d : ℕ} (h : ∀ X Y, Rectangle A R t X Y → score K X.card Y.card ≤ d) :
    peak A R K t ≤ d :=
  Finset.sup_le fun _ hz => h _ _ (mem_filter.mp hz).2

omit [DecidableEq Q] in
lemma peak_mono (hle : s ≤ t) : peak A R K t ≤ peak A R K s :=
  peak_le fun _ _ h => (h.mono hle).le_peak

omit [DecidableEq Q] in
lemma peak_exists (hR : R.Nonempty) (A : Automaton Q α) (K t : ℕ) :
    ∃ X Y, Rectangle A R t X Y ∧ X.card ≤ Y.card ∧ peak A R K t = score K X.card Y.card := by
  let S := (R.powerset ×ˢ R.powerset).filter (fun z => Rectangle A R t z.1 z.2)
  obtain ⟨x,hx⟩ := hR
  have hs : S.Nonempty := by
    have hh : Rectangle A R t {x} {x} := by
      refine ⟨singleton_subset_iff.mpr hx, singleton_subset_iff.mpr hx, by simp, by simp, ?_⟩
      simp [Slow, A.not_areMergedWithin_self]
    exact ⟨({x},{x}),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hh.left,
      mem_powerset.mpr hh.right⟩,hh⟩⟩
  obtain ⟨⟨X,Y⟩,hm,he⟩ := exists_max_image S (fun z => score K z.1.card z.2.card) hs
  have h : Rectangle A R t X Y := (mem_filter.mp hm).2
  have heq : peak A R K t = score K X.card Y.card :=
    le_antisymm (Finset.sup_le he) h.le_peak
  rcases le_total X.card Y.card with hxy | hyx
  · exact ⟨X,Y,h,hxy,heq⟩
  · exact ⟨Y,X,h.swap,hyx,heq.trans (by unfold score; ring)⟩

end TruthMines.Results.FourRendezvous
