module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.FourRendezvous.Degree
public import TruthMines.Results.CompressWithAnother.Reachable

/-!
# Two pair counts for a slow rectangle

When the sum of side lengths reaches the rank, the fast graph inside
every short image has small maximum degree. This is the setting of
the sparse reachable-pair bound. Otherwise we use the lower bound on
the slow degree of every vertex of the whole automaton.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TripleRendezvous
  TruthMines.Results.CompressWithAnother
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {R X Y : Finset Q} {v : List α} {q t B e r P b h c : ℕ}

omit [Fintype Q] [DecidableEq Q] in
lemma degree_split (A : Automaton Q α) (t : ℕ) (S : Finset Q) (x : Q) :
    #(bipartiteAbove (A.AreMergedWithin t) S x) + #(bipartiteAbove (Slow A t) S x) = S.card :=
  @card_filter_add_card_filter_not Q S (A.AreMergedWithin t x)
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)

lemma Rectangle.lower (f : Rectangle A R t X Y) (hsync : A.IsSynchronizing)
    (hs : 2 < X.card+Y.card) :
    2*t ≤ #(Rel.interedges (Reachable A R t) univ univ) := by
  obtain ⟨x,hx⟩ := f.xl
  obtain ⟨y,hy⟩ := f.yr
  by_cases hh : 1 < X.card
  · obtain ⟨z,hz,hzy⟩ := exists_mem_ne hh y
    exact reachable_lower hsync (f.left hz) (f.right hy) hzy (f.cross _ hz _ hy)
  · obtain ⟨z,hz,hzx⟩ := exists_mem_ne (show 1 < Y.card by omega) x
    exact reachable_lower hsync (f.left hx) (f.right hz) hzx.symm (f.cross _ hx _ hz)

private lemma global_count {d : ℕ} (hsc : A.IsStronglyConnected)
    (hR : R.Nonempty) (hB : Fintype.card Q ≤ B)
    (hd : ∀ u : List α, u.length ≤ B → ∀ y ∈ A.image R u,
      d ≤ #(bipartiteAbove (Slow A (t+P)) (A.image R u) y) + r)
    (hl : 2*t ≤ #(Rel.interedges (Reachable A R t) univ univ)) :
    2*t + Fintype.card Q*d ≤ Fintype.card Q^2 + Fintype.card Q*r := by
  obtain ⟨x,hx⟩ := hR
  have hh (y : Q) (_ : y ∈ (univ : Finset Q)) :
      d-r ≤ #(bipartiteAbove (Slow A t) univ y) := by
    obtain ⟨u,hu,he⟩ := A.exists_word_le_pred_card hsc x y
    have hh := hd u (by omega) y (A.mem_image.mpr ⟨x,hx,he⟩)
    refine (Nat.sub_le_iff_le_add.mpr hh).trans (card_le_card ?_)
    intro z hz
    exact (mem_bipartiteAbove _).mpr ⟨mem_univ _, fun h => ((mem_bipartiteAbove _).mp hz).2
      (A.areMergedWithin_mono (Nat.le_add_right _ _) h)⟩
  let S := Rel.interedges (Slow A t) univ univ
  let U := Rel.interedges (Reachable A R t) univ univ
  have hdis : Disjoint U S := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ ha hb
    exact (Rel.mk_mem_interedges_iff.mp hb).2.2 (Rel.mk_mem_interedges_iff.mp ha).2.2.1
  have hu : U.card + S.card ≤ Fintype.card Q^2 := by
    rw [← card_union_of_disjoint hdis, sq, ← Fintype.card_prod]
    exact card_le_univ _
  have hs : Fintype.card Q*(d-r) ≤ S.card := by
    simpa [S] using count_ge_of_degree (Subset.refl _) hh
  change 2*t ≤ U.card at hl
  linarith only [hu,hs,hl,Nat.mul_le_mul_left (Fintype.card Q)
    (show d ≤ d-r+r by omega)]

/-- A bound for the time a large slow rectangle can persist. -/
lemma rectangle_time (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 2 ≤ Fintype.card Q) (hR : R = A.image univ v) (hc : R.card+c = Fintype.card Q)
    (hB : Fintype.card Q + 1 + v.length ≤ B) (hPB : P ≤ B)
    (hq : 0 < q) (he : steps q * e ≤ Fintype.card Q)
    (hr : 8*(Fintype.card Q/q+1) + e ≤ r)
    (hloss : ∀ u : List α, u.length ≤ 2*B → R.card ≤ #(A.image R u) + e)
    (hb : 0 < b) (herr : 2*b^2*r ≤ Fintype.card Q)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P)
    (f : Rectangle A R (t+P+2*B+steps q*(2*B)) X Y) (hs : 2 < X.card + Y.card) :
    (X.card + Y.card < R.card ∧
      2*t + Fintype.card Q*(X.card+Y.card) ≤ Fintype.card Q^2 + Fintype.card Q*r) ∨
    2*t ≤ c^2 + (3*h + 9*r + 6 + b^b*r) * Fintype.card Q := by
  have hd (u : List α) (hu : u.length ≤ B) (y : Q) (hy : y ∈ A.image R u) :
      min R.card (X.card+Y.card) ≤ #(bipartiteAbove (Slow A (t+P)) (A.image R u) y) + r := by
    have := all_degrees hsync hsc hR hB hq he hloss f hu hy
    omega
  have hl := (f.mono (show t ≤ t+P+2*B+steps q*(2*B) by omega)).lower hsync hs
  have hne := f.xl.mono f.left
  by_cases h : X.card + Y.card < R.card
  · rw [min_eq_right h.le] at hd
    exact .inl ⟨h,global_count hsc hne (by omega) hd hl⟩
  · rw [min_eq_left (le_of_not_gt h)] at hd
    have hdeg (u : List α) (hu : u.length ≤ P) (y : Q) (hy : y ∈ A.image R u) :
        #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R u) y) ≤ r := by
      have := hd u (hu.trans hPB) y hy
      have := degree_split A (t+P) (A.image R u) y
      have := A.card_image_le R u
      omega
    have hsparse := sparse_reachable_count (by omega) hne hb herr hsep hP
      (fun u hu => (hloss u (by omega)).trans (Nat.add_le_add_left (by omega : e ≤ r) _)) hdeg
    exact .inr (square_estimate hn hc (hl.trans hsparse))

end TruthMines.Results.FourRendezvous
