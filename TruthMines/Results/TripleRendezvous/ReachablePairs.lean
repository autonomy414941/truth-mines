module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.TripleRendezvous.Containers
public import TruthMines.Results.TripleRendezvous.Projection
public import TruthMines.Results.TripleRendezvous.ShortImages

/-!
# Counting pairs reachable from the image of a short word

Only count edges of the merge graph whose endpoints occur together in an
image of the fixed set `R`. Every distance up to the merger time of a pair in
`R` still contributes both orientations of an edge. On the other hand, all
these edges are covered by the containers. Combining this with the projection
bound gives the estimate for low corank.
-/

@[expose] public section

open TruthMines.Core.Automata
open Finset

open TruthMines.Core.Combinatorics.FiniteRelationCounting

open scoped Classical

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {R : Finset Q} {t : ℕ}

/-- An edge in the merge graph whose endpoints occur in a common image of `R`. -/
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

/-- All but a controlled number of the reachable edges inject into ordered
pairs of double fibers. -/
lemma reachable_upper
    {m f : Q → Q} {B : Finset Q} {P b h e : ℕ}
    (hsc : A.IsStronglyConnected) (hn : 0 < Fintype.card Q)
    (hb : 0 < b) (herr : 2*b^2*e ≤ Fintype.card Q) (hsmall : 5*e < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) (hR : R.Nonempty)
    (hm : Function.Involutive m) (hf : ∀ x y, f x = f y → y = x ∨ y = m x)
    (hB : ∀ x, m x ≠ x → f x ∈ B)
    (hs : ∀ u : List α, u.length ≤ 2*P →
      Sparse (A.AreMergedWithin (t+P)) m e (A.image R u)) :
    #(Rel.interedges (Reachable A R t) univ univ) ≤ B.card^2 +
      (6*e + 4*h + b^b*(3*e))*Fintype.card Q := by
  let G := Reachable A R t
  have gsymm : ∀ ⦃x y⦄, G x y → G y x := fun _ _ he => he.symm
  have hs' (x : Q) : ∃ X, x ∈ X ∧ Sparse G m e X := by
    obtain ⟨y, hy⟩ := hR
    obtain ⟨u, hu, he⟩ := A.exists_word_le_pred_card hsc y x
    have hle : Fintype.card Q ≤ b^b * Fintype.card Q :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
    refine ⟨_, A.mem_image.mpr ⟨y, hy, he⟩, (hs u (by omega)).mono ?_⟩
    exact fun _ _ hg => A.areMergedWithin_mono (Nat.le_add_right t P) hg.1
  have hu := projection_bound gsymm hm hf hB hs'
  have dsymm : ∀ ⦃x y⦄, complementary G m x y → complementary G m y x :=
    fun _ _ he => ⟨gsymm he.1, gsymm he.2⟩
  obtain ⟨C, hdeg, hd⟩ := exists_core dsymm (2*h)
  have hc : Core (A.AreMergedWithin t) m C e h := by
    refine ⟨hm, fun _ _ => A.areMergedWithin_symm, hsmall, fun x hx => ?_⟩
    refine (hdeg x hx).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hy, h₁, h₂⟩ := (mem_bipartiteAbove _).mp hy
    exact (mem_bipartiteAbove _).mpr ⟨hy, h₁.1, h₂.1⟩
  obtain ⟨J, U, hJ, hcover, hU⟩ := containers hn hb herr hsep hP hR hc hs
  have hcov (x y : Q) (he : G x y) : ∃ j ∈ J, x ∈ U j ∧ y ∈ U j := by
    obtain ⟨w, hx, hy⟩ := he.2
    obtain ⟨j, hj, hj'⟩ := hcover w
    exact ⟨j, hj, hj' hx, hj' hy⟩
  have hcore := (complementary_core_bound (fun _ _ he => he.1) hcov hU).trans
    (Nat.mul_le_mul_right _ hJ)
  apply hu.trans
  rw [add_assoc]
  apply Nat.add_le_add_left
  apply (Nat.add_le_add_left (hd.trans (Nat.add_le_add_right hcore _)) _).trans
  exact le_of_eq (by ring)

/-- If the short words have small corank, few edges are available along the
trajectory of a pair that has yet to meet. -/
theorem low_corank_bound [Nonempty Q] (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 3 ≤ Fintype.card Q)
    {T L P b h r : ℕ} (hT : NoTriple A T) (hL : 1 ≤ L)
    (ht : 2*L + Fintype.card Q + 3*P + t ≤ T)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + r)
    (hb : 0 < b) (herr : 4*b^2*r ≤ Fintype.card Q) (hsmall : 10*r < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    2*t ≤ A.maxCorankAtLength L ^ 2 +
      (12*r + 4*h + b^b*(6*r))*Fintype.card Q := by
  obtain ⟨v, hv, _, hc⟩ := A.exists_word_maxCorankAtLength hsync L
  obtain ⟨m, B, hm, hf, hB, hcard, hsub⟩ := pair_fibers (hT v (by omega))
  let R := A.image univ v
  change R.card + B.card = Fintype.card Q at hcard
  change R.card + _ = _ at hc
  have he : B.card = A.maxCorankAtLength L := by omega
  have hsize : B.card ≤ R.card := card_le_card hsub
  obtain ⟨x, hx⟩ := exists_doubled hsync hn hL hc
  have hxR : x ∈ R := hx.mem_image
  obtain ⟨y, hy, hne⟩ := exists_mem_ne (show 1 < R.card by omega) x
  have hl := reachable_lower (t := t) hsync hxR hy hne.symm (hT.no_third hx (by omega) hy)
  have hs := sparse_extensions hsc hT ht hslow hv hc hx hf
  have hu := reachable_upper hsc (by omega) hb
    (by rw [show 2*b^2*(2*r) = 4*b^2*r by ring]; exact herr)
    (by omega : 5*(2*r) < h) hsep hP ⟨x, hxR⟩ hm hf hB hs
  rw [he] at hu
  exact (hl.trans hu).trans (le_of_eq (by ring))

end TruthMines.Results.TripleRendezvous
