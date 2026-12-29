module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.CompressWithAnother.PairCount
public import TruthMines.Core.Automata.MergeGraph

/-!
# Transporting closures under a letter

The threshold in the closure rule counts *preimages* in a fixed set `R`.
This is the rule in §6 of [Gu](https://doi.org/10.5281/zenodo.25196201),
with an extra time allowance of `P` for the originating word. Thus all the
short images are available for comparison even at the initial step.
-/

@[expose] public section

open TruthMines.Core.Automata Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)
  (R : Finset Q) (t P k i : ℕ)

/-- Adjoin a state if at least `k` points of `R` are carried into `W` by
a common short word and their images all stay separate from the state. -/
def ClosedAt (W : Finset Q) : Prop :=
  ∀ (y : Q) (w : List α), w.length ≤ P+i → ∀ B ⊆ R, k ≤ B.card →
    A.image B w ⊆ W → (∀ z ∈ A.image B w, ∀ u : List α, u.length ≤ t+(P-i) →
      A.eval y u ≠ A.eval z u) → y ∈ W

/-- The least set containing `X` and closed under the rule at step `i`. -/
noncomputable def hull (X : Finset Q) : Finset Q :=
  univ.filter fun y => ∀ W, X ⊆ W → ClosedAt A R t P k i W → y ∈ W

variable {A R t P k i} {X Y W : Finset Q} {w : List α} {e h : ℕ}

private lemma mem_hull {x : Q} : x ∈ hull A R t P k i X ↔
    ∀ W, X ⊆ W → ClosedAt A R t P k i W → x ∈ W := by simp [hull]

lemma subset_hull : X ⊆ hull A R t P k i X :=
  fun _ hx => mem_hull.mpr fun _ h _ => h hx

private lemma hull_closed : ClosedAt A R t P k i (hull A R t P k i X) := by
  intro y w hw B hB hb hs he
  refine mem_hull.mpr fun W hX hc => hc y w hw B hB hb ?_ he
  exact fun z hz => mem_hull.mp (hs hz) W hX hc

omit [Fintype Q] in
private lemma closed_prev (hc : ClosedAt A R t P k (i+1) W) : ClosedAt A R t P k i W :=
  fun y w hw B hB hb hs he =>
    hc y w (by omega) B hB hb hs (fun z hz u hu => he z hz u (by omega))

lemma hull_step : hull A R t P k i X ⊆ hull A R t P k (i+1) X :=
  fun _ hx => mem_hull.mp hx _ subset_hull (closed_prev hull_closed)

lemma hull_eq_step (he : hull A R t P k i X = hull A R t P k i Y) :
    hull A R t P k (i+1) X = hull A R t P k (i+1) Y := by
  have hx : X ⊆ hull A R t P k (i+1) Y :=
    (show X ⊆ hull A R t P k i Y by rw [← he]; exact subset_hull).trans hull_step
  have hy : Y ⊆ hull A R t P k (i+1) X :=
    (show Y ⊆ hull A R t P k i X by rw [he]; exact subset_hull).trans hull_step
  exact Subset.antisymm (fun _ hz => mem_hull.mp hz _ hx hull_closed)
    (fun _ hz => mem_hull.mp hz _ hy hull_closed)

lemma hull_letter (hi : i < P) (a : α) :
    A.image (hull A R t P k i X) [a] ⊆ hull A R t P k (i+1) (A.image X [a]) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := A.mem_image.mp hz
  let U := hull A R t P k (i+1) (A.image X [a])
  have hs : X ⊆ A.preimage U [a] :=
    fun p hp => A.mem_preimage.mpr (subset_hull (A.mem_image.mpr ⟨p,hp,rfl⟩))
  apply A.mem_preimage.mp
  apply mem_hull.mp hx _ hs
  intro y w hw B hB hb him he
  apply A.mem_preimage.mpr
  apply hull_closed (A.eval y [a]) (w ++ [a]) (by simp; omega) B hB hb
  · rw [A.image_append]
    intro p hp
    obtain ⟨b, hb', rfl⟩ := A.mem_image.mp hp
    exact A.mem_preimage.mp (him hb')
  · rw [A.image_append]
    intro p hp u hu
    obtain ⟨b, hb', rfl⟩ := A.mem_image.mp hp
    exact he b hb' (a :: u) (by simp; omega)

omit [Fintype Q] in
private lemma loss_le {B : Finset Q} (hb : B ⊆ R)
    (he : R.card ≤ #(A.image R w) + e) : B.card ≤ #(A.image B w) + e := by
  have hs : A.image R w ⊆ A.image B w ∪ A.image (R \ B) w := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := A.mem_image.mp hx
    by_cases h : p ∈ B
    · exact mem_union_left _ (A.mem_image.mpr ⟨p,h,rfl⟩)
    exact mem_union_right _ (A.mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,h⟩,rfl⟩)
  have := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (A.card_image_le (R \ B) w) _))
  have := card_sdiff_add_card_eq_card hb
  omega

lemma hull_generated (hi : i ≤ P)
    (hloss : ∀ u : List α, u.length ≤ 2*P → R.card ≤ #(A.image R u) + e) :
    Generated (A.AreMergedWithin t) (k-e) X (hull A R t P k i X) := by
  intro W hX hc x hx
  apply mem_hull.mp hx W hX
  intro y w hw B hB hb him he
  have hcard := loss_le hB (hloss w (by omega))
  apply hc
  have hsub : A.image B w ⊆ W \ bipartiteAbove (A.AreMergedWithin t) W y := by
    intro z hz
    refine mem_sdiff.mpr ⟨him hz, fun h => ?_⟩
    obtain ⟨_, _, u, hu, heq⟩ := (mem_bipartiteAbove _).mp h
    exact he z hz u (by omega) heq
  exact (show k-e ≤ #(A.image B w) by omega).trans (card_le_card hsub)

private lemma ClosedAt.adjoin (hc : ClosedAt A R t P k i W)
    (hw : w.length ≤ P) {Z : Finset Q} (hz : Z ⊆ A.image R w) (hs : Z ⊆ W)
    {y : Q} (hsize : k + #(bipartiteAbove (A.AreMergedWithin (t+P)) Z y) ≤ Z.card) :
    y ∈ W := by
  by_contra hy
  let M := Z \ bipartiteAbove (A.AreMergedWithin (t+P)) Z y
  let B := R ∩ A.preimage M w
  have he : A.image B w = M := by
    apply Subset.antisymm
    · intro z hz'
      obtain ⟨p, hp, rfl⟩ := A.mem_image.mp hz'
      exact A.mem_preimage.mp (mem_inter.mp hp).2
    · intro z hz'
      obtain ⟨p, hp, rfl⟩ := A.mem_image.mp (hz (mem_sdiff.mp hz').1)
      exact A.mem_image.mpr ⟨p, mem_inter.mpr ⟨hp, A.mem_preimage.mpr hz'⟩, rfl⟩
  have hcard : k ≤ B.card := by
    apply le_trans _ (A.card_image_le B w)
    rw [he]
    unfold M
    rw [card_sdiff_of_subset (show bipartiteAbove (A.AreMergedWithin (t+P)) Z y ⊆ Z from filter_subset _ _)]
    omega
  apply hy
  apply hc y w (by omega) B inter_subset_left hcard
  · rw [he]
    exact sdiff_subset.trans hs
  · rw [he]
    intro z hz' u hu heq
    obtain ⟨hzZ, hn⟩ := mem_sdiff.mp hz'
    exact hn ((mem_bipartiteAbove _).mpr ⟨hzZ, fun h => hy (h ▸ hs hzZ), u, by omega, heq⟩)

/-- Fewer than `h²` fast cross pairs leave fewer than `h` exceptional
vertices. Adjoin all ordinary vertices first, then use these new vertices
and internal sparsity to include the exceptional ones. -/
private lemma include_image {u v : List α}
    (hu : u.length ≤ P) (hv : v.length ≤ P)
    (hu' : R.card ≤ #(A.image R u) + e) (hv' : R.card ≤ #(A.image R v) + e)
    (hd : ∀ x ∈ A.image R u, #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R u) x) ≤ e)
    (hcross : #(Rel.interedges (A.AreMergedWithin (t+P)) (A.image R u) (A.image R v)) < h^2)
    (hc : ClosedAt A R t P (R.card - (h+2*e)) i W) (hs : A.image R v ⊆ W) :
    A.image R u ⊆ W := by
  let E := A.AreMergedWithin (t+P)
  let X := A.image R u
  let Y := A.image R v
  let D := X.filter fun x => h ≤ #(bipartiteAbove E Y x)
  have hD : D ⊆ X := filter_subset _ _
  have hcount : D.card < h := by
    have hh := count_ge_of_degree (E := E) (Y := Y) (h := h) hD
      (fun x hx => (mem_filter.mp hx).2)
    by_contra! hle
    exact hcross.not_ge ((show h^2 ≤ D.card * h by rw [sq]; exact Nat.mul_le_mul_right _ hle).trans hh)
  have hfirst : X \ D ⊆ W := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    have hlt : #(bipartiteAbove E Y x) < h :=
      lt_of_not_ge fun hge => hx' (mem_filter.mpr ⟨hx, hge⟩)
    apply hc.adjoin hv (Subset.refl _) hs
    change R.card - (h + 2*e) + #(bipartiteAbove E Y x) ≤ Y.card
    change R.card ≤ Y.card + e at hv'
    have hle : #(bipartiteAbove E Y x) ≤ Y.card := card_filter_le _ _
    omega
  intro x hx
  have hle : bipartiteAbove E (X \ D) x ⊆ bipartiteAbove E X x := by
    intro z hz
    obtain ⟨hz, he⟩ := (mem_bipartiteAbove _).mp hz
    exact (mem_bipartiteAbove _).mpr ⟨sdiff_subset hz, he⟩
  have hcnt := (card_le_card hle).trans (hd x hx)
  apply hc.adjoin hu sdiff_subset hfirst
  change R.card - (h+2*e) + #(bipartiteAbove E (X \ D) x) ≤ #(X \ D)
  have hbound : #(bipartiteAbove E (X \ D) x) ≤ #(X \ D) := card_filter_le _ _
  change R.card ≤ X.card + e at hu'
  have := card_sdiff_add_card_eq_card hD
  omega

lemma hull_eq_of_cross {u v : List α}
    (hu : u.length ≤ P) (hv : v.length ≤ P)
    (hloss : ∀ w : List α, w.length ≤ 2*P → R.card ≤ #(A.image R w) + e)
    (hd : ∀ w : List α, w.length ≤ P → ∀ x ∈ A.image R w,
      #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R w) x) ≤ e)
    (hcross : #(Rel.interedges (A.AreMergedWithin (t+P)) (A.image R u) (A.image R v)) < h^2) :
    hull A R t P (R.card - (h+2*e)) i (A.image R u) =
    hull A R t P (R.card - (h+2*e)) i (A.image R v) := by
  have h₁ := hloss u (by omega)
  have h₂ := hloss v (by omega)
  have : Std.Symm (A.AreMergedWithin (t+P)) := ⟨fun _ _ => A.areMergedWithin_symm⟩
  have hsymm := Rel.card_interedges_comm (r := A.AreMergedWithin (t+P))
    (A.image R v) (A.image R u)
  apply Subset.antisymm
  · intro x hx
    exact mem_hull.mp hx _
      (include_image hu hv h₁ h₂ (hd u hu) hcross hull_closed subset_hull) hull_closed
  · intro x hx
    exact mem_hull.mp hx _
      (include_image hv hu h₂ h₁ (hd v hv) (hsymm.trans_lt hcross) hull_closed subset_hull)
      hull_closed

end TruthMines.Results.CompressWithAnother
