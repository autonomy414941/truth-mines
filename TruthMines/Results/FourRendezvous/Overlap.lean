module

public import TruthMines.Results.FourRendezvous.Labels

/-!
# Large overlaps of short translates force a single class

If any two translates meeting at a point have more than half the original
size in common, intersection is transitive. A return that loses few points
cannot make disjoint translates intersect. Labeling points by the resulting
classes and applying the linear obstruction leaves just one class.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open scoped Classical

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α}
  {R X Y : Finset Q} {v u : List α} {e B r : ℕ}

lemma loss_on_subset (hx : X ⊆ R) (he : R.card ≤ #(A.image R u) + e) :
    X.card ≤ #(A.image X u) + e := by
  have hh : A.image R u ⊆ A.image X u ∪ A.image (R \ X) u := by
    intro z hz
    obtain ⟨x, hxr, rfl⟩ := A.mem_image.mp hz
    by_cases h : x ∈ X
    · exact mem_union_left _ (A.mem_image.mpr ⟨x,h,rfl⟩)
    exact mem_union_right _ (A.mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hxr,h⟩,rfl⟩)
  have := (card_le_card hh).trans (card_union_le _ _)
  have := A.card_image_le (R \ X) u
  have := card_sdiff_add_card_eq_card hx
  omega

lemma overlap_loss (hx : X ⊆ R) (hy : Y ⊆ R) (he : R.card ≤ #(A.image R u) + e) :
    #(A.image X u ∩ A.image Y u) ≤ #(X ∩ Y) + e := by
  have hi : A.image (X ∪ Y) u = A.image X u ∪ A.image Y u := image_union X Y
  have h := loss_on_subset (union_subset hx hy) he
  rw [hi] at h
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter (A.image X u) (A.image Y u)
  have := A.card_image_le X u
  have := A.card_image_le Y u
  omega

/-- A word of length at most `B` mapping `R` into itself. -/
def Return (A : Automaton Q α) (R : Finset Q) (B : ℕ) (u : List α) : Prop :=
  u.length ≤ B ∧ A.image R u ⊆ R

lemma Return.mono (hu : Return A R B u) {B' : ℕ} (h : B ≤ B') : Return A R B' u :=
  ⟨hu.1.trans h, hu.2⟩

lemma Return.append (hu : Return A R B u) (hv : Return A R B v) :
    Return A R (2*B) (u ++ v) := by
  refine ⟨by rw [List.length_append]; have := hu.1; have := hv.1; omega, ?_⟩
  rw [A.image_append]
  exact (A.image_subset_image hu.2 v).trans hv.2

lemma Return.subset (hu : Return A R B u) (hx : X ⊆ R) : A.image X u ⊆ R :=
  (A.image_subset_image hx u).trans hu.2

variable [Fintype Q]

lemma has_return (hsc : A.IsStronglyConnected) (hB : Fintype.card Q + 1 + v.length ≤ B)
    (x : Q) {y : Q} (hy : y ∈ A.image univ v) :
    ∃ w, Return A (A.image univ v) B w ∧ A.eval x w = y := by
  obtain ⟨z, _, rfl⟩ := A.mem_image.mp hy
  obtain ⟨u, hu, he⟩ := A.exists_word_le_pred_card hsc x z
  exact ⟨u ++ v, ⟨by rw [List.length_append]; omega,
    (A.image_subset_image (subset_univ _) _).trans (A.image_univ_append_subset _ _)⟩,
    by rw [A.eval_append, he]⟩

/-- Implication used for both sides of a rectangle. -/
lemma common_class (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hR : R = A.image univ v) (hB : Fintype.card Q + 1 + v.length ≤ B)
    (hx : X ⊆ R) (hne : X.Nonempty)
    (hsize : 2*r < X.card) (her : e ≤ r)
    (hloss : ∀ u, Return A R B u → R.card ≤ #(A.image R u) + e)
    (hover : ∀ u, Return A R (2*B) u → ∀ w, Return A R (2*B) w →
      (A.image X u ∩ A.image X w).Nonempty →
        X.card ≤ #(A.image X u ∩ A.image X w) + r) :
    ∀ u, Return A R B u → X.card ≤ #(X ∩ A.image X u) + r := by
  let F := fun w => A.image X w
  let meet := fun w w' => (F w ∩ F w').Nonempty
  have sym {u w : List α} : meet u w → meet w u := by
    simp only [meet, inter_comm]
    exact id
  have tr {u w s : List α} (hu : Return A R (2*B) u) (hw : Return A R (2*B) w)
      (hs : Return A R (2*B) s) (h : meet u w) (h' : meet w s) : meet u s := by
    have hc := hover u hu w hw h
    have hc' := hover w hw s hs h'
    have hcard := card_union_add_card_inter (F u ∩ F w) (F w ∩ F s)
    have hle := card_le_card (show (F u ∩ F w) ∪ (F w ∩ F s) ⊆ F w from
      union_subset inter_subset_right inter_subset_left)
    have hsize' : #(F w) ≤ X.card := A.card_image_le _ _
    have hsub : (F u ∩ F w) ∩ (F w ∩ F s) ⊆ F u ∩ F s :=
      inter_subset_inter inter_subset_left inter_subset_right
    apply Nonempty.mono hsub
    rw [← card_pos]
    unfold F at *
    omega
  have wide {u} (hu : Return A R B u) := hu.mono (show B ≤ 2*B by omega)
  let g (x : Q) : Set (List α) :=
    {u | Return A R (2*B) u ∧ ∃ w, Return A R (2*B) w ∧ x ∈ F w ∧ meet u w}
  have eq {x y : Q} {u w : List α} (hu : Return A R (2*B) u) (hw : Return A R (2*B) w)
      (hxu : x ∈ F u) (hyw : y ∈ F w) : g x = g y ↔ meet u w := by
    constructor
    · intro he
      have hh : u ∈ g x := ⟨hu,u,hu,hxu,⟨x,mem_inter.mpr ⟨hxu,hxu⟩⟩⟩
      rw [he] at hh
      obtain ⟨_, s, hs, hys, h⟩ := hh
      exact tr hu hs hw h ⟨y,mem_inter.mpr ⟨hys,hyw⟩⟩
    · intro h
      ext a
      constructor
      · rintro ⟨ha,s,hs,hxs,has⟩
        exact ⟨ha,w,hw,hyw,tr ha hu hw (tr ha hs hu has ⟨x,mem_inter.mpr ⟨hxs,hxu⟩⟩) h⟩
      · rintro ⟨ha,s,hs,hys,has⟩
        exact ⟨ha,u,hu,hxu,tr ha hw hu (tr ha hs hw has ⟨y,mem_inter.mpr ⟨hys,hyw⟩⟩) (sym h)⟩
  obtain ⟨a, ha⟩ := hne
  have cover (x : Q) (h : x ∈ R) : ∃ w, Return A R B w ∧ x ∈ F w := by
    obtain ⟨w, hw, he⟩ := has_return hsc hB a (hR ▸ h : x ∈ A.image univ v)
    exact ⟨w, by rwa [hR], A.mem_image.mpr ⟨a,ha,he⟩⟩
  have hall : ∀ x ∈ R, ∀ y ∈ R, g x = g y := by
    apply (show (∀ x ∈ A.image univ v, ∀ y ∈ A.image univ v, g x = g y) →
        ∀ x ∈ R, ∀ y ∈ R, g x = g y by rw [hR]; exact id)
    apply unique_label hsync g
    intro u hu x hx' y hy' he
    have hf : Return A R B (u ++ v) :=
      ⟨by rw [List.length_append]; omega, (A.image_subset_image (subset_univ _) _).trans
        ((A.image_univ_append_subset _ _).trans (by rw [hR]))⟩
    obtain ⟨s, hs, hxs⟩ := cover x (by rwa [hR])
    obtain ⟨t, ht, hyt⟩ := cover y (by rwa [hR])
    have push {z : Q} {w : List α} (hz : z ∈ F w) : A.eval z (u ++ v) ∈ F (w ++ (u ++ v)) := by
      unfold F
      rw [A.image_append]
      exact A.mem_image.mpr ⟨z,hz,rfl⟩
    have hov := hover _ (hs.append hf) _ (ht.append hf)
      ((eq (hs.append hf) (ht.append hf) (push hxs) (push hyt)).mp he)
    rw [A.image_append, A.image_append X t] at hov
    have hl := overlap_loss (hs.subset hx) (ht.subset hx) (hloss _ hf)
    apply (eq (wide hs) (wide ht) hxs hyt).mpr
    change (A.image X s ∩ A.image X t).Nonempty
    rw [← card_pos]
    omega
  intro u hu
  have hnil : Return A R (2*B) [] := ⟨by simp, by simp⟩
  have hmem : A.eval a u ∈ F u := A.mem_image.mpr ⟨a,ha,rfl⟩
  have he := hall a (hx ha) (A.eval a u) (hu.subset hx hmem)
  have hm := (eq hnil (wide hu) (by simpa [F] using ha) hmem).mp he
  simpa using hover _ hnil u (wide hu) hm

end TruthMines.Results.FourRendezvous
