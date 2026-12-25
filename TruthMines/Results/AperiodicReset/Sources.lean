module

public import TruthMines.Results.AperiodicReset.Orientation

/-!
# Compressing an image with no isolated vertices

A source in an image lifts to a source before the word, by taking a
minimum-height point of its fiber. Steering any source to a global
maximum excludes it as such a lift unless the new image is a singleton.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset.Orientation

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {G : Orientation A}
    {S : Finset Q}

/-- Any nontrivial word image has no isolated vertices. -/
def Linked (G : Orientation A) (S : Finset Q) : Prop :=
  ∀ (w : List α), 1 < #(A.image S w) → ∀ x ∈ A.image S w,
    ∃ y ∈ A.image S w, G.edge x y ∨ G.edge y x

lemma Linked.image (h : G.Linked S) (w : List α) : G.Linked (A.image S w) := by
  intro u
  rw [← A.image_append]
  exact h _

noncomputable def sources (G : Orientation A) (S : Finset Q) :=
  open Classical in
  S.filter fun x => ∀ y ∈ S, ¬ G.edge y x

omit [DecidableEq Q] in
lemma source_iff {x : Q} : x ∈ G.sources S ↔ x ∈ S ∧ ∀ y ∈ S, ¬ G.edge y x := by
  classical
  exact mem_filter

omit [DecidableEq Q] in
private lemma nonempty (G : Orientation A) (hS : S.Nonempty) : (G.sources S).Nonempty := by
  obtain ⟨x,hx,hl⟩ := exists_min_image S G.height hS
  exact ⟨x,source_iff.mpr ⟨hx,fun y hy he => not_lt_of_ge (hl _ hy) (G.up he)⟩⟩

private lemma lift_source {w : List α} {x : Q} (hx : x ∈ G.sources (A.image S w)) :
    x ∈ A.image (G.sources S) w := by
  have hh := source_iff.mp hx
  obtain ⟨y,hy,hy'⟩ := A.mem_image.mp hh.1
  let T := S.filter fun p => A.eval p w = x
  obtain ⟨z,hz,hmin⟩ := exists_min_image T G.height ⟨y,mem_filter.mpr ⟨hy,hy'⟩⟩
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  refine A.mem_image.mpr ⟨z,source_iff.mpr ⟨hz,?_⟩,hz'⟩
  intro u hu he
  rcases G.stable he w with h|h
  · exact not_lt_of_ge (hmin _ (mem_filter.mpr ⟨hu,h.trans hz'⟩)) (G.up he)
  exact hh.2 _ (A.mem_image.mpr ⟨u,hu,rfl⟩) (hz' ▸ h)

variable [Fintype Q]

private lemma shrink (hc : A.IsStronglyConnected) (h : G.Linked S) (hs : 1 < #S) :
    ∃ w : List α, w.length + #(G.sources S) ≤ Fintype.card Q ∧
      (#(A.image S w) ≤ 1 ∨ #(G.sources (A.image S w)) < #(G.sources S)) := by
  obtain ⟨x,hx⟩ := nonempty G (card_pos.mp (by omega : 0 < #S))
  have : Nonempty Q := ⟨x⟩
  obtain ⟨z,_,hz⟩ := exists_max_image univ G.height univ_nonempty
  obtain ⟨w,hw,hz'⟩ := A.steer z (G.sources S) ⟨x,hx,hc x z⟩
  refine ⟨w,hw,?_⟩
  rcases le_or_gt #(A.image S w) 1 with ht|ht
  · exact .inl ht
  right
  apply lt_of_lt_of_le _ (A.card_image_le (G.sources S) w)
  apply card_lt_card
  apply (ssubset_iff_of_subset (fun _ hx => lift_source hx)).mpr
  refine ⟨z,hz',?_⟩
  intro hn
  obtain ⟨hm,hno⟩ := source_iff.mp hn
  obtain ⟨y,hy,he|he⟩ := h w ht z hm
  · exact not_lt_of_ge (hz _ (mem_univ y)) (G.up he)
  exact hno _ hy he

private lemma sum_step (n i j a b : ℕ) (hin : i ≤ n) (hj : j < i) (ha : a+i ≤ n)
    (hb : 2*b + j*(j+1) ≤ 2*n*j) :
    2*(a+b)+i*(i+1) ≤ 2*n*i := by
  have hz : (i-(j+1))*(i+j) ≤ (i-(j+1))*(2*n) :=
    Nat.mul_le_mul_left _ (by omega)
  have eq : i-(j+1) + (j+1) = i := by omega
  nlinarith

lemma compress (hc : A.IsStronglyConnected) {S : Finset Q} (h : G.Linked S) :
    ∃ w : List α, #(A.image S w) ≤ 1 ∧
      2*w.length + #(G.sources S)*(#(G.sources S)+1) ≤ 2*Fintype.card Q*#(G.sources S) := by
  have hin := card_le_univ (G.sources S)
  rcases le_or_gt #S 1 with hs|hs
  · refine ⟨[],by simpa using hs,?_⟩
    rw [List.length_nil]
    by_cases hz : #(G.sources S) = 0
    · simp [hz]
    have hh : #(G.sources S)+1 ≤ 2*Fintype.card Q := by omega
    nlinarith [Nat.mul_le_mul_right #(G.sources S) hh]
  obtain ⟨w,hw,ht|ht⟩ := shrink hc h hs
  · have hp := card_pos.mpr (nonempty G (card_pos.mp (by omega : 0 < #S)))
    exact ⟨w,ht,by simpa using sum_step _ _ 0 _ 0 hin hp hw (by simp)⟩
  obtain ⟨v,hv,hl⟩ := compress hc (h.image w)
  exact ⟨w++v,by rw [A.image_append]; exact hv,by
    rw [List.length_append]; exact sum_step _ _ _ _ _ hin ht hw hl⟩
termination_by #(G.sources S)

end TruthMines.Results.AperiodicReset.Orientation
