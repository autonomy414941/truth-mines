module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Results.TripleRendezvous.Deficiency
public import TruthMines.Results.TripleRendezvous.Agreement

/-!
# Images of short words

Let a short word `v` have minimum rank at its time scale, with only a small
possible further loss of rank on a longer scale. Under the no-triple hypothesis
we can pair the inputs in every double fiber of `v`. The images of short
extensions of `v` then satisfy both conditions of `Sparse`.

For the degree bound we first steer a doubled output to a chosen input, then
replay the extended word. This makes any specified point of its image a doubled
output, at the cost of omitting only a few points of that image.
-/

@[expose] public section

open TruthMines.Core.Automata
open Finset


open scoped Classical

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Swap the two elements of each double fiber and fix all remaining elements. -/
lemma pair_fibers {f : Q → Q} (h : ∀ y, #{x | f x = y} ≤ 2) :
    ∃ (m : Q → Q) (B : Finset Q), Function.Involutive m ∧
      (∀ x y, f x = f y → y = x ∨ y = m x) ∧ (∀ x, m x ≠ x → f x ∈ B) ∧
      #(univ.image f) + B.card = Fintype.card Q ∧ B ⊆ univ.image f := by
  let F (y : Q) := univ.filter (fun x => f x = y)
  let R := univ.image f
  let B := R.filter fun y => (F y).card = 2
  have pair (x y : Q) (hne : y ≠ x) (hxy : f x = f y) : F (f x) = {x, y} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair hne.symm]; exact h _)
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [F]
    · rw [mem_singleton.mp hz]
      simp [F, hxy]
  have haveMate (x : Q) : ∃ z, f x = f z ∧ ∀ y, f x = f y → y = x ∨ y = z := by
    by_cases hz : ∃ z, z ≠ x ∧ f x = f z
    · obtain ⟨z, hne, he⟩ := hz
      refine ⟨z, he, fun y hy => ?_⟩
      have hy' : y ∈ F (f x) := mem_filter.mpr ⟨mem_univ _, hy.symm⟩
      simpa only [pair x z hne he, mem_insert, mem_singleton] using hy'
    · exact ⟨x, rfl, fun y hy => .inl (by_contra fun hn => hz ⟨y, hn, hy⟩)⟩
  choose m hm using haveMate
  refine ⟨m, B, ?_, fun x => (hm x).2, ?_, ?_, filter_subset _ _⟩
  · intro x
    rcases (hm (m x)).2 x (hm x).1.symm with he | he
    · exact (congrArg m he.symm).trans he.symm
    · exact he.symm
  · intro x hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩
    rw [pair x (m x) hx (hm x).1, card_pair hx.symm]
  · have total : ∑ y ∈ R, (F y).card = Fintype.card Q := by
      have hm' : ∀ x ∈ (univ : Finset Q), f x ∈ R :=
        fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
      simpa [F] using sum_fiberwise_of_maps_to hm' (fun _ => (1 : ℕ))
    have hsize (y : Q) (hy : y ∈ R) :
        (F y).card = 1 + (if (F y).card = 2 then 1 else 0) := by
      obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
      have hlo : 0 < (F y).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
      have hhi : (F y).card ≤ 2 := h y
      split <;> omega
    rw [sum_congr rfl hsize, sum_add_distrib, sum_boole] at total
    simpa [B, R] using total

lemma missed_bound {f m : Q → Q}
    (h : ∀ y, #{x | f x = y} ≤ 2)
    (hf : ∀ x y, f x = f y → y = x ∨ y = m x) (X : Finset Q) :
    #(missed m X) ≤ 2 * (#(univ.image f) - #(X.image f)) := by
  let F (y : Q) := univ.filter fun x => f x = y
  let D := univ.image f \ X.image f
  have hs : missed m X ⊆ D.biUnion F := by
    intro x hx
    obtain ⟨hn, hm⟩ := mem_missed.mp hx
    refine mem_biUnion.mpr ⟨f x, mem_sdiff.mpr ⟨mem_image_of_mem f (mem_univ _), ?_⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    intro hmem
    obtain ⟨y, hy, he⟩ := mem_image.mp hmem
    rcases hf x y he.symm with rfl | he'
    · exact hn hy
    · exact hm (he' ▸ hy)
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  have hd : D.card = #(univ.image f) - #(X.image f) :=
    card_sdiff_of_subset (image_subset_image (subset_univ _))
  simpa [hd, mul_comm] using sum_le_card_nsmul D (fun y => (F y).card) 2 (fun y _ => h y)

variable {A : Automaton Q α} {v : List α} {x : Q} {T : ℕ}

/-- If the maximum corank grows by only `r`, all the short extensions meet almost
every fiber, and all their vertices have small internal degree. -/
lemma sparse_extensions [Nonempty Q] (hsc : A.IsStronglyConnected)
    (h : NoTriple A T) {P t L r : ℕ} (ht : 2*L + Fintype.card Q + 3*P + t ≤ T)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + r)
    (hv : v.length ≤ L) (hc : #(A.image univ v) + A.maxCorankAtLength L = Fintype.card Q)
    (hx : Doubled A v x) {m : Q → Q}
    (hf : ∀ a b, A.eval a v = A.eval b v → b = a ∨ b = m a)
    (u : List α) (hu : u.length ≤ 2*P) :
    Sparse (A.AreMergedWithin (t+P)) m (2*r) (A.image (A.image univ v) u) := by
  let R := A.image univ v
  let X := A.image R u
  have hrank (w : List α) (hw : w.length ≤ 2*L + Fintype.card Q + 2*P) :
      R.card ≤ #(A.image univ w) + r := by
    have := (A.corank_le_maxCorankAtLength hw).trans hslow
    change R.card + _ = _ at hc
    omega
  constructor
  · refine (missed_bound (h v (by omega)) hf X).trans (Nat.mul_le_mul_left 2 ?_)
    change R.card - #(A.image X v) ≤ r
    have hret := hrank ((v ++ u) ++ v) (by simp only [List.length_append]; omega)
    rw [A.image_append, A.image_append] at hret
    exact Nat.sub_le_iff_le_add'.mpr hret
  · intro y hy
    obtain ⟨z, _, hzy⟩ := A.mem_image.mp (show y ∈ A.image univ (v ++ u) by
      rwa [A.image_append])
    obtain ⟨b, hb, hxb⟩ := A.exists_word_le_pred_card hsc x z
    let w := (v ++ b) ++ (v ++ u)
    have hw : w.length ≤ 2*L + Fintype.card Q + 2*P := by
      simp only [w, List.length_append]
      omega
    have hd : Doubled A w y := by
      have hd' := (hx.append b).append (v ++ u)
      rwa [hxb, hzy] at hd'
    have hsub : bipartiteAbove (A.AreMergedWithin (t+P)) X y ⊆ X \ A.image univ w := by
      intro q hq
      obtain ⟨hq, he⟩ := (mem_bipartiteAbove _).mp hq
      exact mem_sdiff.mpr ⟨hq, fun hq' => h.no_third hd (by omega) hq' he⟩
    have hwX : A.image univ w ⊆ X := by
      have hi := A.image_univ_append_subset (v ++ b) (v ++ u)
      rwa [A.image_append univ v u] at hi
    apply (card_le_card hsub).trans
    rw [card_sdiff_of_subset hwX]
    have hX : X.card ≤ R.card := A.card_image_le R u
    have := hrank w hw
    omega

end TruthMines.Results.TripleRendezvous
