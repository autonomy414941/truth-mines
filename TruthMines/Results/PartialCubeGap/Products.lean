module

public import TruthMines.Results.CubeJoin.Compression
public import TruthMines.Results.PartialCubeGap.Paths

/-!
# Products of partial cubes

A Cartesian product keeps shortest paths and adds VC dimensions.
We keep the empty row and require every coordinate to vary so all
coordinates of the isometric embedding are used.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset CubeJoin

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

structure Input (C : Finset (Finset X)) (d : ℕ) : Prop where
  zero : ∅ ∈ C
  live : ∀ i, ∃ x ∈ C, i ∈ x
  steps : Steps C
  rank : C.vcDim = d

variable [Fintype X] [Fintype Y] {A : Finset (Finset X)} {B : Finset (Finset Y)}

def join (A : Finset (Finset X)) (B : Finset (Finset Y)) : Finset (Finset (X ⊕ Y)) :=
  univ.filter fun t => t.toLeft ∈ A ∧ t.toRight ∈ B

@[simp] theorem mem_join {t : Finset (X ⊕ Y)} :
    t ∈ join A B ↔ t.toLeft ∈ A ∧ t.toRight ∈ B := by simp [join]

theorem pair_mem {x : Finset X} {y : Finset Y} (hx : x ∈ A) (hy : y ∈ B) :
    x.disjSum y ∈ join A B := by
  rw [mem_join,toLeft_disjSum,toRight_disjSum]
  exact ⟨hx,hy⟩

private theorem left_move {x x' : Finset X} {y y' : Finset Y}
    (hy : y ∈ B) (h : Move A x x') :
    Move (join A B) (x.disjSum y) (x'.disjSum y') := by
  rcases h with ⟨i,hi,hn,hu⟩ | ⟨i,hi,hn,hu⟩
  · refine .inl ⟨.inl i,inl_mem_disjSum.mpr hi, fun he => hn (inl_mem_disjSum.mp he),?_⟩
    rw [show (x.disjSum y).erase (.inl i) = (x.erase i).disjSum y by ext (a|a) <;> simp]
    simp [hu,hy]
  refine .inr ⟨.inl i,inl_mem_disjSum.mpr hi, fun he => hn (inl_mem_disjSum.mp he),?_⟩
  rw [show insert (.inl i) (x.disjSum y) = (insert i x).disjSum y by ext (a|a) <;> simp]
  simp [hu,hy]

private theorem right_move {x x' : Finset X} {y y' : Finset Y}
    (hx : x ∈ A) (h : Move B y y') :
    Move (join A B) (x.disjSum y) (x'.disjSum y') := by
  rcases h with ⟨i,hi,hn,hu⟩ | ⟨i,hi,hn,hu⟩
  · refine .inl ⟨.inr i,inr_mem_disjSum.mpr hi, fun he => hn (inr_mem_disjSum.mp he),?_⟩
    rw [show (x.disjSum y).erase (.inr i) = x.disjSum (y.erase i) by ext (a|a) <;> simp]
    simp [hu,hx]
  refine .inr ⟨.inr i,inr_mem_disjSum.mpr hi, fun he => hn (inr_mem_disjSum.mp he),?_⟩
  rw [show insert (.inr i) (x.disjSum y) = x.disjSum (insert i y) by ext (a|a) <;> simp]
  simp [hu,hx]

private theorem join_steps (ha : Steps A) (hb : Steps B) : Steps (join A B) := by
  intro u hu v hv hn
  obtain ⟨hu₁,hu₂⟩ := mem_join.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_join.mp hv
  rw [← toLeft_disjSum_toRight (u := u), ← toLeft_disjSum_toRight (u := v)]
  by_cases h : u.toLeft = v.toLeft
  · apply right_move hu₁
    exact hb _ hu₂ _ hv₂ fun he => hn (by
      simpa only [toLeft_disjSum_toRight] using disjSum_inj.mpr ⟨h,he⟩)
  exact left_move hu₂ (ha _ hu₁ _ hv₁ h)

private theorem join_rank (ha : ∅ ∈ A) (hb : ∅ ∈ B) :
    (join A B).vcDim = A.vcDim + B.vcDim := by
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    have h := mem_shatterer.mp hs
    have h₁ : A.Shatters s.toLeft := by
      intro t ht
      obtain ⟨u,hu,he⟩ := h (disjSum_subset.mpr ⟨ht,empty_subset _⟩)
      rw [split_trace,disjSum_inj] at he
      exact ⟨_,(mem_join.mp hu).1,he.1⟩
    have h₂ : B.Shatters s.toRight := by
      intro t ht
      obtain ⟨u,hu,he⟩ := h (disjSum_subset.mpr ⟨empty_subset _,ht⟩)
      rw [split_trace,disjSum_inj] at he
      exact ⟨_,(mem_join.mp hu).2,he.2⟩
    rw [← card_toLeft_add_card_toRight]
    exact Nat.add_le_add h₁.card_le_vcDim h₂.card_le_vcDim
  obtain ⟨s,hs,es⟩ := A.shatterer.exists_mem_eq_sup
    ⟨∅,mem_shatterer.mpr (shatters_empty.mpr ⟨_,ha⟩)⟩ card
  obtain ⟨t,ht,et⟩ := B.shatterer.exists_mem_eq_sup
    ⟨∅,mem_shatterer.mpr (shatters_empty.mpr ⟨_,hb⟩)⟩ card
  have hh : (join A B).Shatters (s.disjSum t) := by
    intro w hw
    obtain ⟨x,hx,he⟩ := mem_shatterer.mp hs (show w.toLeft ⊆ s from
      by simpa using toLeft_subset_toLeft hw)
    obtain ⟨y,hy,hg⟩ := mem_shatterer.mp ht (show w.toRight ⊆ t from
      by simpa using toRight_subset_toRight hw)
    exact ⟨x.disjSum y,by simp [hx,hy], by rw [split_trace]; simp [he,hg,toLeft_disjSum_toRight]⟩
  simpa only [card_disjSum, vcDim, es, et] using hh.card_le_vcDim

theorem Input.join_input {d k : ℕ} (ha : Input A d) (hb : Input B k) :
    Input (join A B) (d + k) := by
  refine ⟨by simpa only [empty_disjSum, map_empty] using pair_mem ha.zero hb.zero, ?_, join_steps ha.steps hb.steps,
    by rw [join_rank ha.zero hb.zero, ha.rank, hb.rank]⟩
  rintro (i|i)
  · obtain ⟨x,hx,hi⟩ := ha.live i
    exact ⟨x.disjSum ∅,pair_mem hx hb.zero, inl_mem_disjSum.mpr hi⟩
  obtain ⟨y,hy,hi⟩ := hb.live i
  exact ⟨disjSum ∅ y,pair_mem ha.zero hy, inr_mem_disjSum.mpr hi⟩

end TruthMines.Results.PartialCubeGap
