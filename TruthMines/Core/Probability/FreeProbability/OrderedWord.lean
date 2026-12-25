/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Cumulants
public import TruthMines.Core.Probability.FreeProbability.AdjacentContraction

/-! # Ordered products, scalar deletion and adjacent multiplication -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [LinearOrder α] {s : Finset α}

variable {A : Type*} [Ring A] [Algebra ℂ A]

private def before (s : Finset α) (a : α) := s.filter (·<a)
private def after (s : Finset α) (a : α) := s.filter (a<·)

private theorem sort_split_at (s : Finset α) (a : α) (ha : a∈s) :
    s.sort=(before s a).sort++a::(after s a).sort := by
  let l := (before s a).sort
  let r := (after s a).sort
  have hL : l.Pairwise (·<·) := (Finset.sortedLT_sort _).pairwise
  have hR : r.Pairwise (·<·) := (Finset.sortedLT_sort _).pairwise
  have hl (x : α) (hx : x∈l) : x<a :=
    (mem_filter.mp ((Finset.mem_sort _).mp hx)).2
  have hr (x : α) (hx : x∈r) : a<x :=
    (mem_filter.mp ((Finset.mem_sort _).mp hx)).2
  have hp : (l++a::r).Pairwise (·<·) := by
    rw [List.pairwise_append,List.pairwise_cons]
    refine ⟨hL,⟨hr,hR⟩,?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with e|e
    · rw [e]; exact hl x hx
    · exact (hl x hx).trans (hr y e)
  have hset : (l++a::r).toFinset=s := by
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,l,r,before,after,Finset.mem_sort,mem_filter]
    constructor
    · rintro (h|rfl|h)
      · exact h.1
      · exact ha
      · exact h.1
    · intro h
      rcases lt_trichotomy x a with hx|hx|hx
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr ⟨h,hx⟩)
  have he := (List.toFinset_sort (r := (·≤·)) (hp.imp (fun h => ne_of_lt h))).2
    (hp.imp (fun h => le_of_lt h))
  simpa only [hset] using he

private theorem sort_erase_split (s : Finset α) (a : α) :
    (s.erase a).sort=(before s a).sort++(after s a).sort := by
  let l := (before s a).sort
  let r := (after s a).sort
  have hL : l.Pairwise (·<·) := (Finset.sortedLT_sort _).pairwise
  have hR : r.Pairwise (·<·) := (Finset.sortedLT_sort _).pairwise
  have hp : (l++r).Pairwise (·<·) := by
    rw [List.pairwise_append]
    refine ⟨hL,hR,?_⟩
    intro x hx y hy
    exact ((mem_filter.mp ((Finset.mem_sort _).mp hx)).2 : x<a).trans
      ((mem_filter.mp ((Finset.mem_sort _).mp hy)).2 : a<y)
  have hset : (l++r).toFinset=s.erase a := by
    ext x
    simp only [List.mem_toFinset,List.mem_append,l,r,before,after,Finset.mem_sort,mem_filter,mem_erase]
    constructor
    · rintro (h|h)
      · exact ⟨h.2.ne,h.1⟩
      · exact ⟨h.2.ne.symm,h.1⟩
    · rintro ⟨hne,hm⟩
      rcases lt_or_gt_of_ne hne with hl|hr
      · exact Or.inl ⟨hm,hl⟩
      · exact Or.inr ⟨hm,hr⟩
  have he := (List.toFinset_sort (r := (·≤·)) (hp.imp (fun h => ne_of_lt h))).2
    (hp.imp (fun h => le_of_lt h))
  simpa only [hset] using he

theorem wordProd_congr {x y : α→A} (h : ∀ a∈s, x a=y a) : wordProd s x=wordProd s y := by
  unfold wordProd
  congr 1
  apply List.map_congr_left
  intro a ha
  exact h a ((Finset.mem_sort _).mp ha)

private theorem wordProd_split (s : Finset α) (x : α→A) (a : α) (ha : a∈s) :
    wordProd s x=wordProd (before s a) x*x a*wordProd (after s a) x := by
  unfold wordProd
  rw [sort_split_at s a ha,List.map_append,List.map_cons,List.prod_append,List.prod_cons,mul_assoc]

theorem wordProd_update (x : α→A) (a : α) (v : A) (ha : a∈s) :
    wordProd s (Function.update x a v)=wordProd (s.filter (·<a)) x*v*wordProd (s.filter (a<·)) x := by
  change _=wordProd (before s a) x*v*wordProd (after s a) x
  have hl : wordProd (before s a) (Function.update x a v)=wordProd (before s a) x :=
    wordProd_congr (fun y hy => Function.update_of_ne (mem_filter.mp hy).2.ne _ _)
  have hr : wordProd (after s a) (Function.update x a v)=wordProd (after s a) x :=
    wordProd_congr (fun y hy => Function.update_of_ne (mem_filter.mp hy).2.ne.symm _ _)
  rw [wordProd_split _ _ _ ha,Function.update_self,hl,hr]

theorem wordProd_erase_of_one (x : α→A) (a : α) (ha : a∈s) (h : x a=1) :
    wordProd s x=wordProd (s.erase a) x := by
  rw [wordProd_split _ _ _ ha,h,mul_one]
  unfold wordProd
  rw [sort_erase_split,List.map_append,List.prod_append]

theorem wordProd_adjacent_merge (x : α→A) {i j : α} (hij : adjacentIn s i j) :
    wordProd s x=wordProd (s.erase j) (Function.update x i (x i*x j)) := by
  have hj : j∈after s i := mem_filter.mpr ⟨hij.2.1,hij.2.2.1⟩
  have hmin : ∀ z∈(after s i).erase j, j≤z := by
    intro z hz
    have hz' := mem_filter.mp (mem_erase.mp hz).2
    exact (hij.2.2.2 z hz'.1).resolve_left (not_le_of_gt hz'.2)
  have hs : (after s i).sort=j::((after s i).erase j).sort := by
    rw [← insert_erase hj,Finset.sort_insert _ hmin (notMem_erase j _)]
    simp
  have hi : i∈s.erase j := mem_erase.mpr ⟨hij.2.2.1.ne,hij.1⟩
  rw [wordProd_split _ _ _ hij.1,wordProd_update x i (x i*x j) hi]
  change wordProd (before s i) x*x i*wordProd (after s i) x =
    wordProd (before (s.erase j) i) x*(x i*x j)*wordProd (after (s.erase j) i) x
  have hl : before (s.erase j) i=before s i := by
    ext z
    simp only [before,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨_,hs⟩,hh⟩; exact ⟨hs,hh⟩
    · rintro ⟨hs,hh⟩
      exact ⟨⟨(hh.trans hij.2.2.1).ne,hs⟩,hh⟩
  have hr : after (s.erase j) i=(after s i).erase j := by
    ext z
    simp [after,and_assoc,and_left_comm]
  rw [hl,hr]
  unfold wordProd
  rw [hs,List.map_cons,List.prod_cons]
  simp [mul_assoc]

end TruthMines.Core.Probability.FreeProbability
