module

public import TruthMines.Results.RecoveringLower.Patterns

/-!
# Decoding from either polarity on an edge-free set
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

abbrev Site (k t : ℕ) := Fin k ⊕ Fin k ⊕ Fin t

variable {k t : ℕ}

def read (x : Word k t) : Site k t → Bool
  | .inl i => x.1 i
  | .inr (.inl i) => !x.1 i
  | .inr (.inr i) => x.2 i

def Agree (b : Bool) (x y r s : Word k t) : Prop :=
  ∀ i, same b (read x i) (read y i) (read r i) (read s i)

variable {S : Finset (Word k t)} {x y r s : Word k t} {b : Bool}

private theorem both (h : Agree b x y r s) (i : Fin k) (c : Bool) :
    same c (x.1 i) (y.1 i) (r.1 i) (s.1 i) := by
  by_cases hc : c = b
  · subst c
    exact h (.inl i)
  have he := h (.inr (.inl i))
  cases b <;> cases c <;> simp_all [read,same]

private theorem cancel_bit (a b c d : Bool) (h : same b a c a d) : a = b ∨ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [same]

private theorem equal_front (h : Agree b x y x r) : y.1 = r.1 := by
  funext i
  have hh := cancel_bit _ _ _ _ (both h i (!x.1 i))
  simpa using hh

private theorem far (hf : ∀ e ∈ forbidden k t, ¬ e ⊆ S) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (he : x.1 = y.1) : cutoff t ≤ (dist x.2 y.2 : ℝ) := by
  by_contra! hd
  have ha : univ.image ![x,y] = ({x,y} : Finset (Word k t)) := by
    ext i
    simp [Fin.exists_fin_succ,eq_comm]
  have hc : (univ.image ![x,y]).card = 2 := by rw [ha]; simp [hxy]
  have hm := mem_edges (P := close) hc ⟨he,hd.le⟩
  apply hf (univ.image ![x,y]) _ _
  · simp only [forbidden,mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
  rw [ha]
  simp [insert_subset_iff,hx,hy]

theorem shared_ne (hs : S ⊆ pool k t) (hf : ∀ e ∈ forbidden k t, ¬ e ⊆ S)
    (hx : x ∈ S) (hy : y ∈ S) (hr : r ∈ S)
    (hxy : x ≠ y) (hxr : x ≠ r) (hyr : y ≠ r) : ¬ Agree b x y x r := by
  intro h
  have he := equal_front h
  have hd := far hf hy hr hyr he
  have ht : triple b ![x,y,r] :=
    ⟨he,(mem_filter.mp (hs hx)).2,hd,fun j ↦
      cancel_bit _ _ _ _ (h (.inr (.inr j)))⟩
  have ha : univ.image ![x,y,r] = ({x,y,r} : Finset (Word k t)) := by
    ext i
    simp [Fin.exists_fin_succ,eq_comm]
  have hc : (univ.image ![x,y,r]).card = 3 := by rw [ha]; simp [hxy,hxr,hyr]
  have hm := mem_edges hc ht
  apply hf (univ.image ![x,y,r]) _ _
  · simp only [forbidden,mem_union]
    cases b
    · exact Or.inl (Or.inl (Or.inr hm))
    exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
  rw [ha]
  simp [insert_subset_iff,hx,hy,hr]

theorem disjoint_ne (hs : S ⊆ pool k t) (hf : ∀ e ∈ forbidden k t, ¬ e ⊆ S)
    (hx : x ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hxy : x ≠ y) (hxr : x ≠ r) (hxs : x ≠ s)
    (hyr : y ≠ r) (hys : y ≠ s) (hrs : r ≠ s) : ¬ Agree b x y r s := by
  intro h
  have ha : univ.image ![x,y,r,s] = ({x,y,r,s} : Finset (Word k t)) := by
    ext i
    simp [Fin.exists_fin_succ,eq_comm]
  have hsub : univ.image ![x,y,r,s] ⊆ S := by rw [ha]; simp [insert_subset_iff,hx,hy,hr,ht]
  have hq : quad b ![x,y,r,s] :=
    ⟨both h,fun j ↦ h (.inr (.inr j)),fun i ↦
      (mem_filter.mp (hs (image_subset_iff.mp hsub i (mem_univ i)))).2⟩
  have hc : (univ.image ![x,y,r,s]).card = 4 := by
    rw [ha]
    simp [hxy,hxr,hxs,hyr,hys,hrs]
  have hm := mem_edges hc hq
  apply hf _ _ hsub
  simp only [forbidden,mem_union]
  cases b
  · exact Or.inr hm
  exact Or.inl (Or.inr hm)

end TruthMines.RecoveringLower
