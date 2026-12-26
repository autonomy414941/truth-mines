module

public import TruthMines.Results.IdealOscillation.Regions

/-!
# Three free variables on each widened row

Only v is fixed. The u coordinate starts at the boundary, and
exactly one of the two remaining coordinates starts at twice the
power index.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Slot Core.Combinatorics Finset

private def row (k s t j : ℕ) : Space Slot :=
  ⟨coord (4*k-j) j s t,{u,a,b}⟩

private theorem covers (k s t j : ℕ) (x : Scalars) :
    (row k s t j).contains x ↔
      x v = j ∧ 4*k ≤ x u + x v ∧ s ≤ x a ∧ t ≤ x b := by
  constructor
  · intro h
    have hu := (h u).1
    have hv := (h v).2 (by simp [row])
    have ha := (h a).1
    have hb := (h b).1
    simp only [row,coord] at hu hv ha hb
    omega
  rintro ⟨hv,hu,ha,hb⟩ i
  cases i <;> simp [row,coord] <;> omega

private theorem rows (k s t : ℕ) (F : Finset ℕ) (D : Set Scalars)
    (h : ∀ x, x ∈ D ↔ x v ∈ F ∧ 4*k ≤ x u + x v ∧ s ≤ x a ∧ t ≤ x b) : Deep D 3 := by
  classical
  refine ⟨F.image (row k s t),⟨?_,?_⟩,?_⟩
  · intro p hp x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨he,hg⟩ := (covers _ _ _ _ _).mp hx
    exact (h x).mpr ⟨he.symm ▸ hj,hg⟩
  · intro x hx
    obtain ⟨hm,hg⟩ := (h x).mp hx
    refine ⟨_,⟨mem_image_of_mem _ hm, (covers _ _ _ _ _).mpr ⟨rfl,hg⟩⟩,?_⟩
    rintro p ⟨hp,hp'⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact congrArg (row k s t) ((covers _ _ _ _ _).mp hp').1.symm
  intro p hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact (by decide : 3 ≤ ({u,a,b} : Finset Slot).card)

theorem regionA_deep (k : ℕ) : Deep (regionA k) 3 := by
  apply rows k (2*k) 0 ((range (4*k+1)).filter fun j => j%2 = 1)
  intro x
  simp only [regionA,Set.mem_ofPred,mem_filter,mem_range]
  omega

theorem regionB_deep (k : ℕ) : Deep (regionB k) 3 := by
  apply rows k 0 (2*k) ((range (3*k+1)).filter fun j => k ≤ j ∧ j%2 = 0)
  intro x
  simp only [regionB,Set.mem_ofPred,mem_filter,mem_range]
  omega

end TruthMines.Results.IdealOscillation
