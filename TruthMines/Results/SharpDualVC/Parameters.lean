module

public import TruthMines.Results.SharpDualVC.Statement

/-!
# Dual VC dimension and Radon number of a binary class

We use the conventions of Chase, Chornomaz, Hanneke, Moran and Yehudayoff,
*Dual VC Dimension Obstructs Sample Compression by Embeddings* (COLT 2024).
A concept is its set of positive coordinates.
-/

@[expose] public section

namespace TruthMines.Results.SharpDualVC

open Finset

variable {n : ℕ} (C : Finset (Finset (Fin n)))

/-- A column realizing a dichotomy separates the two coordinate hulls. -/
theorem dual_vc_le_radon : (dual C).vcDim ≤ radonNumber C := by
  classical
  apply Finset.sup_le
  intro S hs
  have h := mem_shatterer.mp hs
  have col (P : Finset (Finset (Fin n))) (hp : P ⊆ S) :
      ∃ i : Fin n, S ∩ C.filter (fun r => i ∈ r) = P := by
    obtain ⟨_, hx, he⟩ := h hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i, he⟩
  have hsc : S ⊆ C := by
    obtain ⟨i, he⟩ := col S Subset.rfl
    exact (inter_eq_left.mp he).trans (filter_subset _ _)
  apply le_sup (f := Finset.card)
  refine mem_filter.mpr ⟨mem_powerset.mpr hsc, hsc, ?_⟩
  intro P hp _ _ hmeet
  obtain ⟨z, hz, hz'⟩ := hmeet
  obtain ⟨i, he⟩ := col P hp
  refine (hz'.2.2 i).2 ?_ ((hz.2.2 i).1 ?_)
  · intro r hr hi
    obtain ⟨hsr, hpr⟩ := mem_sdiff.mp hr
    apply hpr
    rw [← he]
    exact mem_inter.mpr ⟨hsr, mem_filter.mpr ⟨hsc hsr, hi⟩⟩
  · intro r hr
    rw [← he] at hr
    exact (mem_filter.mp (mem_inter.mp hr).2).2

theorem radon_le {m : ℕ} (h : ∀ S, RadonIndependent C S → S.card ≤ m) :
    radonNumber C ≤ m := by
  classical
  exact Finset.sup_le fun S hs => h S (mem_filter.mp hs).2

end TruthMines.Results.SharpDualVC
