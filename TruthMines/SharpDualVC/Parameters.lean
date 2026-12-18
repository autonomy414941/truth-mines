module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Dual VC dimension and Radon number of a binary class

We use the conventions of Chase, Chornomaz, Hanneke, Moran and Yehudayoff,
*Dual VC Dimension Obstructs Sample Compression by Embeddings* (COLT 2024).
A concept is its set of positive coordinates.
-/

@[expose] public section

namespace TruthMines.SharpDualVC

open Finset

variable {n : ℕ} (C : Finset (Finset (Fin n)))

/-- The dual class consists of the columns, each represented by its subset of
`C`. Extending the ambient row type has no effect on shattering, since every
shattered set is contained in some column. -/
def dual : Finset (Finset (Finset (Fin n))) :=
  univ.image fun i => C.filter fun r => i ∈ r

/-- The coordinate convex hull of a nonempty family of rows is the set of
concepts satisfying every unanimous label in that family. -/
def InHull (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) : Prop :=
  z ∈ C ∧ P.Nonempty ∧ ∀ i : Fin n,
    ((∀ r ∈ P, i ∈ r) → i ∈ z) ∧ ((∀ r ∈ P, i ∉ r) → i ∉ z)

/-- Every bipartition into two nonempty parts has disjoint coordinate hulls. -/
def RadonIndependent (S : Finset (Finset (Fin n))) : Prop :=
  S ⊆ C ∧ ∀ P ⊆ S, P.Nonempty → (S \ P).Nonempty →
    ¬∃ z, InHull C P z ∧ InHull C (S \ P) z

/-- The largest size of a Radon-independent set (Definitions 10–12). -/
noncomputable def radonNumber : ℕ := by
  classical
  exact (C.powerset.filter (RadonIndependent C)).sup card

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

end TruthMines.SharpDualVC
