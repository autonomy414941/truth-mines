module

public import TruthMines.RelativeLehmer.Powers

/-!
# Relative orbits over arbitrary subfields of the algebraic numbers
-/

@[expose] public noncomputable section

namespace TruthMines.RelativeLehmer

open TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical

/-- Relative degree in the chosen algebraic closure. -/
def degreeOver (F : Subfield A) (x : A) :=
  (minpoly F x).natDegree

lemma integral_over (F : Subfield A) (x : A) : IsIntegral F x :=
  (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top

lemma degreeOver_pos (F : Subfield A) (x : A) : 0 < degreeOver F x :=
  minpoly.natDegree_pos (integral_over F x)

def orbit (F : Subfield A) (x : A) := ((minpoly F x).aroots A).toFinset

variable {F : Subfield A} {x y : A}

theorem mem_orbit : y ∈ orbit F x ↔ IsConjRoot F x y :=
  Multiset.mem_toFinset.trans (isConjRoot_iff_mem_minpoly_aroots (integral_over F x)).symm

lemma abs_conj (h : y ∈ orbit F x) : IsConjRoot ℚ x y :=
  (mem_orbit.mp h).of_isScalarTower (Algebra.IsIntegral.isIntegral x)

lemma orbit_height (h : y ∈ orbit F x) : height y = height x := by
  obtain ⟨σ,rfl⟩ := (abs_conj h).exists_algEquiv
  exact (height_map σ y).symm

private lemma roots_nodup (F : Subfield A) (x : A) :
    ((minpoly F x).aroots A).Nodup :=
  nodup_roots ((minpoly.irreducible (integral_over F x)).separable.map)

theorem card_orbit (F : Subfield A) (x : A) :
    #(orbit F x) = degreeOver F x := by
  rw [orbit, Multiset.toFinset_card_of_nodup (roots_nodup F x), aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rfl

theorem split_orbit (F : Subfield A) (x : A) :
    (minpoly F x).map (algebraMap F A) =
      ∏ y ∈ orbit F x, (X - C y) := by
  have he := (IsAlgClosed.splits _).eq_prod_roots_of_monic
    ((minpoly.monic (integral_over F x)).map (algebraMap F A))
  convert he using 1
  change (Multiset.map _ (orbit F x).val).prod = _
  rw [orbit, Multiset.toFinset_val, (roots_nodup F x).dedup]

lemma orbit_aut (hy : y ∈ orbit F x) : ∃ σ : A ≃ₐ[F] A, σ x = y := by
  have := IsGalois.tower_top_of_isGalois ℚ F A
  exact (mem_orbit.mp hy).symm.exists_algEquiv

abbrev Aut := A ≃ₐ[ℚ] A

def Fixes (F : Subfield A) (σ : Aut) := ∀ a ∈ F, σ a = a

lemma orbit_of_fixes {σ : Aut} (h : Fixes F σ) (x : A) : σ x ∈ orbit F x := by
  let τ : A ≃ₐ[F] A := { σ.toRingEquiv with commutes' := fun a ↦ h a a.property }
  exact mem_orbit.mpr (isConjRoot_of_algEquiv x τ)

lemma get_aut (hy : y ∈ orbit F x) : ∃ σ : Aut, Fixes F σ ∧ σ x = y := by
  obtain ⟨σ,rfl⟩ := orbit_aut hy
  exact ⟨σ.restrictScalars ℚ,fun a ha ↦ σ.commutes ⟨a,ha⟩,rfl⟩

end TruthMines.RelativeLehmer
