module

public import TruthMines.Core.Geometry.Hodge.HKR.HorizontalCocycle

/-! # A finite partition of the identity on an unbounded total complex

Finite support is imposed only in the horizontal direction. No bound
on the vertical coefficient complex or on morphisms in the derived
category is needed. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable (K : HomologicalComplex₂ C upZ upZ) (hd : ∀ a b, K.d a b = 0)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def totalRowProjection (p : ℤ) : K.total upZ ⟶ horizontalRow K p :=
  totalHorizontalCocycle (𝟙 (K.X p)) (fun i _ => by rw [hd, zero_comp])

theorem totalRow_same (p : ℤ) : rowToTotal K hd p ≫ totalRowProjection K hd p = 𝟙 _ := by
  ext i : 1
  change K.ιTotal upZ p (i + -p) i _ ≫ horizontalComponentDegree (𝟙 (K.X p)) i = 𝟙 _
  rw [total_component_same]
  simp

theorem totalRow_other (a p : ℤ) (h : a ≠ p) :
    rowToTotal K hd a ≫ totalRowProjection K hd p = 0 := by
  ext i : 1
  exact total_component_other (𝟙 (K.X p)) h (i + -a) i (rowIndex a i)

theorem finiteTotal_identity (I : Finset ℤ) (hI : ∀ a, a ∉ I → IsZero (horizontalRow K a)) :
    (∑ p ∈ I, totalRowProjection K hd p ≫ rowToTotal K hd p) = 𝟙 (K.total upZ) := by
  classical
  have hs (a : ℤ) : rowToTotal K hd a ≫ (∑ p ∈ I, totalRowProjection K hd p ≫ rowToTotal K hd p) =
      rowToTotal K hd a := by
    by_cases ha : a ∈ I
    · rw [Preadditive.comp_sum, Finset.sum_eq_single a]
      · rw [← Category.assoc, totalRow_same, Category.id_comp]
      · intro b _ hab
        rw [← Category.assoc, totalRow_other K hd a b (Ne.symm hab), zero_comp]
      · exact fun h => (h ha).elim
    · exact (hI a ha).eq_of_src _ _
  apply (cancel_epi (splitHorizontalTotalIso K hd).hom).mp
  apply Sigma.hom_ext
  intro a
  change Sigma.ι _ a ≫ Sigma.desc (rowToTotal K hd) ≫ _ = Sigma.ι _ a ≫ Sigma.desc (rowToTotal K hd) ≫ 𝟙 _
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.comp_id, hs]

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
