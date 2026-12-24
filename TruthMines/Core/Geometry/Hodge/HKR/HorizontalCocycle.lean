module

public import TruthMines.Core.Geometry.Hodge.HKR.SplitHorizontalTotal

/-! # Horizontally closed maps evaluated on the unbounded coproduct total

A vertical complex map in horizontal degree p killing the entering
horizontal differential gives a genuine morphism of total complexes
to its target shifted by minus p. No boundedness condition is used.
The vertical Koszul sign agrees with the shift on the target. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable {K : HomologicalComplex₂ C upZ upZ} {Y : CochainComplex C ℤ} {p : ℤ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def horizontalComponentDegree (v : K.X p ⟶ Y) (n : ℤ) :
    (K.total upZ).X n ⟶ ((CochainComplex.shiftFunctor C (-p)).obj Y).X n :=
  K.totalDesc fun a b h => if ha : a = p then by
    subst a
    exact v.f b ≫ (Y.XIsoOfEq (show b = n + -p by change p+b=n at h; omega)).hom
  else 0

@[reassoc] theorem total_component_same (v : K.X p ⟶ Y) (b n : ℤ)
    (h : ComplexShape.π upZ upZ upZ (p,b) = n) :
    K.ιTotal upZ p b n h ≫ horizontalComponentDegree v n =
      v.f b ≫ (Y.XIsoOfEq (show b = n + -p by change p+b=n at h; omega)).hom := by
  simp [horizontalComponentDegree]

@[reassoc] theorem total_component_other (v : K.X p ⟶ Y) {a : ℤ} (ha : a ≠ p) (b n : ℤ)
    (h : ComplexShape.π upZ upZ upZ (a,b) = n) :
    K.ιTotal upZ a b n h ≫ horizontalComponentDegree v n = 0 := by
  simp [horizontalComponentDegree, ha]

def totalHorizontalCocycle (v : K.X p ⟶ Y)
    (hv : ∀ i, upZ.Rel i p → K.d i p ≫ v = 0) :
    K.total upZ ⟶ (CochainComplex.shiftFunctor C (-p)).obj Y where
  f := horizontalComponentDegree v
  comm' i j hij := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    have hh : ComplexShape.π upZ upZ upZ (a+1,b) = j := by
      change a+b=i at hab; change i+1=j at hij; change a+1+b=j; omega
    have hvv : ComplexShape.π upZ upZ upZ (a,b+1) = j := by
      change a+b=i at hab; change i+1=j at hij; change a+(b+1)=j; omega
    symm
    rw [HomologicalComplex₂.total_d, add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
      HomologicalComplex₂.ι_D₂_assoc, K.d₁_eq upZ (i₁ := a) (i₁' := a+1) rfl b j hh,
      K.d₂_eq upZ a (show upZ.Rel b (b+1) from rfl) j hvv]
    by_cases ha : a = p
    · subst a
      have hn : p+1 ≠ p := by omega
      rw [total_component_same_assoc, Linear.units_smul_comp, Linear.units_smul_comp,
        Category.assoc, total_component_other v hn, comp_zero, smul_zero, zero_add,
        Category.assoc, total_component_same]
      obtain rfl : i = p+b := by change p+b=i at hab; omega
      obtain rfl : j = p+b+1 := hij.symm
      change p.negOnePow • ((K.X p).d b (b+1) ≫ v.f (b+1) ≫ _) =
        v.f b ≫ _ ≫ ((-p).negOnePow • Y.d _ _)
      rw [Int.negOnePow_neg, Linear.comp_units_smul, Linear.comp_units_smul, ← Category.assoc,
        ← v.comm]
      simp only [Category.assoc, HomologicalComplex.d_comp_XIsoOfEq_hom,
        HomologicalComplex.XIsoOfEq_hom_comp_d]
    · simp only [total_component_other_assoc v ha, zero_comp, Linear.units_smul_comp, Category.assoc,
        total_component_other v ha, comp_zero, smul_zero, add_zero]
      by_cases hsa : a+1 = p
      · subst p
        rw [total_component_same, ← Category.assoc]
        have hx := HomologicalComplex.congr_hom (hv a rfl) b
        change (K.d a (a+1)).f b ≫ v.f b = 0 at hx
        rw [hx, zero_comp, smul_zero]
      · rw [total_component_other v hsa, comp_zero, smul_zero]

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
