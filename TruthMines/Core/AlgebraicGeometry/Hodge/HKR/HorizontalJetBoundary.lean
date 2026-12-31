module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SplitHorizontalTotal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahConnectingCocycle

/-! # Transgression of an entire vertical complex in a coproduct total

This computes the Hom-complex differential of a cochain supported
in one horizontal degree, including its sign. It is the unbounded
analogue of the lifting computation for a projective resolution. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable {K : HomologicalComplex₂ C upZ upZ} {Y : CochainComplex C ℤ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def rowCochain (n : ℤ) (v : K.X (-n) ⟶ Y) : Cochain (K.total upZ) Y n :=
  Cochain.mk fun i j hij => K.totalDesc fun a b h => if ha : a = -n then by
    subst a
    exact v.f b ≫ (Y.XIsoOfEq (show b = j by change -n+b=i at h; omega)).hom
  else 0

@[reassoc] theorem ι_rowCochain_same (n : ℤ) (v : K.X (-n) ⟶ Y) (b i j : ℤ)
    (h : ComplexShape.π upZ upZ upZ (-n,b) = i) (hij : i+n=j) :
    K.ιTotal upZ (-n) b i h ≫ (rowCochain n v).v i j hij =
      v.f b ≫ (Y.XIsoOfEq (show b=j by change -n+b=i at h; omega)).hom := by
  simp [rowCochain]

@[reassoc] theorem ι_rowCochain_eq (n : ℤ) (v : K.X (-n) ⟶ Y) {a : ℤ} (ha : a = -n)
    (b i j : ℤ) (h : ComplexShape.π upZ upZ upZ (a,b) = i) (hij : i+n=j) :
    K.ιTotal upZ a b i h ≫ (rowCochain n v).v i j hij =
      (K.XIsoOfEq ha).hom.f b ≫ v.f b ≫ (Y.XIsoOfEq (show b=j by change a+b=i at h; omega)).hom := by
  subst a
  simp [ι_rowCochain_same]

@[reassoc] theorem ι_rowCochain_other (n : ℤ) (v : K.X (-n) ⟶ Y) {a : ℤ} (ha : a ≠ -n)
    (b i j : ℤ) (h : ComplexShape.π upZ upZ upZ (a,b) = i) (hij : i+n=j) :
    K.ιTotal upZ a b i h ≫ (rowCochain n v).v i j hij = 0 := by
  simp [rowCochain, ha]

theorem δ_rowCochain (n : ℤ) (v : K.X (-n) ⟶ Y) :
    δ n (n+1) (rowCochain n v) =
      (n+1).negOnePow • rowCochain (n+1) (K.d (-(n+1)) (-n) ≫ v) := by
  apply Cochain.ext
  intro i j hij
  rw [δ_v n (n+1) rfl _ i j hij (i+n) (i+1) (by omega) rfl, Cochain.units_smul_v]
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  have hh : ComplexShape.π upZ upZ upZ (a+1,b) = i+1 := by
    change a+b=i at hab; change a+1+b=i+1; omega
  have vv : ComplexShape.π upZ upZ upZ (a,b+1) = i+1 := by
    change a+b=i at hab; change a+(b+1)=i+1; omega
  simp only [comp_add, Linear.comp_units_smul, HomologicalComplex₂.total_d, add_comp, comp_add,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
    K.d₁_eq upZ (i₁' := a+1) rfl b (i+1) hh, K.d₂_eq upZ a (i₂' := b+1) rfl (i+1) vv,
    Linear.units_smul_comp, Category.assoc]
  by_cases ha : a = -n
  · subst a
    have h₁ : -n+1 ≠ -n := by omega
    have h₂ : -n ≠ -(n+1) := by omega
    simp only [ι_rowCochain_same_assoc, ι_rowCochain_same, ι_rowCochain_other n v h₁,
      ι_rowCochain_other _ _ h₂, comp_zero, smul_zero, zero_add]
    change v.f b ≫ (Y.XIsoOfEq _).hom ≫ Y.d _ _ + (n+1).negOnePow •
      ((-n).negOnePow • ((K.X (-n)).d b (b+1) ≫ v.f (b+1) ≫ (Y.XIsoOfEq _).hom)) = 0
    rw [← Category.assoc ((K.X (-n)).d _ _), ← v.comm, Category.assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d,
      Int.negOnePow_neg, ← mul_smul, Int.negOnePow_add, Int.negOnePow_one]
    simp [mul_assoc, mul_comm, mul_left_comm, ← Int.negOnePow_add]
  · by_cases hb : a = -(n+1)
    · have hr : a+1 = -n := by omega
      simp only [ι_rowCochain_other_assoc n v ha, zero_comp, ι_rowCochain_other n v ha,
        comp_zero, smul_zero, add_zero, zero_add]
      subst a
      rw [ι_rowCochain_same]
      rw [ι_rowCochain_eq n v hr]
      change (n+1).negOnePow • ((1 : ℤˣ) • ((K.d _ _).f b ≫ (K.XIsoOfEq hr).hom.f b ≫ _)) = _
      rw [one_smul, ← Category.assoc ((K.d _ _).f _), ← HomologicalComplex.comp_f,
        HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.comp_f, Category.assoc]
    · have hc : a+1 ≠ -n := by omega
      simp only [ι_rowCochain_other_assoc n v ha, zero_comp, ι_rowCochain_other n v ha,
        ι_rowCochain_other n v hc, ι_rowCochain_other _ _ hb, comp_zero, smul_zero, zero_add]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
