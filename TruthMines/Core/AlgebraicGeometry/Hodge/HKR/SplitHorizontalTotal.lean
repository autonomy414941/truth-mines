module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZeroRowTotal
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.TotalComplexShift

/-! # A genuine Hodge direct sum when the horizontal differential is zero

The unbounded coproduct total of a bicomplex with zero horizontal
differential splits into the coproduct of its rows, shifted by minus
the horizontal index. The vertical differential has precisely that
shift's Koszul sign, also at negative indices. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable (K : HomologicalComplex₂ C upZ upZ) (hd : ∀ a b, K.d a b = 0)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev horizontalRow (p : ℤ) := (CochainComplex.shiftFunctor C (-p)).obj (K.X p)

theorem rowIndex (p n : ℤ) : ComplexShape.π upZ upZ upZ (p,n + -p) = n := by
  change p + (n + -p) = n
  omega

include hd in
def rowToTotal (p : ℤ) : horizontalRow K p ⟶ K.total upZ where
  f i := K.ιTotal upZ p (i + -p) i (rowIndex p i)
  comm' i j hij := by
    have hv : upZ.Rel (i + -p) (j + -p) := by change i+1=j at hij; change i+ -p+1=j+ -p; omega
    have hh : ComplexShape.π upZ upZ upZ (p+1,i+ -p) = j := by change i+1=j at hij; change p+1+(i+ -p)=j; omega
    rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      K.d₁_eq upZ (i₁ := p) (i₁' := p+1) rfl (i+ -p) j hh, hd, HomologicalComplex.zero_f, zero_comp, smul_zero, zero_add,
      K.d₂_eq upZ p hv j (rowIndex p j)]
    change p.negOnePow • ((K.X p).d _ _ ≫ _) = ((-p).negOnePow • (K.X p).d _ _) ≫ _
    rw [Int.negOnePow_neg, Linear.units_smul_comp]

def rowsToTotal : (∐ horizontalRow K) ⟶ K.total upZ := Sigma.desc (rowToTotal K hd)

def totalToRowsDegree (n : ℤ) : (K.total upZ).X n ⟶ (∐ horizontalRow K).X n :=
  K.totalDesc (fun p q hpq =>
    ((K.X p).XIsoOfEq (show q = n + -p by change p+q=n at hpq; omega)).hom ≫ (Sigma.ι (horizontalRow K) p).f n)

theorem rowToTotal_comp_ι (p n : ℤ) :
    (Sigma.ι (horizontalRow K) p).f n ≫ (rowsToTotal K hd).f n = (rowToTotal K hd p).f n :=
  HomologicalComplex.congr_hom (Sigma.ι_comp_desc _ p) n

theorem rowsDegreeIso (n : ℤ) : IsIso ((rowsToTotal K hd).f n) := by
  refine ⟨⟨totalToRowsDegree K n, ?_, ?_⟩⟩
  · let V := eval C upZ n
    let sc := sigmaComparison V (horizontalRow K)
    apply (cancel_epi sc).mp
    apply Sigma.hom_ext
    intro p
    change Sigma.ι _ p ≫ sc ≫ (rowsToTotal K hd).f n ≫ totalToRowsDegree K n =
      Sigma.ι _ p ≫ sc ≫ 𝟙 _
    rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc, Category.comp_id,
      ← Category.assoc]
    change ((Sigma.ι (horizontalRow K) p).f n ≫ (rowsToTotal K hd).f n) ≫ totalToRowsDegree K n =
      (Sigma.ι (horizontalRow K) p).f n
    rw [rowToTotal_comp_ι]
    change K.ιTotal upZ p (n+ -p) n _ ≫ K.totalDesc _ = _
    rw [HomologicalComplex₂.ι_totalDesc]
    simp
  · apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change K.ιTotal upZ p q n h ≫ K.totalDesc _ ≫ (rowsToTotal K hd).f n = _
    rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc, rowToTotal_comp_ι, Category.comp_id]
    have hq : q = n + -p := by change p+q=n at h; omega
    cases hq
    simp [rowToTotal]

def splitHorizontalTotalIso : (∐ horizontalRow K) ≅ K.total upZ := by
  have (i : ℤ) : IsIso ((rowsToTotal K hd).f i) := rowsDegreeIso K hd i
  have := HomologicalComplex.Hom.isIso_of_components (rowsToTotal K hd)
  exact asIso (rowsToTotal K hd)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
