module

public import TruthMines.Core.Geometry.Hodge.HKR.KernelTotalEvaluation

/-! # The zero row in an unbounded total complex

When all other horizontal degrees vanish, the inclusion of the zero row
is an isomorphism of complexes. In particular the vertical differential
on degree zero has no additional sign. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable (K : HomologicalComplex₂ C upZ upZ)
variable (hK : ∀ (p : ℤ), p ≠ 0 → ∀ q, IsZero ((K.X p).X q))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem zeroPlusDegree (i : ℤ) : ComplexShape.π upZ upZ upZ (0,i) = i := zero_add i

include hK in
def zeroRowInclusion : K.X 0 ⟶ K.total upZ where
  f i := K.ιTotal upZ 0 i i (zeroPlusDegree i)
  comm' i j hij := by
    rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      K.d₁_eq upZ (i₁ := (0 : ℤ)) (i₁' := (1 : ℤ)) rfl i j (by change 1+i=j; change i+1=j at hij; omega),
      K.d₂_eq upZ 0 hij j (zeroPlusDegree j)]
    have h₁ : (K.d 0 1).f i = 0 := (hK 1 (by decide) i).eq_of_tgt _ _
    have h₂ : ComplexShape.ε₂ upZ upZ upZ (0,i) = 1 := by
      change (0 : ℤ).negOnePow = 1
      simp
    simp [h₁, h₂]

def zeroRowProjectionDegree (n : ℤ) : (K.total upZ).X n ⟶ (K.X 0).X n :=
  K.totalDesc (fun p q hpq => if hp : p = 0 then
    eqToHom (by subst p; change 0+q=n at hpq; simpa using congrArg (fun t => (K.X 0).X t) (zero_add q ▸ hpq)) else 0)

theorem zeroRowDegree_isIso (n : ℤ) : IsIso ((zeroRowInclusion K hK).f n) := by
  refine ⟨⟨zeroRowProjectionDegree K n, ?_, ?_⟩⟩
  · change K.ιTotal upZ 0 n n _ ≫ K.totalDesc _ = _
    rw [HomologicalComplex₂.ι_totalDesc]
    simp
  · apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    by_cases hp : p = 0
    · subst p
      have hq : q = n := by change 0+q=n at hpq; omega
      cases hq
      simp [zeroRowProjectionDegree, zeroRowInclusion]
    · exact (hK p hp q).eq_of_src _ _

def zeroRowTotalIso : K.X 0 ≅ K.total upZ := by
  have (n : ℤ) : IsIso ((zeroRowInclusion K hK).f n) := zeroRowDegree_isIso K hK n
  have := HomologicalComplex.Hom.isIso_of_components (zeroRowInclusion K hK)
  exact asIso (zeroRowInclusion K hK)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
