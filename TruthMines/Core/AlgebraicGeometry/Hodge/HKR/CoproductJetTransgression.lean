module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.HorizontalJetBoundary

/-! # A two-row lifting formula for native derived connecting morphisms

A vertical lift of a horizontal cochain computes the composite with
the actual connecting map of a short exact sequence of *complexes*.
The proof uses the cone representing that triangle, so gives a global
derived equality and works with unbounded coefficient complexes. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open CochainComplex.HomComplex DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
variable {K : HomologicalComplex₂ C upZ upZ} {Y Z : CochainComplex C ℤ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem rowCochain_zero (n : ℤ) : rowCochain (K := K) (Y := Y) n 0 = 0 := by
  apply Cochain.ext
  intro i j hij
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  by_cases ha : a = -n
  · subst a
    simp [ι_rowCochain_same]
  · simp [ι_rowCochain_other n _ ha]

theorem rowCochain_postcomp (n : ℤ) (v : K.X (-n) ⟶ Y) (t : Y ⟶ Z) :
    (rowCochain n v).comp (Cochain.ofHom t) (add_zero n) = rowCochain n (v ≫ t) := by
  apply Cochain.ext
  intro i j hij
  rw [Cochain.comp_v _ _ _ i j j hij (add_zero j), Cochain.ofHom_v]
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  by_cases ha : a = -n
  · subst a
    rw [ι_rowCochain_same_assoc, ι_rowCochain_same, HomologicalComplex.comp_f, Category.assoc]
    congr 1
    obtain rfl : b = j := by change -n+b=i at hab; omega
    simp
  · simp [ι_rowCochain_other n _ ha, ι_rowCochain_other_assoc n _ ha]

def rowCocycle (n : ℤ) (v : K.X (-n) ⟶ Y) (hc : K.d (-(n+1)) (-n) ≫ v = 0) :
    Cocycle (K.total upZ) Y n :=
  Cocycle.mk (rowCochain n v) _ rfl (by rw [δ_rowCochain, hc, rowCochain_zero, smul_zero])

/-- Transfer one connecting step through an arbitrary unbounded
coefficient before tracing. The sign is forced by the two differentials,
rather than built into the characteristic. -/
theorem rowCocycle_connect [HasDerivedCategory.{w} C] {J : ShortComplex (CochainComplex C ℤ)}
    (he : J.ShortExact) (n : ℤ) (x : K.X (-n) ⟶ J.X₃) (b : K.X (-n) ⟶ J.X₂)
    (y : K.X (-(n+1)) ⟶ J.X₁)
    (hx : K.d (-(n+1)) (-n) ≫ x = 0)
    (hy : K.d (-(n+1+1)) (-(n+1)) ≫ y = 0)
    (hb : b ≫ J.g = x) (hdb : K.d (-(n+1)) (-n) ≫ b = y ≫ J.f) :
    ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm (rowCocycle n x hx)) Q)
        (triangleOfSESδ he) (show 1+n=n+1 by omega) =
      ShiftedHom.map (Cocycle.equivHomShift.symm ((n+1).negOnePow • rowCocycle (n+1) y hy)) Q := by
  let a := -((n+1).negOnePow • rowCocycle (n+1) y hy)
  have h1 : (rowCochain n b).comp (Cochain.ofHom J.g) (add_zero n) = (rowCocycle n x hx).1 := by
    rw [rowCochain_postcomp, hb]; rfl
  have h2 : δ n (n+1) (rowCochain n b) + a.1.comp (Cochain.ofHom J.f) (add_zero _) = 0 := by
    change _ + (-((n+1).negOnePow • rowCochain (n+1) y)).comp _ _ = 0
    rw [δ_rowCochain, hdb, Cochain.neg_comp, Cochain.units_smul_comp, rowCochain_postcomp, add_neg_cancel]
  simpa [a] using Atiyah.postcomp_triangleOfSESδ_of_lift he rfl (rowCocycle n x hx) (rowCochain n b) a h1 h2

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
