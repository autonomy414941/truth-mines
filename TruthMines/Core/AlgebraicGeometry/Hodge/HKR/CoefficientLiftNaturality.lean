module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDerivedCoefficientChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCoefficientNaturality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapComparison

/-! # Naturality of the coefficient-resolution comparison

A map from a possibly non-injective resolution into an injective one,
over a given coefficient map, is unique up to chain homotopy. This
applies before taking sections; taking sections is not assumed exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
open ZariskiHKR
universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Precomposition by a resolution determines a lift to a bounded-below
injective complex up to homotopy. The source resolution need not consist of
projectives or injectives. -/
theorem injectiveLift_homotopic {D : Type u} [Category.{v} D] [Abelian D]
    {T B J : CochainComplex D ℕ} [∀ n, Injective (J.X n)]
    (b : T ⟶ B) [QuasiIso b] {m m' : B ⟶ J} (h : Homotopy (b ≫ m) (b ≫ m')) :
    Nonempty (Homotopy m m') := by
  let := HasDerivedCategory.standard D
  let e := ComplexShape.embeddingUpNat
  let E := e.extendFunctor D
  let H := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let I := quotientCompQhIso D
  have (K : CochainComplex D ℤ) : IsIso (I.hom.app K) := inferInstance
  have : QuasiIso (E.map b) := inferInstanceAs (QuasiIso (extendMap b ComplexShape.embeddingUpNat))
  have : CochainComplex.IsKInjective (E.obj J) := inferInstanceAs (CochainComplex.IsKInjective (J.extend ComplexShape.embeddingUpNat))
  have hq : Q.map (E.map m) = Q.map (E.map m') := by
    apply (cancel_epi (Q.map (E.map b))).mp
    have s := Q_map_eq_of_homotopy D (h.extend e)
    change Q.map (E.map (b ≫ m)) = Q.map (E.map (b ≫ m')) at s
    simpa only [Functor.map_comp] using s
  have hh : H.map (E.map m) = H.map (E.map m') := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ (E.obj J)).injective
    rw [← cancel_mono (I.hom.app (E.obj J))]
    change Qh.map ((HomotopyCategory.quotient _ _).map (E.map m)) ≫
      (quotientCompQhIso D).hom.app _ = Qh.map ((HomotopyCategory.quotient _ _).map (E.map m')) ≫
      (quotientCompQhIso D).hom.app _
    rw [quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, hq]
  exact ⟨Homotopy.ofExtend (HomotopyCategory.homotopyOfEq _ _ hh)⟩

/-- Comparison maps from two non-injective resolutions to injective
resolutions form a homotopy-commutative square over a coefficient map. -/
theorem injectiveLift_natural {D : Type u} [Category.{v} D] [Abelian D]
    {T T' B B' J J' : CochainComplex D ℕ} [∀ n, Injective (J'.X n)]
    (b : T ⟶ B) (b' : T' ⟶ B') [QuasiIso b] (j : T ⟶ J) (j' : T' ⟶ J')
    (t : B ⟶ J) (t' : B' ⟶ J') (ht : Homotopy (b ≫ t) j) (ht' : Homotopy (b' ≫ t') j')
    (u : T ⟶ T') (v : B ⟶ B') (w : J ⟶ J') (hv : b ≫ v = u ≫ b') (hw : j ≫ w = u ≫ j') :
    Nonempty (Homotopy (t ≫ w) (v ≫ t')) := by
  apply injectiveLift_homotopic b
  refine (Homotopy.ofEq (Category.assoc b t w).symm).trans ((ht.compRight w).trans ?_)
  refine (Homotopy.ofEq hw).trans ((ht'.symm.compLeft u).trans ?_)
  exact Homotopy.ofEq (by rw [← Category.assoc, ← hv, Category.assoc])

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
