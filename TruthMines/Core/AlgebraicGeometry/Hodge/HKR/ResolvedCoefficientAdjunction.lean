module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Additive coefficient adjunction on the actual total Hom complex

Adjunction on two complexes is realized by the degreewise transpose. The
graded sign and both differentials commute with this transpose. This lets
one pass from an actual sheafified resolution to arbitrary coefficients
without assuming its individual sheaf terms are projective.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex CochainComplex CochainComplex.HomComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type w} [Category.{v} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [F.Additive] [G.Additive]
  (P : CochainComplex C ℤ) (I : CochainComplex D ℤ)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Simultaneous transposition in every degree pair of a cochain. -/
def transposedCochain (n : ℤ) :
    Cochain ((F.mapHomologicalComplex _).obj P) I n ≃+
      Cochain P ((G.mapHomologicalComplex _).obj I) n where
  toFun z t := a.homEquiv (P.X t.p) (I.X t.q) (z t)
  invFun z t := (a.homEquiv (P.X t.p) (I.X t.q)).symm (z t)
  left_inv z := by funext t; exact (a.homEquiv _ _).symm_apply_apply (z t)
  right_inv z := by funext t; exact (a.homEquiv _ _).apply_symm_apply (z t)
  map_add' x y := by funext t; exact (a.homAddEquiv _ _).map_add (x t) (y t)

/-- The sign in the Hom differential is the native cohomological sign.
This statement does not require either adjoint to be exact. -/
theorem transposedCochain_delta (n m : ℤ)
    (z : Cochain ((F.mapHomologicalComplex _).obj P) I n) :
    δ n m (transposedCochain a P I n z) = transposedCochain a P I m (δ n m z) := by
  by_cases h : n + 1 = m
  · apply Cochain.ext
    intro p q hpq
    change (δ n m (transposedCochain a P I n z)).v p q hpq =
      a.homEquiv _ _ ((δ n m z).v p q hpq)
    rw [δ_v n m h _ p q hpq (q-1) (p+1) rfl rfl, δ_v n m h _ p q hpq (q-1) (p+1) rfl rfl]
    have hr := a.homEquiv_naturality_right (X := P.X p)
      (z.v p (q-1) (by omega)) (I.d (q-1) q)
    have hl := a.homEquiv_naturality_left
      (m.negOnePow • P.d p (p+1)) (z.v (p+1) q (by omega))
    rw [F.map_units_smul] at hl
    rcases Int.units_eq_one_or m.negOnePow with hs | hs <;>
      simpa [hs, transposedCochain, Cochain.v, Functor.mapHomologicalComplex_obj_d,
        Adjunction.homAddEquiv_apply] using
        (((a.homAddEquiv (P.X p) (I.X q)).map_add _ _).trans (congrArg₂ (· + ·) hr hl)).symm
  · simp only [δ_shape _ _ h, map_zero]

/-- Additive adjunction as a genuine isomorphism of the two total Hom
complexes. In particular it is compatible with all cohomology groups. -/
def adjointHomComplexIso :
    HomComplex ((F.mapHomologicalComplex _).obj P) I ≅
      HomComplex P ((G.mapHomologicalComplex _).obj I) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (transposedCochain a P I n).toAddCommGrpIso) (fun n m _ => by
      apply ConcreteCategory.hom_ext
      intro z
      exact transposedCochain_delta a P I n m z)

def adjointHomCohomology (n : ℤ) :
    CohomologyClass ((F.mapHomologicalComplex _).obj P) I n ≃+
      CohomologyClass P ((G.mapHomologicalComplex _).obj I) n :=
  (homologyAddEquiv _ _ n).symm.trans
    (((homologyFunctor _ _ n).mapIso (adjointHomComplexIso a P I)).addCommGroupIsoToAddEquiv.trans
      (homologyAddEquiv _ _ n))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
