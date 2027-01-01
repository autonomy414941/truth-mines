module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape

universe u

variable {R : Type u} [CommRing R] {I : Type} [AddMonoid I] [DecidableEq I]
    {c : ComplexShape I} [c.TensorSigns]

/-- The native tensor map preserves identities by the existing total-complex
identity law. No monoidal associator hypotheses are needed. -/
theorem nativeTensorHom_id (K L : HomologicalComplex (ModuleCat.{u} R) c) :
    HomologicalComplex.tensorHom (𝟙 K) (𝟙 L) = 𝟙 (HomologicalComplex.tensorObj K L) := by
  simp [HomologicalComplex.tensorHom, mapBifunctorMap]

/-- The native tensor map preserves composition by the existing total-complex
composition law and naturality of the actual bifunctor. -/
theorem nativeTensorHom_comp
    {K K' K'' L L' L'' : HomologicalComplex (ModuleCat.{u} R) c}
    (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L'') :
    HomologicalComplex.tensorHom f g ≫ HomologicalComplex.tensorHom f' g' =
      HomologicalComplex.tensorHom (f ≫ f') (g ≫ g') := by
  unfold HomologicalComplex.tensorHom mapBifunctorMap
  rw [← HomologicalComplex₂.total.map_comp]
  congr 1
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

/-- Tensor two native homotopy equivalences in the signed total complex.
This applies to both ordinary chain complexes and cochain complexes. -/
def nativeTensorHomotopyEquiv
    {K K' L L' : HomologicalComplex (ModuleCat.{u} R) c}
    (f : HomotopyEquiv K K') (g : HomotopyEquiv L L') :
    HomotopyEquiv (HomologicalComplex.tensorObj K L) (HomologicalComplex.tensorObj K' L') where
  hom := HomologicalComplex.tensorHom f.hom g.hom
  inv := HomologicalComplex.tensorHom f.inv g.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (nativeTensorHom_comp f.hom f.inv g.hom g.inv)).trans
      ((mapBifunctorMapHomotopy₁ f.homotopyHomInvId (g.hom ≫ g.inv)
        (curriedTensor (ModuleCat.{u} R)) c).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 K) g.homotopyHomInvId (curriedTensor (ModuleCat.{u} R))
          c).trans (Homotopy.ofEq (nativeTensorHom_id K L))))
  homotopyInvHomId :=
    (Homotopy.ofEq (nativeTensorHom_comp f.inv f.hom g.inv g.hom)).trans
      ((mapBifunctorMapHomotopy₁ f.homotopyInvHomId (g.inv ≫ g.hom)
        (curriedTensor (ModuleCat.{u} R)) c).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 K') g.homotopyInvHomId (curriedTensor (ModuleCat.{u} R))
          c).trans (Homotopy.ofEq (nativeTensorHom_id K' L'))))

end TruthMines.Core.RingTheory.LocalHomological
