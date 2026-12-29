module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexExact
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open ComplexTensor

universe u

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance finiteBiproductsComplex : HasFiniteBiproducts (Cpx R) :=
  Abelian.hasFiniteBiproducts

namespace FiniteComplex

/-- The actual categorical finite biproduct retains the connective and
degreewise finite conditions. -/
def sum {I : Type} [Fintype I] (K : I → FiniteComplex R) : FiniteComplex R where
  obj := ⨁ (fun i => (K i).obj)
  finite j := by
    let e : (⨁ (fun i => (K i).obj) : Cpx R).X j ≅ ModuleCat.of R (∀ i : I, (K i).obj.X j) := Functor.mapBiproduct (HomologicalComplex.eval (ModuleCat R) (.up ℤ) j)
        (fun i => (K i).obj) ≪≫ ModuleCat.biproductIsoPi (fun i => (K i).obj.X j)
    exact (Module.Finite.equiv_iff e.toLinearEquiv).mpr inferInstance
  zero j hj := by
    let e : (⨁ (fun i => (K i).obj) : Cpx R).X j ≅ ModuleCat.of R (∀ i : I, (K i).obj.X j) := Functor.mapBiproduct (HomologicalComplex.eval (ModuleCat R) (.up ℤ) j)
        (fun i => (K i).obj) ≪≫ ModuleCat.biproductIsoPi (fun i => (K i).obj.X j)
    letI (i : I) := ModuleCat.subsingleton_of_isZero ((K i).zero j hj)
    exact ((ModuleCat.isZero_of_iff_subsingleton (R := R) (M := (∀ i : I, (K i).obj.X j))).mpr inferInstance).of_iso e

abbrev freeModule (R : Type u) [CommRing R] (m : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (Fin m →₀ R)

instance freeModule_finite (m : ℕ) : Module.Finite R (freeModule R m) := by
  change Module.Finite R (Fin m →₀ R)
  infer_instance

/-- The point complex of a finite free module is a genuine finite
biproduct of tensor-unit complexes. -/
def freeSingleIso (m : ℕ) :
    (single (freeModule R m)).obj ≅
      (sum (fun _ : Fin m => single (ModuleCat.of R R))).obj := by
  let F := HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0
  let e : freeModule R m ≅ ⨁ (fun _ : Fin m => ModuleCat.of R R) :=
    (Finsupp.linearEquivFunOnFinite R R (Fin m)).toModuleIso ≪≫
      (ModuleCat.biproductIsoPi (fun _ : Fin m => ModuleCat.of R R)).symm
  exact F.mapIso e ≪≫ Functor.mapBiproduct F _

end FiniteComplex

namespace ComplexTensor

/-- Tensoring commutes with the actual finite biproduct. -/
def sumRightIso (P : FiniteComplex R) {I : Type} [Fintype I]
    (K : I → FiniteComplex R) :
    tensor P.obj (FiniteComplex.sum K).obj ≅
      (FiniteComplex.sum (fun i => finiteTensor P (K i))).obj :=
  Functor.mapBiproduct (leftFunctor P.obj) (fun i => (K i).obj)

/-- The analogous finite biproduct comparison in the other variable. -/
def sumLeftIso (P : FiniteComplex R) {I : Type} [Fintype I]
    (K : I → FiniteComplex R) :
    tensor (FiniteComplex.sum K).obj P.obj ≅
      (FiniteComplex.sum (fun i => finiteTensor (K i) P)).obj :=
  Functor.mapBiproduct (rightFunctor P.obj) (fun i => (K i).obj)

/-- Tensor of a finite free point complex with any connective complex is
the finite biproduct of copies of that complex. -/
def freeSingleTensorIso (W : FiniteComplex R) (m : ℕ) :
    tensor (FiniteComplex.single (FiniteComplex.freeModule R m)).obj W.obj ≅
      (FiniteComplex.sum (fun _ : Fin m => W)).obj :=
  (rightFunctor W.obj).mapIso (FiniteComplex.freeSingleIso m) ≪≫
    sumLeftIso W (fun _ : Fin m => FiniteComplex.single (ModuleCat.of R R)) ≪≫
      biproduct.mapIso (fun _ : Fin m => HomologicalComplex.leftUnitor W.obj)

/-- In tensor products, the lowest supported degrees add. -/
theorem tensor_zero_lower (K L : FiniteComplex R) (a b n : ℤ)
    (hK : ∀ i<a, IsZero (K.obj.X i))
    (hL : ∀ i<b, IsZero (L.obj.X i)) (hn : n<a+b) :
    IsZero ((tensor K.obj L.obj).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n at hij
  by_cases hi : i<a
  · exact (summand_zero_left K.obj L.obj i j (hK i hi)).eq_of_src _ _
  · exact (summand_zero_right K.obj L.obj i j (hL j (by omega))).eq_of_src _ _

end ComplexTensor

end TruthMines.Core.RingTheory.LocalHomological
