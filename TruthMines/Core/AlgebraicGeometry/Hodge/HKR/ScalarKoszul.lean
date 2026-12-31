module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulBaseChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive

/-!
# Extending a coordinate Koszul complex along a tower

The comparison is compatible with the actual scalar-extension functor.
This turns the localized polynomial resolution into the ordinary Koszul
complex on the images of the diagonal differences.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings
open TensorProduct TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable {A S U : Type u} {I : Type} [CommRing A] [CommRing S] [CommRing U]
  [Algebra A S] [Algebra S U] [Algebra A U] [IsScalarTower A S U]
  [Fintype I]


/-- The coordinate Koszul complex with the possibly different ring of
coordinates and ring of coefficients displayed explicitly. -/
def scalarKoszulComplex (x : I → S) : ChainComplex (ModuleCat.{u} S) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of S (Term A S I n))
    (fun n => ModuleCat.ofHom (differential x n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (differential_sq x n)))

@[simp] theorem scalarKoszulComplex_d (x : I → S) (n : ℕ) :
    (scalarKoszulComplex (A := A) x).d (n + 1) n = ModuleCat.ofHom (differential x n) := by
  simp only [scalarKoszulComplex, ChainComplex.of, ChainComplex.of_d]

variable [LinearOrder I]

/-- On each term, combine the two scalar extensions and use the
graded exterior base-change isomorphism. -/
def extendCoordinateTerm (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap S U)).obj (ModuleCat.of S (Term A S I n)) ≅
      ModuleCat.of U (⋀[U]^n (I → U)) := by
  let V := (ModuleCat.restrictScalars (algebraMap S U)).obj (ModuleCat.of U U)
  letI : Module U V := inferInstanceAs (Module U U)
  letI : IsScalarTower S U V :=
    ⟨fun s u v => by
      change (s • u) * (show U from v) = algebraMap S U s * (u * (show U from v))
      rw [Algebra.smul_def, mul_assoc]⟩
  let eV : V ≃ₗ[U] U :=
    { AddEquiv.refl U with
      map_smul' := fun _ _ => rfl }
  exact (((AlgebraTensorModule.congr eV (LinearEquiv.refl S (Term A S I n))).trans
    (AlgebraTensorModule.cancelBaseChange A S U U (⋀[A]^n (I → A)))).trans
      (coordinateExteriorBaseChange A U I n)).toModuleIso

@[simp] theorem extendCoordinateTerm_tmul (n : ℕ) (u : U) (s : S)
    (v : ⋀[A]^n (I → A)) :
    (extendCoordinateTerm (I := I) n).hom
        (u ⊗ₜ[S,algebraMap S U] (s ⊗ₜ[A] v)) =
      coordinateExteriorBaseChange A U I n ((s • u) ⊗ₜ[A] v) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The scalar-extended coordinate complex is the native covector complex
of the images of its given generators. -/
def extendCoordinateComplex (x : I → S) :
    ((ModuleCat.extendScalars (algebraMap S U)).mapHomologicalComplex _).obj
        (scalarKoszulComplex (A := A) x) ≅
      covectorComplex (coordinateCovector (fun i => algebraMap S U (x i))) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => extendCoordinateTerm n) (by
    intro i j h
    change j + 1 = i at h
    subst i
    simp only [Functor.mapHomologicalComplex_obj_d, scalarKoszulComplex_d, covectorComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change
      contract (coordinateCovector (fun i => algebraMap S U (x i))) j
        ((extendCoordinateTerm (I := I) (j + 1)).hom z) =
      (extendCoordinateTerm (I := I) j).hom
        ((ModuleCat.extendScalars (algebraMap S U)).map
          (ModuleCat.ofHom (differential x j)) z)
    change TensorProduct S
      ((ModuleCat.restrictScalars (algebraMap S U)).obj (ModuleCat.of U U))
      (Term A S I (j + 1)) at z
    induction z using TensorProduct.inductionOn with
    | add p q hp hq =>
      rw [show (extendCoordinateTerm (I := I) (j + 1)).hom (p + q) =
        (extendCoordinateTerm (I := I) (j + 1)).hom p +
        (extendCoordinateTerm (I := I) (j + 1)).hom q from
          map_add (extendCoordinateTerm (I := I) (j + 1)).hom.hom p q]
      rw [map_add, hp, hq]
      rw [show ((ModuleCat.extendScalars (algebraMap S U)).map
            (ModuleCat.ofHom (differential x j))).hom (p + q) = _ from map_add _ p q]
      exact (map_add (extendCoordinateTerm (I := I) j).hom.hom _ _).symm
    | tmul u v =>
      change U at u
      induction v using TensorProduct.inductionOn with
      | add p q hp hq =>
        erw [TensorProduct.tmul_add]
        rw [show (extendCoordinateTerm (I := I) (j + 1)).hom
              ((u ⊗ₜ[S,algebraMap S U] p) + (u ⊗ₜ[S,algebraMap S U] q)) = _ from
          map_add (extendCoordinateTerm (I := I) (j + 1)).hom.hom _ _]
        rw [map_add, hp, hq]
        rw [show ((ModuleCat.extendScalars (algebraMap S U)).map
              (ModuleCat.ofHom (differential x j))).hom
              ((u ⊗ₜ[S,algebraMap S U] p) + (u ⊗ₜ[S,algebraMap S U] q)) = _ from
            map_add _ _ _]
        exact (map_add (extendCoordinateTerm (I := I) j).hom.hom _ _).symm
      | tmul s w =>
        change
          contract (coordinateCovector (fun i => algebraMap S U (x i))) j
            ((extendCoordinateTerm (I := I) (j + 1)).hom
              (u ⊗ₜ[S,algebraMap S U] (s ⊗ₜ[A] w))) =
          (extendCoordinateTerm (I := I) j).hom
              (u ⊗ₜ[S,algebraMap S U] differential x j (s ⊗ₜ[A] w))
        erw [extendCoordinateTerm_tmul]
        rw [← coordinateExteriorBaseChange_differential]
        simp only [differential_tmul, TensorProduct.tmul_sum, map_sum]
        change ∑ i, coordinateExteriorBaseChange A U I j
            ((algebraMap S U (x i) * (s • u)) ⊗ₜ[A] contract (LinearMap.proj i) j w) = _
        refine Finset.sum_congr rfl (fun i _ => ?_)
        let w' := contract (LinearMap.proj i) j w
        have hs : algebraMap S U (x i) * (s • u) = (x i * s) • u := by
          simp only [Algebra.smul_def, map_mul, mul_assoc]
        exact (congrArg (fun a : U => coordinateExteriorBaseChange A U I j (a ⊗ₜ[A] w')) hs).trans
          (extendCoordinateTerm_tmul (I := I) j u (x i * s) w').symm)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
