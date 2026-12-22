module

public import TruthMines.Core.Geometry.Hodge.HKR.ExteriorKoszul
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Change of generators for native Koszul complexes

Restriction of Clifford contraction at the zero quadratic form is
natural in a linear map that pulls back the covector. In particular,
changes of generators of a diagonal ideal give maps of actual
chain complexes with the expected map in degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable {A M N : Type u} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Contraction commutes with the exterior map and pullback of covectors. -/
theorem ambientContract_map (f : M →ₗ[A] N) (g : N →ₗ[A] A) (x : ExteriorAlgebra A M) :
    ExteriorAlgebra.map f (ambientContract (g.comp f) x) =
      ambientContract g (ExteriorAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero,
      (ExteriorAlgebra.map f).commutes, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    change ExteriorAlgebra.map f
        (ambientContract (g.comp f) (ExteriorAlgebra.ι A m * x)) =
      ambientContract g (ExteriorAlgebra.map f (ExteriorAlgebra.ι A m * x))
    simp only [ambientContract_mul, map_mul, map_sub, map_smul,
      ExteriorAlgebra.map_apply_ι, LinearMap.comp_apply, hx]

/-- Naturality of contraction in consecutive homogeneous degrees. -/
theorem contract_map (f : M →ₗ[A] N) (g : N →ₗ[A] A) (n : ℕ)
    (x : ⋀[A]^(n + 1) M) :
    exteriorPower.map n f (contract (g.comp f) n x) =
      contract g n (exteriorPower.map (n + 1) f x) := by
  apply Subtype.ext
  simp only [exteriorPower.coe_map, contract_coe]
  exact ambientContract_map f g x

/-- The Koszul complex of the actual linear map into the coefficient
ring, using the canonical exterior powers and contraction. -/
def covectorComplex (f : M →ₗ[A] A) : ChainComplex (ModuleCat.{u} A) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of A (⋀[A]^n M))
    (fun n => ModuleCat.ofHom (contract f n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact contract_contract f n x)

theorem covectorComplex_d (f : M →ₗ[A] A) (n : ℕ) :
    (covectorComplex f).d (n + 1) n = ModuleCat.ofHom (contract f n) := by
  simp only [covectorComplex, ChainComplex.of, ChainComplex.of_d]

/-- Pulling back the covector induces a Koszul map by exterior powers
of the given linear map. -/
def covectorComplexMap (f : M →ₗ[A] N) (g : N →ₗ[A] A) :
    covectorComplex (g.comp f) ⟶ covectorComplex g where
  f n := ModuleCat.ofHom (exteriorPower.map n f)
  comm' := by
    intro i j h
    change j + 1 = i at h
    subst i
    simp only [covectorComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (contract_map f g j x).symm

/-- The change-of-generators map respects the usual degree-zero
augmentation to the coefficient ring. -/
theorem covectorComplexMap_zero (f : M →ₗ[A] N) (g : N →ₗ[A] A) :
    (exteriorPower.zeroEquiv A N).toLinearMap.comp ((covectorComplexMap f g).f 0).hom =
      (exteriorPower.zeroEquiv A M).toLinearMap :=
  exteriorPower.zeroEquiv_naturality f

end TruthMines.Core.Geometry.Hodge.Hochschild
