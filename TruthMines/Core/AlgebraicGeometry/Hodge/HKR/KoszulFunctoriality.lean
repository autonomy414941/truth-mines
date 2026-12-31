module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorKoszul
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Change of generators for native Koszul complexes

Restriction of Clifford contraction at the zero quadratic form is
natural in a linear map that pulls back the covector. In particular,
the naturality applies to the exactness comparison of different
generators of a diagonal ideal.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u v w

section Maps

variable {A : Type u} [CommRing A] {M : Type v} {N : Type w}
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

end Maps

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]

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

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
