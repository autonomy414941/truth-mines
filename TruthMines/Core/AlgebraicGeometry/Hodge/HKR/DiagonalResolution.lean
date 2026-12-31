module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.PolynomialDiagonal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.PolynomialKoszulHomotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The relative polynomial diagonal projective resolution

Exactness of the Koszul maps is first established over the coefficient ring of the
centered chart. It transfers to the actual enveloping-module complex by
elementwise exactness. The coefficient division homotopy is not asserted to be
linear over the enveloping algebra.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The actual degree-`n` term of the enveloping-module Koszul resolution. -/
abbrev DiagonalTerm (n : ℕ) :=
  Koszul.Term (Poly R m) (Envelope R m) (Fin m) n

/-- The Koszul differential on the actual diagonal differences. -/
abbrev diagonalD (n : ℕ) : DiagonalTerm R m (n + 1) →ₗ[Envelope R m] DiagonalTerm R m n :=
  Koszul.differential (difference R m) n

/-- Transport the polynomial coefficient of an exterior term into centered coordinates. -/
def termCoordinates (n : ℕ) :
    DiagonalTerm R m n ≃ₗ[Poly R m] Koszul.PolyTerm (Poly R m) (Fin m) n :=
  TensorProduct.congr (coordinates R m).toLinearEquiv (LinearEquiv.refl _ _)

@[simp] theorem termCoordinates_tmul (n : ℕ) (p : Envelope R m)
    (w : ⋀[Poly R m]^n (Fin m → Poly R m)) :
    termCoordinates R m n (p ⊗ₜ[Poly R m] w) = coordinates R m p ⊗ₜ[Poly R m] w := rfl

theorem termCoordinates_d (n : ℕ) (z : DiagonalTerm R m (n + 1)) :
    termCoordinates R m n (diagonalD R m n z) =
      Koszul.polynomialD n (termCoordinates R m (n + 1) z) := by
  simpa only [termCoordinates, coordinates_difference] using
    Koszul.differential_congr (coordinates R m) (difference R m) n z

private theorem termCoordinates_comp_d (n : ℕ) :
    (Koszul.polynomialD n).restrictScalars (Poly R m) ∘ₗ (termCoordinates R m (n + 1)).toLinearMap =
      (termCoordinates R m n).toLinearMap ∘ₗ (diagonalD R m n).restrictScalars (Poly R m) :=
  LinearMap.ext fun z => (termCoordinates_d R m n z).symm

theorem diagonal_exact_succ (n : ℕ) :
    Function.Exact (diagonalD R m (n + 1)) (diagonalD R m n) :=
  (Function.Exact.iff_of_ladder_linearEquiv (termCoordinates_comp_d R m (n + 1))
    (termCoordinates_comp_d R m n)).mp (Koszul.polynomial_exact_succ n)

/-- Consecutive diagonal differentials compose to zero. -/
theorem diagonal_square (n : ℕ) :
    (diagonalD R m n).comp (diagonalD R m (n + 1)) = 0 :=
  LinearMap.ext fun z => Koszul.differential_sq (difference R m) n z

/-- The Koszul complex of the actual polynomial diagonal as enveloping modules. -/
def diagonalComplex : ChainComplex (ModuleCat.{u} (Envelope R m)) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of (Envelope R m) (DiagonalTerm R m n))
    (fun n => ModuleCat.ofHom (diagonalD R m n))
    (fun n => ModuleCat.hom_ext (diagonal_square R m n))

@[simp] theorem diagonalComplex_d (n : ℕ) :
    (diagonalComplex R m).d (n + 1) n = ModuleCat.ofHom (diagonalD R m n) := by
  simp only [diagonalComplex, ChainComplex.of, ChainComplex.of_d]

theorem diagonalComplex_exactAt_succ (n : ℕ) : (diagonalComplex R m).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((diagonalComplex R m).d ((n + 1) + 1) (n + 1))
    ((diagonalComplex R m).d (n + 1) n)
  rw [diagonalComplex_d, diagonalComplex_d]
  exact diagonal_exact_succ R m n

/-- The augmentation underlying the multiplication morphism over the coefficient algebra. -/
def augOverBase : DiagonalTerm R m 0 →ₗ[Poly R m] Poly R m :=
  Koszul.zeroAugmentation ∘ₗ (termCoordinates R m 0).toLinearMap

private theorem augOverBase_tmul (p : Envelope R m)
    (w : ⋀[Poly R m]^0 (Fin m → Poly R m)) :
    augOverBase R m (p ⊗ₜ[Poly R m] w) =
      Algebra.TensorProduct.lmul'' R p * exteriorPower.zeroEquiv _ _ w := by
  rw [augOverBase, LinearMap.comp_apply, LinearEquiv.coe_coe, termCoordinates_tmul,
    Koszul.zeroAugmentation_tmul]
  change evaluateZero R m (coordinates R m p) * _ = _
  rw [evaluateZero_coordinates]

/-- Augmentation by multiplication, a morphism to the actual diagonal module. -/
def diagonalAugmentation : (diagonalComplex R m).X 0 ⟶ diagonalModule R m :=
  ModuleCat.ofHom (X := (diagonalComplex R m).X 0) (Y := diagonalModule R m)
    { toFun := augOverBase R m
      map_add' := map_add _
      map_smul' := fun p z => by
        change Envelope R m at p
        change DiagonalTerm R m 0 at z
        change augOverBase R m (p • z) =
          Algebra.TensorProduct.lmul'' R p * augOverBase R m z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
          rw [show (p • (x + y) : DiagonalTerm R m 0) = p • x + p • y from smul_add p x y,
            map_add, hx, hy, map_add, mul_add]
        | tmul s w =>
          change augOverBase R m ((p * s) ⊗ₜ[Poly R m] w) =
            Algebra.TensorProduct.lmul'' R p * augOverBase R m (s ⊗ₜ[Poly R m] w)
          rw [augOverBase_tmul, augOverBase_tmul, map_mul, mul_assoc] }

@[simp] theorem diagonalAugmentation_tmul (p : Envelope R m)
    (w : ⋀[Poly R m]^0 (Fin m → Poly R m)) :
    diagonalAugmentation R m (p ⊗ₜ[Poly R m] w) =
      Algebra.TensorProduct.lmul'' R p * exteriorPower.zeroEquiv _ _ w :=
  augOverBase_tmul R m p w

private theorem augExact :
    Function.Exact (diagonalD R m 0) (augOverBase R m) :=
  (Function.Exact.iff_of_ladder_linearEquiv (termCoordinates_comp_d R m 0)
    (e₃ := LinearEquiv.refl (Poly R m) (Poly R m)) (by rfl)).mp Koszul.polynomial_exact_zero

/-- The Koszul augmentation annihilates the degree-one boundaries. -/
theorem diagonalAugmentation_d :
    (diagonalComplex R m).d 1 0 ≫ diagonalAugmentation R m = 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, diagonalComplex_d]
  ext z
  exact (augExact R m _).2 ⟨z, rfl⟩

private theorem diagonalAugmentation_epi : Epi (diagonalAugmentation R m) := by
  rw [ModuleCat.epi_iff_surjective]
  intro a
  change Poly R m at a
  use algebraMap (Poly R m) (Envelope R m) a ⊗ₜ[Poly R m] (exteriorPower.zeroEquiv _ _).symm 1
  have ha : Algebra.TensorProduct.lmul'' R (algebraMap (Poly R m) (Envelope R m) a) = a :=
    (Algebra.TensorProduct.lmul'' R : Envelope R m →ₐ[Poly R m] Poly R m).commutes a
  rw [diagonalAugmentation_tmul, ha, LinearEquiv.apply_symm_apply, mul_one]

private theorem diagonalAugmentation_exact :
    (ShortComplex.mk ((diagonalComplex R m).d 1 0) (diagonalAugmentation R m)
      (diagonalAugmentation_d R m)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((diagonalComplex R m).d 1 0) (diagonalAugmentation R m)
  rw [show (1 : ℕ) = 0 + 1 from rfl, diagonalComplex_d]
  exact augExact R m

/-- The multiplication module has the polynomial diagonal Koszul projective resolution. -/
def diagonalResolution : ProjectiveResolution (diagonalModule R m) where
  complex := diagonalComplex R m
  projective n := by
    change Projective (ModuleCat.of (Envelope R m) (DiagonalTerm R m n))
    let _ : Module.Free (Envelope R m) (DiagonalTerm R m n) :=
      .of_basis (((Pi.basisFun (Poly R m) (Fin m)).exteriorPower n).baseChange (Envelope R m))
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨diagonalAugmentation R m, diagonalAugmentation_d R m⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨diagonalAugmentation_exact R m, diagonalAugmentation_epi R m⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
          (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
            ChainComplex.toSingle₀Equiv_symm_apply_f_zero])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact diagonalComplex_exactAt_succ R m n
      · exact ChainComplex.exactAt_succ_single_obj _ n⟩

end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR
