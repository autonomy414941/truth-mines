module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulLocalComparison
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Checking positive Koszul exactness at maximal localizations

This file uses Mathlib's elementwise localization criterion. If the
localized covector hits one, left wedge by a preimage is the
contracting homotopy.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable {D V : Type u} [CommRing D] [AddCommGroup V] [Module D V]

/-- A covector hitting one has exact Koszul differentials in positive degrees. -/
theorem exact_contract_of_hits_one (f : V →ₗ[D] D) (v : V) (hv : f v = 1) (n : ℕ) :
    Function.Exact (contract f (n + 1)) (contract f n) := by
  intro z
  constructor
  · intro hz
    refine ⟨wedge v (n + 1) z, ?_⟩
    rw [contract_wedge_succ, hz, hv, one_smul, map_zero, sub_zero]
  · rintro ⟨w, rfl⟩
    exact contract_contract f n w

private theorem localizedMap_tensor {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module D M] [Module D N] (p : Submonoid D) (L : Type u) [CommRing L] [Algebra D L]
    [IsLocalization p L] (f : M →ₗ[D] N) :
    IsLocalizedModule.map p (TensorProduct.mk D L M 1) (TensorProduct.mk D L N 1) f =
      (AlgebraTensorModule.lTensor L L f).restrictScalars D := by
  apply IsLocalizedModule.linearMap_ext p (TensorProduct.mk D L M 1) (TensorProduct.mk D L N 1)
  exact IsLocalizedModule.map_comp p _ _ f

/-- Exactness after localization of the covector at every maximal ideal
detects exactness of the original differentials. -/
theorem exact_contract_of_maximal (f : V →ₗ[D] D) (n : ℕ)
    (h : ∀ (p : Ideal D) [p.IsMaximal],
      Function.Exact (contract (extendCovector (Localization.AtPrime p) f) (n + 1))
        (contract (extendCovector (Localization.AtPrime p) f) n)) :
    Function.Exact (contract f (n + 1)) (contract f n) := by
  refine exact_of_isLocalized_maximal
    (fun p _ => Localization.AtPrime p ⊗[D] (⋀[D]^(n + 2) V))
    (fun p _ => TensorProduct.mk D (Localization.AtPrime p) _ 1)
    (fun p _ => Localization.AtPrime p ⊗[D] (⋀[D]^(n + 1) V))
    (fun p _ => TensorProduct.mk D (Localization.AtPrime p) _ 1)
    (fun p _ => Localization.AtPrime p ⊗[D] (⋀[D]^n V))
    (fun p _ => TensorProduct.mk D (Localization.AtPrime p) _ 1)
    (contract f (n + 1)) (contract f n) ?_
  intro p hp
  let L := Localization.AtPrime p
  rw [localizedMap_tensor, localizedMap_tensor]
  change Function.Exact (AlgebraTensorModule.lTensor L L (contract f (n + 1)))
    (AlgebraTensorModule.lTensor L L (contract f n))
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := exteriorBaseChange D L V (n + 2)) (e₂ := exteriorBaseChange D L V (n + 1))
    (e₃ := exteriorBaseChange D L V n) ?_ ?_).mp (h p)
  · exact LinearMap.ext (fun z => (exteriorBaseChange_contract L f (n + 1) z).symm)
  · exact LinearMap.ext (fun z => (exteriorBaseChange_contract L f n z).symm)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
