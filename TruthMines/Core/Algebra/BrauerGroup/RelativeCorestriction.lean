/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.RelativeRestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteCorestriction
public import Mathlib.GroupTheory.Index

/-!
# Brauer transfer for finite Galois splitting towers

Using the proven restriction square and native finite-group transfer,
corestriction on relative Brauer groups is defined for every
intermediate field and its composite with scalar extension is the
degree power. In particular finite relative groups are killed by
the extension degree, without cyclicity.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K E L : Type u} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]

/-- The actual Galois subgroup fixing the intermediate field. -/
abbrev intermediateGaloisSubgroup :=
  (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range

/-- Identify the native Galois automorphisms over E with their
actual range subgroup over K. -/
def intermediateGaloisEquiv :
    Gal(L/E) ≃* intermediateGaloisSubgroup (K := K) (E := E) (L := L) :=
  MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)

local notation "H" => intermediateGaloisSubgroup (K := K) (E := E) (L := L)
local notation "i" => intermediateGaloisEquiv (K := K) (E := E) (L := L)

theorem intermediateGaloisEquiv_symm_apply (g : H) :
    ((i).symm g).restrictScalars K = g.val :=
  MonoidHom.apply_ofInjective_symm (AlgEquiv.restrictScalarsHom_injective K) g

/-- The coefficient map from the actual E-Galois representation
back to the restricted K-Galois representation on the subgroup. -/
def factorRepSubgroupCoefficient : res (i).symm.toMonoidHom (factorRep E L) ⟶
    res (H).subtype (factorRep K L) := by
  refine Rep.ofHom ⟨LinearMap.id,?_⟩
  intro g
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  change ((i).symm g) a.toMul.val = g.val a.toMul.val
  exact congrArg (fun s : Gal(L/K) => s a.toMul.val) (intermediateGaloisEquiv_symm_apply g)

variable [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional E L]
  [IsGalois K L] [IsGalois E L]

theorem intermediateGaloisSubgroup_index :
    (H).index = Module.finrank K E := by
  have hc : Nat.card H = Module.finrank E L :=
    (Nat.card_congr ((i).toEquiv.symm)).trans (IsGalois.card_aut_eq_finrank E L)
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := E) (M := L))
  rw [← hc,(H).index_mul_card,IsGalois.card_aut_eq_finrank K L,hc,Module.finrank_mul_finrank K E L]

/-- Corestriction of the universe-compatible native field-unit H²
through actual finite Galois intermediate fields. -/
def factorRepH2Corestriction :
    H2 (factorRep E L) →ₗ[ULift.{u} ℤ] H2 (factorRep K L) :=
  (finiteCorestriction H (factorRep K L) 2).comp
    (groupCohomology.map (i).symm.toMonoidHom factorRepSubgroupCoefficient 2).hom

omit [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
theorem factorRepH2Restriction_subgroup (x : H2 (factorRep K L)) :
    groupCohomology.map (i).symm.toMonoidHom factorRepSubgroupCoefficient 2
      (factorRepH2Restriction (E := E) x) =
        finiteSubgroupRestriction H (factorRep K L) 2 x := by
  obtain ⟨z,rfl⟩ := factorSet_surjective (K := K) (L := L) x
  rw [factorRepH2Restriction_π,H2π_comp_map_apply]
  change H2π _ _ = groupCohomology.map (H).subtype (𝟙 _) 2 (H2π _ z)
  rw [H2π_comp_map_apply]
  congr 1
  apply Subtype.ext
  funext p
  change z (((i).symm p.1).restrictScalars K,((i).symm p.2).restrictScalars K) =
    z (p.1.val,p.2.val)
  rw [intermediateGaloisEquiv_symm_apply,intermediateGaloisEquiv_symm_apply]

theorem factorRepH2Corestriction_restriction (x : H2 (factorRep K L)) :
    factorRepH2Corestriction (E := E) (factorRepH2Restriction (E := E) x) =
      Module.finrank K E • x := by
  change finiteCorestriction H (factorRep K L) 2
    (groupCohomology.map (i).symm.toMonoidHom factorRepSubgroupCoefficient 2
      (factorRepH2Restriction (E := E) x)) = _
  rw [factorRepH2Restriction_subgroup,finiteCorestriction_restriction,
    intermediateGaloisSubgroup_index]

/-- The transfer in the actual relative Brauer groups, transported
through the established native finite Galois comparison. -/
def relativeBrauerCorestriction : relativeBrauerGroup E L →* relativeBrauerGroup K L :=
  (relativeBrauerH2Equiv (K := K) (L := L)).toMonoidHom.comp
    ((factorRepH2Corestriction (K := K) (E := E) (L := L)).toAddMonoidHom.toMultiplicative.comp
      (relativeBrauerH2Equiv (K := E) (L := L)).symm.toMonoidHom)

/-- Transfer after actual scalar extension is the exact degree power. -/
theorem relativeBrauerCorestriction_restriction (x : relativeBrauerGroup K L) :
    relativeBrauerCorestriction (E := E) (relativeBrauerRestriction (E := E) x) =
      x ^ Module.finrank K E := by
  obtain ⟨y,rfl⟩ := (relativeBrauerH2Equiv (K := K) (L := L)).surjective x
  rw [relativeBrauerH2Equiv_restriction]
  change relativeBrauerH2Equiv (Multiplicative.ofAdd
    (factorRepH2Corestriction (E := E)
      ((relativeBrauerH2Equiv (K := E) (L := L)).symm
        (relativeBrauerH2Equiv (Multiplicative.ofAdd (factorRepH2Restriction (E := E) y.toAdd)))).toAdd)) =
    _
  rw [MulEquiv.symm_apply_apply]
  change relativeBrauerH2Equiv (Multiplicative.ofAdd
    (factorRepH2Corestriction (E := E) (factorRepH2Restriction (E := E) y.toAdd))) = _
  rw [factorRepH2Corestriction_restriction]
  exact map_pow (relativeBrauerH2Equiv (K := K) (L := L)) y (Module.finrank K E)

/-- A relative class split by the intermediate field is annihilated
by the degree of that field, including nonnormal intermediate fields. -/
theorem relativeBrauer_pow_of_restriction_eq_one (x : relativeBrauerGroup K L)
    (hx : relativeBrauerRestriction (E := E) x = 1) :
    x ^ Module.finrank K E = 1 := by
  rw [← relativeBrauerCorestriction_restriction (E := E) x,hx,map_one]

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois E L] in
/-- The finite relative Brauer group is annihilated by the actual
Galois extension degree, without requiring cyclicity. -/
theorem relativeBrauer_pow_finrank (x : relativeBrauerGroup K L) :
    x ^ Module.finrank K L = 1 := by
  apply relativeBrauer_pow_of_restriction_eq_one (E := L)
  apply Subtype.ext
  exact x.prop

end TruthMines.Core.Algebra.BrauerGroup
