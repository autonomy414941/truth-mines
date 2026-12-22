module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SmoothReductionGroup
public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import Mathlib.Algebra.Exact.Basic

/-!
# The smooth reduction exact sequence over number-field completions

Silverman, *The Arithmetic of Elliptic Curves*, VII.2, Proposition 2.1.
The three groups are the actual identity residue disc, smooth reduction
subgroup, and nonsingular points of the reduced Weierstrass equation. The
proof uses the existing isometric completion embedding into the completed
algebraic closure of the rational p-adic field and the generic reduction
law, including singular special fibers and residue characteristics 2 and 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section CompletedNumberField
open WeierstrassCurve IsLocalRing
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

local notation "τ" => (IsAlgClosed.lift : K →ₐ[ℚ_[p]] ℂ_[p])

/-- The genuine smooth reduction subgroup E₀ for any finite completion of a number field. -/
def placeNativeSmoothReductionSubgroup (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : AddSubgroup W.toAffine.Point :=
  nativeSmoothReductionSubgroup_of_algClosed (τ).toRingHom
    (v.norm_algHom τ) W

/-- The usual reduction on E₀ for any choice of minimal model over the finite completion. -/
def placeNativeSmoothReductionHom (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    placeNativeSmoothReductionSubgroup v W →+ (W.reduction O).toAffine.Point :=
  nativeSmoothReductionHom_of_algClosed (τ).toRingHom
    (v.norm_algHom τ) W

/-- The exact smooth-reduction sequence, with its native identity disc as kernel. -/
private theorem placeNativeSmoothReductionHom_spec (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Function.Surjective (placeNativeSmoothReductionHom v W) ∧
      ∀ P : placeNativeSmoothReductionSubgroup v W,
        placeNativeSmoothReductionHom v W P = 0 ↔ nativeProjectiveSpecializesInfinity W P.val :=
  ⟨nativeSmoothReductionHom_of_algClosed_surjective (τ).toRingHom
      (v.norm_algHom τ) W, fun P ↦
    nativeSmoothReductionHom_of_algClosed_eq_zero_iff (τ).toRingHom
      (v.norm_algHom τ) W P⟩

/-- The genuine identity residue disc E₁ as an additive subgroup. -/
def placeNativeFormalDisc (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] : AddSubgroup W.toAffine.Point where
  carrier := {P | nativeProjectiveSpecializesInfinity W P}
  zero_mem' := trivial
  add_mem' := (nativeFormalDisc_add_isometry_of_algClosed (τ).toRingHom (v.norm_algHom τ) W).1 _ _
  neg_mem' := (nativeFormalDisc_add_isometry_of_algClosed (τ).toRingHom (v.norm_algHom τ) W).2.1 _

/-- The actual inclusion of E₁ into E₀. -/
def placeNativeFormalDisc_inclusion (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    placeNativeFormalDisc v W →+ placeNativeSmoothReductionSubgroup v W :=
  (placeNativeFormalDisc v W).subtype.codRestrict (placeNativeSmoothReductionSubgroup v W)
    (fun P ↦ ⟨0, (nativeSmoothSpecializes_zero_iff W P.val).mpr P.property⟩)

/-- Silverman VII.2.1 on every finite completion of every number field:
the native smooth-reduction sequence is short exact. -/
theorem placeNativeSmoothReduction_shortExact (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Function.Injective (placeNativeFormalDisc_inclusion v W) ∧
    Function.Exact (placeNativeFormalDisc_inclusion v W) (placeNativeSmoothReductionHom v W) ∧
    Function.Surjective (placeNativeSmoothReductionHom v W) := by
  have he := placeNativeSmoothReductionHom_spec v W
  refine ⟨fun P Q h ↦ Subtype.ext (congrArg (fun T : placeNativeSmoothReductionSubgroup v W ↦ T.val) h), ?_, he.1⟩
  intro P
  constructor
  · intro h
    exact ⟨⟨P.val, (he.2 P).mp h⟩, Subtype.ext rfl⟩
  · rintro ⟨Q, rfl⟩
    exact (he.2 _).mpr Q.property

end CompletedNumberField
end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
