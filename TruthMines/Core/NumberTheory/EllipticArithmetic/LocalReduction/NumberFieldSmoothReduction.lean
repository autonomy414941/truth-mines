module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SmoothReductionGroup
public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import Mathlib.Algebra.Exact.Basic
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscFiniteIndex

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
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers)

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

/-- An affine point outside the actual smooth-specialization subgroup has
integral coordinates and a singular specialization in the minimal model. -/
theorem exists_integral_singular_specialization (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hP : Affine.Point.some x y h ∉ placeNativeSmoothReductionSubgroup v W) :
    ∃ X Y : O, (X : K) = x ∧ (Y : K) = y ∧ (W.integralModel O).toAffine.Equation X Y ∧
      ¬ (W.reduction O).toAffine.Nonsingular (residue O X) (residue O Y) := by
  rcases nativeAffine_nonintegral_to_infinity W (normIntegral_of_isIntegral W) h with
    ⟨hx,hy⟩ | hInf
  · let X : O := ⟨x,mem_integers.mpr hx⟩
    let Y : O := ⟨y,mem_integers.mpr hy⟩
    let U := W.integralModel O
    have hU : U.map (algebraMap O K) = W := baseChange_integralModel_eq O W
    have hEq : U.toAffine.Equation X Y := by
      apply (U.toAffine.map_equation (IsFractionRing.injective O K) X Y).mp
      change (U.map (algebraMap O K)).toAffine.Equation x y
      rw [hU]
      exact h.1
    refine ⟨X,Y,rfl,rfl,hEq,?_⟩
    intro hN
    exact hP ⟨.some (residue O X) (residue O Y) hN,X,Y,rfl,rfl,rfl,rfl⟩
  · exact (hP ⟨0,hInf⟩).elim

/-- An affine point of a good-reduction minimal equation belongs to the
genuine smooth reduction subgroup. -/
theorem some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal O] (hGood : W.HasGoodReduction O)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W := by
  by_contra hSing
  obtain ⟨X,Y,_,_,hEq,hSingR⟩ := exists_integral_singular_specialization v W h hSing
  let : (W.reduction O).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction O).mp hGood
  have hr : (W.reduction O).toAffine.Equation (residue O X) (residue O Y) :=
    hEq.map (residue O)
  exact hSingR ((W.reduction O).toAffine.equation_iff_nonsingular.mp hr)

/-- The genuine identity residue disk E₁ as an additive subgroup. -/
def placeNativeFormalDisc (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] : AddSubgroup W.toAffine.Point :=
  nativeFormalDisc_of_algClosed (τ).toRingHom (v.norm_algHom τ) W

/-- The actual inclusion of E₁ into E₀. -/
def placeNativeFormalDisc_inclusion (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    placeNativeFormalDisc v W →+ placeNativeSmoothReductionSubgroup v W :=
  nativeFormalDisc_inclusion_of_algClosed (τ).toRingHom (v.norm_algHom τ) W

/-- Silverman VII.2.1 on every finite completion of every number field:
the native smooth-reduction sequence is short exact. -/
theorem placeNativeSmoothReduction_shortExact (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Function.Injective (placeNativeFormalDisc_inclusion v W) ∧
    Function.Exact (placeNativeFormalDisc_inclusion v W) (placeNativeSmoothReductionHom v W) ∧
    Function.Surjective (placeNativeSmoothReductionHom v W) :=
  nativeSmoothReduction_shortExact_of_algClosed (τ).toRingHom (v.norm_algHom τ) W

end CompletedNumberField
end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
