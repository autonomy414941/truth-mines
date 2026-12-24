/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.UnitarySatakeRoots
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalParameterCriterion

/-! # Reciprocal Satake roots of the smooth local dual without unitarity

The local theorem works for arbitrary smooth representations with a native
scalar spherical character. It needs no unitary form or local admissibility. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke Representation TruthMines.Core.NumberTheory.Arith

variable {K V : Type*} [Field K] [NumberField K] {n : ℕ} [AddCommGroup V] [Module ℂ V]

theorem evaluate_inverse_central_one (v : FinPlace K) (a : SatakeParameter (n+1)) :
    parameterCharacter a (finitePlaceNormalizedSatake n v (trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)⁻¹ (sphericalCosetSupport_finite v _))) =
    parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v
      (cartanOperator v (constantCartanWeight (n+1) 1))) := by
  have invcos : trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)⁻¹ (sphericalCosetSupport_finite v _) =
      cartanOperator v (constantCartanWeight (n+1) (-1)) := by
    simp only [scalarDiagonal_inv_one, cartanOperator]
  rw [invcos, finitePlaceNormalizedSatake_central, finitePlaceNormalizedSatake_central,
    ← elementaryLaurent_top, parameterCharacter_reciprocal_elementary a _ le_rfl,
    Nat.sub_self, parameterCharacter_elementary_zero, one_mul]

theorem evaluate_inverse_jump (v : FinPlace K) (a : SatakeParameter (n+1)) (i : Fin n) :
    parameterCharacter a (finitePlaceNormalizedSatake n v (trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (jumpCartanWeight i).val)⁻¹ (sphericalCosetSupport_finite v _))) =
    parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i))) := by
  rw [inverse_jump_trueDoubleCoset, map_mul, map_mul, finitePlaceNormalizedSatake_minuscule,
    finitePlaceNormalizedSatake_central, finitePlaceNormalizedSatake_minuscule, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, normalizationUnit_complement, parameterCharacter_reciprocal_elementary a _ (by omega)]
  have hr : n-i.rev.val = n+1-(n-i.val) := by rw [Fin.val_rev]; omega
  rw [hr, mul_assoc]

/-- Reciprocal roots give the intrinsic parameter of the genuine smooth
contragredient of any smooth local representation with a Satake parameter,
irrespective of the dimension of its fixed space. -/
theorem IsLocalSatakeParameter.smoothContragredient
    {v : FinPlace K} {τ : Representation ℂ (FinitePlaceGL (n+1) v) V}
    (hτ : IsSmooth τ) {a : SatakeParameter (n+1)} (ha : IsLocalSatakeParameter v τ a) :
    IsLocalSatakeParameter v (Spherical.smoothContragredient τ) a.reciprocal := by
  let H := Hyperspecial (n+1) v
  have ho : IsOpen (H : Set (FinitePlaceGL (n+1) v)) := finitePlaceIntegralSubgroup_isOpen (n+1) v
  have hc : IsCompact (H : Set (FinitePlaceGL (n+1) v)) := finitePlaceIntegralSubgroup_isCompact (n+1) v
  let : Nontrivial (invariants (τ.comp H.subtype)) := ha.1
  refine ⟨(smoothContragredientFixedEquiv τ hτ H ho hc).toEquiv.nontrivial,?_⟩
  let D := Spherical.smoothContragredient τ
  have gen (h : AscendingWeight (n+1))
      (he : parameterCharacter a (finitePlaceNormalizedSatake n v (trueDoubleCoset ℂ H
        (uniformizerDiagonal v h.val)⁻¹ (sphericalCosetSupport_finite v _))) =
        parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v (cartanOperator v h))) :
      localHeckeAction v D (cartanOperator v h) =
        algebraMap ℂ (Module.End ℂ (sphericalInvariants v D))
          (parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v (cartanOperator v h))) := by
    let g := uniformizerDiagonal v h.val
    apply LinearMap.ext
    intro x
    exact (trueDoubleCoset_acts H g (sphericalCosetSupport_finite v g) D x).trans
      ((smoothContragredient_doubleCoset_character τ hτ H ho hc g _ _ (finitePlace_card_inverse_doubleCoset v g)
        _ (ha.cosetAction g⁻¹) x).trans (congrArg (fun z : ℂ => z • x) he))
  apply localHeckeHom_ext_generators
  · exact gen _ (evaluate_inverse_central_one v a)
  · intro i
    exact gen _ (evaluate_inverse_jump v a i)

end TruthMines.Core.NumberTheory.Automorphic.Spherical
