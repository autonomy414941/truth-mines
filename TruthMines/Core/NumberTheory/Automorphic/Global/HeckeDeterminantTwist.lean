/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.CFT.Hecke
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerPeriod
import Mathlib.Topology.Algebra.Group.Matrix

/-! Finite-order determinant twists on genuine adelic cuspidal functions. -/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix MeasureTheory NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The native finite-order idele class character pulled back along the actual
adelic determinant, as a nonzero complex scalar. -/
def heckeDetCharacter (n : ℕ) (η : CFT.Hecke K) : AdelicGL n K →* ℂˣ :=
  (Units.map (algebraMap _ ℂ).toMonoidHom).comp
    (η.toChar.toUnits.comp (Idele.unitsEquiv.symm.toMonoidHom.comp GeneralLinearGroup.det))

private theorem detChar_val (η : CFT.Hecke K) (g : AdelicGL n K) :
    (heckeDetCharacter n η g : ℂ) =
      (η (Idele.unitsEquiv.symm (GeneralLinearGroup.det g)) : ℂ) := rfl

@[simp] theorem heckeDetCharacter_rational (η : CFT.Hecke K)
    (γ : GeneralLinearGroup (Fin n) K) : heckeDetCharacter n η (rationalGL n K γ) = 1 := by
  apply Units.ext
  rw [detChar_val, rationalGL, GeneralLinearGroup.map_det]
  change (η (Idele.diag (GeneralLinearGroup.det γ)) : ℂ) = 1
  simp

private theorem detChar_pattern (η : CFT.Hecke K) (r : Pattern n) (u : r.grp (Adele K)) :
    heckeDetCharacter n η u.val = 1 := by
  have h : GeneralLinearGroup.det u.val = 1 := Units.ext ((r.fits u).det)
  apply Units.ext
  rw [detChar_val, h]
  simp

private theorem continuous_detChar_val (η : CFT.Hecke K) :
    Continuous fun g : AdelicGL n K => (heckeDetCharacter n η g : ℂ) :=
  ((η.locallyConstant.comp (fun z => (z : ℂ))).comp_continuous
    (Idele.continuous_unitsEquiv_symm.comp GeneralLinearGroup.continuous_det)).continuous

/-- After embedding one local matrix, its determinant twist is the actual
local component of the same Hecke character evaluated on its determinant. -/
theorem heckeDetCharacter_placeGLEmbed (η : CFT.Hecke K) (v : Place K) (g : PlaceGL n v) :
    (heckeDetCharacter n η (placeGLEmbed n v g) : ℂ) =
      (η.component v (GeneralLinearGroup.det g) : ℂ) := by
  rw [detChar_val, CFT.Hecke.component_apply]
  suffices h : Idele.unitsEquiv.symm (GeneralLinearGroup.det (placeGLEmbed n v g)) =
        Idele.single v (GeneralLinearGroup.det g) by rw [h]
  apply Subtype.ext
  funext w
  have hd (a : AdelicGL n K) :
      (Idele.unitsEquiv.symm (GeneralLinearGroup.det a)) w =
        GeneralLinearGroup.det (adelicGLEval n w a) := by
    rw [adelicGLEval, GeneralLinearGroup.map_det]
    rfl
  change (Idele.unitsEquiv.symm (GeneralLinearGroup.det (placeGLEmbed n v g))) w =
    (Idele.single v (GeneralLinearGroup.det g)) w
  rw [hd]
  by_cases he : w = v
  · subst w
    rw [adelicGLEval_placeGLEmbed_same, Idele.single_same]
  · rw [adelicGLEval_placeGLEmbed_ne n he, map_one, Idele.single_ne he]

/-- Twisting by an idele class character preserves every rational parabolic
constant-term vanishing condition, not only the standard Borel condition. -/
theorem isCuspidalAutomorphicFunction_heckeDetTwist
    (η : CFT.Hecke K) {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ) :
    IsCuspidalAutomorphicFunction fun g => (heckeDetCharacter n η g : ℂ) * φ g where
  continuous := (continuous_detChar_val η).mul hφ.continuous
  left_invariant γ g := by simp [map_mul, hφ.left_invariant γ g]
  parabolic_constantTerm_zero f hf γ g := by
    let r := Pattern.ofLT f
    have h (u : r.grp (Adele K)) :
        heckeDetCharacter n η (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g) =
          heckeDetCharacter n η g := by
      simp only [map_mul, map_inv, heckeDetCharacter_rational, detChar_pattern, inv_one, one_mul]
    change (∫ u in PatternUnipotent.fundamentalDomain r K,
      (heckeDetCharacter n η (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g) : ℂ) *
        φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g)
        ∂(PatternUnipotent.adelicHaar r K)) = 0
    simp_rw [h]
    rw [integral_const_mul, hφ.parabolic_constantTerm_zero f hf γ g, mul_zero]

/-- On actual automorphic functions the determinant twist intertwines the
right-translation action with its twist by exactly the same character. -/
def heckeDetTwist (η : CFT.Hecke K) :
    cuspidalFunctionSubmodule n K →ₗ[ℂ] cuspidalFunctionSubmodule n K where
  toFun φ := ⟨_, isCuspidalAutomorphicFunction_heckeDetTwist η φ.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

theorem heckeDetTwist_translate (η : CFT.Hecke K) (φ : cuspidalFunctionSubmodule n K)
    (h : AdelicGL n K) :
    cuspidalRightAction n K h (heckeDetTwist η φ) =
      (heckeDetCharacter n η h : ℂ) • heckeDetTwist η (cuspidalRightAction n K h φ) := by
  apply Subtype.ext
  funext g
  change (heckeDetCharacter n η (g * h) : ℂ) * φ.val (g * h) =
    (heckeDetCharacter n η h : ℂ) * ((heckeDetCharacter n η g : ℂ) * φ.val (g * h))
  rw [map_mul, Units.val_mul, mul_assoc, mul_left_comm]

/-- Finite order is used here: twisting does not change the norm of the
function at any point, hence changes no square integral on a fundamental domain. -/
@[simp] theorem norm_heckeDetTwist_apply (η : CFT.Hecke K)
    (φ : cuspidalFunctionSubmodule n K) (g : AdelicGL n K) :
    ‖(heckeDetTwist η φ).val g‖ = ‖φ.val g‖ := by
  change ‖(heckeDetCharacter n η g : ℂ) * φ.val g‖ = _
  rw [norm_mul, detChar_val, CFT.Hecke.norm_coe_apply, one_mul]

/-- Inverse twisting really takes the image back to the original cuspidal
realization; no equivalence relation on preassigned Satake labels is used. -/
def heckeDetTwistEquiv (η : CFT.Hecke K) :
    cuspidalFunctionSubmodule n K ≃ₗ[ℂ] cuspidalFunctionSubmodule n K where
  toLinearMap := heckeDetTwist η
  invFun := heckeDetTwist η⁻¹
  left_inv φ := by
    apply Subtype.ext
    funext g
    change (heckeDetCharacter n η⁻¹ g : ℂ) * ((heckeDetCharacter n η g : ℂ) * φ.val g) = _
    rw [← mul_assoc, detChar_val, detChar_val]
    norm_cast
    simp [CFT.Hecke.ne_zero]
  right_inv φ := by
    apply Subtype.ext
    funext g
    change (heckeDetCharacter n η g : ℂ) * ((heckeDetCharacter n η⁻¹ g : ℂ) * φ.val g) = _
    rw [← mul_assoc, detChar_val, detChar_val]
    norm_cast
    simp [CFT.Hecke.ne_zero]

/-- The same twist commutes through the global Whittaker integral, since the
true unipotent radical has determinant one. -/
theorem globalWhittakerCoeff_heckeDetTwist (η : CFT.Hecke K)
    (φ : cuspidalFunctionSubmodule n K) (g : AdelicGL n K) :
    globalWhittakerCoeff (heckeDetTwist η φ).val g =
      (heckeDetCharacter n η g : ℂ) * globalWhittakerCoeff φ.val g := by
  unfold globalWhittakerCoeff
  change (∫ u in PatternUnipotent.fundamentalDomain (Pattern.full n) K,
    ((heckeDetCharacter n η (u.val * g) : ℂ) * φ.val (u.val * g)) *
      ((globalGenericChar n K u)⁻¹ : ℂˣ).val
      ∂(PatternUnipotent.adelicHaar (Pattern.full n) K)) = _
  simp only [map_mul, detChar_pattern η (Pattern.full n), one_mul, mul_assoc, integral_const_mul]

end TruthMines.Core.NumberTheory.Automorphic.Global
