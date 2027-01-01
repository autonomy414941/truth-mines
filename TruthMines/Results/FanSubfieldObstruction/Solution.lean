module

public import TruthMines.Results.FanSubfieldObstruction.Statement
import TruthMines.Results.ArcMatrixKernelRigidity.CoreBridge
import TruthMines.Results.FanSubfieldObstruction.Main

/-!
# Proofs for Subfield-Arc Obstructions and GF(81) Lift Rigidity
-/

set_option autoImplicit false

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.Results.FanSubfieldObstruction

open Matrix TruthMines.ArcMatrixKernelRigidity TruthMines.FanSubfieldObstruction

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Refutation of proposed normal-rational-curve rigidity of Fan's reduced matching system
`D_3^{(2)}(9)` on 9-arcs in `PG(3, K)` in characteristic three. -/
public theorem fanSystemD32NineArcRigidity_refuted : Claim.fanSystemD32NineArcRigidity_refuted := by
  intro hconj
  obtain ⟨v, y, hv, hnot_nrc, hnz, hchow, hfan, _⟩ :=
    refutation_of_fan_D32_rigidity_galoisField 1 (by decide)
  have hcard3 : ({0, 1, 2} : Finset (Fin 9)).card = 3 := by decide
  exact hnot_nrc (hconj (GaloisField 3 (2 * 1)) v hv
    ⟨y, ⟨{0, 1, 2}, hcard3, hnz {0, 1, 2} hcard3⟩, hchow, hfan⟩)

/-- Complete exclusion of nontrivial degree-two Chowdhury left-kernel vectors across all
`1,387,584` projective `GF(81)` 11-arc lifts of the 10-point `GF(9)` Glynn non-NRC arc. -/
public theorem glynnTenArcLiftKernelExclusionGF81 : Claim.glynnTenArcLiftKernelExclusionGF81 :=
  glynn_lift_exclusion

/-- Complete classification and height rigidity across all `1,554,192` projective `GF(81)`
11-arc lifts in the `GF(9)`-subfield projection family over the 10-point `GF(9)`-rational
normal quartic in `PG(5, 81)`. -/
public theorem rationalNormalQuarticLiftRigidityGF81 :
    Claim.rationalNormalQuarticLiftRigidityGF81 := by
  classical
  refine ⟨full_normal_lift_height_rigidity, full_normal_lift_h4_star_6,
    fun φ h harc => ?_⟩
  have harc' : IsArc (NrcSecant.normalLift φ h) :=
    (isArc_iff_core_isArc (by decide) (NrcSecant.normalLift φ h)).mpr harc
  constructor
  · rintro ⟨y, ⟨C, hne⟩, hmul⟩
    let yExt : Finset (Fin 11) → GaloisField 3 4 := fun S =>
      if hS : S.card = 5 then y ⟨S, hS⟩ else 0
    have hyExt_eq : (fun R : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 11 5 => yExt R.val) = y := by
      funext R
      simp [yExt, R.property]
    have hker : InChowdhuryLeftKernel (NrcSecant.normalLift φ h) 2 yExt := by
      rw [inChowdhuryLeftKernel_iff_core_chowdhury, hyExt_eq]
      exact hmul
    refine full_normal_lift_h4_star_6 φ h harc' ⟨yExt, hker, C.val, C.property, ?_⟩
    simpa [yExt, C.property] using hne
  · intro hnrc
    have hrec : NrcSecant.ReciprocalClass φ h :=
      (NrcSecant.normalLift_nrc_iff_reciprocal φ h harc').mp hnrc
    obtain ⟨y, hy, C, hC, hne⟩ := (full_normal_lift_height_rigidity φ h harc').mpr hrec
    refine ⟨fun R => y R.val, ⟨⟨C, hC⟩, hne⟩,
      (inChowdhuryLeftKernel_iff_core_chowdhury (NrcSecant.normalLift φ h) y).mp hy⟩

end TruthMines.Results.FanSubfieldObstruction
