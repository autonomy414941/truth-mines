import TruthMines.Frontier
import TruthMines.ArcMatrixKernelRigidity.CoreBridge
import TruthMines.FanSubfieldObstruction.Main

set_option autoImplicit false

/-!
# Registered Questions for `TruthMines.FanSubfieldObstruction`
-/

namespace TruthMines.FanSubfieldObstruction

open Matrix TruthMines.ArcMatrixKernelRigidity

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Proposed normal-rational-curve rigidity of Fan's reduced matching system `D_3^{(2)}(9)` on
nine-arcs in `PG(3, K)` in characteristic three. Unconditionally refuted over every field
`GaloisField 3 (2 * m)` (`m ≥ 1`) by the projected Glynn nine-arc. -/
@[open_question, search_keys "Fan matching system" "Glynn arc" "nine-arc" "characteristic three" "MDS conjecture"]
def FanSystemD32NineArcRigidity : Prop :=
  ∀ (K : Type) [Field K] [CharP K 3] (v : Fin 9 → Fin 4 → K), IsArc v →
    (∃ y : Finset (Fin 9) → K,
      (∃ C : Finset (Fin 9), C.card = 3 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧
      InFanKernelD v 2 y) →
    LiesOnNRC v

theorem fanSystemD32NineArcRigidity_refuted : ¬ FanSystemD32NineArcRigidity := by
  intro hconj
  obtain ⟨v, y, hv, hnot_nrc, hnz, hchow, hfan, _⟩ :=
    refutation_of_fan_D32_rigidity_galoisField 1 (by decide)
  have hcard3 : ({0, 1, 2} : Finset (Fin 9)).card = 3 := by decide
  exact hnot_nrc (hconj (GaloisField 3 (2 * 1)) v hv
    ⟨y, ⟨{0, 1, 2}, hcard3, hnz {0, 1, 2} hcard3⟩, hchow, hfan⟩)

/-- Complete exclusion of nontrivial degree-two Chowdhury left-kernel vectors across all
`1,387,584` projective `GF(81)` eleven-arc lifts of the ten-point `GF(9)` Glynn non-NRC arc. -/
@[open_question, search_keys "Glynn ten-arc" "Chowdhury arc matrix" "GF(81)" "eleven-arc lift" "MDS conjecture"]
def GlynnTenArcLiftKernelExclusionGF81 : Prop :=
  GlynnLiftExclusionStatement

theorem glynnTenArcLiftKernelExclusionGF81_proved : GlynnTenArcLiftKernelExclusionGF81 :=
  glynn_lift_exclusion

/-- Complete classification and height rigidity across all `1,554,192` projective `GF(81)`
eleven-arc lifts in the `GF(9)`-subfield projection family over the ten-point `GF(9)`-rational
normal quartic in `PG(5, 81)` (one point above Fan's unconditional ten-point rank range at
`p = 3, k = 6, e = 2`, `arXiv:2610.03740v2` §4.4): a nontrivial left-kernel vector of
`TruthMines.ArcMatrix.chowdhury` at lift `e = 2` exists if and only if the eleven-arc belongs to
one of the `72` reciprocal classes, and if and only if all eleven points lie on a degree-five
normal rational curve in `PG(5, 81)`. Arbitrary eleven-arcs in `PG(5, 81)` and the dimension-30
MDS conjecture over `GF(81)` remain open below. -/
@[open_question, search_keys "degree-five normal rational curve" "Chowdhury arc matrix" "GF(81)" "height rigidity" "subfield projection family"]
def RationalNormalQuarticLiftRigidityGF81 : Prop :=
  NrcSecant.FullNormalHeightRigidity.Statement ∧
  NrcSecant.FullNormalH4.Statement ∧
  (∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    TruthMines.ArcMatrix.IsArc (Matrix.of (NrcSecant.normalLift φ h)) →
      ((∃ y : TruthMines.ArcMatrix.Row 11 5 → GaloisField 3 4,
          (∃ C : TruthMines.ArcMatrix.Row 11 5, y C ≠ 0) ∧
          (TruthMines.ArcMatrix.chowdhury (Matrix.of (NrcSecant.normalLift φ h)) 2)ᵀ.mulVec y = 0) ↔
        LiesOnNRC (NrcSecant.normalLift φ h)))

theorem rationalNormalQuarticLiftRigidityGF81_proved :
    RationalNormalQuarticLiftRigidityGF81 := by
  classical
  refine ⟨full_normal_lift_height_rigidity, full_normal_lift_h4_star_six,
    fun φ h harc => ?_⟩
  have harc' : IsArc (NrcSecant.normalLift φ h) :=
    (isArc_iff_core_isArc (by decide) (NrcSecant.normalLift φ h)).mpr harc
  constructor
  · rintro ⟨y, ⟨C, hne⟩, hmul⟩
    let yExt : Finset (Fin 11) → GaloisField 3 4 := fun S =>
      if hS : S.card = 5 then y ⟨S, hS⟩ else 0
    have hyExt_eq : (fun R : TruthMines.ArcMatrix.Row 11 5 => yExt R.val) = y := by
      funext R
      simp [yExt, R.property]
    have hker : InChowdhuryLeftKernel (NrcSecant.normalLift φ h) 2 yExt := by
      rw [inChowdhuryLeftKernel_iff_core_chowdhury, hyExt_eq]
      exact hmul
    refine full_normal_lift_h4_star_six φ h harc' ⟨yExt, hker, C.val, C.property, ?_⟩
    simpa [yExt, C.property] using hne
  · intro hnrc
    have hrec : NrcSecant.ReciprocalClass φ h :=
      (NrcSecant.normalLift_nrc_iff_reciprocal φ h harc').mp hnrc
    obtain ⟨y, hy, C, hC, hne⟩ := (full_normal_lift_height_rigidity φ h harc').mpr hrec
    refine ⟨fun R => y R.val, ⟨⟨C, hC⟩, hne⟩,
      (inChowdhuryLeftKernel_iff_core_chowdhury (NrcSecant.normalLift φ h) y).mp hy⟩

/-- Open degree-two Chowdhury left-kernel rigidity conjecture `H4*(6)` for arbitrary
eleven-arcs in `PG(5, 81)` toward a degree-five normal rational curve (settled above for both
`GF(9)`-subfield ten-arc projection families `Glynn10` and `NRC10`). -/
@[open_question, search_keys "Chowdhury arc matrix" "eleven-arc" "normal rational quintic" "GF(81)" "MDS conjecture"]
def ElevenArcChowdhuryRigidityGF81 : Prop :=
  H4StarSix.Statement (GaloisField 3 4)

/-- Open dimension-30 case of Segre's 1955 MDS conjecture over `GF(81)`: no `83`-arc exists
in `PG(29, 81)` (equivalently, no `[83, 30]_{81}` MDS code exists). -/
@[open_question, search_keys "MDS conjecture" "Segre conjecture" "GF(81)" "83-arc" "dimension 30"]
def MdsConjectureGF81DimensionThirty : Prop :=
  MdsGF81DimensionThirty.Statement

end TruthMines.FanSubfieldObstruction
