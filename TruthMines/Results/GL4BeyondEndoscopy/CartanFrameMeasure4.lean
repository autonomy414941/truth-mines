-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanCoefficientCalibration4
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Actual Weyl measure in cyclic-frame coordinates

After dividing the calibrated coefficient volume, all three Cartan
signatures yield the same frame Haar density times the inverse square
root of the discriminant. The identities are equalities of measures,
so they control Bochner integrals as well as absolute convergence. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "U4" => Fin 3 → V4

def frameHaarDensity4 (u : U4) : ℝ≥0∞ :=
  ENNReal.ofReal (|(freeFrame4 u).det|⁻¹ ^ 3)

theorem measurable_frameHaarDensity4 : Measurable frameHaarDensity4 :=
  (continuous_freeFrame4.matrix_det.abs.measurable.inv.pow_const 3).ennreal_ofReal

/-- Entrywise frame measure in the twelve free coordinates. -/
def frameHaarMeasure4 : Measure U4 := volume.withDensity frameHaarDensity4

theorem frameHaarDensity4_lt_top (u : U4) : frameHaarDensity4 u < ∞ :=
  ENNReal.ofReal_lt_top

/-- The actual calibrated Cartan measure in the free-frame chart. -/
theorem realQuotientMeasureAbelian4_eq_frameMeasure
    (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hcomm : ∀ u : H, Commute (S⁻¹*u.val*S).val (companionMatrix4 d))
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ u v : H, u*v = v*u)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0 < V) :
    realQuotientMeasureAbelian4 H hH hComm B V =
      ((ENNReal.ofReal V)⁻¹ * (∫⁻ a, coefficientShellWeight4 H d S hmem B a)) •
        frameHaarMeasure4.map (fun u => inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hg : Measurable (fun u : U4 => F (inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹))) :=
    hF.comp (measurable_freeFrameCoset4 H S)
  rw [realQuotientMeasureAbelian4_lintegral_frames H d S hcomm hmem hH hComm B hBcompact hBint V hV F hF,
    lintegral_smul_measure,lintegral_map hF (measurable_freeFrameCoset4 H S),frameHaarMeasure4,
    lintegral_withDensity_eq_lintegral_mul volume measurable_frameHaarDensity4
      hg,smul_eq_mul,mul_assoc]
  congr 2
  apply lintegral_congr
  intro u
  change freeFrameWeight4 H S F u = ENNReal.ofReal (|(freeFrame4 u).det|⁻¹ ^ 3) *
    F (inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹))
  by_cases hu : (freeFrame4 u).det ≠ 0
  · rw [freeFrameWeight4,ite_eq_left hu]
  · rw [freeFrameWeight4,ite_eq_right hu,not_ne_iff.mp hu,abs_zero,_root_.inv_zero]
    norm_num

private theorem normalized_volume_factor4 (D V A r : ℝ)
    (_hD : 0 < D) (hV : 0 < V) (hA : 0 < A) (hr : 0 < r)
    (ha : r*A = D) :
    (ENNReal.ofReal (r*V))⁻¹ * (ENNReal.ofReal A⁻¹ * ENNReal.ofReal V) =
      ENNReal.ofReal D⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos (mul_pos hr hV),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← ha]
  field_simp [hV.ne',hA.ne',hr.ne']

/-- Split signature: the calibrated factor is exactly the inverse
discriminant square root. -/
theorem splitTorusQuotientMeasure4_eq_frameMeasure (u : Fin 4 → ℝˣ) (b : Fin 3 → ℝ) (c : ℝ)
    (hD : quarticDiscPoly b c ≠ 0)
    (ht : (splitTorusHom4 u).val.charpoly = steinbergCharPoly 4 b c) :
    let hd := splitEvaluation_data4 u b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (splitEvaluation4 (fun i => (u i:ℝ))) hd.1
    splitTorusQuotientMeasure4 =
      ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|)⁻¹ •
        frameHaarMeasure4.map (fun v => inverseCoset splitTorus4 (S*(unitsOfMatrix4 (freeFrame4 v))⁻¹)) := by
  let d := quarticCompanionCoeff4 b c
  let hd := splitEvaluation_data4 u b c ht hD
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (splitEvaluation4 (fun i => (u i:ℝ))) hd.1
  let t : splitTorus4 := ⟨splitTorusHom4 u,⟨u,rfl⟩⟩
  have hs : S.val*companionMatrix4 d = t.val.val*S.val := hd.2.1
  let hm := splitCartan_contains_conjugated4 u d S hs
  have hc := cartan_conjugated_commutes4 splitTorus4 t d S splitTorus_comm4 hs
  change realQuotientMeasureAbelian4 splitTorus4 isClosed_splitTorus4 splitTorus_comm4 splitShell4 16 = _
  rw [realQuotientMeasureAbelian4_eq_frameMeasure splitTorus4 d S hc hm isClosed_splitTorus4
    splitTorus_comm4 splitShell4 isCompact_splitShell4 splitShell4_interior_nonempty 16 (by norm_num)]
  congr 1
  simp_rw [splitCoefficientWeight_eval4 u d S rfl hs]
  rw [evaluation_lintegral4 S splitEntryShellWeight4 measurable_splitEntryShellWeight4,
    splitEntryShellWeight_lintegral4]
  have he : |S.val.det| = Real.sqrt |quarticDiscPoly b c| := hd.2.2
  rw [he,show (16:ℝ≥0∞) = ENNReal.ofReal (16:ℝ) from by norm_num]
  have hpos := Real.sqrt_pos.mpr (abs_pos.mpr hD)
  convert normalized_volume_factor4 (Real.sqrt |quarticDiscPoly b c|) 16
    (Real.sqrt |quarticDiscPoly b c|) 1 hpos (by norm_num) hpos (by norm_num)
    (by ring) using 1
  norm_num

/-- Mixed signature: the ordinary complex coordinate contributes half
the reference Haar normalization, canceled by the evaluation determinant. -/
theorem mixedTorusQuotientMeasure4_eq_frameMeasure (u v : ℝˣ) (z : ℂˣ)
    (b : Fin 3 → ℝ) (c : ℝ) (hD : quarticDiscPoly b c ≠ 0)
    (ht : (mixedTorusHom4 (u,v,z)).val.charpoly = steinbergCharPoly 4 b c) :
    let hd := mixedEvaluation_data4 (u:ℝ) (v:ℝ) (z:ℂ) b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (mixedEvaluation4 (u:ℝ) (v:ℝ) (z:ℂ)) hd.1
    mixedTorusQuotientMeasure4 =
      ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|)⁻¹ •
        frameHaarMeasure4.map (fun a => inverseCoset mixedTorus4 (S*(unitsOfMatrix4 (freeFrame4 a))⁻¹)) := by
  let d := quarticCompanionCoeff4 b c
  let hd := mixedEvaluation_data4 (u:ℝ) (v:ℝ) (z:ℂ) b c ht hD
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (mixedEvaluation4 (u:ℝ) (v:ℝ) (z:ℂ)) hd.1
  let t : mixedTorus4 := ⟨mixedTorusHom4 (u,v,z),⟨(u,v,z),rfl⟩⟩
  have hs : S.val*companionMatrix4 d = t.val.val*S.val := hd.2.1
  let hm := mixedCartan_contains_conjugated4 u v z d S hs
  have hc := cartan_conjugated_commutes4 mixedTorus4 t d S mixedTorus_comm4 hs
  change realQuotientMeasureAbelian4 mixedTorus4 isClosed_mixedTorus4 mixedTorus_comm4 mixedShell4 (8*Real.pi) = _
  rw [realQuotientMeasureAbelian4_eq_frameMeasure mixedTorus4 d S hc hm isClosed_mixedTorus4
    mixedTorus_comm4 mixedShell4 isCompact_mixedShell4 mixedShell4_interior_nonempty (8*Real.pi)
    (by positivity)]
  congr 1
  simp_rw [mixedCoefficientWeight_eval4 u v z d S rfl hs]
  rw [evaluation_lintegral4 S mixedEntryShellWeight4 measurable_mixedEntryShellWeight4,
    mixedEntryShellWeight_lintegral4,show 8*Real.pi = 2*(4*Real.pi) by ring]
  exact normalized_volume_factor4 (Real.sqrt |quarticDiscPoly b c|) (4*Real.pi)
    |S.val.det| 2 (Real.sqrt_pos.mpr (abs_pos.mpr hD)) (by positivity)
    (abs_pos.mpr S.det_ne_zero) (by norm_num) hd.2.2

/-- Elliptic signature: two complex pairs give the corresponding factor
four, again leaving exactly the inverse discriminant square root. -/
theorem ellipticTorusQuotientMeasure4_eq_frameMeasure (z w : ℂˣ)
    (b : Fin 3 → ℝ) (c : ℝ) (hD : quarticDiscPoly b c ≠ 0)
    (ht : (ellipticTorusHom4 (z,w)).val.charpoly = steinbergCharPoly 4 b c) :
    let hd := ellipticEvaluation_data4 (z:ℂ) (w:ℂ) b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipticEvaluation4 (z:ℂ) (w:ℂ)) hd.1
    ellipticTorusQuotientMeasure4 =
      ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|)⁻¹ •
        frameHaarMeasure4.map (fun a => inverseCoset ellipticTorus4 (S*(unitsOfMatrix4 (freeFrame4 a))⁻¹)) := by
  let d := quarticCompanionCoeff4 b c
  let hd := ellipticEvaluation_data4 (z:ℂ) (w:ℂ) b c ht hD
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipticEvaluation4 (z:ℂ) (w:ℂ)) hd.1
  let t : ellipticTorus4 := ⟨ellipticTorusHom4 (z,w),⟨(z,w),rfl⟩⟩
  have hs : S.val*companionMatrix4 d = t.val.val*S.val := hd.2.1
  let hm := ellipticCartan_contains_conjugated4 z w d S hs
  have hc := cartan_conjugated_commutes4 ellipticTorus4 t d S ellipticTorus_comm4 hs
  change realQuotientMeasureAbelian4 ellipticTorus4 isClosed_ellipticTorus4 ellipticTorus_comm4 ellipticShell4
    (4*Real.pi^2) = _
  rw [realQuotientMeasureAbelian4_eq_frameMeasure ellipticTorus4 d S hc hm isClosed_ellipticTorus4
    ellipticTorus_comm4 ellipticShell4 isCompact_ellipticShell4 ellipticShell4_interior_nonempty
    (4*Real.pi^2) (by positivity)]
  congr 1
  simp_rw [ellipticCoefficientWeight_eval4 z w d S rfl hs]
  rw [evaluation_lintegral4 S ellipticEntryShellWeight4 measurable_ellipticEntryShellWeight4,
    ellipticEntryShellWeight_lintegral4]
  exact normalized_volume_factor4 (Real.sqrt |quarticDiscPoly b c|) (Real.pi^2)
    |S.val.det| 4 (Real.sqrt_pos.mpr (abs_pos.mpr hD)) (by positivity)
    (abs_pos.mpr S.det_ne_zero) (by norm_num) hd.2.2

end TruthMines.Results.GL4BeyondEndoscopy
