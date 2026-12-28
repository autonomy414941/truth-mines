-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanFrameMeasure4

/-! # Genuine normalized orbital integral in universal cyclic-frame coordinates

The normalized orbital integral at any regular characteristic polynomial
is the same twelve-dimensional weighted integral in the genuine
companion orbit. This works for all three real signatures simultaneously;
it uses actual Weil Haar normalization and not a formal orbit-density
comparison. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "U4" => Fin 3 → V4

/-- Genuine invertible companion for nonzero constant coefficient. -/
def quarticCompanionGL4 (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) : RealGL4 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (companionMatrix4 (quarticCompanionCoeff4 b c)) (by
    rw [companionMatrix4_det]
    change -(-c) ≠ 0
    simpa using hc)

theorem quarticCompanionGL4_val (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    (quarticCompanionGL4 b c hc).val = companionMatrix4 (quarticCompanionCoeff4 b c) := rfl

/-- The universal genuine conjugacy orbit parameterized by cyclic frames.
The singular frame locus has identically zero density. -/
def companionFrameOrbit4 (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) (u : U4) : RealGL4 :=
  unitsOfMatrix4 (freeFrame4 u) * quarticCompanionGL4 b c hc * (unitsOfMatrix4 (freeFrame4 u))⁻¹

def companionFrameIntegral4 (f : RealGL4 → ℂ) (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) : ℂ :=
  ∫ u, f (companionFrameOrbit4 b c hc u) ∂frameHaarMeasure4

private theorem conjugate_invCoset4 (H : Subgroup RealGL4) (t : H) (hComm : ∀ a b : H, a*b = b*a)
    (f : RealGL4 → ℂ) (u : H) (g : RealGL4) :
    f ((u.val*g)⁻¹*t.val*(u.val*g)) = f (g⁻¹*t.val*g) := by
  congr 1
  have hu : Commute t.val u.val := congrArg Subtype.val (hComm t u)
  have hUTC : u.val⁻¹*t.val*u.val = t.val := by
    calc
      _ = u.val⁻¹*(t.val*u.val) := by group
      _ = u.val⁻¹*(u.val*t.val) := by rw [hu.eq]
      _ = _ := by group
  calc
    _ = g⁻¹*(u.val⁻¹*t.val*u.val)*g := by group
    _ = _ := by rw [hUTC]

private theorem abelianTorusOrbital4_frame_integral (H : Subgroup RealGL4) (t : H)
    (hComm : ∀ u v : H, u*v = v*u) (S : RealGL4) (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hS : S.val*companionMatrix4 (quarticCompanionCoeff4 b c) = t.val.val*S.val)
    (μ : Measure (RealGL4 ⧸ H))
    (hμ : μ = ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|)⁻¹ • frameHaarMeasure4.map
      (fun u => inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹)))
    (f : RealGL4 → ℂ) (hf : Measurable f) :
    abelianTorusOrbital4 H hComm μ f t =
      ((Real.sqrt |quarticDiscPoly b c|)⁻¹ : ℝ) • companionFrameIntegral4 f b c hc := by
  let C := quarticCompanionGL4 b c hc
  have hSC : S*C = t.val*S := Units.ext hS
  have ht : S⁻¹*t.val*S = C := by
    calc
      _ = S⁻¹*(t.val*S) := by group
      _ = S⁻¹*(S*C) := by rw [hSC]
      _ = _ := by simp
  let F := descend H (fun g => f (g⁻¹*t.val*g)) (conjugate_invCoset4 H t hComm f)
  have hFg : Measurable (fun g : RealGL4 => f (g⁻¹*t.val*g)) :=
    hf.comp ((continuous_inv.mul continuous_const).mul continuous_id).measurable
  have hF : Measurable F := measurable_descend H hFg _
  change (∫ q, F q ∂μ) = _
  rw [hμ,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    integral_map (measurable_freeFrameCoset4 H S).aemeasurable hF.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    let P := unitsOfMatrix4 (freeFrame4 u)
    change F (inverseCoset H (S*P⁻¹)) = f (P*C*P⁻¹)
    dsimp only [F]
    rw [descend_inverseCoset]
    congr 1
    calc
      _ = P*(S⁻¹*t.val*S)*P⁻¹ := by group
      _ = _ := by rw [ht]

/-- For any regular quartic, all native real Cartan representatives give
the same actual normalized orbital formula, with the discriminant factor
cancelled exactly by the reference Haar normalization. -/
theorem archNormalizedOrbital4_eq_frameIntegral (f : RealGL4 → ℂ) (hf : Measurable f)
    (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) (hD : quarticDiscPoly b c ≠ 0) :
    archNormalizedOrbital4 f c b = companionFrameIntegral4 f b c hc := by
  have hDpos := Real.sqrt_pos.mpr (abs_pos.mpr hD)
  obtain ⟨_,hex,h0,h1,h2⟩ := clause3_quarticSignature_partition f b c hD hc
  rw [archNormalizedOrbital4,ite_eq_left hD]
  have hscalar (v : ℂ) : (Real.sqrt |quarticDiscPoly b c| : ℂ) *
      ((Real.sqrt |quarticDiscPoly b c|)⁻¹ : ℝ) • v = v := by
    rw [Complex.real_smul,← mul_assoc,Complex.ofReal_inv,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hDpos.ne'),one_mul]
  rcases hex with ⟨_,t,ht⟩|⟨_,t,ht⟩|⟨_,t,ht⟩
  · rw [(h0 t ht).2]
    rcases t with ⟨_,u,rfl⟩
    let hd := splitEvaluation_data4 u b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (splitEvaluation4 (fun i => (u i:ℝ))) hd.1
    let t : splitTorus4 := ⟨splitTorusHom4 u,⟨u,rfl⟩⟩
    change _ * abelianTorusOrbital4 splitTorus4 splitTorus_comm4 splitTorusQuotientMeasure4 f t = _
    rw [abelianTorusOrbital4_frame_integral splitTorus4 t splitTorus_comm4 S b c hc hd.2.1 _
      (splitTorusQuotientMeasure4_eq_frameMeasure u b c hD ht) f hf]
    exact hscalar _
  · rw [(h1 t ht).2]
    rcases t with ⟨_,⟨u,v,z⟩,rfl⟩
    let hd := mixedEvaluation_data4 (u:ℝ) (v:ℝ) (z:ℂ) b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (mixedEvaluation4 (u:ℝ) (v:ℝ) (z:ℂ)) hd.1
    let t : mixedTorus4 := ⟨mixedTorusHom4 (u,v,z),⟨(u,v,z),rfl⟩⟩
    change _ * abelianTorusOrbital4 mixedTorus4 mixedTorus_comm4 mixedTorusQuotientMeasure4 f t = _
    rw [abelianTorusOrbital4_frame_integral mixedTorus4 t mixedTorus_comm4 S b c hc hd.2.1 _
      (mixedTorusQuotientMeasure4_eq_frameMeasure u v z b c hD ht) f hf]
    exact hscalar _
  · rw [(h2 t ht).2]
    rcases t with ⟨_,⟨z,w⟩,rfl⟩
    let hd := ellipticEvaluation_data4 (z:ℂ) (w:ℂ) b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipticEvaluation4 (z:ℂ) (w:ℂ)) hd.1
    let t : ellipticTorus4 := ⟨ellipticTorusHom4 (z,w),⟨(z,w),rfl⟩⟩
    change _ * abelianTorusOrbital4 ellipticTorus4 ellipticTorus_comm4 ellipticTorusQuotientMeasure4 f t = _
    rw [abelianTorusOrbital4_frame_integral ellipticTorus4 t ellipticTorus_comm4 S b c hc hd.2.1 _
      (ellipticTorusQuotientMeasure4_eq_frameMeasure z w b c hD ht) f hf]
    exact hscalar _

end TruthMines.Results.GL4BeyondEndoscopy
