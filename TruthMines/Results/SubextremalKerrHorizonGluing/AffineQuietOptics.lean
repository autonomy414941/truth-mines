module
public import TruthMines.Results.SubextremalKerrHorizonGluing.StationaryCalculus
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineRadiusVariation
public import TruthMines.Results.SubextremalKerrHorizonGluing.FinalAffineHistory
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseSignals
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalSlopes

/-! The early open affine cylinder has zero optical first variation. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness Pulse

lemma clippedAffineTime_early {κ V : ℝ} (hκ : 0<κ)
    (hV : V<killingTime κ (15/16)) : clippedAffineTime κ V<15/16 := by
  by_cases he : affineClipBase κ+affineClipWidth κ≤V
  · rw [clippedAffineTime_eq hκ he]
    have hpos : 0<V := (Real.exp_pos _).trans_le
      ((le_add_of_nonneg_right (affineClipWidth_pos hκ).le).trans he)
    have hl := Real.log_lt_log hpos hV
    rw [killingTime,Real.log_exp] at hl
    unfold affineTime
    have hd : Real.log V/κ < (15/16:ℝ)-1 := (div_lt_iff₀ hκ).mpr (by linarith [hl])
    linarith
  · have hS : 0<safeAffineV κ V := (Real.exp_pos _).trans_le (safeAffineV_lower hκ _)
    have hl := Real.log_lt_log hS (safeAffineV_before hκ (lt_of_not_ge he))
    rw [killingTime,Real.log_exp] at hl
    unfold clippedAffineTime affineTime
    have hd : Real.log (safeAffineV κ V)/κ < (3/4:ℝ)-1 := (div_lt_iff₀ hκ).mpr (by linarith [hl])
    linarith

namespace Correction

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool) (R : X→L[ℝ] Potentials (s+8))

def quietAffine (b : ℝ) := cylH4 (-1) (killingTime (unitKerrKappa b) (15/16))

include hb in
lemma quietAffine_subset : quietAffine b⊆cylH4 (affinePatch b c).lo (affinePatch b c).hi := by
  intro z hz
  exact ⟨⟨hz.1.1,hz.1.2.trans (Real.exp_lt_exp.mpr (by
    have h:=unitKerrKappa_pos hb
    nlinarith))⟩,hz.2⟩

lemma affineLapse_early (x : State X s) {z : Vec4} (hz : z∈quietAffine b) :
    affineLapse b hb s c x z=1/Real.sqrt (unitKerrKappa b) := by
  have hh:=clippedAffineTime_early (unitKerrKappa_pos hb) hz.1.2
  unfold affineLapse
  rw [(Waveform.first _).off _ (by apply lt_abs.mpr;right;linarith)]
  simp

lemma affineAngular_early (x : State X s) (i : Fin 3) {z : Vec4} (hz : z∈quietAffine b) :
    affineAngular b hb s c R x i z=referenceComponent b i (angle z) := by
  have hh:=clippedAffineTime_early (unitKerrKappa_pos hb) hz.1.2
  unfold affineAngular
  rw [pulseAngular_off b hb s c R x i (by simp only [generatorChange_one];apply lt_abs.mpr;right;linarith)]
  simp [angle]

namespace EntranceSetup

variable {b hb s R} {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)
variable (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1)

include hM ha₁ hr₁ hμ ha ha0 hs

theorem affine_smooth (w : State X s) (c : Bool) (i : Fin 16)
    {z : Vec4} (hz : z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi) :
    AtSmooth 4 (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i.castSucc.castSucc.castSucc) z := by
  have h := E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs
  have hr := (h.1 c).orders
  have hp := h.2.mono fun x hx=> (hx.1 c).proj
  fin_cases i
  · exact ((hr.seed.lapse.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).1) w z hz)
  · exact ((hr.seed.xx.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.1) w z hz)
  · exact ((hr.seed.xy.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.1) w z hz)
  · exact ((hr.seed.yy.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.1) w z hz)
  · exact ((hr.b12.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.1) w z hz)
  · exact ((hr.b13.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.1) w z hz)
  · exact ((hr.k22.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.1) w z hz)
  · exact ((hr.k23.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.k33.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.w1.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.b22.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.b23.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.h22.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.h23.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.h33.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w z hz)
  · exact ((hr.w2.rep 2 (by omega)).smoothAlong (hp.mono fun _ h q hq=>(h q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w z hz)


theorem affine_lapse_quiet_variation (w : State X s) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).Ω₀) := by
  have h := E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs
  have hS (z : Vec4) (hz : z∈quietAffine b) := E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 0
    (quietAffine_subset b hb c hz)
  refine ⟨hS,fun z hz=>?_⟩
  apply variation_fixed ((hS z hz).lower (by norm_num)) (1/Real.sqrt (unitKerrKappa b))
  filter_upwards [(Collar.along w).eventually h.2] with t ht
  exact ((ht.1 c).optical_same ((affineOptical_pair b hb s R).geo c) z).1.trans
    (affineLapse_early b hb s c (t•w) hz)

theorem affine_metric_quiet_variation (w : State X s) (c : Bool) (i : Fin 3) :
    ZeroVariation (quietAffine b) 3 (fun t=>metricOf (shots (E.affineHistory D C) w c t) i) := by
  have h := E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs
  have hS (z : Vec4) (hz : z∈quietAffine b) :
      AtSmooth 4 (fun t=>metricOf (shots (E.affineHistory D C) w c t) i) z := by
    fin_cases i
    · exact E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 1 (quietAffine_subset b hb c hz)
    · exact E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 2 (quietAffine_subset b hb c hz)
    · exact E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 (quietAffine_subset b hb c hz)
  refine ⟨hS,fun z hz=>?_⟩
  have hz' := quietAffine_subset b hb c hz
  let Y : Family:=fun t q=>affineRadius b hb s c R (t•w) q 0
  have hY := (((affineRadius_rep (X:=X) b hb s c R) 0).lower (r:=2) (by omega)).smoothAlong
    ((affineRadius_solution (X:=X) b hb s c R).mono fun _ h q _=>congrFun (h.projected q) 0) w z hz'
  have hYd:=variation_spec (hY.differentiableAt (by norm_num))
  change HasDerivAt (fun t=>Y t z) (variation Y z) 0 at hYd
  have hv : variation Y z=0:=affineRadius_variation_zero b hb s c R (by omega) w hz' 0
  rw [hv] at hYd
  have he : HasDerivAt (fun t=>Y t z^2*referenceComponent b i (angle z)) 0 0 := by
    simpa using (hYd.pow 2).mul_const (referenceComponent b i (angle z))
  apply (variation_spec ((hS z hz).differentiableAt (by norm_num))).unique
  apply he.congr_of_eventuallyEq
  filter_upwards [(Collar.along w).eventually h.2,
    (Collar.along w).eventually (affineMetric_proj (X:=X) b hb s c R)] with t ht hp
  have hG := congrFun ((ht.1 c).optical_same ((affineOptical_pair b hb s R).geo c) z).2 i
  have hG' : metricOf (shots (E.affineHistory D C) w c t) i z=affineMetric b hb s c R (t•w) i (projH4 z) := by
    fin_cases i <;> exact hG
  rw [hG',hp,affineMetric,affineAngular_early b hb s c R (t•w) i hz]

end EntranceSetup
end Correction
end TruthMines.SubextremalKerrHorizonGluing
