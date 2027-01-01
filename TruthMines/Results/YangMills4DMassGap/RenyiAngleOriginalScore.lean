module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleEnergyKernel
public import TruthMines.Results.YangMills4DMassGap.RenyiAngleSlabGeometry

/-! # The energy insertion read on the original periodic links

All temporal links, including the wrap-around, are exactly those of the
original Wilson torus. The signed slab action is the half-spatial plus
full-temporal energy in the partition's normalization.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators ENNReal

noncomputable section

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ}
local notation "L" => (Fin.cons p S : Fin 4→ℕ)
local notation "Cfg" => SliceSpace S N

/-- Actual signed action of one step, as a function of all original links. -/
def originalSlabScore (t : ZMod p) (U : GaugeConfig N L) : ℝ :=
  let V : Cfg := spatialSliceAt (L:=L) U t
  let V' : Cfg := spatialSliceAt (L:=L) U (t+(1:ZMod p))
  let W : SliceGaugeGroup (S:=S) (N:=N) := temporalVertexFieldAt (L:=L) U t
  slabScoreReal (S:=S) (N:=N) V (sliceGauge (S:=S) (N:=N) W V')

theorem continuous_originalSlabScore (t : ZMod p) :
    Continuous (originalSlabScore (N:=N) (S:=S) t) :=
  continuous_slabScoreReal.comp ((continuous_spatialSliceAt (L:=L) (N:=N) t).prodMk
    ((continuous_sliceGauge_pair (S:=S) (N:=N)).comp ((continuous_temporalVertexFieldAt (L:=L) (N:=N) t).prodMk
      (continuous_spatialSliceAt (L:=L) (N:=N) (t+(1:ZMod p))))))

private theorem shift_cons {L' : Fin 4→ℕ} (τ t : ZMod (L' 0))
    (x : (i : Fin 3)→ZMod (L' i.succ)) :
    timeShiftSite τ (Fin.cons t x) = Fin.cons (t+τ) x := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [timeShiftSite]
  · simp [timeShiftSite]

omit [∀ j,NeZero (S j)] in
private theorem spatialSliceAt_shift (τ t : ZMod p) (U : GaugeConfig N L) :
    spatialSliceAt (timeShiftConfig τ U) t = spatialSliceAt U (t+τ) := by
  funext j
  unfold spatialSliceAt
  rw [timeShiftConfig_apply]
  exact congrArg (fun x : Site4D L => U (x,j.val.2))
    (shift_cons (L':=L) τ t (fun i=>j.val.1 i.succ))

omit [∀ j,NeZero (S j)] in
private theorem temporalVertexFieldAt_shift (τ t : ZMod p) (U : GaugeConfig N L) :
    temporalVertexFieldAt (timeShiftConfig τ U) t = temporalVertexFieldAt U (t+τ) := by
  funext j
  unfold temporalVertexFieldAt
  rw [timeShiftConfig_apply]
  exact congrArg (fun x : Site4D L=> U (x,0))
    (shift_cons (L':=L) τ t (fun i=>j i.succ))

/-- True periodic time shift of the actual signed slab energy. -/
theorem originalSlabScore_shift (τ t : ZMod p) (U : GaugeConfig N L) :
    originalSlabScore t (timeShiftConfig τ U) = originalSlabScore (t+τ) U := by
  simp only [originalSlabScore,spatialSliceAt_shift,temporalVertexFieldAt_shift]
  try rw [show t+1+τ=t+τ+1 by abel]

/-- The derivative observable summed over all steps is exactly minus
the canonical full Wilson action. The factorization into native slabs,
including the periodic seam, is already kernel checked. -/
theorem sum_originalSlabScore [NeZero p] [∀ i,NeZero (L i)] (U : GaugeConfig N L) :
    (∑ t : ZMod p, originalSlabScore t U) = -wilsonAction 1 U := by
  have hs (t : ZMod p) :
      slabWilsonWeight (S:=S) (N:=N) 1 (spatialSliceAt U t) (spatialSliceAt U (t+(1:ZMod p)))
        (temporalVertexFieldAt U t) = Real.exp (originalSlabScore t U) := by
    apply Complex.ofReal_inj.mp
    rw [← rawWilsonSlabKernel_withLinks]
    rw [rawWilsonSlabKernel_eq_score_exp]
    let z : Cfg × Cfg := (spatialSliceAt U t,
      sliceGauge (temporalVertexFieldAt U t) (spatialSliceAt U (t+1)))
    have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z)
      (continuous_eval_const z) ((1:ℂ) • slabScore (S:=S) (N:=N))
    simp only [ContinuousMap.evalAlgHom_apply,ContinuousMap.smul_apply,smul_eq_mul,slabScore_apply] at he
    change (NormedSpace.exp ((1:ℂ) • slabScore) z) =
      NormedSpace.exp ((1:ℂ)*(originalSlabScore t U:ℂ)) at he
    change (NormedSpace.exp ((1:ℂ) • slabScore) z) = _
    rw [he,one_mul,← NormedSpace.ofReal_exp_ℝ_ℝ,← Real.exp_eq_exp_ℝ]
  have h := boltzmannWeight_eq_temporalSpatial_product (N:=N) 1 U
  unfold boltzmannWeight at h
  simp_rw [hs] at h
  rw [← Real.exp_sum] at h
  exact (Real.exp_injective h).symm

/-- Exact translation-invariant one-step Wilson expectation. -/
theorem integral_originalSlabScore_eq_zero [NeZero p] [∀ i,NeZero (L i)]
    (b : ℝ) (t : ZMod p) :
    (∫ U, originalSlabScore (S:=S) (N:=N) t U ∂wilsonMeasure N L b) =
      ∫ U, originalSlabScore 0 U ∂wilsonMeasure N L b := by
  have h := wilsonExpectation_timeShiftConfig (N:=N) (L:=L) b t (originalSlabScore 0)
  simp_rw [originalSlabScore_shift,zero_add] at h
  simpa only [integral_wilsonMeasure] using h

/-- The full derivative expectation is the time period times the literal
one-step action expectation. -/
theorem integral_wilsonAction_eq_period_score [NeZero p] [∀ i,NeZero (L i)] (b : ℝ) :
    (∫ U, -wilsonAction 1 U ∂wilsonMeasure N L b) =
      (p:ℝ)*(∫ U, originalSlabScore (N:=N) (S:=S) 0 U ∂wilsonMeasure N L b) := by
  rw [show (fun U : GaugeConfig N L => -wilsonAction 1 U) =
      fun U => ∑ t : ZMod p, originalSlabScore t U from
        funext fun U => (sum_originalSlabScore U).symm]
  rw [integral_finsetSum]
  · simp_rw [integral_originalSlabScore_eq_zero b]
    simp
  · intro t _
    exact (continuous_originalSlabScore t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
