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
local notation "Box" => (Fin.cons p S : Fin 4→ℕ)
local notation "Cfg" => SliceSpace S N

/-- Actual signed one-step action for any period profile. -/
def originalSlabScoreGeneric {L' : Fin 4→ℕ} [∀ j : Fin 3,NeZero (L' j.succ)]
    (t : ZMod (L' 0)) (U : GaugeConfig N L') : ℝ :=
  slabScoreReal (spatialSliceAt U t)
    (sliceGauge (temporalVertexFieldAt U t) (spatialSliceAt U (t+1)))

set_option backward.isDefEq.respectTransparency true in
theorem continuous_originalSlabScoreGeneric {L' : Fin 4→ℕ} [∀ j : Fin 3,NeZero (L' j.succ)]
    (t : ZMod (L' 0)) :
    Continuous (originalSlabScoreGeneric (N:=N) t) := by
  let S' : Fin 3 → ℕ := fun j => L' j.succ
  haveI : ∀ j, NeZero (S' j) := inferInstance
  let f : GaugeConfig N L' → SliceSpace S' N := fun U => spatialSliceAt U t
  let g : GaugeConfig N L' → SliceGaugeGroup (S:=S') (N:=N) := fun U => temporalVertexFieldAt U t
  let h : GaugeConfig N L' → SliceSpace S' N := fun U => spatialSliceAt U (t+1)
  have hf : Continuous f := continuous_spatialSliceAt (N:=N) (L:=L') t
  have hg : Continuous g := continuous_temporalVertexFieldAt (N:=N) (L:=L') t
  have hh : Continuous h := continuous_spatialSliceAt (N:=N) (L:=L') (t+1)
  have hpair : Continuous (fun U => (f U,sliceGauge (S:=S') (g U) (h U))) :=
    hf.prodMk ((continuous_sliceGauge_pair (S:=S') (N:=N)).comp (hg.prodMk hh))
  exact (continuous_slabScoreReal (S:=S') (N:=N)).comp hpair

/-- Actual signed action of one step, as a function of all original links. -/
def originalSlabScore (t : ZMod p) (U : GaugeConfig N Box) : ℝ :=
  letI : ∀ j : Fin 3, NeZero (Box j.succ) := fun j => by simpa only [Fin.cons_succ] using (inferInstance : NeZero (S j))
  originalSlabScoreGeneric (L':=Box) t U

theorem continuous_originalSlabScore (t : ZMod p) :
    Continuous (originalSlabScore (N:=N) (S:=S) t) := by
  letI : ∀ j : Fin 3, NeZero (Box j.succ) := fun j => by simpa only [Fin.cons_succ] using (inferInstance : NeZero (S j))
  exact continuous_originalSlabScoreGeneric (L':=Box) (N:=N) t

private theorem shift_cons {L' : Fin 4→ℕ} (τ t : ZMod (L' 0))
    (x : (i : Fin 3)→ZMod (L' i.succ)) :
    timeShiftSite τ (Fin.cons t x) = Fin.cons (t+τ) x := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [timeShiftSite]
  · simp [timeShiftSite]

omit [∀ j,NeZero (S j)] in
private theorem spatialSliceAt_shift (τ t : ZMod p) (U : GaugeConfig N Box) :
    spatialSliceAt (timeShiftConfig τ U) t = spatialSliceAt U (t+τ) := by
  funext j
  unfold spatialSliceAt
  rw [timeShiftConfig_apply]
  exact congrArg (fun x : Site4D Box => U (x,j.val.2))
    (shift_cons (L':=Box) τ t (fun i=>j.val.1 i.succ))

omit [∀ j,NeZero (S j)] in
private theorem temporalVertexFieldAt_shift (τ t : ZMod p) (U : GaugeConfig N Box) :
    temporalVertexFieldAt (timeShiftConfig τ U) t = temporalVertexFieldAt U (t+τ) := by
  funext j
  unfold temporalVertexFieldAt
  rw [timeShiftConfig_apply]
  exact congrArg (fun x : Site4D Box=> U (x,0))
    (shift_cons (L':=Box) τ t (fun i=>j i.succ))

/-- True periodic time shift of the actual signed slab energy. -/
theorem originalSlabScore_shift (τ t : ZMod p) (U : GaugeConfig N Box) :
    originalSlabScore t (timeShiftConfig τ U) = originalSlabScore (t+τ) U := by
  simp only [originalSlabScore,originalSlabScoreGeneric,spatialSliceAt_shift,temporalVertexFieldAt_shift]
  try rw [show t+1+τ=t+τ+1 by abel]

/-- The derivative observable summed over all steps is exactly minus
the canonical full Wilson action. The factorization into native slabs,
including the periodic seam, is already kernel checked. -/
theorem sum_originalSlabScore [NeZero p] [∀ i,NeZero (Box i)] (U : GaugeConfig N Box) :
    (∑ t : ZMod p, originalSlabScore t U) = -wilsonAction 1 U := by
  have hs (t : ZMod p) :
      slabWilsonWeight (S:=S) (N:=N) 1 (spatialSliceAt U t) (spatialSliceAt (L:=Box) U (t+(1:ZMod p)))
        (temporalVertexFieldAt U t) = Real.exp (originalSlabScore t U) := by
    apply Complex.ofReal_inj.mp
    rw [← rawWilsonSlabKernel_withLinks,rawWilsonSlabKernel_apply,sliceWeight_apply,sliceWeight_apply,
      Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
    congr 2
    unfold originalSlabScore originalSlabScoreGeneric slabScoreReal
    ring
  have h := boltzmannWeight_eq_temporalSpatial_product (N:=N) 1 U
  unfold boltzmannWeight at h
  simp_rw [hs] at h
  rw [← Real.exp_sum] at h
  exact (Real.exp_injective h).symm

/-- Exact translation-invariant one-step Wilson expectation. -/
theorem integral_originalSlabScore_eq_zero [NeZero p] [∀ i,NeZero (Box i)]
    (b : ℝ) (t : ZMod p) :
    (∫ U, originalSlabScore (S:=S) (N:=N) t U ∂wilsonMeasure N Box b) =
      ∫ U, originalSlabScore 0 U ∂wilsonMeasure N Box b := by
  have h := wilsonExpectation_timeShiftConfig (N:=N) (L:=Box) b t (originalSlabScore 0)
  simp_rw [originalSlabScore_shift,zero_add] at h
  simpa only [integral_wilsonMeasure] using h

/-- The full derivative expectation is the time period times the literal
one-step action expectation. -/
theorem integral_wilsonAction_eq_period_score [NeZero p] [∀ i,NeZero (Box i)] (b : ℝ) :
    (∫ U, -wilsonAction 1 U ∂wilsonMeasure N Box b) =
      (p:ℝ)*(∫ U, originalSlabScore (N:=N) (S:=S) 0 U ∂wilsonMeasure N Box b) := by
  rw [show (fun U : GaugeConfig N Box => -wilsonAction 1 U) =
      fun U => ∑ t : ZMod p, originalSlabScore t U from
        funext fun U => (sum_originalSlabScore U).symm]
  rw [integral_finsetSum]
  · simp_rw [integral_originalSlabScore_eq_zero b]
    simp
  · intro t _
    exact (continuous_originalSlabScore t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
