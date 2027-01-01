module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabKernel
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The actual finite Wilson energy insertion

Use the canonical compact continuous-kernel Banach algebra and actual
Gauss-fixed Hilbert space. The operator-norm derivative follows by
differentiating the exponential kernel, before the two bounded linear
maps. This is not an assertion about the trace norm of an arbitrary
trace-class family.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer
open _root_.MeasureTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S:=S) (N:=N)
local notation "H" => gaugeFixed (S:=S) (N:=N)

/-- Genuine signed one-step action, with the two spatial half-actions. -/
def slabScoreReal (U V : Cfg) : ℝ :=
  -(wilsonKernelEnergy U V + spatialActionOnSlice 1 (sliceLift U)/2 +
    spatialActionOnSlice 1 (sliceLift V)/2)

private theorem continuous_slabScoreReal : Continuous (fun z : Cfg × Cfg => slabScoreReal z.1 z.2) := by
  have ht : Continuous (fun z : Cfg × Cfg => wilsonKernelEnergy z.1 z.2) := by
    unfold wilsonKernelEnergy
    refine continuous_finsetSum _ fun e _ => continuous_const.sub ?_
    exact (continuous_sun_trace_re.comp (((continuous_apply e).comp continuous_fst).mul
      (((continuous_apply e).comp continuous_snd).inv))).div_const _
  have hs := (continuous_spatialActionOnSlice (N:=N) (S:=S) 1).comp continuous_sliceLift
  exact ((ht.add ((hs.comp continuous_fst).div_const 2)).add ((hs.comp continuous_snd).div_const 2)).neg

/-- The canonical continuous energy multiplier before temporal Haar averaging. -/
def slabScore : C(Cfg × Cfg, ℂ) :=
  ⟨fun z => (slabScoreReal z.1 z.2 : ℂ), Complex.continuous_ofReal.comp continuous_slabScoreReal⟩

theorem slabScore_apply (U V : Cfg) :
    slabScore (U,V) = (slabScoreReal U V : ℂ) := rfl

theorem slabScore_gaugeBoth (g : Gg) (U V : Cfg) :
    slabScore (sliceGauge g U, sliceGauge g V) = slabScore (U,V) := by
  simp only [slabScore_apply, slabScoreReal, wilsonKernelEnergy_gaugeBoth,
    spatialActionOnSlice_sliceGauge]

theorem rawWilsonSlabKernel_eq_score_exp (b : ℝ) :
    rawWilsonSlabKernel (S:=S) (N:=N) b = NormedSpace.exp (b • slabScore) := by
  apply ContinuousMap.ext
  rintro ⟨U,V⟩
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ (U,V))
    (continuous_eval_const (U,V)) (b • slabScore (S:=S) (N:=N))
  change (NormedSpace.exp (b • slabScore) (U,V)) =
    NormedSpace.exp ((b : ℂ)*(slabScoreReal U V : ℂ)) at he
  rw [he, ← Complex.ofReal_mul, ← NormedSpace.ofReal_exp_ℝ_ℝ, ← Real.exp_eq_exp_ℝ]
  rw [rawWilsonSlabKernel_apply,sliceWeight_apply,sliceWeight_apply,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
  congr 2
  unfold slabScoreReal spatialActionOnSlice
  ring

private theorem inserted_unit_eq_transfer {b : ℝ} (hb : 0≤b) :
    insertedWilsonSlabTransfer (S:=S) (N:=N) b 1 = spatialPhysicalWilsonTransfer b := by
  have h1 : ∀ (g : Gg) (U : Cfg), (1:C(Cfg,ℂ)) (sliceGauge g U) = (1:C(Cfg,ℂ)) U := fun _ _ => rfl
  have hsep : separatedSlabObservable (1:C(Cfg,ℂ)) 1 = 1 := by ext z; simp [separatedSlabObservable]
  rw [← hsep, insertedWilsonSlabTransfer_eq_spatial hb 1 h1]
  have hmul : physicalSliceMultiplier (1:C(Cfg,ℂ)) h1 = (1:H→L[ℂ]H) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [physicalSliceMultiplier_apply_ae 1 h1 f] with U hU
    simpa using hU
  rw [hmul,one_mul]

/-- The actual finite positive Wilson transfer differentiates in operator
norm to the canonical inserted transfer, with the literal signed action.
Trace differentiation is handled separately by the finite Wilson law. -/
theorem physicalWilsonTransfer_hasDerivAt {b : ℝ} (hb : 0<b) :
    HasDerivAt (spatialPhysicalWilsonTransfer (S:=S) (N:=N))
      (insertedWilsonSlabTransfer b slabScore) b := by
  let M : C(Cfg × Cfg, ℂ) →L[ℝ] (H→L[ℂ]H) :=
    (physicalWilsonKernel.comp gaussKernel).restrictScalars ℝ
  have h := NormedSpace.hasDerivAt_exp_smul_const' (𝕂:=ℝ) (slabScore (S:=S) (N:=N)) b
  have h' := M.hasFDerivAt.comp_hasDerivAt b h
  have hraw : (fun x : ℝ => NormedSpace.exp (x • slabScore (S:=S) (N:=N))) =
      rawWilsonSlabKernel := funext fun x => (rawWilsonSlabKernel_eq_score_exp x).symm
  rw [hraw,← rawWilsonSlabKernel_eq_score_exp] at h'
  change HasDerivAt (fun b => physicalWilsonKernel (gaussKernel (rawWilsonSlabKernel b)))
    (insertedWilsonSlabTransfer b slabScore) b at h'
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hb] with t ht
  rw [← inserted_unit_eq_transfer (S:=S) (N:=N) ht.le]
  simp [insertedWilsonSlabTransfer,projectedWilsonSlabKernel]

/-- The actual energy insertion is self-adjoint, since it is the
operator-norm derivative of the self-adjoint transfer on the open
positive-coupling interval. -/
theorem inserted_slabScore_selfAdjoint {b : ℝ} (hb : 0<b) :
    IsSelfAdjoint (insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore) := by
  let J : (H→L[ℂ]H) →L[ℝ] (H→L[ℂ]H) :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r A => by simp [star_smul]
      cont := continuous_star }
  have hd := physicalWilsonTransfer_hasDerivAt (S:=S) (N:=N) hb
  have hj := J.hasFDerivAt.comp_hasDerivAt b hd
  change HasDerivAt (fun t => star (spatialPhysicalWilsonTransfer (S:=S) (N:=N) t))
    (star (insertedWilsonSlabTransfer b slabScore)) b at hj
  have hj' : HasDerivAt (spatialPhysicalWilsonTransfer (S:=S) (N:=N))
    (star (insertedWilsonSlabTransfer b slabScore)) b := by
    apply hj.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hb] with t ht
    exact (spatialPhysicalWilsonTransfer_positive (S:=S) (N:=N) ht.le).isSelfAdjoint
  exact hj'.unique hd

/-- The unit observation in any untouched slab is the very same transfer. -/
theorem inserted_unit_transfer {b : ℝ} (hb : 0≤b) :
    insertedWilsonSlabTransfer (S:=S) (N:=N) b 1 = spatialPhysicalWilsonTransfer b :=
  inserted_unit_eq_transfer hb

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
