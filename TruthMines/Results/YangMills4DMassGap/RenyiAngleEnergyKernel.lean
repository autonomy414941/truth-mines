module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabKernel
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # The actual finite Wilson energy insertion

Use the canonical compact continuous-kernel Banach algebra and actual
Gauss-fixed Hilbert space. The continuous kernel exponential differentiates in norm, and the
matrix-element derivative is then obtained by its scalar continuous
linear functional. This is not an assertion about the trace norm of an arbitrary
trace-class family.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

theorem continuous_slabScoreReal : Continuous (fun z : Cfg × Cfg => slabScoreReal z.1 z.2) := by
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
    rawWilsonSlabKernel (S:=S) (N:=N) b = NormedSpace.exp ((b:ℂ) • slabScore) := by
  apply ContinuousMap.ext
  rintro ⟨U,V⟩
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ (U,V))
    (continuous_eval_const (U,V)) ((b:ℂ) • slabScore (S:=S) (N:=N))
  change (NormedSpace.exp ((b:ℂ) • slabScore) (U,V)) =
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

/-- Entire continuation of the actual continuous-kernel transfer in the
complex coupling. At a nonnegative real coupling this equals the physical
transfer; the same pair of bounded linear maps is used. -/
def energyTransferComplex (z : ℂ) : H→L[ℂ]H :=
  physicalWilsonKernel (gaussKernel (NormedSpace.exp (z • slabScore)))

theorem energyTransferComplex_real {b : ℝ} (hb : 0≤b) :
    energyTransferComplex (S:=S) (N:=N) (b:ℂ) = spatialPhysicalWilsonTransfer b := by
  unfold energyTransferComplex
  rw [← rawWilsonSlabKernel_eq_score_exp]
  rw [← inserted_unit_eq_transfer (S:=S) (N:=N) hb]
  simp [insertedWilsonSlabTransfer,projectedWilsonSlabKernel]

/-- Derivative along the actual positive real coupling, evaluated in any
fixed pair of Hilbert states. The continuous kernel's complex exponential
is differentiated before applying the scalar continuous linear functional. -/
theorem physicalTransfer_inner_hasDerivAt {b : ℝ} (hb : 0<b) (x y : H) :
    HasDerivAt (fun t : ℝ => ⟪x,spatialPhysicalWilsonTransfer t y⟫_ℂ)
      ⟪x,insertedWilsonSlabTransfer b slabScore y⟫_ℂ b := by
  let E : C(Cfg × Cfg,ℂ) →L[ℂ] ℂ :=
    ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)).comp
      (physicalWilsonKernel.comp gaussKernel)
  have h := hasDerivAt_exp_smul_const' (𝕂:=ℂ) (slabScore (S:=S) (N:=N)) (b:ℂ)
  have hc := E.hasFDerivAt.comp_hasDerivAt (b:ℂ) h
  rw [← rawWilsonSlabKernel_eq_score_exp] at hc
  have hc' : HasDerivAt (fun z : ℂ => ⟪x,energyTransferComplex z y⟫_ℂ)
      ⟪x,insertedWilsonSlabTransfer b slabScore y⟫_ℂ (b:ℂ) := hc
  have hd : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) b := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x:=b))
  have hr := (hc'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt b hd
  have hreal : HasDerivAt (fun t : ℝ => ⟪x,energyTransferComplex (t:ℂ) y⟫_ℂ)
      ⟪x,insertedWilsonSlabTransfer b slabScore y⟫_ℂ b := by
    simpa only [Function.comp_apply,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hr
  apply hreal.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hb] with t ht
  rw [energyTransferComplex_real ht.le]

/-- The actual energy insertion is self-adjoint because its matrix element
is the derivative of the self-adjoint transfer on positive real coupling. -/
theorem inserted_slabScore_selfAdjoint {b : ℝ} (hb : 0<b) :
    IsSelfAdjoint (insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore) := by
  let A : H→L[ℂ]H := insertedWilsonSlabTransfer b slabScore
  change star A=A
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hx := physicalTransfer_inner_hasDerivAt hb x y
  have hy := physicalTransfer_inner_hasDerivAt hb y x
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt b hy
  have hc : HasDerivAt (fun t : ℝ => star ⟪y,spatialPhysicalWilsonTransfer t x⟫_ℂ)
      (star ⟪y,A x⟫_ℂ) b := hconj
  have hx' : HasDerivAt (fun t : ℝ => ⟪x,spatialPhysicalWilsonTransfer t y⟫_ℂ)
      (star ⟪y,A x⟫_ℂ) b := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hb] with t ht
    change ⟪x,spatialPhysicalWilsonTransfer t y⟫_ℂ =
      (starRingEnd ℂ) ⟪y,spatialPhysicalWilsonTransfer t x⟫_ℂ
    rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right]
    have ht' : (spatialPhysicalWilsonTransfer (S:=S) (N:=N) t).adjoint =
        spatialPhysicalWilsonTransfer t := (spatialPhysicalWilsonTransfer_positive ht.le).isSelfAdjoint
    rw [ht']
  calc
    ⟪A x,y⟫_ℂ = star ⟪y,A x⟫_ℂ := (inner_conj_symm (A x) y).symm
    _ = _ := hx'.unique hx

/-- The unit observation in any untouched slab is the very same transfer. -/
theorem inserted_unit_transfer {b : ℝ} (hb : 0≤b) :
    insertedWilsonSlabTransfer (S:=S) (N:=N) b 1 = spatialPhysicalWilsonTransfer b :=
  inserted_unit_eq_transfer hb

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
