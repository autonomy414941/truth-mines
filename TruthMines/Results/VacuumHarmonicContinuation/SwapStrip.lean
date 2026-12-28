module

public import TruthMines.Results.VacuumHarmonicContinuation.Spacetime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fubini on the shrinking cone with its actual vertical endpoints -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

variable {F G : V → ℝ}

def endTime (x : Vec3) := min u.stop (-‖x‖/2)

theorem vert_time (hx : x ∈ ball (-u.R)) : u.endTime x ∈ u.timespan :=
  ⟨le_min u.term.1 (by linarith only [ball_iff.mp hx]),min_le_left _ _⟩

theorem vert_ball (x : Vec3) : x ∈ ball (u.endTime x) :=
  ball_iff.mpr (by linarith only [show u.endTime x ≤ -‖x‖/2 from min_le_right _ _])

theorem vert_cont (hf : ContinuousOn F u.region) (ht : t ∈ u.timespan) (hx : x ∈ ball t) :
    ContinuousOn (line x F) (Icc (-u.R) t) :=
  hf.comp (f := fun s => point s x)
    (point_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ hs => u.prior ht hx hs)

def sectionMask (F : V → ℝ) (t : ℝ) (x : Vec3) :=
  (ball t).indicator (fun z => F (point t z)) x

theorem mask_slice (ht : t ∈ u.timespan) (F : V → ℝ) :
    (∫ x in ball (-u.R), sectionMask F t x) = cut t F := by
  have hh : ball t ⊆ ball (-u.R) := Metric.closedBall_subset_closedBall
    (by linarith only [ht.1])
  rw [show sectionMask F t = (ball t).indicator (fun z => F (point t z)) from rfl,
    setIntegral_indicator measurableSet_closedBall,inter_eq_self_of_subset_right hh]
  rfl

theorem mask_line (x : Vec3) (F : V → ℝ) :
    (∫ s in u.timespan, sectionMask F s x) = ∫ s in Icc (-u.R) (u.endTime x), line x F s := by
  have he : (fun s => sectionMask F s x) = (Iic (-‖x‖/2)).indicator (line x F) := by
    funext s
    have hh : x ∈ ball s ↔ s ∈ Iic (-‖x‖/2) := by
      rw [ball_iff,mem_Iic]
      constructor <;> intro h <;> linarith only [h]
    simp only [sectionMask,Set.indicator,hh,line]
  have hh : u.timespan ∩ Iic (-‖x‖/2) = Icc (-u.R) (u.endTime x) := by
    ext s
    simp only [timespan,endTime,mem_inter_iff,mem_Icc,mem_Iic,le_min_iff,and_assoc]
  rw [he,setIntegral_indicator measurableSet_Iic,hh]

theorem mask_integrable (hf : ContinuousOn F u.region) :
    Integrable (Function.uncurry (sectionMask F))
      ((volume.restrict u.timespan).prod (volume.restrict (ball (-u.R)))) := by
  let S := {z : ℝ × Vec3 | z.2 ∈ ball z.1}
  have hc : IsClosed S := by
    simp only [S,ball_iff]
    exact isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.neg)
  have h1 : IsCompact (u.timespan ×ˢ ball (-u.R)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : Function.uncurry (sectionMask F) = S.indicator
      (fun z => F (point z.1 z.2)) := by
    ext z
    change (ball z.1).indicator (fun x => F (point z.1 x)) z.2 =
      S.indicator (fun y => F (point y.1 y.2)) z
    by_cases h : z.2 ∈ ball z.1
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show z ∈ S from h)]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show z ∉ S from h)]
  rw [he,Measure.prod_restrict]
  apply (integrableOn_indicator_iff hc.measurableSet.nullMeasurableSet).mpr
  exact (hf.comp point_cont.continuousOn (fun _ hz => u.member hz.2.1 hz.1)).integrableOn_compact
    (h1.inter_left hc)

theorem swap (hf : ContinuousOn F u.region) :
    u.total F = ∫ x in ball (-u.R), ∫ s in (-u.R)..u.endTime x, line x F s := by
  rw [total,intervalIntegral.integral_of_le u.term.1,← integral_Icc_eq_integral_Ioc]
  have hh := integral_integral_swap (f := sectionMask F) (u.mask_integrable hf)
  refine (setIntegral_congr_fun measurableSet_Icc
    (fun t ht => (u.mask_slice ht F).symm)).trans (hh.trans ?_)
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  rw [u.mask_line,intervalIntegral.integral_of_le (u.vert_time hx).1,integral_Icc_eq_integral_Ioc]

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
