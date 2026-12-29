module

public import TruthMines.Results.VacuumCurvatureContinuation.Vertical
public import TruthMines.Results.VacuumCurvatureContinuation.ScaleContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial norms on shrinking sections -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

def profile (f : V → ℝ) (t : ℝ) (x : Space) := f (location t x)
def moment (f : V → ℝ) (t : ℝ) := scales (profile f t)
def bulk (f : V → ℝ) (t : ℝ) := two (profile f t)
def cost (f : V → ℝ) (t : ℝ) := (-t)*moment f t

variable {f : V → ℝ} {t s R : ℝ} {x : Space}

theorem scaled_mem (ht : t ∈ Time.span R) (hx : x ∈ ball) : location t x ∈ cone R := by
  refine ⟨ht.1,ht.2,?_⟩
  rw [location_time,location,space_event,norm_smul,Real.norm_eq_abs,abs_of_pos (neg_pos.mpr ht.2)]
  exact mul_le_of_le_one_right (neg_nonneg.mpr ht.2.le) (in_ball.mp hx)

theorem represent {p : V} (hp : p ∈ cone R) :
    ∃ x ∈ ball, location (p 0) x = p := by
  have ht := neg_pos.mpr hp.2.1
  refine ⟨(-(p 0))⁻¹ • space p,in_ball.mpr ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
    exact hp.2.2
  rw [location,smul_inv_smul₀ ht.ne',reassemble]

theorem scaled_early (ht : t ∈ Time.span R) (hx : x ∈ ball) (hs : s ∈ Icc (-R) t) :
    event s ((-t) • x) ∈ cone R := by
  have hh := scaled_mem ht hx
  refine ⟨hs.1,hs.2.trans_lt ht.2,?_⟩
  rw [event_time,space_event]
  have he := hh.2.2
  rw [location_time,location,space_event] at he
  exact he.trans (neg_le_neg hs.2)

theorem profile_cont (hf : ContinuousOn f (cone R)) (ht : t ∈ Time.span R) :
    ContinuousOn (profile f t) ball := by
  have h : Continuous (location t) :=
    location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact hf.comp h.continuousOn (fun _ hx => scaled_mem ht hx)

theorem on_profile {P : Type*} [MetricSpace P] {K : Set P} {u : P → ℝ}
    (hf : ContinuousOn f (cone R)) (hu : ContinuousOn u K) (hm : MapsTo u K (Time.span R)) :
    ContinuousOn (fun q : P × Space => profile f (u q.1) q.2) (K ×ˢ ball) :=
  hf.comp (location_smooth.continuous.comp_continuousOn
    ((hu.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd))
      (fun _ h => scaled_mem (hm h.1) h.2)

theorem slice_function {g : ℝ → ℝ}
    (he : ∀ b ∈ Time.span R, ContinuousOn g (Icc (-R) b)) : ContinuousOn g (Time.span R) := by
  intro t ht
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hc := he b ⟨ht.1.trans htb.le,hb⟩
  refine (hc t ⟨ht.1,htb.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htb)] with s hs hs'
  exact ⟨hs.1,le_of_lt hs'⟩

theorem moment_cont (hf : ContinuousOn f (cone R)) : ContinuousOn (moment f) (Time.span R) :=
  slice_function fun _ hb => scales_cont (F := profile f) isCompact_Icc
    (on_profile (u := id) hf continuousOn_id (fun _ h => Time.earlier hb h))

theorem bulk_cont (hf : ContinuousOn f (cone R)) : ContinuousOn (bulk f) (Time.span R) := by
  refine slice_function fun b hb => ?_
  have hr := on_profile (u := id) (K := Icc (-R) b) hf continuousOn_id
    (fun _ h => Time.earlier hb h)
  have hi : ContinuousOn (fun s => ∫ x in ball, profile f s x ^ 2) (Icc (-R) b) :=
    continuousOn_setIntegral_closedBall isCompact_Icc 0 1
      (F := fun q => profile f q.1 q.2 ^ 2) (hr.pow 2)
  refine hi.sqrt.congr ?_
  intro u _
  dsimp only
  rw [bulk,← two_sq (profile f u),Real.sqrt_sq (two_nn _)]

theorem cost_cont (hf : ContinuousOn f (cone R)) : ContinuousOn (cost f) (Time.span R) :=
  continuousOn_id.neg.mul (moment_cont hf)

theorem cost_nonneg (hf : ContinuousOn f (cone R)) (ht : t ∈ Time.span R) : 0 ≤ cost f t :=
  mul_nonneg (neg_nonneg.mpr ht.2.le) (scales_nn (profile_cont hf ht))

end Average

end TruthMines.Results.VacuumCurvatureContinuation
