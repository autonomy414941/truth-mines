module

public import TruthMines.Results.VacuumHarmonicContinuation.TrialNorms
public import TruthMines.Results.VacuumHarmonicContinuation.SwapStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral comparison along fixed labels and monotonicity of the depth -/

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

theorem line_mono {f g : V → ℝ} (hf : ContinuousOn f u.region)
    (hg : ContinuousOn g u.region)
    (he : ∀ t ∈ u.timespan, ∀ x ∈ ball t,
      (∫ s in (-u.R)..t, line x f s) ≤ ∫ s in (-u.R)..t, line x g s) :
    u.total f ≤ u.total g := by
  rw [← sub_nonneg,← u.total_sub hg hf,u.swap (F := fun p => g p - f p) (hg.sub hf)]
  refine setIntegral_nonneg measurableSet_closedBall (fun x hx => ?_)
  have ht := u.vert_time hx
  have hu := u.vert_ball x
  change 0 ≤ ∫ s in (-u.R)..u.endTime x, line x g s - line x f s
  rw [intervalIntegral.integral_sub
    ((u.vert_cont hg ht hu).intervalIntegrable_of_Icc ht.1)
    ((u.vert_cont hf ht hu).intervalIntegrable_of_Icc ht.1)]
  exact sub_nonneg.mpr (he _ ht _ hu)

theorem deeper (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hs : s ∈ Icc (-u.R) t) :
    depth (point t x) ≤ depth (point s x) := by
  rcases hs.2.eq_or_lt with he|he
  · rw [he]
  have hq := sub_pos.mpr he
  have hr : Reach u.R t (t-s) :=
    ⟨(u.at_time ht).2,hq,by linarith only [hs.1]⟩
  have hh := u.geom.track_depth hr hx label_zero (right_mem_Icc.mpr hq.le)
  simp only [track,smul_zero,add_zero,sub_sub_cancel] at hh
  linarith only [hh,hq]

theorem level_cont (ht : t ∈ u.timespan) (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) :
    ContinuousOn (line x u.r) (Icc (-u.R) t) := by
  have hc := line_cont u.geom.inside (trace_cont u.geom.geo) (u.at_time ht) hx
  have he := u.vert_cont ((depth_cont u.R).mono (strip_subset _ _)) ht hx
  have hj := u.plan.cont.mono (Past.start_sub (u.at_time ht))
  exact (hc.add hj).add (continuousOn_const.div he
    (fun _ hs => (hd.trans_le (u.deeper ht hx hs)).ne'))

theorem account (ht : t ∈ u.timespan) (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) {l : ℝ} (hl : l ∈ Icc 0 (t-(-u.R))) :
    Past.avg (line x (u.r-normalTrace u.g)) t l ≤ u.h (point t x) -
      normalTrace u.g (point t x) := by
  let k := u.σ⁻¹ / depth (point t x)
  have hh : u.h (point t x) - normalTrace u.g (point t x) = history u.R u.j t + k := by
    change normalTrace u.g (point t x) + history u.R u.j t + k -
      normalTrace u.g (point t x) = _
    ring
  rw [hh]
  have he (s : ℝ) (hs : s ∈ Icc (-u.R) t) :
      line x (u.r-normalTrace u.g) s ≤ u.j s + k := by
    change normalTrace u.g (point s x) + u.j s + u.σ⁻¹ / depth (point s x) -
      normalTrace u.g (point s x) ≤ _
    have hi : 0 < u.σ := u.plan.pos
    unfold k
    linarith only [div_le_div_of_nonneg_left (inv_pos.mpr hi).le hd (u.deeper ht hx hs)]
  have hj := u.plan.cont.mono (Past.start_sub (u.at_time ht))
  have hb := right_mem_Icc.mpr ht.1
  rcases hl.1.eq_or_lt with hz|hz
  · rw [← hz,Past.avg_zero]
    exact (he t hb).trans (add_le_add (u.plan.self_le (u.at_time ht)) le_rfl)
  have hm : Icc (t-l) t ⊆ Icc (-u.R) t := Icc_subset_Icc_left (by linarith only [hl.2])
  have hc := (u.level_cont ht hx hd).sub
    (line_cont u.geom.inside (trace_cont u.geom.geo) (u.at_time ht) hx)
  refine (Past.avg_mono hz (hc.mono hm) ((hj.mono hm).add (continuousOn_const (c := k)))
    (fun _ hs => he _ (hm hs))).trans ?_
  change Past.avg (fun s => u.j s + k) t l ≤ _
  rw [Past.avg_add hz (hj.mono hm) (continuousOn_const (c := k)),Past.avg_const]
  exact add_le_add (Past.avg_le hj hb hl) le_rfl

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
