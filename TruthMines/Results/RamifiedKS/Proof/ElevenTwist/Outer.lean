module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Recenter
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.NewDisk

/-!
# The reciprocal coordinate on the exterior disk

The numerator of the original coordinate never vanishes, even on
the closed disk. The only point over infinity is the center.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def numerator (r : ℂ) (X : ℂ → A) (w : ℂ × ℂ) := r/4 + w.1^2 * evaluate X w
def reciprocal (r : ℂ) (X : ℂ → A) (w : ℂ × ℂ) := w.1 / numerator r X w
def disturbance (Y : ℂ → A) (w : ℂ × ℂ) := w.2 + w.1 * evaluate Y w

variable {z r a b : ℂ} {X Y : ℂ → A}

theorem numerator_analytic (r : ℂ) (hx : AnalyticAt ℂ X b) (hz : z ∈ U) :
    AnalyticAt ℂ (numerator r X) (z,b) :=
  analyticAt_const.add ((analyticAt_fst.pow 2).mul (evaluate_joint hx hz))

theorem disturbance_analytic (hy : AnalyticAt ℂ Y b) (hz : z ∈ U) :
    AnalyticAt ℂ (disturbance Y) (z,b) :=
  analyticAt_snd.add (analyticAt_fst.mul (evaluate_joint hy hz))

theorem numerator_zero (h : X 0 = 0) (r z : ℂ) : numerator r X (z,0) = r/4 := by
  simp [numerator,evaluate,h,extend]

theorem numerator_cont (h : AnalyticAt ℂ X 0) (r : ℂ) (z : D) :
    ContinuousAt (fun p : ℂ × D => numerator r X (p.2.val,p.1)) (0,z) :=
  continuousAt_const.add (((continuous_subtype_val.comp continuous_snd).continuousAt.pow 2).mul
    (eval_cont h z))

theorem on_closed {P : ℂ → D → Prop} (h : ∀ z : D,
    ∀ᶠ p in 𝓝 ((0:ℂ),z), P p.1 p.2) :
    ∀ᶠ b in 𝓝 0, ∀ z, P b z :=
  (isCompact_univ.eventually_forall_of_forall_eventually (P:=P)
    (fun z _ => h z)).mono fun _ hb z => hb z trivial

theorem avoids_zero (hr : r ≠ 0) (hx : AnalyticAt ℂ X 0) (h : X 0 = 0) :
    ∀ᶠ b in 𝓝 0, ∀ z : D, numerator r X (z.val,b) ≠ 0 := by
  apply on_closed
  intro z
  apply (numerator_cont hx r z).eventually_ne
  rw [numerator_zero h]
  exact div_ne_zero hr (by norm_num)

def Exterior (r : ℂ) (X Y : ℂ → A) (b : ℂ) : Prop :=
  (∀ z ∈ closedBall (0:ℂ) 1, numerator r X (z,b) ≠ 0 ∧
    (reciprocal r X (z,b) = 0 ↔ z = 0)) ∧
  (∀ z ∈ U, AnalyticAt ℂ (reciprocal r X) (z,b) ∧ AnalyticAt ℂ (disturbance Y) (z,b)) ∧
  HasDerivAt (fun z => reciprocal r X (z,b)) (4/r) 0

theorem exterior (hr : r ≠ 0) (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0)
    (h : X 0 = 0) : ∀ᶠ b in 𝓝 0, Exterior r X Y b := by
  filter_upwards [avoids_zero hr hx h,hx.eventually_analyticAt,hy.eventually_analyticAt]
    with b hn hX hY
  refine ⟨fun z hz => ⟨hn ⟨z,hz⟩,div_eq_zero_iff.trans
    (or_iff_left (hn ⟨z,hz⟩))⟩,fun z hz => ⟨analyticAt_fst.div
    (numerator_analytic r hX hz) (hn ⟨z,ball_subset_closedBall hz⟩),
    disturbance_analytic hY hz⟩,?_⟩
  have hd : AnalyticAt ℂ (fun z => numerator r X (z,b)) 0 :=
    (numerator_analytic r hX (mem_ball_self one_pos)).comp
      (f:=fun z => (z,b)) (analyticAt_id.prod analyticAt_const)
  have he := (hasDerivAt_id' (0:ℂ)).div hd.differentiableAt.hasDerivAt
    (hn ⟨0,mem_closedBall_self zero_le_one⟩)
  convert he using 1
  · rfl
  · simp [numerator]
    field_simp

theorem band_coordinate (r b : ℂ) (X Y : ℂ → A) (k : Band) :
    let w := ((right k).val,b)
    numerator r X w = q k * outerT r (X b) k ∧
    disturbance Y w = outerD b (Y b) k := by
  simp only [numerator,disturbance,evaluate,extend,clip_coe,outerT,outerD]
  change r/4 + (q k)^2 * (X b).val (right k) =
    q k*(r*p k + q k*(X b).val (right k)) ∧ _
  exact ⟨by linear_combination -r*relation k,rfl⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
