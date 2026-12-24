module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DiskInput
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Bidisk
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Interior

/-!
# The two signed developments on the overlap

All branches are evaluated inside their neighborhoods of holomorphy.
The denominator and the old cubic are units on the closed annulus.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

def splice (r : ℂ) (X Y : ℂ → A) (b : ℂ) (k : Band) : ℂ × ℂ :=
  (outerT r (X b) k,outerD b (Y b) k / outerT r (X b) k)

variable {r : ℂ} {X Y : ℂ → A}

theorem left_ne (k : Band) : p k ≠ 0 := by
  intro e
  simpa [e] using relation k

theorem outer_cont (hx : AnalyticAt ℂ X 0) (r : ℂ) (k : Band) :
    ContinuousAt (fun w : ℂ × Band => outerT r (X w.1) w.2) (0,k) := by
  have hc : ContinuousAt (fun w : ℂ × Band => (X w.1).val) (0,k) :=
    continuous_subtype_val.continuousAt.comp (hx.continuousAt.comp
      (f:=fun w : ℂ × Band => w.1) (x:=(0,k)) continuous_fst.continuousAt)
  have hd : Continuous (fun w : ℂ × Band => right w.2) := by fun_prop
  unfold outerT
  have he := hc.eval hd.continuousAt
  fun_prop

theorem splice_cont (hr : r ≠ 0) (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0)
    (h : X 0 = 0) (k : Band) :
    ContinuousAt (fun w : ℂ × Band => splice r X Y w.1 w.2) (0,k) := by
  have hc : ContinuousAt (fun w : ℂ × Band => (Y w.1).val) (0,k) :=
    continuous_subtype_val.continuousAt.comp (hy.continuousAt.comp
      (f:=fun w : ℂ × Band => w.1) (x:=(0,k)) continuous_fst.continuousAt)
  have hd : Continuous (fun w : ℂ × Band => right w.2) := by fun_prop
  have he := hc.eval hd.continuousAt
  apply (outer_cont hx r k).prodMk_nhds
  apply ContinuousAt.div _ (outer_cont hx r k)
  · simp [outerT,h,hr,left_ne]
  · unfold outerD
    fun_prop

theorem on_splice {S : ℂ × ℂ → Prop} (hs : ∀ᶠ p in 𝓝 0, S p) :
    ∀ᶠ r : ℂ in 𝓝[≠] 0, ∀ {X Y : ℂ → A},
      AnalyticAt ℂ X 0 → AnalyticAt ℂ Y 0 → X 0 = 0 → Y 0 = 0 →
      ∀ᶠ b in 𝓝 0, ∀ k, S (splice r X Y b k) := by
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hv := on_disk (ht.eventually (eventually_eventually_nhds.mpr hs))
  filter_upwards [self_mem_nhdsWithin,hv.filter_mono nhdsWithin_le_nhds] with r hr h X Y hx hy x y
  suffices ha : ∀ᶠ b in 𝓝 0, ∀ k ∈ (univ : Set Band), S (splice r X Y b k) from
    ha.mono fun _ hb k => hb k trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro k _
  apply (splice_cont hr hx hy x k).eventually
  simp only [splice,outerT,outerD,x,y,ZeroMemClass.coe_zero,ContinuousMap.zero_apply,
    mul_zero,add_zero,zero_div]
  exact h (left k)

def Sound (a b c : ℂ) (Y G f : ℂ → ℂ) (w : ℂ × ℂ) : Prop :=
  let l := first a b c Y G f
  let r := first a b c (-Y) G f
  Y w.1 ^ 2 = cub a b c w.1 ∧ Y w.1 ≠ 0 ∧ G w.2 ^ 2 = rev a b c w.2 ∧
    1-w.1*w.2^2 ≠ 0 ∧ AnalyticAt ℂ l w ∧ AnalyticAt ℂ r w ∧ ‖l w‖ < 1 ∧ ‖r w‖ < 1

theorem sound_germ {a b c : ℂ} {Y G f : ℂ → ℂ}
    (hY : RootAtZero a b c Y) (hG : RootAtInfinity a b c G) (hf : Develop f) :
    ∀ᶠ w in 𝓝 0, Sound a b c Y G f w := by
  have hl := first_analytic hY.analytic hG hf
  have hr := first_analytic hY.analytic.neg hG hf
  have ht : Continuous (fun p : ℂ × ℂ => 1-p.1*p.2^2) := by fun_prop
  have h₀ : ∀ g, first a b c g G f 0 = 0 :=
    fun g => (first_at_zero a b c g G f 0).trans hf.zero
  exact (continuous_fst.continuousAt.eventually hY.root).and
    ((continuous_fst.continuousAt.eventually (hY.analytic.continuousAt.eventually_ne hY.ne)).and
    ((continuous_snd.continuousAt.eventually hG.root).and
    ((ht.continuousAt.eventually_ne (by simp : 1-(0:ℂ)*(0:ℂ)^2 ≠ 0)).and
    (hl.eventually_analyticAt.and (hr.eventually_analyticAt.and
    ((hl.continuousAt.norm.eventually (gt_mem_nhds (by simp [h₀] : ‖first a b c Y G f 0‖ < 1))).and
      (hr.continuousAt.norm.eventually (gt_mem_nhds (by simp [h₀] : ‖first a b c (-Y) G f 0‖ < 1)))))))))

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
