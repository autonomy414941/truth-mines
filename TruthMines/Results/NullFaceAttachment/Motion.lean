module

public import TruthMines.Results.NullFaceAttachment.Sheet
public import Mathlib.Topology.ExtendFrom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform continuity of the target position in mixed coordinates -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}

lemma path_mem_side {r : ℝ} {a b : Event} (ha : a ∈ side r) (hb : b ∈ side r) :
    MapsTo (path a b) (Icc 0 1) (side r) := by
  intro t ht
  have h := convex_closedBall (0:Event) r (mem_closedBall_zero_iff.mpr ha.1)
    (mem_closedBall_zero_iff.mpr hb.1) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc,← smul_sub] at h
  refine ⟨mem_closedBall_zero_iff.mp h,?_⟩
  rw [(path_coordinates a b t).1]
  rcases le_total a.1 b.1 with hab | hab
  · linarith only [hb.2, mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab)]
  linarith only [ha.2, mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hab)]

lemma dense_side {r : ℝ} (hr : 0 < r) : closedSide r ⊆ closure (side r) := by
  rintro ⟨v,z⟩ ⟨hp,hv⟩
  change v ≤ 0 at hv
  rcases hv.eq_or_lt with rfl|hv
  · have h : Tendsto (fun v : ℝ => (v,z)) (𝓝[<] 0) (𝓝 (0,z)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    apply mem_closure_of_tendsto h
    have ht : ∀ᶠ v in 𝓝[<] (0:ℝ), v ∈ Ico (-r) 0 :=
      mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨-r,neg_lt_zero.mpr hr,subset_rfl⟩
    filter_upwards [ht] with v hv'
    have hz : ‖z‖ ≤ r := (norm_snd_le ((0 : ℝ),z)).trans hp
    exact ⟨by rw [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
              exact ⟨abs_le.mpr ⟨hv'.1,hv'.2.le.trans hr.le⟩,hz⟩,hv'.2⟩
  exact subset_closure ⟨hp,hv⟩

namespace Sheet

variable (S : Sheet F) {a b : Event}

lemma segment (ha : a ∈ side S.r) (hb : b ∈ side S.r) :
    Straight d.K Y a b (S.q a) (S.q b) := by
  have hp := path_mem_side ha hb
  have h : Lift (mixed Y) Y.source (S.q a) (path a b) 1 (S.q ∘ path a b) :=
    ⟨by simp, S.cont.comp (path_cont a b).continuousOn hp,fun _ hx => S.src (hp hx),
      fun _ hx => S.inv _ (hp hx)⟩
  have hh := d.straight subset_rfl h (right_mem_Icc.mpr zero_le_one)
  rwa [comp_apply,path_end] at hh

lemma estimate (ha : a ∈ side S.r) (hb : b ∈ side S.r) :
    (b.1-a.1) * (S.u b - S.u a) ≤ d.K * action a b := (S.segment ha hb).grow

lemma modulus (ha : a ∈ side S.r) (hb : b ∈ side S.r) :
    dist (S.Z b) (S.Z a) ^ 2 ≤ d.K * (3 * d.K * dist b a ^ 2 + dist b a) := by
  have hk := d.K_pos
  have hu : |S.u b - S.u a| ≤ 1 := by
    have h1 : |S.u a| ≤ 1/2 := (abs_u _).trans (S.size ha).le
    have h2 : |S.u b| ≤ 1/2 := (abs_u _).trans (S.size hb).le
    exact (abs_sub _ _).trans (by linarith only [h1,h2])
  have hv : |b.1-a.1| ≤ ‖b-a‖ := abs_v (b-a)
  have he := mul_le_mul hv hu (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul,mul_one] at he
  rw [dist_eq_norm,dist_eq_norm]
  refine (S.segment ha hb).dist.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  change d.K * action a b - (b.1 - a.1) * (S.u b - S.u a) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (action_bound a b) hk.le,(abs_le.mp he).1]

lemma uniform : UniformContinuousOn S.Z (side S.r) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let f := fun x : ℝ => d.K * (3*d.K*x^2+x)
  have hc : Continuous f := by unfold f; fun_prop
  have hf : f 0 < ε^2 := by simpa [f] using sq_pos_of_pos hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (gt_mem_nhds hf))
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have hh : f (dist x y) < ε^2 :=
    hδ' (show dist x y ∈ ball (0:ℝ) δ by simpa [abs_of_nonneg dist_nonneg])
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((S.modulus hy hx).trans_lt hh)

end Sheet

end TruthMines.Results.NullFaceAttachment
