module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.LiftNorm

/-!
# The derivative of substitution on the overlap

The inverse function theorem will be applied at a loop and not at
a constant value. Evaluation commutes with the derivative on every
loop in one common neighborhood.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def pointL (k : Band) : L × L →L[ℂ] ℂ × ℂ :=
  ((ev L k).comp (ContinuousLinearMap.fst ℂ L L)).prod
    ((ev L k).comp (ContinuousLinearMap.snd ℂ L L))

theorem compact_ev {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ), P z) :
    ∀ᶠ t : L in 𝓝 0, ∀ k, P (ev L k t) := by
  obtain ⟨r,hr,hp⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:L) hr] with t ht k
  apply hp
  rw [mem_ball_zero_iff] at ht ⊢
  exact (t.val.norm_coe_le_norm k).trans_lt ht

def traceable (f : ℂ × ℂ → ℂ) (F : L × L → L) (x : L × L) : Prop :=
  AnalyticAt ℂ F x ∧ (∀ᶠ y in 𝓝 x, ∀ k, ev L k (F y) = f (point k y))

theorem realize_germ {f : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    ∃ F : L × L → L, ∀ᶠ x in 𝓝 0, traceable f F x := by
  obtain ⟨F,hF,he⟩ := apply_lift L h
  exact ⟨F,hF.eventually_analyticAt.and (eventually_eventually_nhds.mpr he)⟩

theorem tangent_point {f : ℂ × ℂ → ℂ} {F : L × L → L} {x : L × L}
    (h : traceable f F x) (k : Band) (hf : AnalyticAt ℂ f (point k x)) (v : L × L) :
    ev L k (fderiv ℂ F x v) = fderiv ℂ f (point k x) (point k v) := by
  have hc : (ev L k) ∘ F =ᶠ[𝓝 x] f ∘ (pointL k) := h.2.mono fun _ hh => hh k
  have h₁ := (ev L k).hasFDerivAt.comp x h.1.differentiableAt.hasFDerivAt
  have h₂ := hf.differentiableAt.hasFDerivAt.comp x (pointL k).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq hc)) v

structure Normalized (h g : ℂ × ℂ → ℂ) : Prop where
  tangent : AnalyticAt ℂ h 0
  normal : AnalyticAt ℂ g 0
  axis : ∀ᶠ t : ℂ in 𝓝 0, h (t,0) = t ∧ g (t,0) = 0 ∧ fderiv ℂ g (t,0) (0,1) = t

theorem d_axis {h g : ℂ × ℂ → ℂ} (e : Normalized h g) :
    ∀ᶠ t : ℂ in 𝓝 0, AnalyticAt ℂ h (t,0) ∧ AnalyticAt ℂ g (t,0) ∧
      h (t,0) = t ∧ g (t,0) = 0 ∧ fderiv ℂ g (t,0) (0,1) = t ∧
      fderiv ℂ h (t,0) (1,0) = 1 ∧ fderiv ℂ g (t,0) (1,0) = 0 := by
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually e.tangent.eventually_analyticAt,
    ht.eventually e.normal.eventually_analyticAt,eventually_eventually_nhds.mpr e.axis]
    with t hh hg hx
  obtain ⟨ha,hb,hc⟩ := hx.self_of_nhds
  have he : (fun z : ℂ => h (z,0)) =ᶠ[𝓝 t] id := hx.mono fun _ h' => h'.1
  have hf : (fun z : ℂ => g (z,0)) =ᶠ[𝓝 t] fun _ => 0 := hx.mono fun _ h' => h'.2.1
  have hd := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℂ))
  exact ⟨hh,hg,ha,hb,hc,
    (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_id t).congr_of_eventuallyEq he),
    (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq hf)⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
