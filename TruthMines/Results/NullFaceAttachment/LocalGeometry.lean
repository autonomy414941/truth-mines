module

public import TruthMines.Results.NullFaceAttachment.LocalChart
public import TruthMines.Results.NullFaceAttachment.PatchScale
public import TruthMines.Results.NullFaceAttachment.Comparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The rescaled chart represents the same metric on the overlap -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Collar

variable {g : Optical} {Y : Chart} {m : Event → Form} {ε : ℝ}
  (A : Collar Y ε) {p : Event}

lemma source (hp : p ∈ slab) : A.r • p ∈ Y.source := A.src (scale_side A.hr.1 hp)

lemma image (hp : p ∈ capped) (hsrc : Y.source ⊆ interiorBox) :
    A.r • A.chart p ∈ ball (0:Event) ε := by
  change A.r • A.f p ∈ _
  rw [A.label_eq hsrc hp,smul_inv_smul₀ A.hr.1.ne']
  exact A.small (scale_capped A.hr.1 hp)

lemma image_slab (hp : p ∈ slab) (hsrc : Y.source ⊆ interiorBox) :
    A.r • A.chart p ∈ Y.target ∩ ball (0:Event) ε :=
  ⟨by change A.r • A.f p ∈ _; rw [A.scale_f (A.source hp)];exact Y.map_source (A.source hp),
    A.image (slab_capped hp) hsrc⟩

variable (d : Crossing g Y m)
include d

lemma attached : Attached A.chart := by
  refine ⟨fun _ hp => A.source hp,?_,?_,?_,?_⟩
  · intro p hp
    have h := A.source hp
    apply (((d.smooth h).comp p (scale_smooth A.r p)).const_smul A.r⁻¹).congr_of_eventuallyEq
    exact A.orig_near h
  · intro p hp
    have h := (A.image_slab hp d.hit.source).1
    exact (((d.hit.inverse _ h).comp _ (scale_smooth A.r (A.chart p))).const_smul _)
  · have hc := A.cont.comp (continuous_const_smul A.r).continuousOn
      (show MapsTo (fun x => A.r • x) capped (closedSide A.r) from
        fun _ hp => scale_capped A.hr.1 hp)
    exact (hc.const_smul A.r⁻¹).congr (fun _ hp => A.label_eq d.hit.source hp)
  · intro p hp q hq h
    change A.f p = A.f q at h
    rw [A.label_eq d.hit.source hp,A.label_eq d.hit.source hq] at h
    have h1 := congrArg (fun x : Event => A.r • x) h
    simp only [smul_inv_smul₀ A.hr.1.ne'] at h1
    have h2 := A.inj (scale_capped A.hr.1 hp) (scale_capped A.hr.1 hq) h1
    simpa only [inv_smul_smul₀ A.hr.1.ne'] using congrArg (fun x : Event => A.r⁻¹ • x) h2

lemma jac (hp : A.r • p ∈ Y.source) : J A.chart p = J Y (A.r • p) := by
  exact (A.orig_near hp).fderiv_eq.trans
    (scale_map A.hr.1.ne' ((d.smooth hp).differentiableAt (by simp)))

lemma vel (hp : p ∈ slab) : vertical A.chart p = vertical Y (A.r • p) := by
  have h := (A.image_slab hp d.hit.source).1
  have he : A.r • A.chart p = Y (A.r • p) := A.scale_f (A.source hp)
  have hi : J A.chart.symm (A.chart p) = J Y.symm (A.r • A.chart p) :=
    scale_map A.hr.1.ne' ((d.hit.inverse _ h).differentiableAt (by simp))
  rw [he] at hi
  exact DFunLike.congr_fun hi (1,0,0)

lemma uniform {K : ℝ} (h : ∀ x ∈ Y.source, UniformAt g Y K x) (hp : p ∈ slab) :
    UniformAt (zoom g A.r) A.chart K p := by
  obtain ⟨hl,hu,hm,ht,ha,hb,hU,hL,hs,hc,ho⟩ := h _ (A.source hp)
  constructor <;> simp only [dt, A.jac d (A.source hp),A.vel d hp,zoom.metric_eq,zoom.L_eq]
  all_goals assumption

lemma represents {K : ℝ} (hε : ε ≤ 1)
    (h : ∀ y ∈ ball (0:Event) 1, ∀ V, ‖V‖ ≤ K * ‖m y V‖) :
    Representation (zoom g A.r) A.chart K (fun y => m (A.r • y)) := by
  have hm : MapsTo (fun y => A.r • y) (A.chart '' capped) (ball (0:Event) 1) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ball_subset_ball hε (A.image hp d.hit.source)
  refine ⟨d.tgt.continuous.comp (continuous_const_smul A.r).continuousOn hm,
    fun _ => d.tgt.symm _,fun _ hy => h _ (hm hy),?_,?_⟩
  · intro p hp
    exact (d.hit.metric _ (A.image_slab hp d.hit.source).1).comp _ (scale_smooth A.r _)
  · intro p hp
    filter_upwards [(scale_smooth A.r p).continuousAt.eventually
      (Y.open_source.eventually_mem (A.source hp))] with q hq
    intro X Z
    have he : A.r • A.chart q = Y (A.r • q) := A.scale_f hq
    rw [he,A.jac d hq,zoom.metric_eq,d.hit.isometry _ hq]

end Collar

end TruthMines.Results.NullFaceAttachment
