module

public import TruthMines.Core.Geometry.Lorentzian.AchronalBoundary.FutureSets
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The complete boundary graph in a local vertical box

Every vertical line crosses the boundary because its two ends belong to
opposite open sides. Achronality makes that crossing unique, and the
strict timelike chord criterion gives the Lipschitz bound on the crossing
height. The resulting chart on the actual ambient frontier is a
homeomorphism, not just a parametrization of a subset. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff NNReal
namespace TruthMines.Core.Geometry.Lorentzian.CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [NormedAddCommGroup W]

private def graphHomeomorph (f : W → ℝ) (B : Set W) {K : NNReal} (hf : LipschitzOnWith K f B) :
    (↥B) ≃ₜ ↥((fun w : W => (f w,w)) '' B) := by
  classical
  let C : Set (ℝ×W) := (fun w : W => (f w,w)) '' B
  have iw (z : C) : z.1.2 ∈ B := by
    obtain ⟨w,hw,eq⟩ := z.2
    exact (congrArg Prod.snd eq) ▸ hw
  let g : B → C := fun w => ⟨(f w,w),⟨w,w.2,rfl⟩⟩
  let inv : C → B := fun z => ⟨z.1.2,iw z⟩
  refine ⟨⟨g,inv,?_,?_⟩,?_,?_⟩
  · intro w
    exact Subtype.ext rfl
  · intro z
    obtain ⟨w,hw,eq⟩ := z.2
    apply Subtype.ext
    change (f z.1.2,z.1.2) = z.1
    rw [←eq]
  · have h : Continuous (fun w : B => f w) := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
    exact (h.prodMk continuous_subtype_val).subtype_mk _
  · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- If a genuine local product coordinate box has opposite open sides of a
future set at the two vertical ends, and admits the stated timelike chords,
its entire boundary portion is a locally Lipschitz graph with the indicated
actual topological chart. -/
theorem boundary_graph_in_box {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (hF : T.IsFutureSet F) (φ : OpenPartialHomeomorph (ℝ×W) M)
    {height radius ρ : ℝ} (hh : 0 < height) (hr : 0 < radius) (rp : 0 < ρ)
    (source : Icc (-height) height ×ˢ Metric.ball (0:W) radius ⊆ φ.source)
    (center : φ (0,0) ∈ frontier F)
    (lower : ∀ w ∈ Metric.ball (0:W) radius, φ (-height,w) ∉ closure F)
    (upper : ∀ w ∈ Metric.ball (0:W) radius, φ (height,w) ∈ interior F)
    (steep : ∀ a ∈ Icc (-height) height, ∀ b ∈ Icc (-height) height,
      ∀ x ∈ Metric.ball (0:W) radius, ∀ y ∈ Metric.ball (0:W) radius,
      a < b → ‖y-x‖ < ρ*(b-a) → T.Chronological (φ (a,x)) (φ (b,y))) :
    ∃ (f : W → ℝ) (K : NNReal),
      f 0 = 0 ∧ LipschitzOnWith K f (Metric.ball (0:W) radius) ∧
      (∀ w ∈ Metric.ball (0:W) radius, f w ∈ Ioo (-height) height) ∧
      IsOpen (φ '' (Ioo (-height) height ×ˢ Metric.ball (0:W) radius)) ∧
      φ (0,0) ∈ φ '' (Ioo (-height) height ×ˢ Metric.ball (0:W) radius) ∧
      (fun w => φ (f w,w)) '' Metric.ball (0:W) radius =
        frontier F ∩ φ '' (Ioo (-height) height ×ˢ Metric.ball (0:W) radius) ∧
      (∃ H : (Metric.ball (0:W) radius) ≃ₜ
        (frontier F ∩ φ '' (Ioo (-height) height ×ˢ Metric.ball (0:W) radius) : Set M),
        ∀ w : Metric.ball (0:W) radius, (H w : M) = φ (f w,w)) := by
  classical
  let B := Metric.ball (0:W) radius
  let P (w : W) (t : ℝ) : Prop := t ∈ Ioo (-height) height ∧ φ (t,w) ∈ frontier F
  have unique (w : W) (hw : w ∈ B) : ∃! t, P w t := by
    have ct : ContinuousOn (fun t : ℝ => φ (t,w)) (Icc (-height) height) :=
      φ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => source ⟨ht,hw⟩)
    obtain ⟨t,ht⟩ := TimeOrientation.path_hits_frontier (by linarith : -height ≤ height)
      ct (lower w hw) (upper w hw)
    refine ⟨t,ht,?_⟩
    intro s hs
    rcases lt_trichotomy s t with lt|eq|gt
    · exfalso
      exact hF.frontier_achronal hs.2 ht.2 (steep s (Ioo_subset_Icc_self hs.1)
        t (Ioo_subset_Icc_self ht.1) w hw w hw lt (by
          rw [sub_self,norm_zero]; exact mul_pos rp (sub_pos.mpr lt)))
    · exact eq
    · exfalso
      exact hF.frontier_achronal ht.2 hs.2 (steep t (Ioo_subset_Icc_self ht.1)
        s (Ioo_subset_Icc_self hs.1) w hw w hw gt (by
          rw [sub_self,norm_zero]; exact mul_pos rp (sub_pos.mpr gt)))
  let f : W → ℝ := fun w => if hw : w ∈ B then Classical.choose (unique w hw) else 0
  have hf (w : W) (hw : w ∈ B) : P w (f w) := by
    dsimp [f]
    rw [dite_eq_left hw]
    exact (Classical.choose_spec (unique w hw)).1
  have fzero : f 0 = 0 := by
    have hb : (0:W) ∈ B := Metric.mem_ball_self hr
    have hz : P 0 0 := ⟨⟨by linarith,hh⟩,center⟩
    exact (unique 0 hb).unique (hf 0 hb) hz
  let K : NNReal := ⟨ρ⁻¹,(inv_pos.mpr rp).le⟩
  have lip : LipschitzOnWith K f B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hd (p q : W) (hp : p ∈ B) (hq : q ∈ B) (pq : f p ≤ f q) :
        f q-f p ≤ ρ⁻¹*‖q-p‖ := by
      by_contra! bad
      have dt : f p < f q := by
        have h := mul_nonneg (inv_pos.mpr rp).le (norm_nonneg (q-p))
        linarith
      have cone : ‖q-p‖ < ρ*(f q-f p) := by
        have tmp := mul_lt_mul_of_pos_left bad rp
        rw [←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] at tmp
        exact tmp
      have h1 := hf p hp
      have h2 := hf q hq
      exact hF.frontier_achronal h1.2 h2.2
        (steep (f p) (Ioo_subset_Icc_self h1.1) (f q) (Ioo_subset_Icc_self h2.1) p hp q hq dt cone)
    change dist (f x) (f y) ≤ ρ⁻¹ * dist x y
    rw [Real.dist_eq,dist_eq_norm]
    rcases le_total (f x) (f y) with ex|ey
    · rw [abs_of_nonpos (sub_nonpos.mpr ex),neg_sub,norm_sub_rev]
      exact hd x y hx hy ex
    · rw [abs_of_nonneg (sub_nonneg.mpr ey)]
      exact hd y x hy hx ey
  let box : Set (ℝ×W) := Ioo (-height) height ×ˢ B
  let graph : Set (ℝ×W) := (fun w => (f w,w)) '' B
  have boxsub : box ⊆ φ.source := fun _ ht => source ⟨Ioo_subset_Icc_self ht.1,ht.2⟩
  have graphsub : graph ⊆ box := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨(hf w hw).1,hw⟩
  have image_eq : φ '' graph = frontier F ∩ φ '' box := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨(hf w hw).2,⟨_,⟨(hf w hw).1,hw⟩,rfl⟩⟩
    · rintro _ ⟨h,⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩⟩
      have eq : f w = t := (unique w hw).unique (hf w hw) ⟨ht,h⟩
      exact ⟨(f w,w),⟨w,hw,rfl⟩,by rw [eq]⟩
  refine ⟨f,K,fzero,lip,fun w hw => (hf w hw).1,
    φ.isOpen_image_of_subset_source (isOpen_Ioo.prod Metric.isOpen_ball) boxsub,
    ⟨(0,0),⟨⟨by linarith,hh⟩,Metric.mem_ball_self hr⟩,rfl⟩,?_,?_⟩
  · simpa only [graph,box,B,Set.image_image,Function.comp_def] using image_eq
  · refine ⟨(graphHomeomorph f B lip).trans
      (φ.homeomorphOfImageSubsetSource (graphsub.trans boxsub) image_eq),?_⟩
    intro w
    rfl

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
