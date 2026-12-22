module

public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.CausalDiamond
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Cauchy sections in coordinate diamonds on a Lorentzian manifold

A bound on actual timelike tangent vectors integrates along every smooth future timelike curve and yields its unique crossing. The chart to physical-spacetime step uses relative endpoints in the genuine manifold.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {V H M X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {G : LorentzianMetric I M}

/-- The forward/backward pair of cones truncated at their common spatial section. -/
def CausalDiamond.region (center : X) (c r : ℝ) : Set (ℝ × X) :=
  {z | ‖z.2 - center‖ + c * |z.1| < r}

/-- A diamond cut out by a chart of an actual time-oriented manifold is Cauchy
when the chart bounds its native future timelike vectors. No assumption on
endpoint behavior or crossings of the curves is necessary. -/
theorem TimeOrientation.isCauchyOn_chart_diamond (T : TimeOrientation G)
    (e : OpenPartialHomeomorph M (ℝ × X))
    (smooth : ContMDiffOn I 𝓘(ℝ,ℝ × X) ∞ (e : M → ℝ × X) e.source)
    (center : X) (c r : ℝ) (chart : CausalDiamond.region center c r ⊆ e.target)
    (bound : ∀ m ∈ e.source ∩ e ⁻¹' CausalDiamond.region center c r, ∀ v : TangentSpace I m,
      G.form m v v < 0 → G.form m (T.field m) v < 0 →
      0 < (mfderiv I 𝓘(ℝ,ℝ × X) e m v).1 ∧
      ‖(mfderiv I 𝓘(ℝ,ℝ × X) e m v).2‖ ≤ c * (mfderiv I 𝓘(ℝ,ℝ × X) e m v).1) :
    T.IsCauchyOn ((e.source ∩ e ⁻¹' CausalDiamond.region center c r) ∩ {m | (e m).1 = 0})
      (e.source ∩ e ⁻¹' CausalDiamond.region center c r) := by
  refine ⟨inter_subset_left,?_⟩
  intro J nj oj ord γ future into free
  let F := (e : M → ℝ × X) ∘ γ
  let v (s : ℝ) := mfderiv I 𝓘(ℝ,ℝ × X) e (γ s) (curveVelocity (I := I) γ s)
  let τ (s : ℝ) := (F s).1
  let x (s : ℝ) := (F s).2
  have diff (s : ℝ) (hs : s ∈ J) : HasDerivAt F (v s) s := by
    have he := (smooth.contMDiffAt (e.open_source.mem_nhds (into hs).1)).mdifferentiableAt (by simp)
    have hg := (future.1.contMDiffAt (oj.mem_nhds hs)).mdifferentiableAt (by simp)
    have pair : DifferentiableAt ℝ F s := mdifferentiableAt_iff_differentiableAt.1 (he.comp s hg)
    have comp := mfderiv_comp_apply (g := (e : M → ℝ × X)) (f := γ) s he hg (1 : ℝ)
    rw [mfderiv_eq_fderiv] at comp
    have ev : fderiv ℝ F s (1 : ℝ) = v s := comp
    exact ev ▸ pair.hasFDerivAt.hasDerivAt
  have dt (s : ℝ) (hs : s ∈ J) : HasDerivAt τ (v s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.comp_hasDerivAt s (diff s hs)
  have dx (s : ℝ) (hs : s ∈ J) : HasDerivAt x (v s).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt s (diff s hs)
  have vel (s : ℝ) (hs : s ∈ J) : 0 < (v s).1 ∧ ‖(v s).2‖ ≤ c * (v s).1 :=
    bound _ (into hs) _ (future.2 s hs).1 (future.2 s hs).2
  obtain ⟨mono,cone⟩ := CausalDiamond.integrate_coordinate_cone J (convex_iff_ordConnected.2 ord)
    τ x (fun s => (v s).1) (fun s => (v s).2) c dt dx
    (fun s hs => (vel s hs).1) (fun s hs => (vel s hs).2)
  let : Nonempty J := nj.to_subtype
  have ivt : (range fun s : J => τ s.1).OrdConnected := by
    rw [← image_eq_range]
    exact (ord.isPreconnected.image τ (fun s hs => (dt s hs).continuousAt.continuousWithinAt)).ordConnected
  have stop (l : Filter J) (a : ℝ) (b : X) (int : ‖b - center‖ + c * |a| < r)
      (ht : Tendsto (fun s : J => τ s.1) l (𝓝 a)) (hx : Tendsto (fun s : J => x s.1) l (𝓝 b)) :
      Tendsto (fun s : J => γ s.1) l (𝓝 (e.symm (a,b))) ∧
        e.symm (a,b) ∈ e.source ∩ e ⁻¹' CausalDiamond.region center c r := by
    have hd : (a,b) ∈ CausalDiamond.region center c r := int
    have region := chart hd
    have composed := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds region)).tendsto.comp
      (ht.prodMk_nhds hx)
    refine ⟨composed.congr' (.of_forall fun s => e.left_inv (into s.2).1),e.map_target region,?_⟩
    change e (e.symm (a,b)) ∈ CausalDiamond.region center c r
    rwa [e.right_inv region]
  obtain ⟨s,zero,only⟩ := CausalDiamond.inextendible_curve_hits_initial_slice
    (fun s : J => τ s.1) (fun s : J => x s.1) (fun {a b} ab => mono a.2 b.2 ab) ivt c r center
    (fun a b ab => cone a a.2 b b.2 ab) (fun s => (into s.2).2)
    (fun a b hi ht hx => let h := stop atBot a b hi ht hx; (free _ h.2).1 h.1)
    (fun a b hi ht hx => let h := stop atTop a b hi ht hx; (free _ h.2).2 h.1)
  refine ⟨s.1,⟨s.2,into s.2,zero⟩,?_⟩
  rintro t ⟨ht,_,zt⟩
  exact congrArg Subtype.val (only ⟨t,ht⟩ zt)

end
end TruthMines.Core.Geometry.Lorentzian
