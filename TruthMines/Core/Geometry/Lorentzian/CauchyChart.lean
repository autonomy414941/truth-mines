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

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem CausalDiamond.isOpen_region (center : X) (c r : ℝ) : IsOpen (region center c r) :=
  isOpen_lt (((continuous_snd.sub continuous_const).norm).add
    (continuous_const.mul continuous_fst.abs)) continuous_const

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Diamonds of positive slope form a neighborhood basis at the central time-zero point. -/
theorem CausalDiamond.region_basis (center : X) (c : ℝ) (hc : 0 < c)
    {U : Set (ℝ × X)} (hu : U ∈ 𝓝 (0,center)) :
    ∃ r : ℝ, 0 < r ∧ region center c r ⊆ U := by
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨min ε (c * ε), lt_min he (mul_pos hc he),?_⟩
  rintro ⟨t,y⟩ h
  change ‖y - center‖ + c * |t| < min ε (c * ε) at h
  have sp : ‖y - center‖ < ε :=
    (le_add_of_nonneg_right (mul_nonneg hc.le (abs_nonneg t))).trans_lt
      (h.trans_le (min_le_left _ _))
  have tm : |t| < ε := (mul_lt_mul_iff_right₀ hc).1 <|
    (le_add_of_nonneg_left (norm_nonneg _)).trans_lt (h.trans_le (min_le_right _ _))
  apply ball
  change dist (t,y) ((0:ℝ),center) < ε
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,dist_eq_norm,max_lt_iff]
  exact ⟨tm,sp⟩

omit [CompleteSpace X] in
/-- A smooth chart applied to a genuine manifold curve differentiates to its
actual tangent velocity, viewed in the model vector space. -/
theorem chart_curve_hasDerivAt {γ : ℝ → M} {f : M → X} {s : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ,X) ∞ f (γ s))
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ γ s) :
    HasDerivAt (f ∘ γ) (mfderiv I 𝓘(ℝ,X) f (γ s) (curveVelocity (I := I) γ s)) s := by
  have d := hf.mdifferentiableAt (by simp)
  have g := hg.mdifferentiableAt (by simp)
  have pair : DifferentiableAt ℝ (f ∘ γ) s := mdifferentiableAt_iff_differentiableAt.1 (d.comp s g)
  have comp := mfderiv_comp_apply (g := f) (f := γ) s d g (1 : ℝ)
  rw [mfderiv_eq_fderiv] at comp
  have ev : fderiv ℝ (f ∘ γ) s (1 : ℝ) = mfderiv I 𝓘(ℝ,X) f (γ s) (curveVelocity (I := I) γ s) := comp
  exact ev ▸ pair.hasFDerivAt.hasDerivAt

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
  have diff (s : ℝ) (hs : s ∈ J) : HasDerivAt F (v s) s :=
    chart_curve_hasDerivAt (smooth.contMDiffAt (e.open_source.mem_nhds (into hs).1))
      (future.1.contMDiffAt (oj.mem_nhds hs))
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
