module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldKilling
public import TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
public import TruthMines.Results.BlackHoleUniqueness.DistortedExtremalKerrPolarCharts

/-!
# Intrinsic Killing fields in the two polar charts of distorted extremal Kerr
The comparison of two metric or vector expressions is a first-order germ statement. The
application uses the original polar-collar and horizon generator, not a new Kerr solution.
The metric is a smooth nondegenerate `PseudoRiemannianMetric` on each chart; we do not
construct a bundle-level signature witness or a globally glued spacetime here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.BlackHoleUniqueness.ManifoldKilling
open TruthMines.BlackHoleUniqueness.ManifoldConnection
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Changing either total extension outside a neighborhood changes no component of the metric Lie derivative. -/
theorem lieDerivMetric4_congr_germ {K L : VecField4} {g h : Sym2Field4} {z : Vec4}
    (hK : K =ᶠ[𝓝 z] L) (hg : g =ᶠ[𝓝 z] h) (μ ν : Fin 4) :
    lieDerivMetric4 K g z μ ν = lieDerivMetric4 L h z μ ν := by
  have hdg (i j σ : Fin 4) :
      pderiv4 σ (fun y => g y i j) z = pderiv4 σ (fun y => h y i j) z :=
    pderiv4_eq_of_eventuallyEq (hg.fun_comp (fun A => A i j)) σ
  have hdk (i σ : Fin 4) :
      pderiv4 i (fun y => K y σ) z = pderiv4 i (fun y => L y σ) z :=
    pderiv4_eq_of_eventuallyEq (hK.fun_comp (fun v : Vec4 => v σ)) i
  simp only [lieDerivMetric4, hK.eq_of_nhds, hg.eq_of_nhds, hdg, hdk]

/-- A lifted coordinate vector has its constant components on the chart target. -/
theorem fieldInChart4_coordinateFrame (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (u : Vec4) {y : Vec4} (hy : y ∈ c.target) :
    fieldInChart4 c (AtlasChart.field c u) y = u :=
  AtlasChart.push_field c hc u (c.map_target hy)

/-- Transport a coordinate Killing symmetry through an actual maximal-atlas chart.
Agreement of the field and the metric is required only on the open comparison region. -/
theorem intrinsicKilling_of_coordinate_germs (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {U : Set Vec4} (hU : IsOpen U) (K : PseudoRiemannianMetric.TangentField I₄ M)
    (hK : ∀ p ∈ c.source ∩ c ⁻¹' U,
      MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun z => TotalSpace.mk' Vec4 z (K z)) p)
    {k : VecField4} {h : Sym2Field4} (hk : ∀ y ∈ U ∩ c.target, fieldInChart4 c K y = k y)
    (hg : ∀ y ∈ U ∩ c.target, metricInChart4 g c y = h y) (hcoord : IsKillingField4 k h (U ∩ c.target)) :
    g.IsIntrinsicKillingOn K (c.source ∩ c ⁻¹' U) := by
  apply (intrinsicKilling_iff_chartKilling4 g c hc _ inter_subset_left K hK).2
  rintro _ ⟨p, ⟨hp, hpu⟩, rfl⟩ μ ν
  have hz : c p ∈ U ∩ c.target := ⟨hpu, c.map_source hp⟩
  have N := (hU.inter c.open_target).mem_nhds hz
  have gK : fieldInChart4 c K =ᶠ[𝓝 (c p)] k := Filter.mem_of_superset N hk
  have gg : metricInChart4 g c =ᶠ[𝓝 (c p)] h := Filter.mem_of_superset N hg
  exact (lieDerivMetric4_congr_germ gK gg μ ν).trans (hcoord _ hz μ ν)

/-- A constant coordinate field on an open model inherits its intrinsic Killing
property from the local coefficient field; any preferred chart center suffices. -/
theorem constantField_intrinsicKilling_of_components (U : TopologicalSpace.Opens Vec4) (x₀ : U)
    (v : Vec4) (g : PseudoRiemannianMetric I₄ U) (h : Sym2Field4)
    (rep : ∀ y ∈ U, metricInChart4 g (chartAt Vec4 x₀) y = h y)
    (hK : IsKillingField4 (fun _ => v) h U) : g.IsIntrinsicKillingOn (fun _ : U => v) Set.univ := by
  let c := chartAt Vec4 x₀
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas x₀
  have hfull : c.source ∩ c ⁻¹' (U : Set Vec4) = Set.univ :=
    Set.eq_univ_of_forall fun x : U => ⟨mem_chart_source Vec4 x, x.prop⟩
  have lift_eq : AtlasChart.field c v = (fun _ : U => v) :=
    funext fun x => TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization.open_frame U (p := x₀) (x := x) v
  have hk := intrinsicKilling_of_coordinate_germs g c hc U.isOpen
    (AtlasChart.field c v) (fun x hx => AtlasChart.field_mdifferentiable c hc _ hx.1)
    (k := fun _ => v) (h := h) (fun y hy => fieldInChart4_coordinateFrame c hc _ hy.2)
    (fun y hy => rep y hy.1) (fun y hy => hK y hy.1)
  rwa [lift_eq, hfull] at hk

/-- Each polar chart is the actual (nonempty, open) two-sided collar
manifold, not a postulated tensor with the desired components. The same radius works for the
north and south parametrizations. The vector field is the time-coordinate generator. -/
def PolarCollarKillingRealization (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ U : TopologicalSpace.Opens Vec4,
    (U : Set Vec4) = {z : Vec4 | |z 1| < r} ∧
    ∀ b : Bool, ∃ g : PseudoRiemannianMetric I₄ U,
      (∀ x : U, ∀ z ∈ U, metricInChart4 g (chartAt Vec4 x) z =
        distortedExtremalKerrPolarMetric4 b a₀ N q z) ∧
      g.IsIntrinsicKillingOn (fun _ : U => basisVec4 0) Set.univ

/-- For every finite distorted-extremal-Kerr profile, the actual two polar collar metrics
exist on a common open manifold and their time generators solve the intrinsic Killing equation.
Neither an intrinsic metric nor a Killing field is assumed. The starting coordinate theorem
already constructs a two-sided vacuum collar and proves its degenerate-horizon properties. -/
theorem exists_polarCollarKillingRealization {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    PolarCollarKillingRealization a₀ N q := by
  obtain ⟨r, hr, hpolar, _⟩ := exists_polarCollar_distortedExtremalKerr ha₀ N q
  let U : TopologicalSpace.Opens Vec4 := ⟨{z : Vec4 | |z 1| < r}, (hpolar true).1.isOpen_domain⟩
  refine ⟨r, hr, U, rfl, ?_⟩
  intro b
  let h := distortedExtremalKerrPolarMetric4 b a₀ N q
  have vac : SatisfiesEinsteinVacuum4 h U := (hpolar b).1
  let hs := vac.smooth
  have symm (z : Vec4) (hz : z ∈ U) : (h z).IsSymm := (vac.lorentzian z hz).isSymm
  have det (z : Vec4) (hz : z ∈ U) : (h z).det ≠ 0 := ne_of_lt (vac.lorentzian z hz).det_neg
  let g := TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization.metricOfComponents U h hs symm det
  have rep (x : U) (z : Vec4) (hz : z ∈ U) : metricInChart4 g (chartAt Vec4 x) z = h z :=
    TruthMines.BlackHoleUniqueness.ManifoldConnection.metricOfComponents_chart4 U h hs symm det x hz
  refine ⟨g, rep, ?_⟩
  have hzero : (0 : Vec4) ∈ U := by change |(0 : Vec4) 1| < r; simpa using hr
  exact constantField_intrinsicKilling_of_components U ⟨0,hzero⟩ (basisVec4 0) g h
    (rep ⟨0,hzero⟩) (hpolar b).2.killing

end TruthMines.BlackHoleUniqueness.ManifoldKilling
