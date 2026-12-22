module

public import TruthMines.BlackHoleUniqueness.Calculus4
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Tactic.Ring

/-!
# Levi-Civita connection and the existing four-dimensional component interface

The entries are the original application's `christoffel4`, not a second
formula. The metric and derivative on the left are the existing intrinsic
objects on the Mathlib tangent bundle. No global coordinates, time orientation
or flatness are assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldConnection
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Metric coefficients in an arbitrary actual chart. This total function
only carries a geometric meaning on the chart target. -/
def metricInChart4 (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) : Sym2Field4 := fun y i j =>
  let x := c.symm y
  g.form x (AtlasChart.field c (basisVec4 i) x) (AtlasChart.field c (basisVec4 j) x)

/-- True component of a geometric connection applied to two coordinate fields. -/
def connectionComponent4 (cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (c : OpenPartialHomeomorph M Vec4) (x : M) (k i j : Fin 4) : ℝ :=
  (mvfderiv I₄ c x (cov (AtlasChart.field c (basisVec4 j)) x (AtlasChart.field c (basisVec4 i) x))) k

/-- A single smooth intrinsic connection, with the project coordinate formula in
every member of the maximal smooth atlas, on its source. This proposition
is the target, not an assumption imposing existence. -/
def intrinsicChartLeviCivita4 (M : Type*) [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold I₄ ∞ M] : Prop :=
  ∀ g : PseudoRiemannianMetric I₄ M,
    ∃ cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
      cov.ContMDiffCovariantDerivative ∞ ∧ g.Compatible cov ∧ cov.torsion = 0 ∧
      (∀ (c : OpenPartialHomeomorph M Vec4), c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ x : M, x ∈ c.source → ∀ k i j : Fin 4,
        connectionComponent4 cov c x k i j = christoffel4 (metricInChart4 g c) (c x) k i j) ∧
      ∀ alt : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
        g.Compatible alt → alt.torsion = 0 → ∀ (p : M) (Y : PseudoRiemannianMetric.TangentField I₄ M),
          MDifferentiableAt I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,Vec4)) (fun q => TotalSpace.mk' Vec4 q (Y q)) p → ∀ X : TangentSpace I₄ p, alt Y p X = cov Y p X


theorem metricRate_inChart4 (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) (i j k : Fin 4) :
    g.metricRate (AtlasChart.field c (basisVec4 i)) (AtlasChart.field c (basisVec4 j))
      (AtlasChart.field c (basisVec4 k)) p =
        pderiv4 i (fun z => metricInChart4 g c z j k) (c p) := by
  exact AtlasChart.rate c hchart hp (fun q => g.form q
    (AtlasChart.field c (basisVec4 j) q) (AtlasChart.field c (basisVec4 k) q)) (basisVec4 i)

theorem metricInChart4_symm (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (z : Vec4) (j k : Fin 4) :
    metricInChart4 g c z j k = metricInChart4 g c z k j := g.symmetric _ _ _

/-- The true chart differential identifies the pulled coordinate fields with
a tangent basis, including its coordinates on arbitrary tangent vectors. -/
theorem exists_chartBasis4 (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) :
    ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p),
      (∀ a, B a = AtlasChart.field c (basisVec4 a) p) ∧ ∀ v k, B.equivFun v k =
        (mvfderiv I₄ c p v) k := by
  obtain ⟨C, hC⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hchart hp
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map C.symm.toLinearEquiv
  let frame := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  have push (n : Fin 4) : C (frame n p) = basisVec4 n := by
    change C.toContinuousLinearMap (frame n p) = _
    rw [hC]
    exact AtlasChart.push_field c hchart _ hp
  have basis_eq (n : Fin 4) : B n = frame n p := by
    apply C.injective
    rw [push]
    change C (C.symm ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis n)) = basisVec4 n
    rw [C.apply_symm_apply]
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ n
  have repr_eq (v : TangentSpace I₄ p) (k : Fin 4) : B.equivFun v k = (C v) k := by
    rw [Module.Basis.equivFun_apply]
    change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr (C v) k = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  refine ⟨B,basis_eq,?_⟩
  intro v k
  rw [repr_eq]
  change (C.toContinuousLinearMap v) k = _
  rw [hC]

/-- In such a tangent basis the application metric is literally the intrinsic Gram matrix. -/
theorem metricInChart4_eq_gram (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) {p : M}
    (hp : p ∈ c.source) (B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (basis_eq : ∀ a, B a = AtlasChart.field c (basisVec4 a) p) :
    metricInChart4 g c (c p) = ChartMetricGram.gram g p B := by
  let x := c p
  let frame := fun a : Fin 4 => AtlasChart.field c (basisVec4 a)
  have hsp : p ∈ c.source := hp
  have xm : c.symm x = p := c.left_inv hsp
  ext a b
  change (fun q => g.form q (frame a q) (frame b q)) (c.symm x) =
    g.form p (B a) (B b)
  simpa only [basis_eq] using congrArg (fun q => g.form q (frame a q) (frame b q)) xm

/-- Nondegeneracy on the manifold supplies the determinant condition at every chart point. -/
theorem metricInChart4_isUnit_det (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {z : Vec4} (hz : z ∈ c.target) : IsUnit (metricInChart4 g c z).det := by
  let e := c
  have hp : e.symm z ∈ c.source := e.map_target hz
  obtain ⟨B,hB,_⟩ := exists_chartBasis4 c hchart hp
  have he := metricInChart4_eq_gram g c hp B hB
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g _ B)
  rw [←he] at hu
  have hz' : c (e.symm z) = z := e.right_inv hz
  rwa [hz'] at hu

/-- Every compatible torsion-free geometric connection has the application's
Christoffel coefficients on every smooth atlas chart, not only the selected chartAt charts. -/
theorem connectionComponent4_eq_christoffel4 (g : PseudoRiemannianMetric I₄ M)
    (cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M}
    (hp : p ∈ c.source) (k i j : Fin 4) :
    connectionComponent4 cov c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j := by
  let x := c p
  let frame := fun a : Fin 4 => AtlasChart.field c (basisVec4 a)
  obtain ⟨B,basis_eq,repr_eq⟩ := exists_chartBasis4 c hchart hp
  have eqG := metricInChart4_eq_gram g c hp B basis_eq
  let v := cov (frame j) p (frame i p)
  have lower (a : Fin 4) : 2 * g.form p v (B a) =
      pderiv4 i (fun z => metricInChart4 g c z j a) x +
      pderiv4 j (fun z => metricInChart4 g c z i a) x -
      pderiv4 a (fun z => metricInChart4 g c z i j) x := by
    have h := AtlasChart.koszul c hchart g cov hc ht hp (basisVec4 i) (basisVec4 j) (basisVec4 a)
    rw [metricRate_inChart4 g c hchart hp,metricRate_inChart4 g c hchart hp,metricRate_inChart4 g c hchart hp] at h
    have hsym : (fun z => metricInChart4 g c z a i) = (fun z => metricInChart4 g c z i a) :=
      funext fun z => metricInChart4_symm g c z a i
    rw [hsym] at h
    rw [basis_eq]
    exact h
  have recover := congrFun (ChartMetricGram.raise_components g p B v) k
  rw [repr_eq] at recover
  change (mvfderiv I₄ c p v) k = _
  rw [←recover]
  unfold christoffel4
  change (∑ a, (ChartMetricGram.gram g p B)⁻¹ k a * g.form p v (B a)) = (1/2:ℝ) * ∑ a,
    (metricInChart4 g c x)⁻¹ k a * (_ + _ - _)
  rw [eqG, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [←lower a]
  ring
/-- The chart and uniqueness clauses follow from geometric existence, without a
coordinate hypothesis. This equivalence does not supply that existence. -/
theorem intrinsicChartLeviCivita4_iff_exists :
    intrinsicChartLeviCivita4 M ↔ ∀ g : PseudoRiemannianMetric I₄ M, g.SmoothLeviCivitaExists := by
  constructor
  · intro h g
    obtain ⟨cov,hs,hc,ht,_,_⟩ := h g
    exact ⟨cov,hs,hc,ht⟩
  · intro h g
    obtain ⟨cov,hs,hc,ht⟩ := h g
    refine ⟨cov,hs,hc,ht,?_,?_⟩
    · intro c hchart p hp k i j
      exact connectionComponent4_eq_christoffel4 g cov hc ht c hchart hp k i j
    · intro alt ha ta p Y hY X
      exact g.compatible_torsionFree_unique alt cov ha hc ta ht p Y hY X


theorem smooth_metric_frame (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (u v : Vec4) {p : M}
    (hp : p ∈ c.source) : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞
      (fun q => g.form q (AtlasChart.field c u q) (AtlasChart.field c v q)) p := by
  have hf : ContMDiffAt I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (AtlasChart.field c u q) (AtlasChart.field c v q))) p :=
    (g.smooth_form p).clm_bundle_apply₂ (AtlasChart.field_smooth c hchart u hp) (AtlasChart.field_smooth c hchart v hp)
  exact (Bundle.contMDiffAt_section p).mp hf

theorem metricInChart4_contDiffAt (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (j k : Fin 4)
    {z : Vec4} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (fun y => metricInChart4 g c y j k) z := by
  let e := c
  have hp : e.symm z ∈ c.source := e.map_target hz
  have hi : ContMDiffAt I₄ I₄ ∞ e.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas hchart hz
  exact ((smooth_metric_frame g c hchart (basisVec4 j) (basisVec4 k) hp).comp z hi).contDiffAt

/-- The existing application theorem supplies smoothness of the actual
Christoffel symbols, using only intrinsic metric regularity and nondegeneracy. -/
theorem christoffel4_inChart_contDiffOn (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (k i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 (metricInChart4 g c) z k i j) c.target := by
  exact contDiffOn_christoffel4 c.open_target
    (fun a b z hz => (metricInChart4_contDiffAt g c hchart a b hz).contDiffWithinAt)
    (fun z hz => isUnit_iff_ne_zero.mp (metricInChart4_isUnit_det g c hchart hz)) k i j

/-- A single actual connection realizes the original coefficients on every smooth
chart; neither the connection nor any compatibility law is hypothesized. The
separate smooth-connection statement additionally concerns arbitrary fields. -/
theorem exists_connection_with_chart_coefficients (g : PseudoRiemannianMetric I₄ M) :
    ∃ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
      g.Compatible D ∧ D.torsion = 0 ∧ ∀ (c : OpenPartialHomeomorph M Vec4),
        c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ p ∈ c.source, ∀ k i j : Fin 4,
        connectionComponent4 D c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j := by
  obtain ⟨D,hg,ht⟩ := AtlasConnection.existsCompatibleTorsionFree g
  exact ⟨D,hg,ht,fun _ hc _ hp => connectionComponent4_eq_christoffel4 g D hg ht _ hc hp⟩

open scoped Topology

/-- Bundle the application's scalar Christoffel symbols into their actual
bilinear chart action; the differentiated field occupies the first slot. -/
def symbolMap4 (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (q : M) :
    Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4 :=
  ∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
    christoffel4 (metricInChart4 g c) (c q) k i j •
      (EuclideanSpace.proj j).smulRight ((EuclideanSpace.proj i).smulRight (basisVec4 k))

theorem symbolMap4_basis (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4)
    (q : M) (j i k : Fin 4) :
    (symbolMap4 g c q (basisVec4 j) (basisVec4 i)) k = christoffel4 (metricInChart4 g c) (c q) k i j := by
  classical
  change (EuclideanSpace.proj k) ((symbolMap4 g c q (basisVec4 j)) (basisVec4 i)) = _
  have ev (a b : Fin 4) : (EuclideanSpace.proj a) (basisVec4 b) = if a = b then (1:ℝ) else 0 :=
    basisVec4_apply b a
  simp [symbolMap4,ContinuousLinearMap.smulRight_apply,ev,map_sum,map_smul,
    smul_eq_mul]

theorem symbolMap4_smooth (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) :
    ContMDiffAt I₄ 𝓘(ℝ,Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4) ∞ (symbolMap4 g c) p := by
  unfold symbolMap4
  apply contMDiffAt_finsetSum
  intro j _
  apply contMDiffAt_finsetSum
  intro i _
  apply contMDiffAt_finsetSum
  intro k _
  let a : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj j
  let b : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj i
  let K : Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4 := a.smulRight (b.smulRight (basisVec4 k))
  have h := (christoffel4_inChart_contDiffOn g c hc k i j).contDiffAt (c.open_target.mem_nhds (c.map_source hp))
  have hs : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (fun q => christoffel4 (metricInChart4 g c) (c q) k i j) p :=
    h.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hc hp)
  have hL : ContDiff ℝ ∞ (fun t : ℝ => t • K) := by
    apply contDiff_clm_apply_iff.mpr
    intro u
    apply contDiff_clm_apply_iff.mpr
    intro v
    change ContDiff ℝ ∞ (fun t : ℝ => t • (K u v))
    exact contDiff_id.smul contDiff_const
  exact (show ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4) ∞ (fun t : ℝ => t • K)
    (christoffel4 (metricInChart4 g c) (c p) k i j) from hL.contDiffAt.contMDiffAt).comp p hs

theorem connection_eq_symbol_chart (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hh : ∀ (c : OpenPartialHomeomorph M Vec4),
      c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ p ∈ c.source, ∀ k i j : Fin 4,
      connectionComponent4 D c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₄ M) (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) :
    D Y p = AtlasConnection.connectionFromCoefficients c (symbolMap4 g c) Y p := by
  obtain ⟨b,hb,_⟩ := exists_chartBasis4 c hc hp
  let s := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
  apply AtlasConnection.operation_eq_of_frame hp D (AtlasConnection.connectionFromCoefficients c (symbolMap4 g c))
    D.isCovariantDerivativeOn (AtlasConnection.connectionFromCoefficients_isCovariant c _ hc) b s hb
    (fun i => AtlasChart.field_mdifferentiable c hc (basisVec4 i) hp) _ Y hY
  intro i j
  apply (AtlasConnection.mvfderiv_chart_isInvertible c hc hp).injective
  ext k
  change connectionComponent4 D c p k i j = _
  rw [hh c hc p hp k i j]
  have hframe := AtlasConnection.chartAction_frame c hc (symbolMap4 g c) p hp (basisVec4 j) (basisVec4 i)
  exact (symbolMap4_basis g c p j i k).symm.trans (congrArg (fun w : Vec4 => w k) hframe.symm)

/-- Chart symbols give smooth covariant differentiation on every open set, including
fields smooth only on that set. The global assertion is its specialization to `univ`. -/
theorem smooth_of_chart_symbols4_on_open (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hh : ∀ (c : OpenPartialHomeomorph M Vec4),
      c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ p ∈ c.source, ∀ k i j : Fin 4,
      connectionComponent4 D c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j) (U : Set M) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U := by
  constructor
  intro Y hY p hUmem
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Vec4 p
  have hYs := (hY p hUmem).contMDiffAt (hU.mem_nhds hUmem)
  have hs := AtlasConnection.connectionFromCoefficients_smooth_at p (symbolMap4 g c) (symbolMap4_smooth g c hc hp) Y hYs
  have eq : (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4) q (D Y q)) =ᶠ[𝓝 p]
      (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4) q (AtlasConnection.connectionFromCoefficients c (symbolMap4 g c) Y q)) := by
    filter_upwards [hU.mem_nhds hUmem,c.open_source.mem_nhds hp] with q hqU hq
    rw [connection_eq_symbol_chart g D hh c hc hq Y (((hY q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))]
  exact (hs.congr_of_eventuallyEq eq).contMDiffWithinAt

theorem smooth_of_chart_symbols4 (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hh : ∀ (c : OpenPartialHomeomorph M Vec4),
      c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ p ∈ c.source, ∀ k i j : Fin 4,
      connectionComponent4 D c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j) :
    D.ContMDiffCovariantDerivative ∞ :=
  ⟨smooth_of_chart_symbols4_on_open g D hh univ isOpen_univ⟩

/-- The fundamental theorem in real dimension four, in the original
black-hole chart interface, including genuine smoothness and uniqueness. -/
theorem intrinsicChartLeviCivita4_holds : intrinsicChartLeviCivita4 M := by
  apply intrinsicChartLeviCivita4_iff_exists.mpr
  intro g
  obtain ⟨D,hg,ht,hh⟩ := exists_connection_with_chart_coefficients g
  exact ⟨D,smooth_of_chart_symbols4 g D hh,hg,ht⟩

end TruthMines.BlackHoleUniqueness.ManifoldConnection
