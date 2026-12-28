module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Whitehead
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate

/-! Short logarithms to a moving transverse arc. We need continuous mixed
pairings at a variable base point, without choosing a normal field there. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}

theorem joint_short_logs (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : M) :
    ∃ U ∈ 𝓝 p, ∃ L : (x : M) → M → TangentSpace I₀ x,
      (∀ x ∈ U, ContinuousOn (L x) U) ∧
      (∀ y ∈ U, ∀ z ∈ U, ContinuousAt (fun x => g.form x (L x y) (L x z)) p) ∧
      (∀ x ∈ U, ∀ y ∈ U, let u := TotalSpace.mk' E x (L x y)
        1 ∈ geodesicTimeDomain D hs u ∧ maximalGeodesic D hs u 1 = y) ∧
      (∀ x ∈ U, L x x = 0) ∧
      (∀ Y : Field, ContMDiff I₀ (I₀).tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x ∈ U, ∀ y ∈ U, ContMDiffAt ((I₀).prod I₀) 𝓘(ℝ,ℝ) ∞
          (fun z : M × M => g.form z.1 (Y z.1) (L z.1 z.2)) (x,y)) ∧
      ∀ v : TangentSpace I₀ p, ∀ᶠ t in 𝓝 (0 : ℝ),
        L p (maximalGeodesic D hs (TotalSpace.mk' E p v) t) = t • v := by
  obtain ⟨c,r,hc,pc,hr,bs,_,_,_,⟨W⟩⟩ :=
    whitehead_convex_normal_neighborhood D hs p isOpen_univ (mem_univ _)
  let B := Metric.ball (c p) r
  let U := c.source ∩ c ⁻¹' B
  have hu : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
  have pb : c p ∈ B := Metric.mem_ball_self hr
  have pu : p ∈ U := ⟨pc,pb⟩
  let J := W.endpoints
  let V := fun x y : M => (J.symm (c x,c y)).2
  let L := fun x y : M => AtlasChart.field c (V x y) x
  have loc {x y : M} (hx : x ∈ U) (hy : y ∈ U) : (c x,c y) ∈ J.target := by
    rw [show J.target = B ×ˢ B from W.target_eq]
    exact ⟨hx.2,hy.2⟩
  have reach (x : M) (hx : x ∈ U) (y : M) (hy : y ∈ U) :
      1 ∈ geodesicTimeDomain D hs (TotalSpace.mk' E x (L x y)) ∧
      maximalGeodesic D hs (TotalSpace.mk' E x (L x y)) 1 = y := by
    let σ := fun t : ℝ => c.symm (W.interpolation (t,(c x,c y)))
    obtain ⟨geo,h0,h1,hv,_⟩ := W.segment (c x) hx.2 (c y) hy.2
    have st : σ 0 = x := h0.trans (c.left_inv hx.1)
    have init : tangentLift (E := E) σ 0 = TotalSpace.mk' E x (L x y) := by
      have hit : curveVelocity (I := I₀) σ 0 = AtlasChart.field c (V x y) (σ 0) := by
        have src : σ 0 ∈ c.source := st.symm ▸ hx.1
        apply (AtlasChart.deriv_invertible c hc src).injective
        rw [AtlasChart.push_field c hc _ src]
        exact hv
      change TotalSpace.mk' E (σ 0) (curveVelocity (I := I₀) σ 0) = _
      rw [hit,st]
    have ext := maximalGeodesic_maximal D hs _ isOpen_Ioo ordConnected_Ioo
      (by constructor <;> norm_num) geo init
    have one : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
    exact ⟨ext.1 one,(ext.2 one).trans (h1.trans (c.left_inv hy.1))⟩
  refine ⟨U,hu.mem_nhds pu,L,?_,?_,reach,?_,?_,?_⟩
  · intro x hx y hy
    have ct : ContinuousAt (fun z => (c x,c z)) y :=
      continuousAt_const.prodMk (c.continuousAt hy.1)
    have cy : ContinuousAt (V x) y :=
      ((J.symm.continuousAt (loc hx hy)).comp (f := fun z => (c x,c z)) ct).snd
    exact ((mfderiv I₀ I₀ c x).inverse.continuous.continuousAt.comp cy).continuousWithinAt
  · intro y hy z hz
    have cv (w : M) (hw : w ∈ U) : ContinuousAt (fun x => V x w) p := by
      have ct : ContinuousAt (fun z => (c z,c w)) p :=
        (c.continuousAt pc).prodMk continuousAt_const
      exact ((J.symm.continuousAt (loc pu hw)).comp (f := fun z => (c z,c w)) ct).snd
    have met := ((AtlasChart.metricInChart_smooth g c hc).continuousOn.continuousAt
      (c.open_target.mem_nhds (c.map_source pc))).comp (c.continuousAt pc)
    have pair := (met.clm_apply (cv y hy)).clm_apply (cv z hz)
    apply pair.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds pc] with x hx
    have eq := Jacobi.chart_metric_pair g c hc hx (L x y) (L x z)
    dsimp only [L] at eq
    have push (a : E) : mvfderiv I₀ c x (AtlasChart.field c a x) = a :=
      AtlasChart.push_field c hc _ hx
    rw [push,push] at eq
    exact eq.symm
  · intro x hx
    have zero : V x x = 0 := by
      unfold V
      rw [← (W.zero _ hx.2).2,J.left_inv (W.zero _ hx.2).1]
    unfold L
    rw [zero]
    exact map_zero _
  · intro Y hY x hx y hy
    have sx : ContMDiffAt ((I₀).prod I₀) I₀ ∞ Prod.fst (x,y) := contMDiffAt_fst
    have sy : ContMDiffAt ((I₀).prod I₀) I₀ ∞ Prod.snd (x,y) := contMDiffAt_snd
    have cx := (contMDiffAt_of_mem_maximalAtlas hc hx.1).comp (x,y) sx
    have cy := (contMDiffAt_of_mem_maximalAtlas hc hy.1).comp (x,y) sy
    have vel : ContMDiffAt ((I₀).prod I₀) I₀ ∞ (fun z : M × M => V z.1 z.2) (x,y) := by
      have hJ := W.smooth_inverse.contDiffAt (J.open_target.mem_nhds (loc hx hy))
      exact (contDiffAt_snd.comp _ hJ).contMDiffAt.comp (f := fun z : M × M => (c z.1,c z.2)) (x,y) (cx.prodMk_space cy)
    have met := ((AtlasChart.metricInChart_smooth g c hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source hx.1))).contMDiffAt.comp (x,y) cx
    have vy := (AtlasConnection.coordinateVelocity_smooth c hc hx.1 Y (hY _)).comp (x,y) sx
    apply ((met.clm_apply vy).clm_apply vel).congr_of_eventuallyEq
    filter_upwards [sx.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx.1)] with z hz
    have eq := Jacobi.chart_metric_pair g c hc hz (Y z.1) (L z.1 z.2)
    have push (a : E) : mvfderiv I₀ c z.1 (AtlasChart.field c a z.1) = a :=
      AtlasChart.push_field c hc _ hz
    dsimp only [L] at eq
    rw [push] at eq
    exact eq.symm
  · intro v
    let a := mvfderiv I₀ c p v
    let h := fun s : ℝ => (c p,s • a)
    have c0 : Continuous h := continuous_const.prodMk (continuous_id.smul continuous_const)
    have h0 : h 0 ∈ J.source := by simpa only [h,zero_smul] using (W.zero (c p) pb).1
    filter_upwards [c0.continuousAt.preimage_mem_nhds (J.open_source.mem_nhds h0)] with t ht
    let y := c.symm (J (h t)).2
    have im : J (h t) ∈ B ×ˢ B := W.target_eq ▸ J.map_source ht
    have cy : c y = (J (h t)).2 := c.right_inv (bs im.2)
    have yu : y ∈ U := ⟨c.map_target (bs im.2),by change c y ∈ B; rw [cy]; exact im.2⟩
    have e : L p y = t • v := by
      apply (AtlasChart.deriv_invertible c hc pc).injective
      rw [show L p y = AtlasChart.field c (V p y) p from rfl,
        AtlasChart.push_field c hc _ pc,map_smul]
      have f : (c p,c y) = J (h t) := Prod.ext (W.base _ ht).symm cy
      dsimp only [V]
      rw [f,J.left_inv ht]
      rfl
    have reach' := reach p pu y yu
    rw [e] at reach'
    let u := TotalSpace.mk' E p v
    have dom : (1:ℝ) ∈ geodesicTimeDomain D hs (scaleVector t u) := reach'.1
    have sc := maximalGeodesic_rescale D hs t u ((rescale_domain D hs t u 1).1.mp dom)
    rw [mul_one] at sc
    rw [← sc,show maximalGeodesic D hs (scaleVector t u) 1 = y from reach'.2,e]

theorem short_logs (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : M) :
    ∃ U ∈ 𝓝 p, ∃ L : (x : M) → M → TangentSpace I₀ x,
      (∀ x ∈ U, ContinuousOn (L x) U) ∧
      (∀ y ∈ U, ∀ z ∈ U, ContinuousAt (fun x => g.form x (L x y) (L x z)) p) ∧
      (∀ x ∈ U, ∀ y ∈ U, let u := TotalSpace.mk' E x (L x y)
        1 ∈ geodesicTimeDomain D hs u ∧ maximalGeodesic D hs u 1 = y) ∧
      ∀ v : TangentSpace I₀ p, ∀ᶠ t in 𝓝 (0 : ℝ),
        L p (maximalGeodesic D hs (TotalSpace.mk' E p v) t) = t • v := by
  obtain ⟨U,hu,L,cont,pair,reach,_,_,rad⟩ := joint_short_logs g D hs p
  exact ⟨U,hu,L,cont,pair,reach,rad⟩

end TruthMines.Results.ErgoregionNullLifetime
