module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Intrinsic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussMetricAlgebra
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual pseudo-Riemannian Gauss lemma and normal metric first jet

All differential and metric operations are on the original smooth manifold.
The Levi-Civita connection is constructed and the ball of radial normal
coordinates is taken from the actual exponential, not assumed to satisfy
any metric identity. The radial chart acceleration gives the vanishing
radial symbol, and its symmetry and metric compatibility give the full
Gauss pairing identity, including null vectors.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open AtlasChart
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- Gauss's lemma on every genuine smooth exponential chart with open
star-shaped source. The radial geodesic property and metric compatibility
derive the pairing; there is no assumed Gauss identity or ball hypothesis.
The normal connection symbol and the metric first jet also vanish at the
origin. -/
theorem intrinsic_gauss_of_radial_chart (g : PseudoRiemannianMetric I₀ M)
    (p : M) (D : Conn) (met : g.Compatible D) (tor : D.torsion = 0)
    (exp : OpenPartialHomeomorph E M)
    (hc : exp.symm ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (b0 : (0:E) ∈ exp.source) (star : StarConvex ℝ 0 exp.source)
    (exp0 : exp 0 = p) (hder : mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E)
    (rad : ∀ v ∈ exp.source, ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
      ∃ γ : ℝ → M, IsGeodesicOn D γ (Ioo a b) ∧
        γ 0 = p ∧ (curveVelocity (I := I₀) γ 0 : E) = v ∧ γ 1 = exp v ∧
        ∀ t ∈ Icc (0:ℝ) 1, γ t = exp (t • v)) :
    (∀ v ∈ exp.source, ∀ (a : ℝ) (w : E), g.form (exp v)
      (mfderiv I₀ I₀ (exp : E → M) v (a • v)) (mfderiv I₀ I₀ (exp : E → M) v w) =
        g.form p (a • v) w) ∧
    connectionSymbol (Module.finBasis ℝ E) exp.symm D p = 0 ∧
    fderiv ℝ (metricInChart g exp.symm) 0 = 0 := by
  let c := exp.symm
  let Γ := fun y => connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
  let B := metricInChart g c
  have symΓ (y : E) (hy : y ∈ exp.source) (u w : E) : Γ y u w = Γ y w u :=
    connectionSymbol_symmetric D tor c hc (c.map_target hy) u w
  have along (v : E) (hv : v ∈ exp.source) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      Γ (t • v) v v = 0 := by
    obtain ⟨a,b,ha,hb,γ,geo,_,_,_,radγ⟩ := rad v hv
    have tsub : Ioo (0:ℝ) 1 ⊆ Ioo a b := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
    have inball (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : s • v ∈ exp.source :=
      star.smul_mem hv hs.1.le hs.2.le
    have val (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : γ s = c.symm (s • v) :=
      radγ s (Ioo_subset_Icc_self hs)
    have cs (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : γ s ∈ c.source :=
      val s hs ▸ exp.map_source (inball s hs)
    have cv (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : c (γ s) = s • v := by
      rw [val s hs]
      exact c.right_inv (inball s hs)
    have vel (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : chartVelocity c γ s = v := by
      have hh := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (cs s hs))
        (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds (tsub hs)))
      have e : (fun z => c (γ z)) =ᶠ[𝓝 s] fun z => z • v := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
        exact cv z hz
      have hl : HasDerivAt (fun z : ℝ => z • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      exact hh.unique (hl.congr_of_eventuallyEq e)
    have ev : chartVelocity c γ =ᶠ[𝓝 t] fun _ => v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact vel s hs
    have rate := geo.2 c hc t (tsub ht) (cs t ht)
    rw [←connectionSymbol_apply (Module.finBasis ℝ E) c hc D (cs t ht),vel t ht] at rate
    have zero := rate.unique ((hasDerivAt_const t v).congr_of_eventuallyEq ev)
    rw [neg_eq_zero] at zero
    change connectionSymbol (Module.finBasis ℝ E) c D (c.symm (t • v)) v v = 0
    rw [←val t ht]
    exact zero
  have Γsmooth : ContDiffOn ℝ ∞ Γ exp.source := metricSymbol_smooth g D met tor c hc
  have along_closed (v : E) (hv : v ∈ exp.source) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Γ (t • v) v v = 0 := by
    let f : ℝ → E := fun s => Γ (s • v) v v
    have cg : ContinuousOn (fun s : ℝ => Γ (s • v)) (Icc 0 1) :=
      Γsmooth.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        (fun s hs => star.smul_mem hv hs.1 hs.2)
    have cf : ContinuousOn f (Icc 0 1) :=
      (cg.clm_apply continuousOn_const).clm_apply continuousOn_const
    have closed : IsClosed (Icc (0:ℝ) 1 ∩ f ⁻¹' ({0}:Set E)) :=
      isClosed_Icc.inter_preimage_val_iff.mp
        (isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp cf))
    have sub : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 ∩ f ⁻¹' ({0}:Set E) :=
      fun s hs => ⟨Ioo_subset_Icc_self hs,along v hv s hs⟩
    have mem : t ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (zero_ne_one : (0:ℝ) ≠ 1)]; exact ht
    exact (closure_minimal sub closed mem).2
  have origin_diag (v : E) : Γ 0 v v = 0 := by
    have h : ContinuousAt (fun s : ℝ => s • v) 0 := (continuous_id.smul continuous_const).continuousAt
    have nei : {s : ℝ | s • v ∈ exp.source} ∈ 𝓝 (0:ℝ) := by
      apply h.preimage_mem_nhds
      simpa only [zero_smul] using exp.open_source.mem_nhds b0
    obtain ⟨δ,δpos,δsub⟩ := Metric.mem_nhds_iff.mp nei
    let s := δ/2
    have sp : 0 < s := by dsimp [s]; positivity
    have sd : s ∈ ball (0:ℝ) δ := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos sp]; dsimp [s]; linarith
    have a := along_closed (s • v) (δsub sd) 0 (by norm_num)
    rw [zero_smul] at a
    have h' : s • (s • Γ 0 v v) = 0 := by simpa only [map_smul,smul_apply] using a
    exact (smul_eq_zero.mp ((smul_eq_zero.mp h').resolve_left sp.ne')).resolve_left sp.ne'
  have Γ0 : Γ 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    have h := origin_diag (u+w)
    simp only [map_add,add_apply] at h
    rw [origin_diag u,origin_diag w,zero_add,add_zero,symΓ 0 b0 w u] at h
    have two : (2:ℝ) • Γ 0 u w = 0 := by simpa [two_smul] using h
    exact (smul_eq_zero.mp two).resolve_left (by norm_num)
  have Γrad (y : E) (hy : y ∈ exp.source) : Γ y y y = 0 := by
    simpa only [one_smul] using along_closed y hy 1 (by norm_num)
  have rate (y : E) (hy : y ∈ exp.source) (s u w : E) :
      fderiv ℝ B y s u w = B y (Γ y u s) w + B y (Γ y w s) u :=
    metricInChart_compatible_rate g D met c hc hy s u w
  have Bsym (y : E) (hy : y ∈ exp.source) (u w : E) : B y u w = B y w u :=
    g.symmetric _ _ _
  have Bsmooth : ContDiffOn ℝ ∞ B (exp.source) := metricInChart_smooth g c hc
  have gauss := GaussMetricAlgebra.radial_pairing_star exp.open_source b0 star Bsmooth Bsym symΓ Γ0 Γrad rate
  have Bexp (y : E) (hy : y ∈ exp.source) (u w : E) :
      B y u w = g.form (exp y) (mfderiv I₀ I₀ (exp : E → M) y u) (mfderiv I₀ I₀ (exp : E → M) y w) := by
    change g.form (c.symm y) (field c u (c.symm y)) (field c w (c.symm y)) = _
    rw [field_eq_inverse_derivative c hc hy u,
      field_eq_inverse_derivative c hc hy w]
    rfl
  have hgauss (v : E) (hv : v ∈ exp.source) (w : E) :
      g.form (exp v) (mfderiv I₀ I₀ (exp : E → M) v v) (mfderiv I₀ I₀ (exp : E → M) v w) =
        g.form p v w := by
    have h := gauss v hv w
    rw [Bexp v hv v w,Bexp 0 b0 v w,exp0,hder] at h
    exact h
  have origin : connectionSymbol (Module.finBasis ℝ E) c D p = 0 := by
    rw [←exp0]
    exact Γ0
  have firstJet : fderiv ℝ B 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro s
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ B 0 s u w = 0
    rw [rate 0 b0,Γ0]
    simp
  refine ⟨?_,origin,firstJet⟩
  intro v hv a w
  simp only [map_smul,smul_apply]
  rw [hgauss v hv w]

/-- In the actual local exponential chart of a smooth pseudo-Riemannian
metric, the differential is a radial isometry (Gauss's lemma). This includes
every tangent vector, even zero and null vectors, and every second vector.
The actual torsion-free compatible connection has zero Christoffel symbol
at the origin of these coordinates and the genuine transported metric has
zero first derivative there. The exponential is the genuine affine endpoint
and takes radial lines to its realized geodesics. -/
theorem intrinsic_gauss_lemma (g : PseudoRiemannianMetric I₀ M) (p : M) :
    ∃ (D : Conn) (exp : OpenPartialHomeomorph E M) (r : ℝ),
      g.Compatible D ∧ D.torsion = 0 ∧
      (∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) ∧
      0 < r ∧ exp.source = ball 0 r ∧ exp 0 = p ∧
      ContMDiffOn I₀ I₀ ∞ (exp : E → M) exp.source ∧
      ContMDiffOn I₀ I₀ ∞ (exp.symm : M → E) exp.target ∧
      mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ v ∈ exp.source, ∃ γ : ℝ → M, IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧
        γ 0 = p ∧ (curveVelocity (I := I₀) γ 0 : E) = v ∧ γ 1 = exp v ∧
        ∀ t ∈ Icc (-1:ℝ) 1, γ t = exp (t • v)) ∧
      (∀ v ∈ exp.source, ∀ (a : ℝ) (w : E), g.form (exp v)
        (mfderiv I₀ I₀ (exp : E → M) v (a • v)) (mfderiv I₀ I₀ (exp : E → M) v w) =
          g.form p (a • v) w) ∧
      connectionSymbol (Module.finBasis ℝ E) exp.symm D p = 0 ∧
      fderiv ℝ (metricInChart g exp.symm) 0 = 0 := by
  obtain ⟨D,met,tor⟩ := AtlasConnection.existsCompatibleTorsionFree g
  have reg := g.compatible_torsionFree_smooth D met tor
  obtain ⟨exp,r,hr,src,exp0,sm,smi,hder,rad⟩ := geodesic_exp_radial_ball D reg p
  have hc : exp.symm ∈ IsManifold.maximalAtlas I₀ ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp.symm smi sm
  have b0 : (0:E) ∈ exp.source := src ▸ mem_ball_self hr
  have star : StarConvex ℝ 0 exp.source := by
    rw [src]
    exact (convex_ball (0:E) r).starConvex (mem_ball_self hr)
  obtain ⟨gauss,origin,firstJet⟩ := intrinsic_gauss_of_radial_chart g p D met tor exp
    hc b0 star exp0 hder (fun v hv => by
      obtain ⟨γ,h,base,vel,end_,eq⟩ := rad v hv
      exact ⟨-2,2,by norm_num,by norm_num,γ,h,base,vel,end_,
        fun t ht => eq t ⟨by linarith [ht.1],ht.2⟩⟩)
  exact ⟨D,exp,r,met,tor,reg,hr,src,exp0,sm,smi,hder,rad,gauss,origin,firstJet⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
