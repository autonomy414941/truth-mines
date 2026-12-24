module

public import TruthMines.Core.Geometry.Lorentzian.NormalCoordinates
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.CurveConnection
public import TruthMines.Core.Geometry.Lorentzian.CausalCone
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian metric form on a genuine normal-geodesic collar

Unit speed persists by metric compatibility. Torsion-freeness and the
commuting coordinate fields then propagate orthogonality of the time
and spatial directions from the initial slice to the entire collar.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

/-- The spatial part of the true metric pulled back by a product chart. -/
def LorentzianMetric.productSliceMetric (G : LorentzianMetric Iₘ M)
    (e : OpenPartialHomeomorph M (ℝ × X)) (z : ℝ × X) : X →L[ℝ] X →L[ℝ] ℝ :=
  let J : (ℝ × X) →L[ℝ] V := mfderiv Iₚ Iₘ e.symm z
  let A := J.comp (ContinuousLinearMap.inr ℝ ℝ X)
  (G.form (e.symm z)).bilinearComp A A

/-- The pullback metric on the full coordinate domain has unit lapse,
zero shift and a smooth, symmetric positive definite spatial metric. -/
def LorentzianMetric.GaussianMetricForm (G : LorentzianMetric Iₘ M)
    (e : OpenPartialHomeomorph M (ℝ × X)) : Prop :=
  ContDiffOn ℝ ∞ (G.productSliceMetric e) e.target ∧
  ∀ z ∈ e.target, let J := mfderiv Iₚ Iₘ e.symm z
    (∀ v w : ℝ × X, G.form (e.symm z) (J v) (J w) =
      -(v.1*w.1) + G.productSliceMetric e z v.2 w.2) ∧
    (∀ v w : X, G.productSliceMetric e z v w = G.productSliceMetric e z w v) ∧
    ∀ v : X, v ≠ 0 → 0 < G.productSliceMetric e z v v

omit [CompleteSpace X] in
/-- From the geodesic equation and the exact initial differential, derive
the Gaussian block form at every point, not only on the initial slice. -/
theorem SpacelikeMarking.gaussianMetric_of_normalGeodesics (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {u : OpenPartialHomeomorph S X} {e : OpenPartialHomeomorph M (ℝ × X)} {W : Set X}
    (H : m.NormalCoordinatesOn u e W) {δ : ℝ} (hδ : 0 < δ) (et : e.target = Ioo (-δ) δ ×ˢ W)
    (D : Conn) (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hgeo : ∀ y ∈ W, IsGeodesicOn D (fun t => e.symm (t,y)) (Ioo (-δ) δ)) :
    G.GaussianMetricForm e := by
  let g := G.toPseudoRiemannianMetric
  let L : (ℝ × X) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq dim
  let d := e.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hd_source (p : M) (hp : p ∈ e.source) : p ∈ d.source := ⟨hp,trivial⟩
  have hd : d ∈ IsManifold.maximalAtlas Iₘ ∞ M := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro p hp
      exact (L.contDiff.contDiffAt.contMDiffAt.comp p
        ((H.smooth p hp.1).contMDiffAt (e.open_source.mem_nhds hp.1))).contMDiffWithinAt
    · intro x hx
      have h : L.symm x ∈ e.target := hx.2
      exact (((H.inverse _ h).contMDiffAt (e.open_target.mem_nhds h)).comp x
        L.symm.contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt
  let F (v : ℝ × X) := AtlasChart.field d (L v)
  let a : ℝ × X := (1,0)
  let B (v w : ℝ × X) (z : ℝ × X) : ℝ := g.pairField (F v) (F w) (e.symm z)
  let J := Ioo (-δ) δ
  have h0 : (0 : ℝ) ∈ J := ⟨by linarith,hδ⟩
  have hmem (t : ℝ) (ht : t ∈ J) (y : X) (hy : y ∈ W) : (t,y) ∈ e.target := et ▸ ⟨ht,hy⟩
  have dp (z : ℝ × X) (hz : z ∈ e.target) : e.symm z ∈ d.source := hd_source _ (e.map_target hz)
  have de (z : ℝ × X) (hz : z ∈ e.target) : d (e.symm z) = L z := by
    change L (e (e.symm z)) = L z
    rw [e.right_inv hz]
  have field_eq (z : ℝ × X) (hz : z ∈ e.target) (v : ℝ × X) :
      F v (e.symm z) = mfderiv Iₚ Iₘ e.symm z v := by
    apply (AtlasChart.deriv_invertible d hd (dp z hz)).injective
    rw [show mfderiv Iₘ Iₘ d (e.symm z) (F v (e.symm z)) = L v from
      AtlasChart.push_field d hd _ (dp z hz)]
    have hchain := mvfderiv_comp_apply (g := (d : M → V)) (f := (e.symm : ℝ × X → M)) z
      ((contMDiffAt_of_mem_maximalAtlas hd (dp z hz)).mdifferentiableAt (by simp))
      (((H.inverse z hz).contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) v
    have ee : (d : M → V) ∘ (e.symm : ℝ × X → M) =ᶠ[𝓝 z] L := by
      filter_upwards [e.open_target.mem_nhds hz] with s hs
      exact de s hs
    have ee' : mvfderiv Iₚ ((d : M → V) ∘ (e.symm : ℝ × X → M)) z v = mvfderiv Iₚ (L : ℝ × X → V) z v := by
      unfold mvfderiv
      rw [ee.mfderiv_eq (I := Iₚ) (I' := Iₘ)]
      rfl
    rw [ee',mvfderiv_eq_fderiv] at hchain
    have hL : fderiv ℝ (L : ℝ × X → V) z = L.toContinuousLinearMap := L.toContinuousLinearMap.fderiv
    rw [hL] at hchain
    exact hchain
  have hB (z : ℝ × X) (hz : z ∈ e.target) (v w : ℝ × X) : ContDiffAt ℝ ∞ (B v w) z :=
    ((AtlasChart.metricField_smooth g d hd (dp z hz) (L v) (L w)).comp z
      ((H.inverse z hz).contMDiffAt (e.open_target.mem_nhds hz))).contDiffAt
  have hRate (z : ℝ × X) (hz : z ∈ e.target) (v w s : ℝ × X) :
      fderiv ℝ (B v w) z s =
        g.form (e.symm z) (D (F v) (e.symm z) (F s (e.symm z))) (F w (e.symm z)) +
          g.form (e.symm z) (D (F w) (e.symm z) (F s (e.symm z))) (F v (e.symm z)) := by
    have hchain := mvfderiv_comp_apply (g := g.pairField (F v) (F w)) (f := (e.symm : ℝ × X → M)) z
      (g.pairField_mdifferentiableAt _ _ _ (AtlasChart.field_mdifferentiable d hd (L v) (dp z hz))
        (AtlasChart.field_mdifferentiable d hd (L w) (dp z hz)))
      (((H.inverse z hz).contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) s
    rw [mvfderiv_eq_fderiv] at hchain
    change fderiv ℝ (B v w) z s = _ at hchain
    rw [hchain,←field_eq z hz s]
    exact hmet _ _ _ (AtlasChart.field_mdifferentiable d hd (L v) (dp z hz))
      (AtlasChart.field_mdifferentiable d hd (L w) (dp z hz)) _
  have htimeDeriv (t : ℝ) (ht : t ∈ J) (y : X) (hy : y ∈ W) (v w : ℝ × X) :
      HasDerivAt (fun s => B v w (s,y)) (fderiv ℝ (B v w) (t,y) a) t := by
    have h := ((hB (t,y) (hmem t ht y hy) v w).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hacc (z : ℝ × X) (hz : z ∈ e.target) : D (F a) (e.symm z) (F a (e.symm z)) = 0 := by
    have hb : z ∈ J ×ˢ W := et ▸ hz
    let γ := fun t : ℝ => e.symm (t,z.2)
    have hγε (t : ℝ) (ht : t ∈ J) : γ t ∈ d.source := dp _ (hmem t ht z.2 hb.2)
    have hvel (t : ℝ) (ht : t ∈ J) : chartVelocity d γ t = L a := by
      have hγ := ((hgeo z.2 hb.2).1 t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)
      have hr := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hd (hγε t ht)) hγ
      have hp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t z.2))
      have ee : (fun s => d (γ s)) =ᶠ[𝓝 t] fun s => L (s,z.2) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact de _ (hmem s hs z.2 hb.2)
      exact hr.unique (hp.congr_of_eventuallyEq ee)
    have he := (hgeo z.2 hb.2).2 d hd z.1 hb.1 (hγε z.1 hb.1)
    have ee : chartVelocity d γ =ᶠ[𝓝 z.1] fun _ => L a := by
      filter_upwards [isOpen_Ioo.mem_nhds hb.1] with t ht
      exact hvel t ht
    have hz0 := he.unique ((hasDerivAt_const z.1 (L a)).congr_of_eventuallyEq ee)
    rw [hvel z.1 hb.1,neg_eq_zero] at hz0
    exact (AtlasConnection.mvfderiv_chart_isInvertible d hd (hγε z.1 hb.1)).injective
      (hz0.trans (map_zero _).symm)
  have norm0 (y : X) (hy : y ∈ W) : B a a (0,y) = -1 := by
    obtain ⟨_,ey,along,jet⟩ := H.slice y hy
    have ha : mfderiv Iₚ Iₘ e.symm (0,y) a = m.normal (u.symm y) := by
      rw [jet a]
      simp [a]
    change g.form (e.symm (0,y)) (F a (e.symm (0,y))) (F a (e.symm (0,y))) = _
    rw [field_eq _ ey a,ha,along]
    exact m.unit _
  have unit_all (z : ℝ × X) (hz : z ∈ e.target) : B a a z = -1 := by
    have hb : z ∈ J ×ˢ W := et ▸ hz
    have hh (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s => B a a (s,z.2)) 0 t := by
      have h := htimeDeriv t ht z.2 hb.2 a a
      rw [hRate _ (hmem t ht z.2 hb.2) a a a,hacc _ (hmem t ht z.2 hb.2),map_zero,zero_apply,add_zero] at h
      exact h
    have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hh t ht).deriv) hb.1 h0
    exact eq.trans (norm0 z.2 hb.2)
  have cross0 (y : X) (hy : y ∈ W) (v : X) : B a (0,v) (0,y) = 0 := by
    obtain ⟨_,ey,along,jet⟩ := H.slice y hy
    have ha : mfderiv Iₚ Iₘ e.symm (0,y) a = m.normal (u.symm y) := by rw [jet a]; simp [a]
    have hv : mfderiv Iₚ Iₘ e.symm (0,y) (0,v) =
        mfderiv Iₛ Iₘ m.map (u.symm y) (mfderiv Iₛ Iₛ u.symm y v) := by rw [jet (0,v)]; simp
    change g.form (e.symm (0,y)) (F a (e.symm (0,y))) (F (0,v) (e.symm (0,y))) = _
    rw [field_eq _ ey a,field_eq _ ey (0,v),ha,hv,along]
    exact m.orth _ _
  have cross_all (z : ℝ × X) (hz : z ∈ e.target) (v : X) : B a (0,v) z = 0 := by
    have hb : z ∈ J ×ˢ W := et ▸ hz
    have hh (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s => B a (0,v) (s,z.2)) 0 t := by
      let x := (t,z.2)
      let p := e.symm x
      have hx := hmem t ht z.2 hb.2
      have hconst : B a a =ᶠ[𝓝 x] fun _ => (-1:ℝ) := by
        filter_upwards [e.open_target.mem_nhds hx] with w hw
        exact unit_all w hw
      have hd0 : fderiv ℝ (B a a) x (0,v) = 0 := by rw [hconst.fderiv_eq]; simp
      rw [hRate x hx a a (0,v)] at hd0
      have horth : g.form p (D (F a) p (F (0,v) p)) (F a p) = 0 := by linarith
      have htor' := D.torsion_eq_zero_iff.mp htor (AtlasChart.field_mdifferentiable d hd (L a) (dp x hx))
        (AtlasChart.field_mdifferentiable d hd (L (0,v)) (dp x hx))
      rw [AtlasChart.field_bracket d hd _ _ (dp x hx)] at htor'
      have hcomm : D (F (0,v)) p (F a p) = D (F a) p (F (0,v) p) := sub_eq_zero.mp htor'
      have h := htimeDeriv t ht z.2 hb.2 a (0,v)
      rw [hRate x hx a (0,v) a,hacc x hx,map_zero,zero_apply,zero_add,hcomm,horth] at h
      exact h
    have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hh t ht).deriv) hb.1 h0
    exact eq.trans (cross0 z.2 hb.2 v)
  refine ⟨?_,?_⟩
  · apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro w
    have h : ContDiffOn ℝ ∞ (B (0,v) (0,w)) e.target := fun z hz => (hB z hz _ _).contDiffWithinAt
    refine h.congr ?_
    intro z hz
    change G.form (e.symm z) (mfderiv Iₚ Iₘ e.symm z (0,v)) (mfderiv Iₚ Iₘ e.symm z (0,w)) = _
    rw [←field_eq z hz (0,v),←field_eq z hz (0,w)]
    rfl
  intro z hz
  let P := mfderiv Iₚ Iₘ e.symm z
  have unit : G.form (e.symm z) (P a) (P a) = -1 := by
    rw [←field_eq z hz a]
    exact unit_all z hz
  have ort (v : X) : G.form (e.symm z) (P a) (P (0,v)) = 0 := by
    rw [←field_eq z hz a,←field_eq z hz (0,v)]
    exact cross_all z hz v
  have ort' (v : X) : G.form (e.symm z) (P (0,v)) (P a) = 0 := (G.symmetric _ _ _).trans (ort v)
  have decomp (v : ℝ × X) : P v = v.1 • P a + P (0,v.2) := by
    have e' : v = v.1 • a + (0,v.2) := by ext <;> simp [a]
    conv_lhs => rw [e',map_add,map_smul]
  refine ⟨?_,?_,?_⟩
  · intro v w
    change G.form (e.symm z) (P v) (P w) = -(v.1*w.1) + G.form (e.symm z) (P (0,v.2)) (P (0,w.2))
    rw [decomp v,decomp w]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,unit,ort,ort']
    ring
  · intro v w
    exact G.symmetric _ _ _
  · intro v hv
    have emd : e.MDifferentiable Iₘ Iₚ := ⟨H.smooth.mdifferentiableOn (by simp),H.inverse.mdifferentiableOn (by simp)⟩
    have inj := (emd.symm.mfderiv hz).injective
    have hne : P (0,v) ≠ 0 := fun h => hv (congrArg Prod.snd (inj (h.trans (map_zero _).symm)))
    exact ObserverFrame.positive_perpendicular G (unit ▸ neg_lt_zero.mpr zero_lt_one) hne (ort v)

end TruthMines.Core.Geometry.Lorentzian
