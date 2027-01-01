/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameJacobian
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicFrame
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-!
# Actual helical pullback of the metric and radial connection

The local map is the chart expression of the specified stationary
isometry. The genuine metric pullback, coordinate Levi-Civita
transformation law, and Riemann intertwining identity are then
available in the same chart. In a normal strip the angular-only
Jacobian has zero affine radial derivative.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
variable {S : HorizonShell4} (c d : NormalChart4 S)

/-- The actual spatial part of the original helical flow in the inverse
source chart. -/
def helicalSpatial (Ω s : ℝ) (z : E) : E4 :=
  S.rotFlow (s * Ω) (c.coord.symm (proj4 z))

lemma helicalSpatial_smooth (Ω s : ℝ) :
    ContDiffOn ℝ ∞ (c.helicalSpatial Ω s) c.spacetimeDomain := by
  have hc := c.smooth_inv.comp contDiff_proj4.contDiffOn
    (show MapsTo proj4 c.spacetimeDomain c.coord.target from fun _ hz => hz)
  exact (S.rotFlow_smooth_on_shell (s * Ω)).comp hc
    (fun _ hz => c.inverse_mem_shell hz)

def helicalOverlap (Ω s : ℝ) : Set E :=
  c.spacetimeDomain ∩ (c.helicalSpatial Ω s) ⁻¹' d.coord.source

lemma helicalOverlap_open (Ω s : ℝ) : IsOpen (c.helicalOverlap d Ω s) :=
  (c.helicalSpatial_smooth Ω s).continuousOn.isOpen_inter_preimage
    c.spacetimeDomain_open d.coord.open_source

lemma helicalChartMap_smooth (Ω s : ℝ) :
    ContDiffOn ℝ ∞ (c.helicalChartMap d Ω s) (c.helicalOverlap d Ω s) := by
  have hsp := d.smooth.comp ((c.helicalSpatial_smooth Ω s).mono inter_subset_left)
    (show MapsTo (c.helicalSpatial Ω s) (c.helicalOverlap d Ω s) d.coord.source from
      fun _ hz => hz.2)
  have ht : ContDiff ℝ ∞ (fun z : E => z 0 + s) :=
    ((ContinuousLinearMap.proj (0 : I) : E →L[ℝ] ℝ).contDiff).add contDiff_const
  exact contDiff_embed4.comp_contDiffOn (ht.contDiffOn.prodMk hsp)

lemma helicalChartMap_mapsTo (Ω s : ℝ) :
    MapsTo (c.helicalChartMap d Ω s) (c.helicalOverlap d Ω s) d.spacetimeDomain := by
  intro z hz
  change proj4 (embed4 (z 0 + s) (d.coord (c.helicalSpatial Ω s z))) ∈ d.coord.target
  rw [proj4_embed4]
  exact d.coord.map_source hz.2

lemma helicalChartMap_inverse (Ω s : ℝ) {z : E} (hz : z ∈ c.helicalOverlap d Ω s) :
    d.spacetimeInverse (c.helicalChartMap d Ω s z) =
      S.stationaryFlow Ω s (c.spacetimeInverse z) := by
  simp only [spacetimeInverse, helicalChartMap, embed4_zero_coord, proj4_embed4,
    HorizonShell4.stationaryFlow]
  exact congrArg (embed4 (z 0 + s)) (d.coord.left_inv hz.2)

lemma helicalChartMap_push (Ω s : ℝ) {z : E} (hz : z ∈ c.helicalOverlap d Ω s)
    (u : E) :
    fderiv ℝ d.spacetimeInverse (c.helicalChartMap d Ω s z)
      (fderiv ℝ (c.helicalChartMap d Ω s) z u) =
    fderiv ℝ (S.stationaryFlow Ω s) (c.spacetimeInverse z)
      (fderiv ℝ c.spacetimeInverse z u) := by
  have hΦ : DifferentiableAt ℝ (c.helicalChartMap d Ω s) z :=
    ((c.helicalChartMap_smooth d Ω s).contDiffAt
      ((c.helicalOverlap_open d Ω s).mem_nhds hz)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ d.spacetimeInverse (c.helicalChartMap d Ω s z) :=
    (d.spacetimeInverse_smooth.contDiffAt
      (d.spacetimeDomain_open.mem_nhds (c.helicalChartMap_mapsTo d Ω s hz))).differentiableAt
      (by simp)
  have hc : DifferentiableAt ℝ c.spacetimeInverse z :=
    (c.spacetimeInverse_smooth.contDiffAt (c.spacetimeDomain_open.mem_nhds hz.1)).differentiableAt
      (by simp)
  have hT : DifferentiableAt ℝ (S.stationaryFlow Ω s) (c.spacetimeInverse z) :=
    ((S.contDiffOn_stationaryFlow Ω s S.r₀).contDiffAt
      ((S.collar_isOpen S.r₀).mem_nhds (c.spacetimeInverse_mapsTo hz.1))).differentiableAt
      (by simp)
  have he : d.spacetimeInverse ∘ c.helicalChartMap d Ω s =ᶠ[𝓝 z]
      S.stationaryFlow Ω s ∘ c.spacetimeInverse := by
    filter_upwards [(c.helicalOverlap_open d Ω s).mem_nhds hz] with y hy
    exact c.helicalChartMap_inverse d Ω s hy
  have hh := (fderiv_comp z hd hΦ).symm.trans (he.fderiv_eq.trans (fderiv_comp z hT hc))
  exact DFunLike.congr_fun hh u

/-- The genuine matrix Jacobian in the native coordinate frame. -/
def helicalJacobian (Ω s : ℝ) (z : E) : Matrix I I ℝ :=
  Coordinate.jacobian e (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ))
    (c.helicalChartMap d Ω s) z

lemma helicalJacobian_entry (Ω s : ℝ) {z : E} (hz : z ∈ c.helicalOverlap d Ω s)
    (i j : I) :
    c.helicalJacobian d Ω s z i j = fderiv ℝ (c.helicalChartMap d Ω s) z (e j) i := by
  have hD := ((c.helicalChartMap_smooth d Ω s).contDiffAt
    ((c.helicalOverlap_open d Ω s).mem_nhds hz)).differentiableAt (by simp)
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt.comp z
    hD.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L (e j)) h

theorem helical_metric_form {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E}
    (hz : z ∈ c.helicalOverlap d Ω s) (u v : E) :
    form (d.metric g (c.helicalChartMap d Ω s z))
      (fderiv ℝ (c.helicalChartMap d Ω s) z u)
      (fderiv ℝ (c.helicalChartMap d Ω s) z v) =
      form (c.metric g z) u v := by
  rw [d.metric_form_eq g (c.helicalChartMap_mapsTo d Ω s hz),
    c.helicalChartMap_push d Ω s hz, c.helicalChartMap_push d Ω s hz,
    c.helicalChartMap_inverse d Ω s hz,
    hg.stationary_isometry s _ (c.spacetimeInverse_mapsTo hz.1),
    c.metric_form_eq g hz.1]

theorem helical_metric_pullback {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E}
    (hz : z ∈ c.helicalOverlap d Ω s) :
    c.metric g z = (c.helicalJacobian d Ω s z).transpose *
      d.metric g (c.helicalChartMap d Ω s z) * c.helicalJacobian d Ω s z := by
  ext i j
  rw [Coordinate.pullback_entry]
  have h := c.helical_metric_form d hg s hz (e i) (e j)
  rw [form_basis] at h
  rw [← h]
  unfold form
  simp only [c.helicalJacobian_entry d Ω s hz]

/-- The actual Riemann intertwining law for the helical chart map. -/
theorem helical_riemann_pullback {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E}
    (hz : z ∈ c.helicalOverlap d Ω s) (k b j a : I) :
    (∑ t, c.helicalJacobian d Ω s z k t *
      Coordinate.riemann D (c.Γc g) z t b j a) =
      ∑ p, ∑ i, ∑ q, c.helicalJacobian d Ω s z p j *
        c.helicalJacobian d Ω s z i a * c.helicalJacobian d Ω s z q b *
          Coordinate.riemann D (d.Γc g) (c.helicalChartMap d Ω s z) k q p i := by
  let π : I → E →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hf : ∀ u : E, u = ∑ a : I, π a u • e a := fun u => (sum_e u).symm
  exact Coordinate.riemann_pullback e π hf
    (c.helicalOverlap_open d Ω s) d.spacetimeDomain_open
    (c.helicalChartMap_smooth d Ω s) (c.helicalChartMap_mapsTo d Ω s)
    (d.metric_smooth hg) (fun _ hy => d.metric_symmetric hg hy)
    (fun i j => (c.metric_smooth hg i j).mono inter_subset_left)
    (fun _ hy => c.helical_metric_pullback d hg s hy)
    (fun _ hy => c.metric_det_ne_zero hg hy.1)
    (fun _ hy => d.metric_det_ne_zero hg hy) hz k b j a

lemma helicalJacobian_radial_column {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (a : I) :
    c.helicalJacobian d Ω s z a 1 = e 1 a := by
  rw [c.helicalJacobian_entry d Ω s (hov hz),
    c.helicalChartMap_fderiv d hg s hU hstrip hz,
    c.helicalBlockDerivative_radial d Ω s]

lemma helicalJacobian_angular_invariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z z' : E} (hz : z ∈ U) (hz' : z' ∈ U)
    (hy : angularProjectionCLM z = angularProjectionCLM z') :
    c.helicalJacobian d Ω s z = c.helicalJacobian d Ω s z' := by
  ext i j
  rw [c.helicalJacobian_entry d Ω s (hov hz), c.helicalJacobian_entry d Ω s (hov hz'),
    c.helicalChartMap_fderiv_angular_invariant d hg s hU hstrip hz hz' hy]

/-- In a normal strip the radial derivative of the actual helical
Jacobian vanishes. -/
lemma helicalJacobian_D_radial_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (a b : I) :
    D 1 (fun y => c.helicalJacobian d Ω s y a b) z = 0 := by
  let F : E → ℝ := fun y => c.helicalJacobian d Ω s y a b
  let γ : ℝ → E := fun t => z + t • e 1
  have hγ : HasDerivAt γ (e 1) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add z
  have hjs : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (c.helicalChartMap d Ω s) x (e b) a) (c.helicalOverlap d Ω s) := by
    have h := ((c.helicalChartMap_smooth d Ω s).fderiv_of_isOpen
      (c.helicalOverlap_open d Ω s) (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := e b))
    exact (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E => (ContinuousLinearMap.proj a : E →L[ℝ] ℝ)) _).clm_apply h
  have hFs : ContDiffOn ℝ ∞ F (c.helicalOverlap d Ω s) :=
    hjs.congr (fun x hx => c.helicalJacobian_entry d Ω s hx a b)
  have hF : DifferentiableAt ℝ F (γ 0) := by
    have hf := (hFs.contDiffAt ((c.helicalOverlap_open d Ω s).mem_nhds
      (hov hz))).differentiableAt (by simp)
    simpa [γ] using hf
  have hfd := hF.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hA : angularProjectionCLM (e 1) = 0 := by
    funext i
    fin_cases i <;> simp [angularIndex, e]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt (hU.mem_nhds (by simpa [γ] using hz))
  have he : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => F z := by
    filter_upwards [hmem] with t ht
    have hy : angularProjectionCLM (γ t) = angularProjectionCLM z := by
      simp [γ, map_add, hA]
    exact congrFun (congrFun
      (c.helicalJacobian_angular_invariant d hg s hU hov hstrip ht hz hy) a) b
  have hzero : HasDerivAt (F ∘ γ) 0 0 :=
    (hasDerivAt_const 0 (F z)).congr_of_eventuallyEq he
  have h := hfd.unique hzero
  simpa [D, Coordinate.partialAlong, F, γ] using h

/-- The Christoffel intertwiner along an affine radial ray is the
actual coordinate pullback identity, with its Jacobian derivative
removed using the proved angular-only property. -/
theorem helical_connection_radial {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (a b : I) :
    (∑ t : I, c.helicalJacobian d Ω s z a t * c.Γc g z t 1 b) =
    ∑ j : I, d.Γc g (c.helicalChartMap d Ω s z) a 1 j *
      c.helicalJacobian d Ω s z j b := by
  let π : I → E →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hf : ∀ u : E, u = ∑ i : I, π i u • e i := fun u => (sum_e u).symm
  have h := Coordinate.christoffel_pullback_c2 e π hf
    (c.helicalOverlap_open d Ω s) d.spacetimeDomain_open
    ((c.helicalChartMap_smooth d Ω s).of_le (by simp))
    (c.helicalChartMap_mapsTo d Ω s)
    (fun i j => (d.metric_smooth hg i j).differentiableOn (by simp))
    (fun _ hy => d.metric_symmetric hg hy)
    (fun _ hy => c.helical_metric_pullback d hg s hy) (hov hz)
    (c.metric_det_ne_zero hg (hov hz).1)
    (d.metric_det_ne_zero hg (c.helicalChartMap_mapsTo d Ω s (hov hz))) a 1 b
  change D 1 (fun y => c.helicalJacobian d Ω s y a b) z =
    (∑ t, c.helicalJacobian d Ω s z a t * c.Γc g z t 1 b) -
    ∑ i, ∑ j, d.Γc g (c.helicalChartMap d Ω s z) a i j *
      c.helicalJacobian d Ω s z i 1 * c.helicalJacobian d Ω s z j b at h
  rw [c.helicalJacobian_D_radial_zero d hg s hU hov hstrip hz] at h
  have hs : (∑ i : I, ∑ j : I,
      d.Γc g (c.helicalChartMap d Ω s z) a i j *
      c.helicalJacobian d Ω s z i 1 * c.helicalJacobian d Ω s z j b) =
      ∑ j : I, d.Γc g (c.helicalChartMap d Ω s z) a 1 j *
        c.helicalJacobian d Ω s z j b := by
    simp only [c.helicalJacobian_radial_column d hg s hU hov hstrip hz, e]
    rw [Finset.sum_eq_single (1 : I)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hs] at h
  exact sub_eq_zero.mp h.symm

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
