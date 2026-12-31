/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.NormalCoordinates
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-!
# Genuine Gaussian-null coordinates on arbitrary angular charts

A spatial normal chart, constructed above at every section point, gives
a spacetime chart with the same generator coordinate and actual normal
radius. The radial and time coordinate vectors are the specified
geometrical vectors. Curvature and the vacuum equation transform using
the existing coordinate pullback API.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- A normal chart obtained by the inverse function theorem, not additional
data or a topology restriction on the horizon in the rigidity theorem. -/
structure NormalChart4 (S : HorizonShell4) where
  index : I4
  coord : OpenPartialHomeomorph E4 E4
  fromNormal : (coord : E4 → E4) = S.normalCoordinates index
  source_sub : coord.source ⊆ S.U_shell
  smooth : ContDiffOn ℝ ∞ (coord : E4 → E4) coord.source
  smooth_inv : ContDiffOn ℝ ∞ (coord.symm : E4 → E4) coord.target

theorem exists_normalChart4 (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection) :
    ∃ c : NormalChart4 S, q ∈ c.coord.source := by
  obtain ⟨j, c, hc, hq', hsub, hs, hsi⟩ := S.exists_normalCoordinates hq
  exact ⟨⟨j, c, hc, hsub, hs, hsi⟩, hq'⟩

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma inverse_radius {y : E4} (hy : y ∈ c.coord.target) :
    S.r_fn (c.coord.symm y) = y 0 := by
  have h := congrFun (c.coord.right_inv hy) 0
  change c.coord (c.coord.symm y) 0 = y 0 at h
  rw [c.fromNormal, HorizonShell4.normalCoordinates_zero] at h
  exact h

lemma inverse_mem_shell {y : E4} (hy : y ∈ c.coord.target) :
    c.coord.symm y ∈ S.U_shell := c.source_sub (c.coord.map_target hy)

/-- The differential of the spatial inverse chart sends the first
coordinate direction to the actual physical normal. -/
lemma inverse_fderiv_radial {y : E4} (hy : y ∈ c.coord.target) :
    fderiv ℝ (c.coord.symm : E4 → E4) y (e4 0) = S.gradR (c.coord.symm y) := by
  let X := c.coord.symm y
  have hx : X ∈ c.coord.source := c.coord.map_target hy
  have hX : DifferentiableAt ℝ (c.coord : E4 → E4) X :=
    (c.smooth.contDiffAt (c.coord.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hY : DifferentiableAt ℝ (c.coord.symm : E4 → E4) (c.coord X) := by
    rw [c.coord.right_inv hy]
    exact (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hy)).differentiableAt (by simp)
  have he : (c.coord.symm : E4 → E4) ∘ (c.coord : E4 → E4) =ᶠ[𝓝 X] id := by
    filter_upwards [c.coord.open_source.mem_nhds hx] with z hz
    exact c.coord.left_inv hz
  have h := (fderiv_comp X hY hX).symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜 := ℝ)))
  have hd := S.normalCoordinates_fderiv_radial c.index (c.source_sub hx)
  rw [← c.fromNormal] at hd
  have hl := DFunLike.congr_fun h (S.gradR X)
  rw [ContinuousLinearMap.comp_apply, hd, c.coord.right_inv hy,
    ContinuousLinearMap.id_apply] at hl
  exact hl

lemma inverse_fderiv_injective {y : E4} (hy : y ∈ c.coord.target) :
    Function.Injective (fderiv ℝ (c.coord.symm : E4 → E4) y) := by
  have hY : DifferentiableAt ℝ (c.coord.symm : E4 → E4) y :=
    (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ (c.coord : E4 → E4) (c.coord.symm y) :=
    (c.smooth.contDiffAt (c.coord.open_source.mem_nhds
      (c.coord.map_target hy))).differentiableAt (by simp)
  have he : (c.coord : E4 → E4) ∘ (c.coord.symm : E4 → E4) =ᶠ[𝓝 y] id := by
    filter_upwards [c.coord.open_target.mem_nhds hy] with z hz
    exact c.coord.right_inv hz
  have h := (fderiv_comp y hX hY).symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜 := ℝ)))
  intro u v huv
  have h₁ := DFunLike.congr_fun h u
  have h₂ := DFunLike.congr_fun h v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, huv] at h₁
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₂
  exact h₁.symm.trans h₂

lemma inverse_fderiv_tangent {y : E4} (hy : y ∈ c.coord.target) (u : E4) :
    dot4 (S.gradR (c.coord.symm y)) (fderiv ℝ (c.coord.symm : E4 → E4) y u) = u 0 := by
  have hY : DifferentiableAt ℝ (c.coord.symm : E4 → E4) y :=
    (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ S.r_fn (c.coord.symm y) :=
    (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds
      (c.inverse_mem_shell hy))).differentiableAt (by simp)
  let p : E4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he : S.r_fn ∘ (c.coord.symm : E4 → E4) =ᶠ[𝓝 y] p := by
    filter_upwards [c.coord.open_target.mem_nhds hy] with z hz
    exact c.inverse_radius hz
  have h := (fderiv_comp y hX hY).symm.trans (he.fderiv_eq.trans p.hasFDerivAt.fderiv)
  have h' := DFunLike.congr_fun h u
  rw [ContinuousLinearMap.comp_apply, S.gradR_fderiv_apply] at h'
  exact h'

/-- Full spacetime chart domain, with the original generator coordinate
unrestricted. This permits exact global periodicity in that coordinate. -/
def spacetimeDomain : Set E := proj4 ⁻¹' c.coord.target

def spacetimeInverse (z : E) : E := embed4 (z 0) (c.coord.symm (proj4 z))

lemma spacetimeDomain_open : IsOpen c.spacetimeDomain :=
  c.coord.open_target.preimage continuous_proj4

lemma spacetimeInverse_smooth :
    ContDiffOn ℝ ∞ c.spacetimeInverse c.spacetimeDomain := by
  have hs := c.smooth_inv.comp contDiff_proj4.contDiffOn
    (show MapsTo proj4 c.spacetimeDomain c.coord.target from fun _ hz => hz)
  exact contDiff_embed4.comp_contDiffOn
    ((ContinuousLinearMap.proj (0 : I)).contDiff.contDiffOn.prodMk hs)

lemma spacetimeInverse_mapsTo : MapsTo c.spacetimeInverse c.spacetimeDomain (S.collar S.r₀) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · exact c.inverse_mem_shell hz
  · exact S.r_bounds _ (c.inverse_mem_shell hz)

lemma spacetimeInverse_fderiv {z : E} (hz : z ∈ c.spacetimeDomain) (u : E) :
    fderiv ℝ c.spacetimeInverse z u =
      embed4 (u 0) (fderiv ℝ (c.coord.symm : E4 → E4) (proj4 z) (proj4 u)) := by
  have hs : DifferentiableAt ℝ (c.coord.symm : E4 → E4) (proj4 z) :=
    (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hz)).differentiableAt (by simp)
  let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hpair := p.hasFDerivAt.prodMk (hs.hasFDerivAt.comp z proj4CLM.hasFDerivAt)
  have hh := (embed4CLM.hasFDerivAt.comp z hpair).fderiv
  have he : (⇑embed4CLM ∘ fun x : E => (p x, ((c.coord.symm : E4 → E4) ∘ proj4) x)) =
      c.spacetimeInverse := by
    funext x
    simp [spacetimeInverse, p]
  rw [he] at hh
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, embed4CLM_apply,
    proj4CLM_apply, p, ContinuousLinearMap.proj_apply] using DFunLike.congr_fun hh u

@[simp] lemma proj4_e_zero : proj4 (e 0) = 0 := by
  funext a
  simp [proj4, e, Fin.succ_ne_zero]

@[simp] lemma proj4_e_succ (a : I4) : proj4 (e a.succ) = e4 a := by
  funext b
  simp [proj4, e, e4, Pi.single_apply]

lemma spacetimeInverse_fderiv_time {z : E} (hz : z ∈ c.spacetimeDomain) :
    fderiv ℝ c.spacetimeInverse z (e 0) = e 0 := by
  rw [c.spacetimeInverse_fderiv hz, proj4_e_zero, map_zero]
  funext i
  refine Fin.cases ?_ (fun a => ?_) i <;> simp [e, embed4]

lemma spacetimeInverse_fderiv_radial {z : E} (hz : z ∈ c.spacetimeDomain) :
    fderiv ℝ c.spacetimeInverse z (e 1) = S.radialDir (c.spacetimeInverse z) := by
  rw [c.spacetimeInverse_fderiv hz]
  change embed4 0 (fderiv ℝ (c.coord.symm : E4 → E4) (proj4 z) (proj4 (e (0 : I4).succ))) =
    embed4 0 (S.gradR (proj4 (c.spacetimeInverse z)))
  rw [proj4_e_succ, c.inverse_fderiv_radial hz, spacetimeInverse, proj4_embed4]

lemma spacetimeInverse_fderiv_injective {z : E} (hz : z ∈ c.spacetimeDomain) :
    Function.Injective (fderiv ℝ c.spacetimeInverse z) := by
  intro u v h
  rw [c.spacetimeInverse_fderiv hz, c.spacetimeInverse_fderiv hz] at h
  have ht : u 0 = v 0 := congrFun h 0
  have hs : fderiv ℝ (c.coord.symm : E4 → E4) (proj4 z) (proj4 u) =
      fderiv ℝ (c.coord.symm : E4 → E4) (proj4 z) (proj4 v) := by
    simpa only [proj4_embed4] using congrArg proj4 h
  have he : proj4 u = proj4 v := c.inverse_fderiv_injective hz hs
  rw [← embed4_proj4 u, ← embed4_proj4 v, ht, he]

/-- Actual tensor pullback of the specified metric into the derived
Gaussian-null chart. -/
def metric (g : MetricField) (z : E) : Matrix I I ℝ :=
  fun i j => form (g (c.spacetimeInverse z))
    (fderiv ℝ c.spacetimeInverse z (e i)) (fderiv ℝ c.spacetimeInverse z (e j))

lemma metric_radial_row {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (i : I) :
    c.metric g z 1 i = (e i) 0 := by
  unfold metric
  rw [c.spacetimeInverse_fderiv_radial hz,
    hg.gaussian_null _ (c.spacetimeInverse_mapsTo hz), c.spacetimeInverse_fderiv hz,
    embed4_zero_coord]

lemma metric_symmetric {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    (c.metric g z).IsSymm := by
  ext i j
  exact form_symm (hg.symmetric _ (c.spacetimeInverse_mapsTo hz)) _ _

lemma spacetimeInverse_periodic {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    c.metric g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) = c.metric g z := by
  let P := HorizonShell4.period Ω
  let z' := HorizonShell4.vTranslationFlow P z
  have hp : proj4 z' = proj4 z := proj4_embed4 _ _
  have hz' : z' ∈ c.spacetimeDomain := by
    change proj4 z' ∈ c.coord.target
    rwa [hp]
  have he : c.spacetimeInverse z' = HorizonShell4.vTranslationFlow P (c.spacetimeInverse z) := by
    simp [z', spacetimeInverse, HorizonShell4.vTranslationFlow]
  have hg' := metric_periodic_translation_base hg hΩ (c.spacetimeInverse_mapsTo hz)
  change c.metric g z' = c.metric g z
  ext i j
  unfold metric
  rw [he, hg', c.spacetimeInverse_fderiv hz', c.spacetimeInverse_fderiv hz',
    c.spacetimeInverse_fderiv hz, c.spacetimeInverse_fderiv hz, hp]

/-- A frame expressed in the frozen coordinate basis. -/
lemma sum_e (u : E) : (∑ i : I, u i • e i) = u := by
  funext i
  simp [e, Pi.single_apply, Finset.sum_apply]

/-- The native Jacobian is the matrix of the actual differential. -/
lemma jacobian_spacetimeInverse {z : E} (hz : z ∈ c.spacetimeDomain) (i j : I) :
    TruthMines.Core.Geometry.Lorentzian.Coordinate.jacobian e
      (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) c.spacetimeInverse z i j =
      fderiv ℝ c.spacetimeInverse z (e j) i := by
  have hD := (c.spacetimeInverse_smooth.contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt
    (by simp)
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt.comp z
    hD.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L (e j)) h

lemma metric_eq_pullback_matrix (g : MetricField) {z : E} (hz : z ∈ c.spacetimeDomain) :
    c.metric g z =
      (TruthMines.Core.Geometry.Lorentzian.Coordinate.jacobian e
        (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) c.spacetimeInverse z).transpose *
      g (c.spacetimeInverse z) *
      (TruthMines.Core.Geometry.Lorentzian.Coordinate.jacobian e
        (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) c.spacetimeInverse z) := by
  ext i j
  rw [TruthMines.Core.Geometry.Lorentzian.Coordinate.pullback_entry]
  unfold metric form
  simp only [c.jacobian_spacetimeInverse hz]

lemma jacobian_spacetimeInverse_det_ne_zero {z : E} (hz : z ∈ c.spacetimeDomain) :
    (TruthMines.Core.Geometry.Lorentzian.Coordinate.jacobian e
      (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) c.spacetimeInverse z).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have he : ∀ u : E,
      (TruthMines.Core.Geometry.Lorentzian.Coordinate.jacobian e
        (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) c.spacetimeInverse z) *ᵥ u =
        fderiv ℝ c.spacetimeInverse z u := by
    intro u
    funext i
    calc
      _ = ∑ j : I, u j * fderiv ℝ c.spacetimeInverse z (e j) i := by
        simp only [Matrix.mulVec, dotProduct, c.jacobian_spacetimeInverse hz]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = fderiv ℝ c.spacetimeInverse z (∑ j : I, u j • e j) i := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = _ := by rw [sum_e]
  intro u v h
  rw [he, he] at h
  exact c.spacetimeInverse_fderiv_injective hz h

lemma metric_det_ne_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) : (c.metric g z).det ≠ 0 := by
  rw [c.metric_eq_pullback_matrix g hz, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero (c.jacobian_spacetimeInverse_det_ne_zero hz)
    (collar_det_ne_zero_base hg (c.spacetimeInverse_mapsTo hz))) (c.jacobian_spacetimeInverse_det_ne_zero hz)

lemma metric_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (i j : I) :
    ContDiffOn ℝ ∞ (fun z => c.metric g z i j) c.spacetimeDomain := by
  have hd : ∀ i j : I, ContDiffOn ℝ ∞
      (fun z => fderiv ℝ c.spacetimeInverse z (e i) j) c.spacetimeDomain := by
    intro i j
    have h := (c.spacetimeInverse_smooth.fderiv_of_isOpen c.spacetimeDomain_open
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply (contDiffOn_const (c := e i))
    exact (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E => (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)) c.spacetimeDomain).clm_apply h
  unfold metric form
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (((hg.smooth a b).comp c.spacetimeInverse_smooth c.spacetimeInverse_mapsTo).mul (hd i a)).mul (hd j b)

/-- The actual Ricci equation in each constructed normal chart. -/
theorem metric_vacuum {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (i j : I) :
    TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
      (TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann D
        (TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel D (c.metric g))) z i j = 0 := by
  let π : I → E →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hf : ∀ u : E, u = ∑ a : I, π a u • e a := fun u => (sum_e u).symm
  have h := TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci_pullback e π hf
    c.spacetimeDomain_open (S.collar_isOpen S.r₀) c.spacetimeInverse_smooth
    c.spacetimeInverse_mapsTo hg.smooth hg.symmetric (c.metric_smooth hg)
    (fun _ hx => c.metric_eq_pullback_matrix g hx) (fun _ hx => c.metric_det_ne_zero hg hx)
    (fun _ hx => collar_det_ne_zero_base hg hx) hz i j
  change TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
      (TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann D
        (TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel D (c.metric g))) z i j = _ at h
  rw [h]
  have hzero (q r : I) : TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
      (TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann
        (TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong e)
        (TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
          (TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong e) g))
      (c.spacetimeInverse z) q r = 0 := hg.vacuum _ (c.spacetimeInverse_mapsTo hz) q r
  simp only [hzero, zero_mul, Finset.sum_const_zero]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
