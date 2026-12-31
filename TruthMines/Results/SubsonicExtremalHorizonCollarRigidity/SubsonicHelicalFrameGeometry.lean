/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.GaussianNullChart
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The actual helical action in normal coordinates

The stationary isometry pushes the affine Gaussian-null radial direction
to itself. Its spatial rotation consequently preserves the normal-ray
retraction, even at rotation axes. On any genuine normal chart this gives
a helical coordinate change whose angular part is independent of radius
and generator time.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace HorizonShell4

variable (S : HorizonShell4)

lemma rotFlow_smooth_on_shell (θ : ℝ) :
    ContDiffOn ℝ ∞ (S.rotFlow θ) S.U_shell := by
  have hpre : ContDiffOn ℝ ∞ (fun x : E4 => (θ, x)) S.U_shell :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact S.smooth_rot.comp hpre (fun _ hx => ⟨mem_univ _, hx⟩)

/-- The actual spatial action inherits radial equivariance from the
stationary spacetime isometry, without assuming a Euclidean isometry. -/
theorem rotFlow_push_gradR {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {X : E4} (hX : X ∈ S.U_shell) :
    fderiv ℝ (S.rotFlow (s * Ω)) X (S.gradR X) =
      S.gradR (S.rotFlow (s * Ω) X) := by
  let L : E4 →L[ℝ] E := embed4CLM.comp (ContinuousLinearMap.inr ℝ ℝ E4)
  let T := S.stationaryFlow Ω s
  have hL (Y : E4) : L Y = embed4 0 Y := by
    simp [L]
  have hx : L X ∈ S.collar S.r₀ := by
    rw [hL]
    exact ⟨by simpa using hX, by simpa using S.r_bounds X hX⟩
  have hT : DifferentiableAt ℝ T (L X) :=
    ((S.contDiffOn_stationaryFlow Ω s S.r₀).contDiffAt
      ((S.collar_isOpen S.r₀).mem_nhds hx)).differentiableAt (by simp)
  have hder := (proj4CLM.hasFDerivAt.comp (L X) hT.hasFDerivAt).comp X
    L.hasFDerivAt
  have hfun : (⇑proj4CLM ∘ T ∘ L) = S.rotFlow (s * Ω) := by
    funext Y
    simp [Function.comp_apply, hL, T, stationaryFlow]
  have hd := DFunLike.congr_fun hder.fderiv (S.gradR X)
  change fderiv ℝ (⇑proj4CLM ∘ T ∘ L) X (S.gradR X) =
    proj4CLM (fderiv ℝ T (L X) (L (S.gradR X))) at hd
  have hrad : L (S.gradR X) = S.radialDir (L X) := by
    simp [hL, radialDir]
  rw [hfun, hrad, stationaryFlow_push_radial_base hg s hx] at hd
  simpa [T, hL, radialDir, stationaryFlow] using hd

/-- The genuine eikonal retraction is constant in the radial direction. -/
lemma normalProjection_fderiv_radial {X : E4} (hX : X ∈ S.U_shell) :
    fderiv ℝ S.normalProjection X (S.gradR X) = 0 := by
  let q := S.normalProjection X
  let r := S.r_fn X
  have hq : q ∈ S.crossSection := S.normalProjection_mem hX
  have hr : |r| < S.r₀ := S.r_bounds X hX
  have hX' : S.normalRay r q = X := S.normalProjection_ray hX
  have hp : DifferentiableAt ℝ S.normalProjection (S.normalRay r q) := by
    rw [hX']
    exact (S.normalProjection_smooth.contDiffAt
      (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have he : (fun t : ℝ => S.normalProjection (S.normalRay t q)) =ᶠ[𝓝 r]
      (fun _ => q) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hr)] with t ht
    exact S.normalProjection_normalRay hq (abs_lt.mpr ht)
  have hd : HasDerivAt (fun t : ℝ => S.normalProjection (S.normalRay t q)) 0 r :=
    (hasDerivAt_const r q).congr_of_eventuallyEq he
  have hc := hp.hasFDerivAt.comp_hasDerivAt r (S.normalRay_hasDerivAt q r)
  change HasDerivAt (fun t : ℝ => S.normalProjection (S.normalRay t q))
      (fderiv ℝ S.normalProjection (S.normalRay r q) (S.gradR q)) r at hc
  have h := hc.unique hd
  rw [hX', S.gradR_normalProjection hX] at h
  exact h

/-- All points along an actual normal ray are transported to the same
rotated section base point. The proof differentiates along the full
open normal interval, then uses connectedness of that interval. -/
theorem normalProjection_rot_normalRay {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {q : E4} (hq : q ∈ S.crossSection) {r : ℝ} (hr : |r| < S.r₀) :
    S.normalProjection (S.rotFlow (s * Ω) (S.normalRay r q)) =
      S.rotFlow (s * Ω) q := by
  let F : ℝ → E4 := fun t => S.normalProjection (S.rotFlow (s * Ω) (S.normalRay t q))
  have hd (t : ℝ) (ht : t ∈ Ioo (-S.r₀) S.r₀) : HasDerivAt F 0 t := by
    have htr : |t| < S.r₀ := abs_lt.mpr ht
    have hy := S.normalRay_mem hq htr
    have hz := S.rot_mapsTo (s * Ω) hy
    have hrot : DifferentiableAt ℝ (S.rotFlow (s * Ω)) (S.normalRay t q) :=
      ((S.rotFlow_smooth_on_shell _).contDiffAt
        (S.isOpen_shell.mem_nhds hy)).differentiableAt (by simp)
    have hP : DifferentiableAt ℝ S.normalProjection
        (S.rotFlow (s * Ω) (S.normalRay t q)) :=
      (S.normalProjection_smooth.contDiffAt
        (S.isOpen_shell.mem_nhds hz)).differentiableAt (by simp)
    have h := hP.hasFDerivAt.comp_hasDerivAt t
      (hrot.hasFDerivAt.comp_hasDerivAt t (S.normalRay_hasDerivAt q t))
    change HasDerivAt F (fderiv ℝ S.normalProjection
      (S.rotFlow (s * Ω) (S.normalRay t q))
      (fderiv ℝ (S.rotFlow (s * Ω)) (S.normalRay t q) (S.gradR q))) t at h
    rw [← S.gradR_normalRay hq htr, S.rotFlow_push_gradR hg s hy,
      S.normalProjection_fderiv_radial hz] at h
    exact h
  have h0 : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨by linarith [S.rad_pos], S.rad_pos⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero ((convex_Ioo _ _).isPreconnected)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) (abs_lt.mp hr) h0
  have hq' : S.rotFlow (s * Ω) q ∈ S.crossSection :=
    ⟨S.rot_mapsTo _ hq.1, (S.rot_preserves_r _ q hq.1).trans hq.2⟩
  simpa [F, normalRay, S.normalProjection_section hq'] using hconst

theorem normalProjection_rotFlow {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {X : E4} (hX : X ∈ S.U_shell) :
    S.normalProjection (S.rotFlow (s * Ω) X) =
      S.rotFlow (s * Ω) (S.normalProjection X) := by
  have h := S.normalProjection_rot_normalRay hg s (S.normalProjection_mem hX)
    (S.r_bounds X hX)
  rw [S.normalProjection_ray hX] at h
  exact h

/-- Equivariance of the true affine normal rays (not a Euclidean
rotation assumption). -/
theorem rotFlow_normalRay {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {q : E4} (hq : q ∈ S.crossSection) {r : ℝ} (hr : |r| < S.r₀) :
    S.rotFlow (s * Ω) (S.normalRay r q) =
      S.normalRay r (S.rotFlow (s * Ω) q) := by
  have hx := S.normalRay_mem hq hr
  have hy := S.rot_mapsTo (s * Ω) hx
  have h := S.normalProjection_ray hy
  rw [S.rot_preserves_r _ _ hx, S.normalRay_radius hq hr,
    S.normalProjection_rot_normalRay hg s hq hr] at h
  exact h.symm

end HorizonShell4

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- On a normal ray remaining in the chart source, the inverse chart
is the actual affine normal ray. -/
lemma inverse_on_normalRay {q : E4} (hq : q ∈ S.crossSection) {r : ℝ}
    (hr : |r| < S.r₀) (hx : S.normalRay r q ∈ c.coord.source) :
    c.coord.symm (Fin.cases r (fun a : Fin 3 => q (c.index.succAbove a))) =
      S.normalRay r q := by
  have h := c.coord.left_inv hx
  rw [c.fromNormal, S.normalCoordinates_normalRay c.index hq hr] at h
  exact h

/-- Actual spacetime chart transition induced by the stationary flow. -/
def helicalChartMap (d : NormalChart4 S) (Ω s : ℝ) (z : E) : E :=
  embed4 (z 0 + s) (d.coord (S.rotFlow (s * Ω) (c.coord.symm (proj4 z))))

/-- On an actual normal ray the helical chart map retains the true
radius and has angular part depending solely on the rotated base. -/
theorem helicalChartMap_normalRay (d : NormalChart4 S) {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s v : ℝ)
    {q : E4} (hq : q ∈ S.crossSection) {r : ℝ} (hr : |r| < S.r₀)
    (hx : S.normalRay r q ∈ c.coord.source) :
    c.helicalChartMap d Ω s
      (embed4 v (Fin.cases r (fun a : Fin 3 => q (c.index.succAbove a)))) =
    embed4 (v + s) (Fin.cases r
      (fun a : Fin 3 => S.rotFlow (s * Ω) q (d.index.succAbove a))) := by
  have hq' : S.rotFlow (s * Ω) q ∈ S.crossSection :=
    ⟨S.rot_mapsTo _ hq.1, (S.rot_preserves_r _ q hq.1).trans hq.2⟩
  simp only [helicalChartMap, embed4_zero_coord, proj4_embed4,
    c.inverse_on_normalRay hq hr hx, S.rotFlow_normalRay hg s hq hr,
    d.fromNormal, S.normalCoordinates_normalRay d.index hq' hr]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
