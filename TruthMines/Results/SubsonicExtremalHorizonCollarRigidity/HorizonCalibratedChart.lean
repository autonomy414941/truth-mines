/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonLapseComparison

/-!
# The original horizon calibration in the actual normal chart

The near-horizon coefficients in the subsonic estimate are those of
the actual affine Gaussian-null metric. The varying angular chart
frame contributes no extra radial twist: its radial derivative is
tangent to the eikonal level set, by symmetry of the inverse chart's
second derivatives and differentiation of the actual unit-normal
identity.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma inverse_partial_component {z : E} (hz : z ∈ c.spacetimeDomain) (a i : I) :
    D a (fun x => c.spacetimeInverse x i) z =
      fderiv ℝ c.spacetimeInverse z (e a) i :=
  c.jacobian_spacetimeInverse hz i a

/-- The first radial derivative of an angular coordinate vector,
pulled back to the ambient collar, is tangent to the actual section.
This follows from the eikonal equation, not from a frozen
orthonormal-frame assumption. -/
theorem inverse_angularFrame_radial_tangent {z : E} (hz : z ∈ c.spacetimeDomain) (a : Fin 3) :
    ∃ w : E4,
      (fun i : I => D 1 (fun y => fderiv ℝ c.spacetimeInverse y (e (angularIndex a)) i) z) =
        embed4 0 w ∧ dot4 (S.gradR (proj4 (c.spacetimeInverse z))) w = 0 := by
  let A := angularIndex a
  let V := fun y : E => fderiv ℝ c.spacetimeInverse y (e A)
  let N := S.radialDir ∘ c.spacetimeInverse
  let dN := fun i : I => D A (fun y => N y i) z
  have hN : ContDiffOn ℝ ∞ N c.spacetimeDomain :=
    (S.radialDir_contDiffOn S.r₀).comp c.spacetimeInverse_smooth c.spacetimeInverse_mapsTo
  have hΦ (i : I) : ContDiffOn ℝ ∞ (fun y => c.spacetimeInverse y i) c.spacetimeDomain :=
    (contDiffOn_pi.mp c.spacetimeInverse_smooth) i
  have he (i : I) : D 1 (fun y => V y i) z = dN i := by
    have hV : (fun y => V y i) =ᶠ[𝓝 z] D A (fun y => c.spacetimeInverse y i) := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact (c.inverse_partial_component hy A i).symm
    have hN' : D 1 (fun y => c.spacetimeInverse y i) =ᶠ[𝓝 z] (fun y => N y i) := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact (c.inverse_partial_component hy 1 i).trans
        (congrFun (c.spacetimeInverse_fderiv_radial hy) i)
    rw [D_congr_nhds hV, D_commute c.spacetimeDomain_open (hΦ i) hz 1 A,
      D_congr_nhds hN']
  have hd0 : dN 0 = 0 := D_const_on_open c.spacetimeDomain_open (fun _ _ => rfl) hz A
  have hn (x : E) (hx : x ∈ c.spacetimeDomain) :
      (∑ i : I4, N x i.succ * N x i.succ) = 1 :=
    S.eikonal (proj4 (c.spacetimeInverse x)) (c.spacetimeInverse_mapsTo hx).1
  have hnd (i : I4) : DifferentiableAt ℝ (fun y => N y i.succ) z :=
    (((contDiffOn_pi.mp hN) i.succ).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hn0 : D A (fun x => ∑ i : I4, N x i.succ * N x i.succ) z = 0 :=
    D_const_on_open c.spacetimeDomain_open hn hz A
  change Coordinate.partialAlong e A (fun x => ∑ i : I4, N x i.succ * N x i.succ) z = 0 at hn0
  rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hnd i).fun_mul (hnd i))] at hn0
  simp_rw [Coordinate.partialAlong_mul e (hnd _) (hnd _)] at hn0
  change (∑ i : I4, (dN i.succ * N z i.succ + N z i.succ * dN i.succ)) = 0 at hn0
  have hdot : dot4 (S.gradR (proj4 (c.spacetimeInverse z))) (proj4 dN) = 0 := by
    change (∑ i : I4, N z i.succ * dN i.succ) = 0
    rw [Finset.sum_add_distrib] at hn0
    have h : (∑ i : I4, dN i.succ * N z i.succ) = ∑ i : I4, N z i.succ * dN i.succ :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h] at hn0
    linarith
  refine ⟨proj4 dN, ?_, hdot⟩
  have hh : dN = embed4 0 (proj4 dN) := by rw [← hd0, embed4_proj4]
  exact (funext he).trans hh

/-- The chart twist is the literal native twist on the corresponding
tangent vector; no derivative of the moving chart frame survives
the horizon orthogonality identity. -/
theorem horizon_chart_twist_native {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain)
    (hr : z 1 = 0) (a : Fin 3) :
    let w := proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
    c.horizonTwist g a z =
      S.radialDeriv (fun y => form (g y) (e 0) (embed4 0 w)) (c.spacetimeInverse z) := by
  let A := angularIndex a
  let V := fun y : E => fderiv ℝ c.spacetimeInverse y (e A)
  let G := fun i : I => fun y : E => g (c.spacetimeInverse y) 0 i
  let w := proj4 (V z)
  let F := fun y : E => form (g y) (e 0) (embed4 0 w)
  let dV := fun i : I => D 1 (fun y => V y i) z
  obtain ⟨u, hu, _, _⟩ := c.inverse_fderiv_angular hz (e A)
    (by simp [A, e, angularIndex]) (by fin_cases a <;> simp [A, e, angularIndex])
  have hw : V z = embed4 0 w := by
    change fderiv ℝ c.spacetimeInverse z (e A) = embed4 0 w
    have he : w = u := by simp [w, V, hu]
    rw [he, hu]
  obtain ⟨dw, hdw, htdw⟩ := c.inverse_angularFrame_radial_tangent hz a
  have hD : dV = embed4 0 dw := hdw
  have hzero : (∑ i : I, G i z * dV i) = 0 := by
    change (∑ i : I, g (c.spacetimeInverse z) 0 i * dV i) = 0
    rw [← form_time_eq_sum, hD]
    exact hg.horizon_orthog _ (c.inverse_horizon hz hr) dw htdw
  have hG (i : I) : DifferentiableAt ℝ (G i) z :=
    (((hg.smooth 0 i).comp c.spacetimeInverse_smooth c.spacetimeInverse_mapsTo).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hV : ContDiffOn ℝ ∞ V c.spacetimeDomain :=
    (c.spacetimeInverse_smooth.fderiv_of_isOpen c.spacetimeDomain_open (by simp)).clm_apply contDiffOn_const
  have hVd (i : I) : DifferentiableAt ℝ (fun y => V y i) z :=
    (((contDiffOn_pi.mp hV) i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => c.metric g y 0 A) =ᶠ[𝓝 z] fun y => ∑ i : I, G i y * V y i := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    unfold metric G V
    rw [c.spacetimeInverse_fderiv_time hy, form_time_eq_sum]
  have hF : ContDiffOn ℝ ∞ F (S.collar S.r₀) := by
    simp only [F, form_time_eq_sum]
    exact ContDiffOn.sum fun i _ => (hg.smooth 0 i).mul contDiffOn_const
  have hfixed : F ∘ c.spacetimeInverse = fun y => ∑ i : I, G i y * V z i := by
    funext y
    simp only [F, form_time_eq_sum, G, Function.comp_apply, hw]
  change D 1 (fun y => c.metric g y 0 A) z = S.radialDeriv F (c.spacetimeInverse z)
  rw [D_congr_nhds he, ← c.radial_deriv_composed hF hz, hfixed]
  change Coordinate.partialAlong e 1 (fun y => ∑ i : I, G i y * V y i) z =
    Coordinate.partialAlong e 1 (fun y => ∑ i : I, G i y * V z i) z
  rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hG i).fun_mul (hVd i)),
    Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hG i).fun_mul (differentiableAt_const _))]
  simp_rw [Coordinate.partialAlong_mul e (hG _) (hVd _),
    Coordinate.partialAlong_mul e (hG _) (differentiableAt_const _), Coordinate.partialAlong_const,
    mul_zero, add_zero]
  change (∑ i : I, (D 1 (G i) z * V z i + G i z * dV i)) =
    ∑ i : I, D 1 (G i) z * V z i
  rw [Finset.sum_add_distrib, hzero, add_zero]

/-- Literal initial angular/radial calibration in the derived chart,
at generator time zero. The scalar lapse calibration uses the
already established second-radial derivative comparison of the
actual coordinate transformation. -/
theorem horizon_chart_calibration {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (hr : z 1 = 0) (ht : z 0 = 0) (a : Fin 3) :
    let q := c.coord.symm (proj4 z)
    let w := proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
    c.horizonTwist g a z =
      (sectionForm g q (k q) w - ∑ j : I4, w j * D4 j Γ q) / Γ q ∧
      (1 / 2 : ℝ) * D 1 (D 1 (fun y => c.metric g y 0 0)) z =
        (sectionForm g q (k q) (k q) - Γ q) / Γ q ^ 2 := by
  let q := c.coord.symm (proj4 z)
  let w := proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
  have hq : q ∈ S.crossSection := ⟨c.inverse_mem_shell hz, (c.inverse_radius hz).trans hr⟩
  have hx : c.spacetimeInverse z = embed4 0 q := by simp [spacetimeInverse, ht, q]
  obtain ⟨u, hu, htu, _⟩ := c.inverse_fderiv_angular hz (e (angularIndex a))
    (by simp [e, angularIndex]) (by fin_cases a <;> simp [e, angularIndex])
  have hwu : w = u := by simp [w, hu]
  have hw : dot4 (S.gradR q) w = 0 := by
    rw [hwu]
    simpa only [hx, proj4_embed4] using htu
  refine ⟨?_, ?_⟩
  · rw [c.horizon_chart_twist_native hg.toGaussianNullVacuumData4 hz hr a, hx]
    exact hg.twist_calibration q hq w hw
  · rw [c.radial_lapse_second_deriv hg.toGaussianNullVacuumData4 hz, hx]
    exact hg.lapse_calibration q hq

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
