module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Data.AreaGeometry
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
import Mathlib.Tactic

/-! # Area-metric potential and curvature identities at arbitrary rotation -/
@[expose] public noncomputable section
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

theorem areaScale_eq (F : Fields) {p : OrbitPlane} (hV : 0 < F.axial p) :
    areaScale F p = Real.exp (2*F.conformal p) * (F.axial p)^2 := by
  unfold areaScale Routhian.VacuumFields.k Routhian.logArea
  rw [mul_add,Real.exp_add,show (2:ℝ)*Real.log (F.axial p) =
    Real.log ((F.axial p)^2) by rw [Real.log_pow]; norm_num,Real.exp_log (sq_pos_of_pos hV)]

theorem completionDensity_sq (F : Fields) {p : OrbitPlane} (h : 0<F.axial p) :
    completionDensity F p ^ 2=areaScale F p := by
  rw [areaScale_eq F h, two_mul, Real.exp_add]
  unfold completionDensity
  ring

/-- The cyclic radius obeys the actual scalar equation of the warped
circle direction. It is not assumed to be a harmonic coordinate. -/
theorem radius_areaLap {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p ∈ Ω) :
    areaLap μ F (orbitRadius F) p = -2*Λ*orbitRadius F p / (F.axial p)^2 := by
  obtain ⟨hU,hV⟩ := hF.positive p hp
  have H := conformal_areaEigen_of_eqV_eqU μ Λ
    (a:=F.conformal) (Y:=F.twist) (hF.Ureg.contDiffAt (hΩ.mem_nhds hp))
    (hF.Vreg.contDiffAt (hΩ.mem_nhds hp)) hU.ne' hV.ne'
  rw [hF.equationV p hp,hF.equationU p hp] at H
  unfold areaLap orbitRadius
  rw [areaScale_eq F hV]
  field_simp [hV.ne',(Real.exp_pos (2*F.conformal p)).ne']
  linarith only [H]

/-- Exact curvature identity on the two-dimensional quotient, stronger
than its nonnegative-curvature corollary. It uses the actual reduced
Einstein equations and makes no assumption on spin. -/
theorem area_gaussian_eq {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p ∈ Ω) :
    gaussianCurvature μ F p = energy μ F p / 2 + Λ / (F.axial p)^2 := by
  obtain ⟨hU,hV⟩ := hF.positive p hp
  have H := conformal_routhian_u_free_pde μ Λ (U:=F.lapse) (Y:=F.twist)
    (hF.Vreg.contDiffAt (hΩ.mem_nhds hp)) (hF.Areg.contDiffAt (hΩ.mem_nhds hp)) hU.ne' hV
  dsimp only at H
  rw [hF.equationA p hp,hF.equationV p hp] at H
  have idexp : 2*(F.conformal p+Real.log (F.axial p))-2*Real.log (F.axial p) =
      2*F.conformal p := by ring
  rw [idexp] at H
  change 2*conformalLaplacian μ F.k p + 2*Λ*Real.exp (2*F.conformal p) +
    1/2*(conformalDot μ (Routhian.logAxial F.axial) (Routhian.logAxial F.axial) p +
      Real.exp (-(2*Routhian.logAxial F.axial p))*conformalDot μ F.twist F.twist p) = _ at H
  unfold gaussianCurvature areaLap energy
  rw [areaScale_eq F hV]
  field_simp [hV.ne',(Real.exp_pos (2*F.conformal p)).ne']
  linarith only [H]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
