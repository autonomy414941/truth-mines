module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonLapse
import Mathlib.Tactic

/-! # The lapse in the two-horizon comparison

The reduced fields satisfy the four vacuum equations on the same conformal
rectangle. Pointwise normalized horizon area densities and matched axial
rod data determine the Ernst potentials and the conformal factor. The
only remaining freedom in the lapse is a constant choice of time unit.
Corner controls below are on the physical fields, not on their quotient.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

abbrev VacuumFields.radius (F : VacuumFields) (p : OrbitPlane) := F.lapse p * F.axial p

/-- Elliptic Dirichlet data on the unquotiented physical determinant radius.
The pointwise linear decay can equivalently be verified side by side. -/
structure RadiusCollar (a b c d M : ℝ) (F : VacuumFields) : Prop where
  vanish : ∀ p ∈ Ioo a b ×ˢ Ioo c d, |F.radius p| ≤ M * rodDistance a b c d p
  derivative_bound : ∀ p ∈ Ioo a b ×ˢ Ioo c d, ∀ i : Fin 2,
    |directional (directions i) F.radius p| ≤ M

private theorem radius_equation {a b c d μ Λ : ℝ} {F : VacuumFields}
    (h : F.Solves μ Λ (Ioo a b ×ˢ Ioo c d)) {p : OrbitPlane} (ip : p ∈ Ioo a b ×ˢ Ioo c d) :
    conformalLaplacian μ F.radius p + 2 * Λ * Real.exp (2 * F.conformal p) * F.radius p = 0 := by
  have nh := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ip
  have hx := conformal_areaEigen_of_eqV_eqU μ Λ (a:=F.conformal) (Y:=F.twist)
    (h.Ureg.contDiffAt nh) (h.Vreg.contDiffAt nh) (h.positive p ip).1.ne' (h.positive p ip).2.ne'
  rw [h.equationV p ip, h.equationU p ip] at hx
  simpa only [mul_zero, zero_add] using hx.symm

/-- Equality of axial and twist potentials, conformal factors, and the lapse
up to a single positive constant on the entire open exterior rectangle.
Both endpoints are solutions; no linearized flux or lapse ratio is input. -/
theorem clock_of_equal_fields {μ Λ a b c d M : ℝ}
    (hm : μ ≠ 0) (hx : a < b) (hy : c < d)
    {F G : VacuumFields}
    (hF : F.Solves μ Λ (Ioo a b ×ˢ Ioo c d)) (hG : G.Solves μ Λ (Ioo a b ×ˢ Ioo c d))
    (e : ∀ p ∈ Ioo a b ×ˢ Ioo c d,
      G.axial p=F.axial p ∧ G.twist p=F.twist p ∧ G.conformal p=F.conformal p)
    (cf : RadiusCollar a b c d M F) (cg : RadiusCollar a b c d M G) :
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ Ioo a b ×ˢ Ioo c d,
      G.axial p = F.axial p ∧ G.twist p = F.twist p ∧ G.conformal p = F.conformal p ∧
      G.lapse p = s * F.lapse p := by
  let Q := fun p => 2 * Λ * Real.exp (2 * F.conformal p)
  have eqs (p) (ip : p ∈ Ioo a b ×ˢ Ioo c d) :
      conformalLaplacian μ G.radius p + Q p * G.radius p = 0 ∧
      conformalLaplacian μ F.radius p + Q p * F.radius p = 0 := by
    have g := radius_equation hG ip
    rw [(e p ip).2.2] at g
    exact ⟨g, radius_equation hF ip⟩
  obtain ⟨s, hs, hscale⟩ := determinant_radii_proportional (M:=M)
    (f:=G.radius) (g:=F.radius) (Q:=Q) hx hy hm
    (hG.Ureg.mul hG.Vreg) (hF.Ureg.mul hF.Vreg)
    (fun p ip => ⟨mul_pos (hG.positive p ip).1 (hG.positive p ip).2,
      mul_pos (hF.positive p ip).1 (hF.positive p ip).2⟩) eqs
    (fun p ip i => ⟨cg.vanish p ip, cf.vanish p ip, cg.derivative_bound p ip i,
      cf.derivative_bound p ip i⟩)
  refine ⟨s, hs, fun p ip => ⟨(e p ip).1,(e p ip).2.1,(e p ip).2.2,?_⟩⟩
  have h := hscale p ip
  change G.lapse p * G.axial p = s * (F.lapse p * F.axial p) at h
  rw [(e p ip).1, ← mul_assoc] at h
  exact mul_right_cancel₀ (hF.positive p ip).2.ne' h

theorem normalized_horizon_rigidity {μ Λ a b c d M : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hM : 0 ≤ M)
    {F G : VacuumFields} {u W : ℝ → OrbitPlane → ℝ}
    (hF : F.Solves μ Λ (Ioo a b ×ˢ Ioo c d)) (hG : G.Solves μ Λ (Ioo a b ×ˢ Ioo c d))
    (geo : PlaneGeodesic u W a b c d)
    (u0 : u 0 = logAxial F.axial) (u1 : u 1 = logAxial G.axial)
    (w0 : W 0 = F.twist) (w1 : W 1 = G.twist)
    (du : ContDiffOn ℝ 1 (speed u 0) (Ioo a b ×ˢ Ioo c d))
    (dw : ContDiffOn ℝ 1 (speed W 0) (Ioo a b ×ˢ Ioo c d))
    (rods : MatchedRods a b c d M F G u W)
    (cf : RadiusCollar a b c d M F) (cg : RadiusCollar a b c d M G) :
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ Ioo a b ×ˢ Ioo c d,
      G.axial p = F.axial p ∧ G.twist p = F.twist p ∧ G.conformal p = F.conformal p ∧
      G.lapse p = s * F.lapse p := by
  have e := horizon_equality hm hl hx hy hM hF hG geo u0 u1 w0 w1 du dw rods
  exact clock_of_equal_fields hm hx hy hF hG e cf cg

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
