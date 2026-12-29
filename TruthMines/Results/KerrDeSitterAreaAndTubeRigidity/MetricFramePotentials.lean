module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricCoordinateDifferentials
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The Kerr–de Sitter potentials in the principal Coulomb gauge -/
@[expose] public section
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge Radial FourCurrent BoyerLindquist

/-- The positivity needed by the square root and the logarithmic gauges.
These follow from position in the open exterior rather than from a choice
of complex branch or a condition on the curvature. -/
theorem exterior_signs {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    0<axial l M a r u ∧ 0<rho l M a r u ∧ 0<sig a r u := by
  have B:=sub_pos.mpr hu
  have S:=kdsSigma_pos (a:=a) (p:=(r,u)) hr
  have Xi:=kdsXi_pos (by positivity : 0≤3*l) a
  have Ga:=kdsMetricA_pos (by positivity : 0≤3*l) hM (a:=a) (p:=(r,u)) hr hu
  have W : 0<1+l*a^2*u^2:=by positivity
  refine ⟨?_,?_,S⟩
  · exact div_pos (mul_pos B Ga) (mul_pos (sq_pos_of_pos Xi) S)
  · exact div_pos (mul_pos (Real.sqrt_pos.mpr hd) (mul_pos (Real.sqrt_pos.mpr B) (Real.sqrt_pos.mpr W))) Xi

/-- Joint differentiability, needed for the pullback to the entire rectangle
(the mere existence of the two partial derivatives would not suffice). -/
structure SmoothPotentials (l M a r u : ℝ) : Prop where
  axial : DifferentiableAt ℝ (fun p : ℝ×ℝ=>Gauge.axial l M a p.1 p.2) (r,u)
  rho : DifferentiableAt ℝ (fun p : ℝ×ℝ=>Gauge.rho l M a p.1 p.2) (r,u)
  sig : DifferentiableAt ℝ (fun p : ℝ×ℝ=>Gauge.sig a p.1 p.2) (r,u)
  twist : DifferentiableAt ℝ (fun p : ℝ×ℝ=>Gauge.twist l M a p.1 p.2) (r,u)
  boost : DifferentiableAt ℝ (fun p : ℝ×ℝ=>Gauge.boost l M a p.1 p.2) (r,u)

theorem smooth_potentials {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) : SmoothPotentials l M a r u := by
  have sr:=exterior_signs hl hM hr hu hd
  have xi:=kdsXi_pos (by positivity : 0≤3*l) a
  have du:0<1+l*a^2*u^2:=by positivity
  have b:=sub_pos.mpr hu
  have fac:=factors hl hM hr hu hd
  have s : DifferentiableAt ℝ (fun p : ℝ×ℝ=>sig a p.1 p.2) (r,u) := by unfold sig kdsSigma; fun_prop
  have p : DifferentiableAt ℝ (fun p : ℝ×ℝ=>P l a p.1 p.2) (r,u) := by
    unfold P w; fun_prop (disch := first | exact du.ne' | positivity)
  have e : DifferentiableAt ℝ (fun p : ℝ×ℝ=>Gauge.E l M a p.1 p.2) (r,u) := by
    unfold Gauge.E v dr; unfold delta at hd ⊢; fun_prop (disch := first | exact b.ne' | exact hd.ne' | positivity)
  have g : DifferentiableAt ℝ (fun p : ℝ×ℝ=>G l M a p.1 p.2) (r,u) := by
    unfold G kdsMetricA kdsDeltaR kdsDeltaU kdsPolarB; fun_prop
  have den : (kdsXi (3*l) a)^2 * sig a r u≠0:=mul_ne_zero (pow_ne_zero 2 xi.ne') sr.2.2.ne'
  refine ⟨?_,?_,s,?_,?_⟩
  · change DifferentiableAt ℝ (fun p : ℝ×ℝ=>(1-p.2^2)*G l M a p.1 p.2/
      ((kdsXi (3*l) a)^2*sig a p.1 p.2)) (r,u)
    fun_prop (disch := first | exact den | assumption)
  · unfold rho v w dr; unfold delta at hd ⊢
    fun_prop (disch := first | exact hd.ne' | exact du.ne' | exact b.ne' | exact xi.ne' | positivity)
  · unfold twist kdsTwist kdsPolarB
    change DifferentiableAt ℝ (fun p : ℝ×ℝ=>(2*M*a*(p.2^3-3*p.2)*sig a p.1 p.2-
      2*M*a^3*p.2*(1-p.2^2)^2)/((kdsXi (3*l) a)^2*sig a p.1 p.2)) (r,u)
    fun_prop (disch := first | exact den | assumption)
  · unfold boost
    let P₀:=fun y : ℝ×ℝ=>P l a y.1 y.2
    let E₀:=fun y : ℝ×ℝ=>Gauge.E l M a y.1 y.2
    change DifferentiableAt ℝ (Real.log ∘ ((P₀-E₀)/(P₀+E₀))) (r,u)
    have s' : DifferentiableAt ℝ (P₀-E₀) (r,u):=p.sub e
    have t' : DifferentiableAt ℝ (P₀+E₀) (r,u):=p.add e
    have nz : (P₀+E₀) (r,u) ≠ 0:=fac.2.2.ne'
    have diff : DifferentiableAt ℝ ((P₀-E₀)/(P₀+E₀)) (r,u) := by
      simpa only [div_eq_mul_inv] using s'.mul (t'.inv nz)
    exact diff.log (div_ne_zero fac.2.1.ne' fac.2.2.ne')

theorem metric_logs {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    let X:=axial l M a r u; let D:=rho l M a r u
    Real.log ((D/Real.sqrt X)*Real.sqrt X)=Real.log D ∧
    Real.log (Real.sqrt X/(D/Real.sqrt X))=shape l M a r u := by
  have pos:=exterior_signs hl hM hr hu hd
  have root:=Real.sqrt_pos.mpr pos.1
  have eq : Real.sqrt (axial l M a r u)/(rho l M a r u/Real.sqrt (axial l M a r u)) =
    axial l M a r u/rho l M a r u := by
    rw [div_div_eq_mul_div,←sq,Real.sq_sqrt pos.1.le]
  exact ⟨by rw [div_mul_cancel₀ _ root.ne'],by rw [eq]; exact (shape_eq hl hM hr hu hd).symm⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
