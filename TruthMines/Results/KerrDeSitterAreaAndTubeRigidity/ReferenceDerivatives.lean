module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BackgroundRiccati
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentIdentity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Differentiating the separated Boyer–Lindquist coefficients -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

theorem dAngular (l a u : ℝ) :
    HasDerivAt (Background.angular l a) (angularSlope l a u) u := by
  unfold Background.angular angularSlope
  convert (Gauge.polar_b u).mul ((((hasDerivAt_id u).pow 2).const_mul (l*a^2)).const_add 1) using 1 <;>
    first | rfl | (funext t; rfl) | (simp; ring)

theorem dAngularSlope (l a u : ℝ) :
    HasDerivAt (angularSlope l a) (angularSecond l a u) u := by
  unfold angularSlope angularSecond
  convert ((hasDerivAt_id u).const_mul (-2)).mul
    ((((((hasDerivAt_id u).pow 2).const_mul 2).sub_const 1).const_mul (l*a^2)).const_add 1) using 1 <;>
    first | rfl | (funext t; rfl) | (simp; ring)

theorem dRadialSlope (l M a r : ℝ) :
    HasDerivAt (Radial.slope l M a) (radialSecond l a r) r := by
  unfold Radial.slope radialSecond
  convert ((((hasDerivAt_id r).const_mul 2).mul ((((hasDerivAt_id r).pow 2).const_mul l).const_sub 1)).sub
    (((hasDerivAt_id r).const_mul (2*l)).mul (((hasDerivAt_id r).pow 2).add_const (a^2)))).sub_const (2*M) using 1 <;>
    simp <;> ring

/-- Differentiation along a separated isothermal line. This computes
the derivatives of the square root and logarithmic slope from the actual
single-variable potential and its first two derivatives. -/
theorem rootLine {f D γ : ℝ→ℝ} {E k t e : ℝ}
    (hk : 0<k) (square : k^2=f (γ t)) (hγ : HasDerivAt γ (e*k) t)
    (df : HasDerivAt f (D (γ t)) (γ t)) (dD : HasDerivAt D E (γ t)) :
    let x:=D (γ t)/(4*k)
    HasDerivAt (fun s=>Real.sqrt (f (γ s))) (e*D (γ t)/2) t ∧
    HasDerivAt (fun s=>D (γ s)/(4*Real.sqrt (f (γ s)))) (e*(E/4-2*x^2)) t := by
  have h0 : 0<f (γ t) := square ▸ sq_pos_of_pos hk
  have root : Real.sqrt (f (γ t))=k := by rw [←square,Real.sqrt_sq hk.le]
  have sq := (Real.hasDerivAt_sqrt h0.ne').comp t (df.comp t hγ)
  have h : HasDerivAt (fun s=>Real.sqrt (f (γ s))) (e*D (γ t)/2) t := by
    apply sq.congr_deriv
    rw [root]
    field_simp [hk.ne']
  refine ⟨h,?_⟩
  have q:=(dD.comp t hγ).div (h.const_mul 4) (show 4*Real.sqrt (f (γ t))≠0 by rw [root]; positivity)
  apply q.congr_deriv
  simp only [Function.comp_apply,root]
  field_simp [hk.ne'];ring

abbrev reField (f : ℝ→ℝ) (z : ℂ) : ℂ := f z.re
abbrev imField (f : ℝ→ℝ) (z : ℂ) : ℂ := f z.im

theorem radial_d {f : ℝ→ℝ} {z : ℂ} {x : ℝ} (h : HasDerivAt f x z.re) (s : ℂ) :
    DifferentiableAt ℝ (reField f) z ∧ d s (reField f) z=(x:ℂ)/2 := by
  have e:=Complex.ofRealCLM.hasFDerivAt.comp z (h.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  change HasFDerivAt (reField f) _ z at e
  refine ⟨e.differentiableAt,?_⟩
  simp [d,e.fderiv,smul_eq_mul]

theorem angular_d {f : ℝ→ℝ} {z : ℂ} {x : ℝ} (h : HasDerivAt f x z.im) (s : ℂ) :
    DifferentiableAt ℝ (imField f) z ∧ d s (imField f) z=s*x/2 := by
  have e:=Complex.ofRealCLM.hasFDerivAt.comp z (h.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt)
  change HasFDerivAt (imField f) _ z at e
  refine ⟨e.differentiableAt,?_⟩
  simp [d,e.fderiv,smul_eq_mul]

theorem div_d {n Z : ℂ→ℂ} {z : ℂ} (s : ℂ)
    (hn : DifferentiableAt ℝ n z) (hZ : DifferentiableAt ℝ Z z) (ne : Z z≠0) :
    d s (fun u=>n u/Z u) z=d s n z/Z z-(n z/Z z)*(d s Z z/Z z) := by
  let F:= fun u=>n u/Z u
  have hInv : DifferentiableAt ℝ (fun x=> (Z x)⁻¹) z :=
    ((hasDerivAt_inv ne).differentiableAt.restrictScalars ℝ).comp z hZ
  have hF : DifferentiableAt ℝ F z := by
    dsimp only [F]; simp only [div_eq_mul_inv];exact hn.mul hInv
  have eq : (fun u=>F u*Z u)=ᶠ[nhds z] n := by
    filter_upwards [hZ.continuousAt.eventually_ne ne] with y hy
    exact div_mul_cancel₀ _ hy
  have e : d s (fun u=>F u*Z u) z=d s n z := by unfold d;rw [eq.fderiv_eq]
  rw [d_mul s hF hZ] at e
  change d s F z=_
  field_simp [ne] at ⊢
  dsimp only [F] at e
  field_simp [ne] at e
  first | exact e | (linear_combination e)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
