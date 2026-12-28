module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Exact regular scalar Einstein equations on a nondegenerate horizon

The singular lapse derivative is regularized with the true smooth sine
factors. Its limiting contribution is the second normal derivative,
not zero. This is the needed boundary calculation for the Weyl moments. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

structure SinNormalDerivative (f:OrbitPlane→ℝ) where
  B:OrbitPlane→ℝ
  smooth:ContDiff ℝ ∞ B
  factor:∀p,orbD 0 f p=Real.sin p.1*B p

variable (S:Space)

theorem axial_sine_derivative : Nonempty (SinNormalDerivative S.V) :=by
  obtain ⟨B,hB,eq⟩:=smooth_divideX (orbD_smooth (V_smooth S) 0)
    (fun p hp=>by
      have f:orbD 0 S.V p=Real.sin p.2*orbD 0 S.v₀ p:=by
        have s:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=Real.contDiff_sin.comp contDiff_snd
        have e:orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0:=
          (sliceX_hasDeriv s p.1 p.2).unique (hasDerivAt_const p.1 (Real.sin p.2))
        change orbD 0 (fun q=>Real.sin q.2*S.v₀ q) p=_
        rw [orbD_mul s S.v₀_smooth,e,zero_mul,zero_add]
      rw [f,reflected_derivativeX_zero S.v₀_smooth S.v₀_reflected hp,mul_zero])
  exact ⟨⟨B,hB,eq⟩⟩

theorem twist_sine_derivative (T:GlobalTwist S):Nonempty (SinNormalDerivative T.Y):=by
  obtain ⟨B,hB,eq⟩:=smooth_divideX (orbD_smooth T.smooth 0)
    (fun p hp=>by rw [T.dx];simp [twistX,hp])
  exact ⟨⟨B,hB,eq⟩⟩

variable {f:OrbitPlane→ℝ}(B:SinNormalDerivative f)

def lapseCross (p:OrbitPlane):ℝ:=
  S.μ⁻¹^2*(Real.cos p.1+Real.sin p.1*orbD 0 S.u₀ p/S.u₀ p)*B.B p+
    (orbD 1 S.u₀ p/S.u₀ p)*orbD 1 f p

theorem lapseCross_smooth (hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (lapseCross S B):=
  ((contDiff_const.mul
    ((Real.contDiff_cos.comp contDiff_fst).add
      ((((Real.contDiff_sin.comp contDiff_fst).mul (orbD_smooth S.u₀_smooth 0)).div
        S.u₀_smooth (fun p=>(uProfile_pos S p).ne'))))).mul B.smooth).add
    (((orbD_smooth S.u₀_smooth 1).div S.u₀_smooth (fun p=>(uProfile_pos S p).ne')).mul
      (orbD_smooth hf 1))

theorem lapseCross_interior (p:OrbitPlane)(hp:p∈Exterior):
    lapseCross S B p=dot S.μ S.U f p/S.U p:=by
  unfold lapseCross dot
  rw [U_dx,U_dy,B.factor]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  field_simp [(uProfile_pos S p).ne',(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne']

theorem normal_second (p:OrbitPlane)(hs:Real.sin p.1=0):
    orbDD 0 0 f p=Real.cos p.1*B.B p:=by
  have e:orbD 0 f=fun q=>Real.sin q.1*B.B q:=funext B.factor
  change orbD 0 (orbD 0 f) p=_
  rw [e]
  have s:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.1):=Real.contDiff_sin.comp contDiff_fst
  have h:orbD 0 (fun p:OrbitPlane=>Real.sin p.1) p=Real.cos p.1:=
    (sliceX_hasDeriv s p.1 p.2).unique (Real.hasDerivAt_sin p.1)
  rw [orbD_mul s B.smooth,h,hs,zero_mul,add_zero]

theorem lapseCross_horizon {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    lapseCross S B (x,y)=S.μ⁻¹^2*orbDD 0 0 f (x,y)+orbD 1 S.a (x,y)*orbD 1 f (x,y):=by
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  unfold lapseCross
  rw [normal_second B _ sx,horizon_uProfile_deriv S hx hy]
  dsimp only
  rw [sx]
  field_simp [(uProfile_pos S (x,y)).ne']
  ring

theorem twist_equation_expanded (T:GlobalTwist S)(p:OrbitPlane)(hp:p∈Exterior):
    lap S.μ T.Y p+dot S.μ S.U T.Y p/S.U p-3*dot S.μ S.V T.Y p/S.V p=0:=by
  have e:=scalar_Y S T hp
  have u0: S.U p≠0:=(U_pos S hp).ne'
  have v0: S.V p≠0:=(V_pos S hp).ne'
  have U: DifferentiableAt ℝ S.U p:=(U_smooth S).differentiable (by simp) p
  have V3:DifferentiableAt ℝ (fun p=>S.V p^3) p:=((V_smooth S).pow 3).differentiable (by simp) p
  have W: DifferentiableAt ℝ (fun p=>S.U p/S.V p^3) p:=by
    simp only [div_eq_mul_inv]
    exact U.mul ((hasDerivAt_inv (pow_ne_zero 3 v0)).differentiableAt.comp p V3)
  change S.μ⁻¹^2*orbD 0 (fun q=>S.U q/S.V q^3*orbD 0 T.Y q) p+
    orbD 1 (fun q=>S.U q/S.V q^3*orbD 1 T.Y q) p=0 at e
  rw [orbD_mul_at W ((orbD_smooth T.smooth 0).differentiable (by simp) p),
    orbD_mul_at W ((orbD_smooth T.smooth 1).differentiable (by simp) p),
    orbD_div_at U V3 (pow_ne_zero _ v0),orbD_div_at U V3 (pow_ne_zero _ v0),
    orbD_pow (V_smooth S) 3,orbD_pow (V_smooth S) 3] at e
  norm_num at e
  unfold lap dot
  field_simp [u0,v0] at e ⊢
  linear_combination e

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
