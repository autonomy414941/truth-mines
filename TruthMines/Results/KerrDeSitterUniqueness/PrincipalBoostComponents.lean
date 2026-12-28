module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedConformalGauss
public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalBoostAlgebra
import Mathlib.Tactic

/-! # Exact real components of the actual Type-D boost connection -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

def logUX (p:OrbitPlane):ℝ:=S.μ⁻¹*dxConformal S.U p/S.U p
def logUY (p:OrbitPlane):ℝ:=dyConformal S.U p/S.U p
def logVX (p:OrbitPlane):ℝ:=S.μ⁻¹*dxConformal S.V p/S.V p
def logVY (p:OrbitPlane):ℝ:=dyConformal S.V p/S.V p
def scaleX (p:OrbitPlane):ℝ:=S.μ⁻¹*dxConformal S.a p
def scaleY (p:OrbitPlane):ℝ:=dyConformal S.a p
def twistRX (p:OrbitPlane):ℝ:=S.μ⁻¹*dxConformal P.Y p/S.V p^2
def twistRY (p:OrbitPlane):ℝ:=dyConformal P.Y p/S.V p^2
def boostRX (p:OrbitPlane):ℝ:=S.μ⁻¹*dxConformal P.lam p/2
def boostRY (p:OrbitPlane):ℝ:=dyConformal P.lam p/2
def ep (p:OrbitPlane):ℝ:=Real.exp (P.lam p/2)
def em (p:OrbitPlane):ℝ:=Real.exp (-P.lam p/2)

theorem boost_exp_product (p:OrbitPlane):ep S P p*em S P p=1:=by
  unfold ep em
  rw [←Real.exp_add]
  rw [show P.lam p/2+ -P.lam p/2=0 by ring,Real.exp_zero]

private theorem exp_pos_sq (p:OrbitPlane):Real.exp (P.lam p)=(ep S P p)^2:=by
  unfold ep
  rw [pow_two,←Real.exp_add]
  congr 1
  ring
private theorem exp_neg_sq (p:OrbitPlane):Real.exp (-P.lam p)=(em S P p)^2:=by
  unfold em
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

theorem L_components (p:OrbitPlane):
    (L S p).re=(logUX S p+logVX S p)/2∧
    (L S p).im= -(logUY S p+logVY S p)/2:=by
  unfold L wirtingerAreaGrad logUX logUY logVX logVY
  rw [dzConformal_ofReal,dzConformal_ofReal]
  simp only [←Complex.ofReal_inv,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  constructor <;> ring

theorem Sz_components (p:OrbitPlane):
    (Sz S p).re=(logVX S p-logUX S p)/2∧
    (Sz S p).im= -(logVY S p-logUY S p)/2:=by
  unfold Sz wirtingerRatioGrad logUX logUY logVX logVY
  rw [dzConformal_ofReal,dzConformal_ofReal]
  simp only [←Complex.ofReal_inv,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  constructor <;> ring

theorem jz_components (p:OrbitPlane):
    (jz S P p).re=twistRX S P p/2 ∧ (jz S P p).im= -twistRY S P p/2:=by
  unfold jz wirtingerTwist twistRX twistRY
  rw [dzConformal_ofReal,←Complex.ofReal_pow]
  simp only [←Complex.ofReal_inv,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  constructor <;> ring

theorem beta_components (p:OrbitPlane):
    (β S P p).re=boostRX S P p+twistRY S P p/2 ∧
    (β S P p).im= -boostRY S P p+twistRX S P p/2:=by
  obtain ⟨jr,ji⟩:=jz_components S P p
  unfold β coulombBoostDrift
  rw [dzConformal_ofReal]
  simp only [←Complex.ofReal_inv,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im]
  unfold boostRX boostRY
  constructor <;> (rw [jr,ji] <;> ring)

theorem shear_components_real (p:OrbitPlane):
    (A S P p).re=(em S P p)^2*(logVX S p-logUX S p+twistRY S P p)/2∧
    (A S P p).im=(em S P p)^2*(logUY S p-logVY S p+twistRX S P p)/2∧
    (C S P p).re=(ep S P p)^2*(logVX S p-logUX S p-twistRY S P p)/2∧
    (C S P p).im=(ep S P p)^2*(logVY S p-logUY S p+twistRX S P p)/2:=by
  obtain ⟨sr,si⟩:=Sz_components S p
  obtain ⟨jr,ji⟩:=jz_components S P p
  unfold A C coulombShearA coulombShearC
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im]
  rw [sr,si,jr,ji,exp_pos_sq S P p,exp_neg_sq S P p]
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
