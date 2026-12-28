/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldReferenceFlux
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldHyperbolicSupport
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldAxisLimits
public import TruthMines.Results.KerrDeSitterUniqueness.GlobalTwist
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.Tactic

/-! Actual normalized upper-half-plane coordinates for a slice.
The signed source uses the genuine globally smooth twist potential.
At either axis the singular quotient is removed by its true
vanishing jets, not an additional boundary hypothesis. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
open Hyperbolic
variable (S:Space)(C:RefClock)(T0:GlobalTwist S)(scale ε:ℝ)

def Z (x y:ℝ):ℝ:=(S.v₀ (x,y))^2/(scale*(refv C S.Λ y)^2)
def diff (x y:ℝ):ℝ:=ε*T0.Y (x,y)-scale*refY C S.Λ y
def Vnorm (x y:ℝ):ℝ:=diff S C T0 scale ε x y/(scale*(sin y*refv C S.Λ y)^2)
def Uvel (x y:ℝ):ℝ:=2*orbD 1 S.V (x,y)/S.V (x,y)
def Jvel (x y:ℝ):ℝ:=ε*orbD 1 T0.Y (x,y)/(S.V (x,y))^2

theorem Z_pos (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Icc 0 π):0<Z S C scale x y:=by
  unfold Z
  exact div_pos (sq_pos_of_pos (vProfile_pos S (x,y)))
    (mul_pos hs (sq_pos_of_pos (refv_pos C S.Λ S.Λ_pos hy)))
theorem Z_continuousAt (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Icc 0 π):ContinuousAt (Z S C scale x) y:=by
  have hv:Continuous (fun y=>S.v₀ (x,y)):=S.v₀_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact (hv.continuousAt.pow 2).div (continuousAt_const.mul
    ((refv_smooth C S.Λ S.Λ_pos).continuous.continuousAt.pow 2))
    (mul_ne_zero hs.ne' (pow_ne_zero 2 (refv_pos C S.Λ S.Λ_pos hy).ne'))

theorem diff_smooth (x:ℝ):ContDiff ℝ ∞ (diff S C T0 scale ε x):=
  (contDiff_const.mul (T0.smooth.comp (contDiff_const.prodMk contDiff_id))).sub
    (contDiff_const.mul (refY_smooth C S.Λ))

def diffFac (x y:ℝ):ℝ:=
    ε*(S.v₀ (x,y))^2*jY S (x,y)-
    scale*2*sqrt t*c C*(refv C S.Λ y)^2*
      ModelRealization.Polar.quotient C y*sqrt (ModelRealization.Polar.δ C y)/P (q C y)

theorem diffFac_smooth (x:ℝ):ContDiff ℝ ∞ (diffFac S C scale ε x):=by
  have v:ContDiff ℝ ∞ (fun y=>S.v₀ (x,y)):=S.v₀_smooth.comp (contDiff_const.prodMk contDiff_id)
  have j:ContDiff ℝ ∞ (fun y=>jY S (x,y)):=(jY_signed S).smooth.comp (contDiff_const.prodMk contDiff_id)
  have qs:=q_smooth C
  have r:=refv_smooth C S.Λ S.Λ_pos
  have sq:ContDiff ℝ ∞ (fun y=>sqrt (ModelRealization.Polar.δ C y)):=by
    have h:ContDiff ℝ ∞ (ModelRealization.Polar.δ C):=by
      rw [show ModelRealization.Polar.δ C=fun y=>1+B*(q C y)^2 from funext (delta_eq C)]
      fun_prop
    exact h.sqrt (fun y=>(ModelRealization.Polar.δ_pos C (by positivity [t_pos]) y).ne')
  have qt:=ModelRealization.Polar.quotient_smooth C (by positivity [t_pos])
  unfold diffFac
  apply ContDiff.sub (by fun_prop)
  apply ContDiff.div (by fun_prop)
  · unfold P;fun_prop
  · exact fun y=>(P_pos _).ne'

theorem diff_rate (x y:ℝ):HasDerivAt (diff S C T0 scale ε x)
    (sin y^3*diffFac S C scale ε x y) y:=by
  have d:=((sliceY_hasDeriv T0.smooth x y).const_mul ε).sub ((refY_rate C S.Λ y).const_mul scale)
  convert d using 1
  · rfl
  unfold diffFac
  rw [T0.dy,←refv_sq C S.Λ S.Λ_pos]
  unfold twistY refj W TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [ModelRealization.Polar.sine_factor C]
  ring

theorem diff_axis_jets (x a:ℝ)(ha:sin a=0):
    deriv (diff S C T0 scale ε x) a=0 ∧ deriv (deriv (diff S C T0 scale ε x)) a=0:=by
  have e:deriv (diff S C T0 scale ε x)=fun y=>sin y^3*diffFac S C scale ε x y:=
    funext (fun y=>(diff_rate S C T0 scale ε x y).deriv)
  constructor
  · rw [e]
    change sin a^3*diffFac S C scale ε x a=0
    rw [ha];norm_num
  · rw [e]
    have d:=((hasDerivAt_sin a).pow 3).mul
      (((diffFac_smooth S C scale ε x).differentiable (by simp) a).hasDerivAt)
    change HasDerivAt (fun y=>sin y^3*diffFac S C scale ε x y) _ a at d
    rw [d.deriv,ha]
    norm_num [Pi.pow_apply,ha]

theorem matched_axis_diff (x:ℝ)
    (hm:4*(ε*T0.J)=scale*sqrt t/S.Λ):
    diff S C T0 scale ε x 0=0 ∧ diff S C T0 scale ε x π=0:=by
  obtain ⟨a,b⟩:=refY_axes C S.Λ S.Λ_pos
  unfold diff
  rw [T0.axisLeft,T0.axisRight,a,b]
  constructor
  · linear_combination -hm
  · linear_combination hm

theorem Vnorm_continuousAt (hs:0<scale)(x:ℝ)
    (hm:4*(ε*T0.J)=scale*sqrt t/S.Λ){y:ℝ}(hy:y∈Icc 0 π):
    ContinuousAt (Vnorm S C T0 scale ε x) y:=by
  have hv:Continuous (refv C S.Λ):=(refv_smooth C S.Λ S.Λ_pos).continuous
  have f:=diff_smooth S C T0 scale ε x
  have zeros:=matched_axis_diff S C T0 scale ε x hm
  have divform : Vnorm S C T0 scale ε x = fun y=> (diff S C T0 scale ε x y/(sin y)^2)/(scale*(refv C S.Λ y)^2):=by
    funext y
    simp [Vnorm,div_eq_mul_inv,mul_inv_rev,mul_pow,mul_assoc,mul_comm,mul_left_comm]
  rw [divform]
  apply ContinuousAt.div _ (continuousAt_const.mul (hv.continuousAt.pow 2))
    (mul_ne_zero hs.ne' (pow_ne_zero 2 (refv_pos C S.Λ S.Λ_pos hy).ne'))
  rcases eq_or_lt_of_le hy.1 with e|e
  · subst y
    obtain ⟨d1,d2⟩:=diff_axis_jets S C T0 scale ε x 0 sin_zero
    exact zero_jet_sine_quotient (f.of_le (by simp)) zeros.1 d1 d2 sin_zero (by simp)
  rcases eq_or_lt_of_le hy.2 with e'|e'
  · subst y
    obtain ⟨d1,d2⟩:=diff_axis_jets S C T0 scale ε x π sin_pi
    exact zero_jet_sine_quotient (f.of_le (by simp)) zeros.2 d1 d2 sin_pi (by simp)
  exact f.continuous.continuousAt.div (Real.continuous_sin.continuousAt.pow 2)
    (pow_ne_zero 2 (sin_pos_of_pos_of_lt_pi e e').ne')

theorem Z_germ (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Ioo 0 π):
    Z S C scale x=ᶠ[𝓝 y] fun z=>S.V (x,z)^2/(scale*refH C S.Λ z):=by
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  unfold Z TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [←refv_sq C S.Λ S.Λ_pos]
  field_simp [hs.ne',(sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne',
    (refv_pos C S.Λ S.Λ_pos (Ioo_subset_Icc_self hz)).ne']
theorem Vnorm_eq (x y:ℝ):Vnorm S C T0 scale ε x y=diff S C T0 scale ε x y/(scale*refH C S.Λ y):=by
  unfold Vnorm
  rw [refv_sq C S.Λ S.Λ_pos]

theorem Z_rate (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (Z S C scale x) (Z S C scale x y*(Uvel S x y-refUrate C y)) y:=by
  have hV:0<S.V (x,y):=by
    exact mul_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have d:=((sliceY_hasDeriv (V_smooth S) x y).pow 2).div
    ((refH_rate C S.Λ S.Λ_pos hy).const_mul scale)
    (mul_ne_zero hs.ne' (refH_pos C S.Λ S.Λ_pos hy).ne')
  have d':HasDerivAt (fun z=>S.V (x,z)^2/(scale*refH C S.Λ z)) _ y:=d
  have h:=d'.congr_of_eventuallyEq (Z_germ S C scale hs x hy)
  convert h using 1
  rw [(Z_germ S C scale hs x hy).eq_of_nhds]
  unfold Uvel
  norm_num
  field_simp [hs.ne',(refH_pos C S.Λ S.Λ_pos hy).ne',hV.ne']

theorem Vnorm_rate (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (Vnorm S C T0 scale ε x)
      (Z S C scale x y*Jvel S T0 ε x y-refj C y-Vnorm S C T0 scale ε x y*refUrate C y) y:=by
  have hV:0<S.V (x,y):=by
    exact mul_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have d:=(((sliceY_hasDeriv T0.smooth x y).const_mul ε).sub ((refY_rate C S.Λ y).const_mul scale)).div
    ((refH_rate C S.Λ S.Λ_pos hy).const_mul scale)
    (mul_ne_zero hs.ne' (refH_pos C S.Λ S.Λ_pos hy).ne')
  have e:HasDerivAt (fun z=>diff S C T0 scale ε x z/(scale*refH C S.Λ z)) _ y:=d
  rw [←show Vnorm S C T0 scale ε x=fun z=>diff S C T0 scale ε x z/(scale*refH C S.Λ z)
    from funext (Vnorm_eq S C T0 scale ε x)] at e
  convert e using 1
  rw [(Z_germ S C scale hs x hy).eq_of_nhds,Vnorm_eq S C T0 scale ε x y]
  unfold Jvel diff
  simp only [Pi.sub_apply]
  field_simp [hs.ne',(refH_pos C S.Λ S.Λ_pos hy).ne']

theorem actual_support (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Ioo 0 π):
    ∃ e f:ℝ,
      HasDerivAt (fun y=>ξa (Z S C scale x y) (Vnorm S C T0 scale ε x y)) e y ∧
      HasDerivAt (fun y=>ξb (Z S C scale x y) (Vnorm S C T0 scale ε x y)) f y ∧
      (refUrate C y)^2+(refj C y)^2+
      2*(refUrate C y*(e+refj C y*ξb (Z S C scale x y) (Vnorm S C T0 scale ε x y))+
        refj C y*(f-refj C y*ξa (Z S C scale x y) (Vnorm S C T0 scale ε x y)))≤
      (Uvel S x y)^2+(Jvel S T0 ε x y)^2:=by
  have hp:=Z_pos S C scale hs x (Ioo_subset_Icc_self hy)
  obtain ⟨a,b,ha,hb,h⟩:=support (Z_rate S C scale hs x hy) (Vnorm_rate S C T0 scale ε hs x hy)
    hp (refUrate C y) (refj C y)
  refine ⟨a,b,ha,hb,?_⟩
  have E:refUrate C y+Z S C scale x y*(Uvel S x y-refUrate C y)/Z S C scale x y=Uvel S x y:=by
    field_simp [hp.ne'];ring
  have F:(refj C y+(Z S C scale x y*Jvel S T0 ε x y-refj C y-Vnorm S C T0 scale ε x y*refUrate C y)+
      refUrate C y*Vnorm S C T0 scale ε x y)/Z S C scale x y=Jvel S T0 ε x y:=by
    field_simp [hp.ne'];ring
  rw [E,F] at h
  exact h

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
