/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Smooth signed polar quotients of genuinely vanishing comparison
fields. Three vanishing transverse jets force the normalized
second quotient to vanish on the rotation axis. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

def sinQuotY (f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  smoothSinQuotientX (fun q=>f (q.2,q.1)) (p.2,p.1)

theorem sinQuotY_smooth {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:∀p:OrbitPlane,sin p.2=0→f p=0):ContDiff ℝ ∞ (sinQuotY f):=
  (smooth_sin_quotient_x (hf.comp (contDiff_snd.prodMk contDiff_fst))
    (fun p hp=>h (p.2,p.1) hp)).comp (contDiff_snd.prodMk contDiff_fst)

theorem sinQuotY_factor {f:OrbitPlane→ℝ}(h:∀p:OrbitPlane,sin p.2=0→f p=0)(p:OrbitPlane):
    f p=sin p.2*sinQuotY f p:=
  smooth_sin_factor (f:=fun q:OrbitPlane=>f (q.2,q.1))
    (fun p hp=>h (p.2,p.1) hp) (p.2,p.1)

theorem sinQuotY_eq {f:OrbitPlane→ℝ}(p:OrbitPlane)(h:sin p.2≠0):
    sinQuotY f p=f p/sin p.2:=by simp [sinQuotY,smoothSinQuotientX,h]

theorem sinY_smooth:ContDiff ℝ ∞ (fun p:OrbitPlane=>sin p.2):=contDiff_sin.comp contDiff_snd
theorem cosY_smooth:ContDiff ℝ ∞ (fun p:OrbitPlane=>cos p.2):=contDiff_cos.comp contDiff_snd
theorem sinY_d (p:OrbitPlane):orbD 1 (fun p:OrbitPlane=>sin p.2) p=cos p.2:=
  (sliceY_hasDeriv sinY_smooth p.1 p.2).unique (hasDerivAt_sin p.2)
theorem cosY_d (p:OrbitPlane):orbD 1 (fun p:OrbitPlane=>cos p.2) p= -sin p.2:=
  (sliceY_hasDeriv cosY_smooth p.1 p.2).unique (hasDerivAt_cos p.2)

theorem quotient_rate_at_axis {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:∀p:OrbitPlane,sin p.2=0→f p=0)(p:OrbitPlane)(hs:sin p.2=0):
    orbD 1 f p=cos p.2*sinQuotY f p:=by
  nth_rw 1 [show f=fun q=>sin q.2*sinQuotY f q from funext (sinQuotY_factor h)]
  rw [orbD_mul sinY_smooth (sinQuotY_smooth hf h),sinY_d,hs,zero_mul,add_zero]

theorem quotient_zero_of_two_jets {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:∀p:OrbitPlane,sin p.2=0→f p=0)
    (hd:∀p:OrbitPlane,sin p.2=0→ orbD 1 f p=0):
    ∀p:OrbitPlane,sin p.2=0→sinQuotY f p=0:=by
  intro p hp
  have E:=quotient_rate_at_axis hf h p hp
  rw [hd p hp] at E
  have c:cos p.2≠0:=by
    rcases sin_eq_zero_iff_cos_eq.mp hp with a|a <;> simp [a]
  exact (mul_eq_zero.mp E.symm).resolve_left c

theorem quotient_second_zero_given_three_jets {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:∀p:OrbitPlane,sin p.2=0→f p=0)
    (hd:∀p:OrbitPlane,sin p.2=0→ orbD 1 f p=0)
    (hdd:∀p:OrbitPlane,sin p.2=0→ orbD 1 (orbD 1 f) p=0):
    ∀p:OrbitPlane,sin p.2=0→sinQuotY (sinQuotY f) p=0:=by
  let g:=sinQuotY f
  have hg:ContDiff ℝ ∞ g:=sinQuotY_smooth hf h
  have g0:=quotient_zero_of_two_jets hf h hd
  have gd (p:OrbitPlane)(hp:sin p.2=0):orbD 1 g p=0:=by
    have E:f=fun q=>sin q.2*g q:=funext (sinQuotY_factor h)
    have F:orbD 1 f=fun q=>cos q.2*g q+sin q.2*orbD 1 g q:=by
      funext q
      nth_rw 1 [E]
      rw [orbD_mul sinY_smooth hg,sinY_d]
    have e:=hdd p hp
    rw [F,orbD_add (cosY_smooth.mul hg) (sinY_smooth.mul (orbD_smooth hg 1)),
      orbD_mul cosY_smooth hg,orbD_mul sinY_smooth (orbD_smooth hg 1),sinY_d,cosY_d,hp,neg_zero,
      zero_mul,zero_add,zero_mul,add_zero] at e
    have c:cos p.2≠0:=by rcases sin_eq_zero_iff_cos_eq.mp hp with a|a <;> simp [a]
    exact (mul_eq_zero.mp (show 2*cos p.2*orbD 1 g p=0 by linarith only [e])).resolve_left
      (mul_ne_zero (by norm_num) c)
  exact quotient_zero_of_two_jets hg g0 gd

theorem quotient_twice_smooth {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:∀p:OrbitPlane,sin p.2=0→f p=0)
    (hd:∀p:OrbitPlane,sin p.2=0→ orbD 1 f p=0):
    ContDiff ℝ ∞ (sinQuotY (sinQuotY f)):=
  sinQuotY_smooth (sinQuotY_smooth hf h) (quotient_zero_of_two_jets hf h hd)

theorem quotient_twice_eq {f:OrbitPlane→ℝ}(p:OrbitPlane)(h:sin p.2≠0):
    sinQuotY (sinQuotY f) p=f p/(sin p.2)^2:=by
  rw [sinQuotY_eq _ h,sinQuotY_eq _ h]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
