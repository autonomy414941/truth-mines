module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Exact real boost identities used in Carter-frame separation -/

public section
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem radial_boost_algebra {e f u v a B bx:ℝ}(ef:e*f=1)
    (hA:f^2*(v-u-2*B-2*bx)=2*a-2*B-u-v)
    (hC:e^2*(v-u+2*B+2*bx)=2*a+2*B-u-v):
    bx*(e+f)=(u-a)*(e-f):=by
  have X:e*(f^2*(v-u-2*B-2*bx))=e*(2*a-2*B-u-v):=congrArg (fun z=>e*z) hA
  have Y:f*(e^2*(v-u+2*B+2*bx))=f*(2*a+2*B-u-v):=congrArg (fun z=>f*z) hC
  have xx:f*(v-u-2*B-2*bx)=e*(2*a-2*B-u-v):=by
    linear_combination X-(f*(v-u-2*B-2*bx))*ef
  have yy:e*(v-u+2*B+2*bx)=f*(2*a+2*B-u-v):=by
    linear_combination Y-(e*(v-u+2*B+2*bx))*ef
  linear_combination (yy-xx)/2

theorem polar_boost_algebra {e f u v a B by':ℝ}(ef:e*f=1)
    (hA:f^2*(u-v+2*B+2*by')=2*a-2*B-u-v)
    (hC:e^2*(v-u+2*B+2*by')= -2*B-2*a+u+v):
    by'*(e-f)=(u-a)*(e+f):=by
  have X:e*(f^2*(u-v+2*B+2*by'))=e*(2*a-2*B-u-v):=congrArg (fun z=>e*z) hA
  have Y:f*(e^2*(v-u+2*B+2*by'))=f*(-2*B-2*a+u+v):=congrArg (fun z=>f*z) hC
  have xx:f*(u-v+2*B+2*by')=e*(2*a-2*B-u-v):=by
    linear_combination X-(f*(u-v+2*B+2*by'))*ef
  have yy:e*(v-u+2*B+2*by')=f*(-2*B-2*a+u+v):=by
    linear_combination Y-(e*(v-u+2*B+2*by'))*ef
  linear_combination (yy-xx)/2

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
