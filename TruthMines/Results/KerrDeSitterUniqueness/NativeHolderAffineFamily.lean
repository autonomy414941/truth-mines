/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReflectedFunctions
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedCornerKernel
import Mathlib.Tactic

/-! # Exact affine paths in the native regular profile space

A smooth tangent in the genuine Hölder space determines the joint
regular family used in the native infinitesimal rigidity proof.
The modulus coordinate is its reciprocal; consequently its native
scale rate is the reference modulus times that coordinate rate. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open scoped NNReal Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {n:ℕ}{α:ℝ≥0}
local notation "H" => EvenPeriodic2 n α

def nativeHolderFields (ha:α≤1)(S:Space)(T:GlobalTwist S):Fin 4→H:=
  let F:=nativeRegularFields S T
  ![reflectedHolder n ha F.r_smooth F.r_reflected,
    reflectedHolder n ha F.a_smooth F.a_reflected,
    reflectedHolder n ha F.b_smooth F.b_reflected,
    reflectedHolder n ha F.W_smooth F.W_reflected]

theorem nativeHolderFields_values (ha:α≤1)(S:Space)(T:GlobalTwist S)(p:OrbitPlane):
    nativeHolderFields (n:=n) ha S T 0 p=(nativeRegularFields S T).r p∧
    nativeHolderFields (n:=n) ha S T 1 p=(nativeRegularFields S T).a p∧
    nativeHolderFields (n:=n) ha S T 2 p=(nativeRegularFields S T).b p∧
    nativeHolderFields (n:=n) ha S T 3 p=(nativeRegularFields S T).W p:=by
  simp [nativeHolderFields]

theorem evenPeriodic_reflected (u:H):IsReflectedEven2D u:=by
  intro x y
  refine ⟨u.even_x x y,?_,u.even_y x y,?_⟩
  · rw [show 2*Real.pi-x= -x+2*Real.pi by ring,u.period_x,u.even_x]
  · rw [show 2*Real.pi-y= -y+2*Real.pi by ring,u.period_y,u.even_y]

def affineProfile (f v:OrbitPlane→ℝ)(z:JointPoint):ℝ:=
  f z.2+z.1*v z.2

theorem affineProfile_smooth {f v:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(hv:ContDiff ℝ ∞ v):
    ContDiff ℝ ∞ (affineProfile f v):=
  (hf.comp contDiff_snd).add (contDiff_fst.mul (hv.comp contDiff_snd))

private theorem affineProfile_reflected {f v:OrbitPlane→ℝ}
    (hf:IsReflectedEven2D f)(hv:IsReflectedEven2D v)(t:ℝ):
    IsReflectedEven2D (fun p=>affineProfile f v (t,p)):=by
  intro x y
  obtain ⟨f0,f1,f2,f3⟩:=hf x y
  obtain ⟨v0,v1,v2,v3⟩:=hv x y
  simp only [affineProfile,f0,f1,f2,f3,v0,v1,v2,v3,and_self]

private theorem affineProfile_rate {f v:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(hv:ContDiff ℝ ∞ v)
    (p:OrbitPlane):parameterRate (affineProfile f v) 0 p=v p:=by
  have D:=jointSlice_time_rate (f:=affineProfile f v)
    ((affineProfile_smooth hf hv).differentiable (by simp) (0,p))
  exact D.unique ((hasDerivAt_const 0 (f p)).add ((hasDerivAt_id 0).mul_const (v p))) |>.trans (by simp)

def nativeAffineFamily (S:Space)(T:GlobalTwist S)(v:Fin 4→H)
    (vs:∀i,ContDiff ℝ ∞ (v i:OrbitPlane→ℝ))(dk:ℝ):JointRegularFamily where
  r:=affineProfile (nativeRegularFields S T).r (v 0)
  a:=affineProfile (nativeRegularFields S T).a (v 1)
  b:=affineProfile (nativeRegularFields S T).b (v 2)
  W:=affineProfile (nativeRegularFields S T).W (v 3)
  scale:=fun t=>1+S.μ*dk*t
  r_smooth:=affineProfile_smooth (nativeRegularFields S T).r_smooth (vs 0)
  a_smooth:=affineProfile_smooth (nativeRegularFields S T).a_smooth (vs 1)
  b_smooth:=affineProfile_smooth (nativeRegularFields S T).b_smooth (vs 2)
  W_smooth:=affineProfile_smooth (nativeRegularFields S T).W_smooth (vs 3)
  scale_smooth:=contDiff_const.add (contDiff_const.mul contDiff_id)

theorem nativeAffineFamily_atNative (S:Space)(T:GlobalTwist S)(v:Fin 4→H)
    (vs:∀i,ContDiff ℝ ∞ (v i:OrbitPlane→ℝ))(dk:ℝ):
    (nativeAffineFamily S T v vs dk).AtNative S T 0:=by
  constructor <;> simp [nativeAffineFamily,affineProfile]

theorem nativeAffineFamily_reflected (S:Space)(T:GlobalTwist S)(v:Fin 4→H)
    (vs:∀i,ContDiff ℝ ∞ (v i:OrbitPlane→ℝ))(dk:ℝ):
    (nativeAffineFamily S T v vs dk).ReflectedFamily:=
  ⟨affineProfile_reflected (nativeRegularFields S T).r_reflected (evenPeriodic_reflected (v 0)),
   affineProfile_reflected (nativeRegularFields S T).a_reflected (evenPeriodic_reflected (v 1)),
   affineProfile_reflected (nativeRegularFields S T).b_reflected (evenPeriodic_reflected (v 2)),
   affineProfile_reflected (nativeRegularFields S T).W_reflected (evenPeriodic_reflected (v 3))⟩

theorem nativeAffineFamily_rates (S:Space)(T:GlobalTwist S)(v:Fin 4→H)
    (vs:∀i,ContDiff ℝ ∞ (v i:OrbitPlane→ℝ))(dk:ℝ):
    let F:=nativeAffineFamily S T v vs dk
    deriv F.scale 0=S.μ*dk∧∀p,parameterRate F.r 0 p=v 0 p∧
      parameterRate F.a 0 p=v 1 p∧parameterRate F.b 0 p=v 2 p∧parameterRate F.W 0 p=v 3 p:=by
  refine ⟨?_,fun p=>⟨affineProfile_rate (nativeRegularFields S T).r_smooth (vs 0) p,
    affineProfile_rate (nativeRegularFields S T).a_smooth (vs 1) p,
    affineProfile_rate (nativeRegularFields S T).b_smooth (vs 2) p,
    affineProfile_rate (nativeRegularFields S T).W_smooth (vs 3) p⟩⟩
  change deriv (fun t:ℝ=>1+S.μ*dk*t) 0=_
  have D:HasDerivAt (fun t:ℝ=>1+S.μ*dk*t) (S.μ*dk) 0:=by
    convert (hasDerivAt_const 0 (1:ℝ)).add ((hasDerivAt_id 0).const_mul (S.μ*dk)) using 1
    · funext t
      rfl
    · ring
  exact D.deriv

theorem nativeAffineFamily_holder_path (ha:α≤1)(S:Space)(T:GlobalTwist S)(v:Fin 4→H)
    (vs:∀i,ContDiff ℝ ∞ (v i:OrbitPlane→ℝ))(dk t:ℝ)(p:OrbitPlane):
    let F:=nativeAffineFamily S T v vs dk
    let u:=nativeHolderFields (n:=n) ha S T+t•v
    F.r (t,p)=u 0 p∧F.a (t,p)=u 1 p∧F.b (t,p)=u 2 p∧F.W (t,p)=u 3 p∧
      F.scale t=S.μ*(S.μ⁻¹+t*dk):=by
  obtain ⟨h0,h1,h2,h3⟩:=nativeHolderFields_values (n:=n) ha S T p
  simp only [nativeAffineFamily,affineProfile,Pi.add_apply,Pi.smul_apply,
    EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,h0,h1,h2,h3,true_and]
  field_simp [S.μ_pos.ne']

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
