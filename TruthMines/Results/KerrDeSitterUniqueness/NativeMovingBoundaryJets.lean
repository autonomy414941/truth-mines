/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFamilyVariationTransfer
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeBoundaryValues
import Mathlib.Tactic

/-! # Differentiated moving-horizon boundary jets

Reflection is imposed on the unscaled regular family at each
parameter. The actual change of modulus moves the right physical
horizon. Differentiating that coordinate change gives the normal
derivative and radius value, rather than imposing a vanishing
normal derivative at the moving boundary.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F:JointRegularFamily)

def movingShift (μ t x:ℝ):ℝ:=μ*x*deriv F.scale t

structure ReflectedFamily : Prop where
  r : ∀t,IsReflectedEven2D (fun q=>F.r (t,q))
  a : ∀t,IsReflectedEven2D (fun q=>F.a (t,q))
  b : ∀t,IsReflectedEven2D (fun q=>F.b (t,q))
  W : ∀t,IsReflectedEven2D (fun q=>F.W (t,q))

theorem movingRate_eq (μ:ℝ)(hμ:μ≠0){f:JointPoint→ℝ}
    (fs:ContDiff ℝ ∞ f){t:ℝ}(hscale:F.scale t=1)(p:OrbitPlane):
    parameterRate (f∘F.movingCoordinate) t p=parameterRate f t p+
      F.movingShift μ t p.1*d μ 0 (fun q=>f (t,q)) p:=by
  have path:HasDerivAt (fun s=>F.movingCoordinate (s,p)) (1,(deriv F.scale t*p.1,0)) t:=
    (hasDerivAt_id t).prodMk (((F.scale_smooth.differentiable (by simp) t).hasDerivAt.mul_const p.1).prodMk
      (hasDerivAt_const t p.2))
  have E:F.movingCoordinate (t,p)=(t,p):=by unfold movingCoordinate;rw [hscale,one_mul]
  have H:= (fs.differentiable (by simp) (F.movingCoordinate (t,p))).hasFDerivAt.comp_hasDerivAt t path
  have H0:=jointSlice_time_rate ((fs.comp F.movingCoordinate_smooth).differentiable (by simp) (t,p))
  have D:=H0.unique H
  rw [D,E]
  change fderiv ℝ f (t,p) (1,(deriv F.scale t*p.1,0))=
    jointDir jointTime f (t,p)+F.movingShift μ t p.1*d μ 0 (fun q=>f (t,q)) p
  rw [jointSlice_space_eq μ 0 (fs.differentiable (by simp) (t,p))]
  have split:((1,(deriv F.scale t*p.1,0)):JointPoint)=jointTime+
      F.movingShift μ t p.1 • jointSpace μ 0:=by
    unfold jointTime jointSpace movingShift
    ext <;> simp
    field_simp [hμ]
  rw [split,map_add,map_smul]
  rfl

theorem movingRate_normal (μ:ℝ)(hμ:μ≠0){f:JointPoint→ℝ}(fs:ContDiff ℝ ∞ f)
    {t:ℝ}(hscale:F.scale t=1)(x y:ℝ)
    (hn:∀s,d μ 0 (fun q=>f (s,q)) (x,y)=0):
    d μ 0 (parameterRate (f∘F.movingCoordinate) t) (x,y)=
      F.movingShift μ t x*d μ 0 (d μ 0 (fun q=>f (t,q))) (x,y):=by
  have rate:=parameter_space_rate μ 0 (U:=Set.univ) isOpen_univ fs.contDiffOn (t:=t) (p:=(x,y)) (by simp)
  have R:d μ 0 (parameterRate f t) (x,y)=0:=
    rate.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hn))
  have E:parameterRate (f∘F.movingCoordinate) t=fun q=>parameterRate f t q+
      F.movingShift μ t q.1*d μ 0 (fun p=>f (t,p)) q:=
    funext (F.movingRate_eq μ hμ fs hscale)
  have S:ContDiff ℝ ∞ (fun q:OrbitPlane=>F.movingShift μ t q.1):=
    ((contDiff_const.mul contDiff_fst).mul contDiff_const)
  have Fs:ContDiff ℝ ∞ (fun q=>f (t,q)):=fs.comp (contDiff_const.prodMk contDiff_id)
  have Df:ContDiff ℝ ∞ (d μ 0 (fun q=>f (t,q))):=regularVariation_d_smooth μ 0 Fs
  rw [E,d_sumTwo μ 0 (f:=parameterRate f t) (g:=fun q=>F.movingShift μ t q.1*d μ 0 (fun p=>f (t,p)) q)
    ((parameterRate_globalSmooth fs t).differentiable (by simp) (x,y))
      ((S.mul Df).differentiable (by simp) (x,y)),R,zero_add,
    d_product μ 0 (f:=fun q=>F.movingShift μ t q.1) (g:=d μ 0 (fun q=>f (t,q)))
      (S.differentiable (by simp) (x,y)) (Df.differentiable (by simp) (x,y)),
    hn t,mul_zero,zero_add]

theorem reflected_normal_zero (μ:ℝ){f:JointPoint→ℝ}(fs:ContDiff ℝ ∞ f)
    (hrefl:∀t,IsReflectedEven2D (fun q=>f (t,q))){x:ℝ}(hx:x=0∨x=Real.pi)(y:ℝ):
    ∀t,d μ 0 (fun q=>f (t,q)) (x,y)=0:=by
  intro t
  have hs:ContDiff ℝ ∞ (fun q=>f (t,q)):=fs.comp (contDiff_const.prodMk contDiff_id)
  have H:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  rw [d0]
  change μ⁻¹*orbD 0 (fun q=>f (t,q)) (x,y)=0
  rw [reflected_derivativeX_zero hs (hrefl t) H,mul_zero]

def rawQreg (z:JointPoint):ℝ:=F.a z+F.b z

theorem rawQreg_smooth:ContDiff ℝ ∞ F.rawQreg:=F.a_smooth.add F.b_smooth

theorem rawQreg_reflected (hrefl:F.ReflectedFamily)(t:ℝ):IsReflectedEven2D (fun q=>F.rawQreg (t,q)):=by
  intro x y
  unfold rawQreg
  obtain ⟨A0,Aπ,A1,A2⟩:=hrefl.a t x y
  obtain ⟨B0,Bπ,B1,B2⟩:=hrefl.b t x y
  dsimp only at A0 Aπ A1 A2 B0 Bπ B1 B2 ⊢
  rw [A0,Aπ,A1,A2,B0,Bπ,B1,B2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem regularVariation_s_eq (t:ℝ):(F.regularVariation t).s=parameterRate (F.rawQreg∘F.movingCoordinate) t:=by
  funext p
  have H:=jointSlice_time_rate ((F.rawQreg_smooth.comp F.movingCoordinate_smooth).differentiable (by simp) (t,p))
  have D:= (jointSlice_time_rate (F.A_smooth.differentiable (by simp) (t,p))).add
    (jointSlice_time_rate (F.C_smooth.differentiable (by simp) (t,p)))
  exact D.unique H

theorem moving_s_normal_weighted (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi):
    meridianDensity S (x,y)*d S.μ 0 (F.regularVariation t).s (x,y)=
      F.movingShift S.μ t x*graphJacobiPotential S x y:=by
  let B:=nativeRegularFields S Q
  have E:(fun q=>F.rawQreg (t,q))=fun q=>B.a q+B.b q:=by
    funext q
    unfold rawQreg
    rw [h.a_eq q,h.b_eq q]
  have H:=F.movingRate_normal S.μ S.μ_pos.ne' F.rawQreg_smooth h.scale_one x y
    (reflected_normal_zero S.μ F.rawQreg_smooth (F.rawQreg_reflected hrefl) hx y)
  rw [←F.regularVariation_s_eq t,E] at H
  rw [H]
  change meridianDensity S (x,y)*(F.movingShift S.μ t x*d S.μ 0
      (translationRegularS S.μ B) (x,y))=_
  rw [show meridianDensity S (x,y)*(F.movingShift S.μ t x*d S.μ 0
      (translationRegularS S.μ B) (x,y))=F.movingShift S.μ t x*
        (meridianDensity S (x,y)*d S.μ 0 (translationRegularS S.μ B) (x,y)) by ring,
    nativeTranslationS_jacobi S Q hx hy]

theorem native_radius_normal_exp (S:Space)(Q:GlobalTwist S){x y:ℝ}(hx:x=0∨x=Real.pi):
    d S.μ 0 (nativeRegularFields S Q).rho (x,y)=S.μ⁻¹*Real.sin y*Real.cos x*
      Real.exp ((nativeRegularFields S Q).r (x,y)):=by
  let R:=nativeRegularFields S Q
  have z:Real.sin x=0:=by rcases hx with H|H <;> simp [H]
  rw [d0]
  change S.μ⁻¹*orbD 0 R.rho (x,y)=_
  rw [R.rho_x]
  change S.μ⁻¹*(Real.sin y*orbD 0 (sineExp 0 R.r) (x,y))=_
  rw [sineExp_first R.r_smooth 0 0,sineCoord_first 0 0]
  simp [sineCoord,cosineCoord,z]
  ring

theorem moving_radius_horizon_value (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc (0:ℝ) Real.pi):
    (F.regularVariation t).v (x,y)=F.movingShift S.μ t x*
      Real.cos x*surfaceGravityProfile S (x,0)*meridianDensity S (x,y):=by
  have z:Real.sin x=0:=by rcases hx with H|H <;> simp [H]
  have H:=jointSlice_time_rate (F.radialFactor_smooth.differentiable (by simp) (t,(x,y)))
  have Dt:=((Real.hasDerivAt_sin (F.scale t*x)).comp t
    ((F.scale_smooth.differentiable (by simp) t).hasDerivAt.mul_const x)).mul
      ((jointSlice_time_rate (F.R_smooth.differentiable (by simp) (t,(x,y)))).exp)
  have E:=H.unique Dt
  change parameterRate F.radialFactor t (x,y)=
    (Real.cos (F.scale t*x)*(deriv F.scale t*x))*Real.exp (F.R (t,(x,y)))+
      Real.sin (F.scale t*x)*(Real.exp (F.R (t,(x,y)))*parameterRate F.R t (x,y)) at E
  rw [h.scale_one,one_mul,z,zero_mul,add_zero,(F.atNative_scaled S Q h (x,y)).1] at E
  have D:=nativeTranslationV_horizon S Q hx hy
  change d S.μ 0 (nativeRegularFields S Q).rho (x,y)=_ at D
  change Real.sin y*parameterRate F.radialFactor t (x,y)=_
  rw [E]
  calc _=F.movingShift S.μ t x*d S.μ 0 (nativeRegularFields S Q).rho (x,y):=by
        rw [native_radius_normal_exp S Q hx]
        unfold movingShift
        field_simp [S.μ_pos.ne']
    _=_:=by rw [D];ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
