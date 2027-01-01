/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSpatialSubstatic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalCurvature
import Mathlib.Tactic

/-! # The actual area-geodesic optical tensor for the frozen chart

The area metric has its literal density V exp(a), radius U V and
twist Y. The existing conformal Hessian and curvature transformations
apply to the four-dimensional coordinate Einstein tensor of the frozen
space, rather than requiring a separately postulated manifold bridge.
This is the pointwise curvature identity underlying the lapse Jacobi
test on crossing curves.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def nativeAreaFields (S:Space)(T:GlobalTwist S):Fields:=⟨S.U,S.V,S.a,T.Y⟩

theorem nativeAreaFields_solves (S:Space)(T:GlobalTwist S):
    (nativeAreaFields S T).Solves S.μ S.Λ Exterior:=by
  refine ⟨(U_smooth S).of_le (by simp) |>.contDiffOn,
    (V_smooth S).of_le (by simp) |>.contDiffOn,S.a_smooth.of_le (by simp) |>.contDiffOn,
    T.smooth.of_le (by simp) |>.contDiffOn,fun p hp=>⟨U_pos S hp,V_pos S hp⟩,
    fun _ hp=>scalar_A S T hp,fun _ hp=>scalar_U S T hp,fun _ hp=>scalar_V S T hp,
    fun _ hp=>scalar_Y S T hp⟩

theorem nativeAreaFields_base (S:Space)(T:GlobalTwist S):
    conformalBase S.μ (nativeAreaFields S T).conformal=Q S:=by
  funext p
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conformalBase,Q,CircularNative.sym2,nativeAreaFields,mul_comm]

theorem nativeHorizontalRic_eq (S:Space)(p:OrbitPlane)(i j:OrbitSlot):
    horizontalRic (Q S) p i j=horizRic S p i j:=by
  unfold horizontalRic horizRic horizGamma
  simp only [Fin.sum_univ_two]
  ring

theorem nativeAreaHorizontalRicci (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)
    (i j:OrbitSlot):
    let F:=nativeAreaFields S T
    horizontalRic (conformalBase S.μ F.k) p i j-
      orbitHess (conformalBase S.μ F.k) (orbitRadius F) i j p/orbitRadius F p=
      2*orbitD i (logRadius F) p*orbitD j (logRadius F) p+
      rotationComponent F p i*rotationComponent F p j/2+
      2*S.Λ/(F.axial p)^2*conformalBase S.μ F.k p j i:=by
  let F:=nativeAreaFields S T
  have hU:=U_pos S hp
  have hV:=V_pos S hp
  have h:=horizontal_einstein S hp i j
  have sym:Q S p j i=Q S p i j:=by fin_cases i <;> fin_cases j <;> simp [Q,CircularNative.sym2]
  rw [spatialDrag_twist_complement S T hp,sym] at h
  have E:horizontalRic (conformalBase S.μ F.conformal) p i j-
      orbitHess (conformalBase S.μ F.conformal) F.lapse i j p/F.lapse p-
      orbitHess (conformalBase S.μ F.conformal) F.axial i j p/F.axial p=
      S.Λ*Q S p i j-2*(spatialTwistSq S T p*Q S p i j-
        spatialTwistB S T p i*spatialTwistB S T p j):=by
    rw [nativeAreaFields_base,nativeHorizontalRic_eq]
    change horizRic S p i j-horizHess S S.U i j p/S.U p-horizHess S S.V i j p/S.V p=_
    linarith
  have A:=areaRic_transformation S.μ_pos.ne' (F:=F) (p:=p) hU hV
    ((U_smooth S).contDiffAt.of_le (by simp)) ((V_smooth S).contDiffAt.of_le (by simp))
    (S.a_smooth.contDiffAt.of_le (by simp)) i j
  have W:=logRadius_drift (isOpen_Ioo.prod isOpen_Ioo) (nativeAreaFields_solves S T) hp
  have hScale:=areaScale_eq (nativeAreaFields S T) hV
  unfold areaScale at hScale
  have qEntry:Q S p i j=flatBaseEntry S.μ i j*Real.exp (2*S.a p):=by
    rw [←sym,←nativeAreaFields_base S T,conformalBase_entry]
    rfl
  dsimp only
  rw [A,E,W,conformalBase_entry,hScale,spatialTwistSq_eq,qEntry]
  have D:conformalDot S.μ T.Y T.Y p=dot S.μ T.Y T.Y p:=by
    change S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p)+orbD 1 T.Y p*orbD 1 T.Y p=_
    ring
  change S.Λ*(flatBaseEntry S.μ i j*Real.exp (2*S.a p))-
    2*((Real.exp (2*S.a p))⁻¹*(dot S.μ T.Y T.Y p/(4*S.V p^4))*
      (flatBaseEntry S.μ i j*Real.exp (2*S.a p))-spatialTwistB S T p i*spatialTwistB S T p j)+
    2*orbitD i (logRadius F) p*orbitD j (logRadius F) p-
    flatBaseEntry S.μ i j*(-S.Λ*Real.exp (2*S.a p)-conformalDot S.μ T.Y T.Y p/(2*S.V p^4))=_
  rw [D]
  unfold spatialTwistB rotationComponent
  change _=2*orbitD i (logRadius F) p*orbitD j (logRadius F) p+
    (orbD i T.Y p/(S.V p)^2)*(orbD j T.Y p/(S.V p)^2)/2+
    2*S.Λ/(S.V p)^2*(flatBaseEntry S.μ i j*(Real.exp (2*S.a p)*S.V p^2))
  field_simp [hV.ne',(Real.exp_pos _).ne']
  ring

namespace Optical
open Bochner

theorem native_rotate_square {μ:ℝ}(hm:μ≠0)(u:CoV)(i j:OrbitSlot):
    flatBaseEntry μ i j*Bochner.dot μ u u-u i*u j=rotateCov μ u i*rotateCov μ u j:=by
  fin_cases i <;> fin_cases j <;> norm_num [flatBaseEntry,Bochner.dot,rotateCov]
  all_goals field_simp [hm]
  all_goals ring

theorem native_tensor_identity (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)(i j:OrbitSlot):
    let F:=nativeAreaFields S T
    let a:=rotateCov S.μ (d (logRadius F) p)
    let b:=rotateCov S.μ (rotationComponent F p)
    opticalTensor S.μ F p i j=2*a i*a j+b i*b j/2:=by
  let F:=nativeAreaFields S T
  have V:ContDiffAt ℝ 2 F.axial p:=(V_smooth S).contDiffAt.of_le (by simp)
  have nv:0<F.axial p:=V_pos S hp
  have K:=area_gaussian_eq (isOpen_Ioo.prod isOpen_Ioo) (nativeAreaFields_solves S T) hp
  have kr:ContDiffAt ℝ 2 F.k p:=(S.a_smooth.contDiffAt.of_le (by simp)).add (V.log nv.ne')
  have R:=nativeAreaHorizontalRicci S T hp i j
  have E:=energy_eq_components S.μ F (V.differentiableAt (by norm_num)) nv
  have J:Bochner.dot S.μ (rotationComponent F p) (rotationComponent F p)=rotationSq S.μ F p:=by
    unfold rotationSq rotationComponent
    rw [dot_forms]
    unfold Bochner.dot d
    ring
  have H:gradSq S.μ F.k (logRadius F) p*Real.exp (2*F.k p)=
      Bochner.dot S.μ (d (logRadius F) p) (d (logRadius F) p):=by
    unfold gradSq scale
    rw [show -(2:ℝ)*F.k p= -(2*F.k p) by ring,Real.exp_neg,dot_forms]
    field_simp [(Real.exp_pos (2*F.k p)).ne']
  have B:spinSq S.μ F p*Real.exp (2*F.k p)=Bochner.dot S.μ (rotationComponent F p) (rotationComponent F p):=by
    rw [J]
    unfold spinSq scale
    rw [show -(2:ℝ)*F.k p= -(2*F.k p) by ring,Real.exp_neg]
    field_simp [(Real.exp_pos (2*F.k p)).ne']
  dsimp only at R ⊢
  rw [baseRic_gaussian S.μ_pos.ne' kr] at R
  change opticalTensor S.μ F p i j=_
  calc _=(2*gaussianCurvature S.μ F p-2*S.Λ/(F.axial p)^2)*conformalBase S.μ F.k p j i-
      2*d (logRadius F) p i*d (logRadius F) p j-rotationComponent F p i*rotationComponent F p j/2:=by
        unfold opticalTensor
        linear_combination -R
    _=_:=by
      rw [K,E,conformalBase_entry]
      have X:=native_rotate_square S.μ_pos.ne' (d (logRadius F) p) i j
      have Y:=native_rotate_square S.μ_pos.ne' (rotationComponent F p) i j
      linear_combination 2*flatBaseEntry S.μ i j*H+flatBaseEntry S.μ i j*B/2+2*X+Y/2

end Optical
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
