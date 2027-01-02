module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalNormalAngle
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointEnergySupport
import Mathlib.Tactic

/-! # Area-speed evolution of the actual optical fronts

The variation uses the mixed partials of its true geodesic family.
The orthogonal tangent may have either orientation. Taking the
squared speed eliminates the arbitrary choice of its sign. -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open Comparison Bochner
local notation "Plane" => (ℝ × ℝ)

def framePlane (v:CoV):Plane:=(v 0,v 1)

theorem area_moving_frame {μ:ℝ}(hm:μ≠0)(F:Fields)(θ:Plane→ℝ)(q:Plane):
    let T:=framePlane (tangentFrame μ F.k θ q)
    let N:=framePlane (normalFrame μ F.k θ q)
    rotateTangent μ T=N ∧ areaMetric μ F q T T=1 ∧
      areaMetric μ F q N N=1 ∧ areaMetric μ F q T N=0 := by
  dsimp only
  let T:=framePlane (tangentFrame μ F.k θ q)
  let N:=framePlane (normalFrame μ F.k θ q)
  have R:rotateTangent μ T=N:=by
    ext <;> simp [rotateTangent,framePlane,T,N,tangentFrame,normalFrame] <;> field_simp [hm]
  have U:areaMetric μ F q T T=1:=by
    have e:Real.exp (2*F.k q)*Real.exp (-F.k q)^2=1:=by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      rw [show 2*F.k q+(2:ℕ)*(-F.k q)=0 by ring,Real.exp_zero]
    calc areaMetric μ F q T T =
        Real.exp (2*F.k q)*Real.exp (-F.k q)^2*(Real.sin (θ q)^2+Real.cos (θ q)^2):=by
          norm_num [areaMetric,areaScale,T,framePlane,tangentFrame]
          field_simp [hm] <;> nlinarith only [Real.sin_sq_add_cos_sq (θ q),e]
         _ = 1:=by rw [Real.sin_sq_add_cos_sq,mul_one,e]
  obtain ⟨UN,E⟩:=normal_frame hm U
  rw [R] at UN E
  exact ⟨R,U,UN,E⟩

theorem moving_frame_orthogonal_span {μ:ℝ}(hm:μ≠0){F:Fields}{θ:Plane→ℝ}{q S:Plane}
    (orth:areaMetric μ F q S (framePlane (normalFrame μ F.k θ q))=0):
    let T:=framePlane (tangentFrame μ F.k θ q)
    ∃c:ℝ,S=c•T := by
  dsimp only
  let T:=framePlane (tangentFrame μ F.k θ q)
  let N:=framePlane (normalFrame μ F.k θ q)
  obtain ⟨R,U,UN,E⟩:=area_moving_frame hm F θ q
  have A:=endpoint_frame_decomposition hm U S
  rw [R] at A
  have Z:areaMetric μ F q N S=0:=by unfold areaMetric at orth ⊢;linear_combination orth
  change areaMetric μ F q T S • T+areaMetric μ F q N S • N=S at A
  rw [Z,zero_smul,add_zero] at A
  exact ⟨_,A.symm⟩

/-- Derivative of the normal field in the fixed conformal chart. -/
theorem normal_plane_direction {μ:ℝ}(hm:μ≠0){k θ:Plane→ℝ}{q S:Plane}
    (hk:DifferentiableAt ℝ k q)(hθ:DifferentiableAt ℝ θ q):
    fderiv ℝ (fun p=>framePlane (normalFrame μ k θ p)) q S=
      -(directional S k q)•framePlane (normalFrame μ k θ q)-
      (directional S θ q)•framePlane (tangentFrame μ k θ q) := by
  have hN:DifferentiableAt ℝ (fun p=>framePlane (normalFrame μ k θ p)) q:=
    ((frame_component_differentiable μ hk hθ 0).2).prodMk
      ((frame_component_differentiable μ hk hθ 1).2)
  have E:S=S.1•planarBasis 0+S.2•planarBasis 1:=by ext <;> simp [planarBasis]
  conv_lhs=>rw [E]
  rw [map_add,map_smul,map_smul,←planeD_eq_fderiv 0 hN,←planeD_eq_fderiv 1 hN]
  have Q(f:Plane→ℝ):directional S f q=S.1*orbitD 0 f q+S.2*orbitD 1 f q:=by
    unfold directional
    conv_lhs=>rw [E]
    rw [map_add,map_smul,map_smul];rfl
  rw [Q k,Q θ]
  ext <;> simp only [planeD,framePlane,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,(frame_partial_derivatives μ hk hθ _ _).2] <;> ring

theorem frameD_directional (T:Plane→CoV)(f:Plane→ℝ)(q:Plane):
    frameD T f q=directional (framePlane (T q)) f q:=by
  unfold directional
  have E:framePlane (T q)=T q 0•planarBasis 0+T q 1•planarBasis 1:=by
    ext <;> simp [planarBasis,framePlane]
  rw [E,map_add,map_smul,map_smul]
  rfl

/-- The exact derivative of the squared area speed under the genuine
normal velocity, where the local angle came from that velocity.
This does not prescribe the curvature's sign: the Einstein-derived
focusing theorem supplies that afterwards. -/
theorem optical_area_speed_jet {μ:ℝ}(hm:μ≠0){F:Fields}{ρ θ:Plane→ℝ}
    {Φ:Plane→Plane}{z:Plane}(reg:ContDiffAt ℝ 2 Φ z)
    (hk:DifferentiableAt ℝ F.k (Φ z))(hρ:DifferentiableAt ℝ ρ (Φ z))
    (hθ:DifferentiableAt ℝ θ (Φ z))
    (velocity:planeD 1 Φ=ᶠ[𝓝 z] fun w=>ρ (Φ w)•framePlane (normalFrame μ F.k θ (Φ w)))
    (orth:areaMetric μ F (Φ z) (planeD 0 Φ z) (framePlane (normalFrame μ F.k θ (Φ z)))=0):
    orbitD 1 (fun w=>areaMetric μ F (Φ w) (planeD 0 Φ w) (planeD 0 Φ w)) z=
      2*ρ (Φ z)*(frameD (normalFrame μ F.k θ) F.k (Φ z)-frameD (tangentFrame μ F.k θ) θ (Φ z))*
        areaMetric μ F (Φ z) (planeD 0 Φ z) (planeD 0 Φ z) := by
  let p:=Φ z
  let S:=planeD 0 Φ z
  let V:=planeD 1 Φ z
  let T:=framePlane (tangentFrame μ F.k θ p)
  let N:=framePlane (normalFrame μ F.k θ p)
  let W:=fun q=>ρ q•framePlane (normalFrame μ F.k θ q)
  have dN:DifferentiableAt ℝ (fun q=>framePlane (normalFrame μ F.k θ q)) p:=
    ((frame_component_differentiable μ hk hθ 0).2).prodMk
      ((frame_component_differentiable μ hk hθ 1).2)
  have dW:DifferentiableAt ℝ W p:=hρ.smul dN
  have dΦ:=reg.differentiableAt (by norm_num)
  have dV:=(planeD_regular reg 1).differentiableAt (by norm_num)
  have dS:=(planeD_regular reg 0).differentiableAt (by norm_num)
  have vel:V=ρ p•N:=velocity.self_of_nhds
  have M:planeD 1 (planeD 0 Φ) z=fderiv ℝ W p S:=by
    rw [planeD_mixed reg,planeD_eq_fderiv 0 dV]
    have f: fderiv ℝ (planeD 1 Φ) z=fderiv ℝ (fun w=>W (Φ w)) z:=velocity.fderiv_eq
    have eq: fderiv ℝ (fun w=>W (Φ w)) z=(fderiv ℝ W p).comp (fderiv ℝ Φ z):=
      (dW.hasFDerivAt.comp z dΦ.hasFDerivAt).fderiv
    rw [f,eq,ContinuousLinearMap.comp_apply,←planeD_eq_fderiv 0 dΦ]
  have A: fderiv ℝ W p S =
      directional S ρ p•N+ρ p•(-(directional S F.k p)•N-(directional S θ p)•T) :=by
    have h:=(hρ.hasFDerivAt.smul dN.hasFDerivAt).fderiv
    change fderiv ℝ W p=_ at h
    rw [h]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply]
    change _=_
    rw [normal_plane_direction hm hk hθ]
    exact add_comm _ _
  obtain ⟨c,sc⟩:=moving_frame_orthogonal_span hm orth
  change S=c•T at sc
  obtain ⟨R,UT,UN,OT⟩:=area_moving_frame hm F θ p
  change areaMetric μ F p T T=1 at UT
  change areaMetric μ F p T N=0 at OT
  have dsmul (f:Plane→ℝ):directional (c•T) f p=c*directional T f p:=by
    unfold directional;rw [map_smul];rfl
  have vscale:directional V F.k p=ρ p*directional N F.k p:=by
    rw [vel];unfold directional;rw [map_smul];rfl
  have EP:areaMetric μ F p S S=c^2:=by
    rw [sc]
    unfold areaMetric at UT ⊢
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination c^2*UT
  have P:areaMetric μ F p (planeD 1 (planeD 0 Φ) z) S =
      -(ρ p)*directional T θ p*c^2:=by
    rw [M,A,sc,dsmul ρ,dsmul F.k,dsmul θ]
    unfold areaMetric at UT OT ⊢
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (c^2*directional T ρ p-c^2*ρ p*directional T F.k p)*OT-c^2*ρ p*directional T θ p*UT
  have Q:areaMetric μ F p S (planeD 1 (planeD 0 Φ) z)=
      -(ρ p)*directional T θ p*c^2:=by
    unfold areaMetric at P ⊢;linear_combination P
  have E:orbitD 1 (fun w=>areaMetric μ F (Φ w) (planeD 0 Φ w) (planeD 0 Φ w)) z=
      2*directional V F.k p*areaMetric μ F p S S+
        areaMetric μ F p (planeD 1 (planeD 0 Φ) z) S+
        areaMetric μ F p S (planeD 1 (planeD 0 Φ) z) :=by
    have H:=direction_flow_pair μ 1 dΦ hk dS dS
    change orbitD 1 (fun w=>areaMetric μ F (Φ w) (planeD 0 Φ w) (planeD 0 Φ w)) z=_ at H
    rw [H]
    unfold areaMetric areaScale flatPair
    ring
  rw [E,vscale,EP,P,Q,frameD_directional,frameD_directional]
  change _=2*ρ p*(directional N F.k p-directional T θ p)*c^2
  ring


end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
