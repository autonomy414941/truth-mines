module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
import Mathlib.Tactic

/-! # The true reparameterized minimizing curve has zero initial area expansion

Changing the affine distance parameter adds only tangential
acceleration. The actual optical normal flow is orthogonal, so
differentiating that cross-pairing and using the genuine
Levi-Civita acceleration shows the pointwise first variation of
the horizontal squared speed is zero. No zero-curvature or
minimal-hypersurface proxy is assumed. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem conformalAcceleration_scale (μ c:ℝ)(k:Plane→ℝ)(p v:Plane):
    conformalAcceleration μ k p (c•v)=c^2•conformalAcceleration μ k p v:=by
  unfold conformalAcceleration directional
  rw [map_smul]
  ext <;> simp [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem actual_reparameterized_geodesic_acceleration {μ:ℝ}{k:Plane→ℝ}
    {β γ:ℝ→Plane}{g:ℝ→ℝ}{s:ℝ}
    (gs:ContDiffAt ℝ 2 g s)(γs:ContDiffAt ℝ 2 γ (g s))
    (nz:deriv g s≠0)
    (eq:β=ᶠ[𝓝 s] fun r=>γ (g r))
    (acc:HasDerivAt (deriv γ) (conformalAcceleration μ k (γ (g s)) (deriv γ (g s))) (g s)):
    ∃c:ℝ,HasDerivAt (deriv β)
      (c•deriv β s+conformalAcceleration μ k (β s) (deriv β s)) s := by
  let d:=deriv g s
  let T:=deriv γ (g s)
  let A:=conformalAcceleration μ k (γ (g s)) T
  have dgs:HasDerivAt g d s:=(gs.differentiableAt (by norm_num)).hasDerivAt
  have D:HasDerivAt β (d•T) s:=
    (((γs.differentiableAt (by norm_num)).hasDerivAt.scomp s dgs).congr_of_eventuallyEq eq)
  have E:deriv β=ᶠ[𝓝 s] fun r=>deriv g r•deriv γ (g r):=by
    filter_upwards [eq.eventuallyEq_nhds,(gs.of_le (by norm_num:(1:ℕ∞ω)≤2)).eventually (by norm_num),
      gs.continuousAt.tendsto.eventually ((γs.of_le (by norm_num:(1:ℕ∞ω)≤2)).eventually (by norm_num))] with r er gr yr
    exact (((yr.differentiableAt (by norm_num)).hasDerivAt.scomp r
      ((gr.differentiableAt (by norm_num)).hasDerivAt)).congr_of_eventuallyEq er).deriv
  have dg':HasDerivAt (deriv g) (deriv (deriv g) s) s:=
    ((gs.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dT:HasDerivAt (fun r=>deriv γ (g r)) (d•A) s:=acc.scomp s dgs
  have H:= (dg'.smul dT).congr_of_eventuallyEq E
  refine ⟨deriv (deriv g) s/d,?_⟩
  rw [D.deriv,eq.self_of_nhds,conformalAcceleration_scale]
  convert H using 1
  ext <;> simp [d,T,A,smul_eq_mul,pow_two] <;> field_simp [nz] <;> ring

private theorem normal_acceleration_pair {μ:ℝ}(hm:μ≠0){k:Plane→ℝ}{p S W:Plane}
    (c:ℝ)(orth:flatPair μ S W=0):
    flatPair μ (c•S+conformalAcceleration μ k p S) W=
      directional W k p*flatPair μ S S := by
  have dir:directional W k p=W.1*orbitD 0 k p+W.2*orbitD 1 k p:=by
    unfold directional
    conv_lhs=>rw [show W=W.1•planarBasis 0+W.2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul];rfl
  have E:flatPair μ (c•S+conformalAcceleration μ k p S) W=
      (c-2*directional S k p)*flatPair μ S W+
        directional W k p*flatPair μ S S:=by
    rw [dir]
    unfold conformalAcceleration flatPair
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp [hm]
    ring
  rw [E,orth,mul_zero,zero_add]

theorem initial_area_expansion_zero {μ:ℝ}(hm:μ≠0){F:Fields}
    {β:ℝ→Plane}{φ:Plane→Plane}{s:ℝ}
    (reg:ContDiffAt ℝ 2 φ (s,0))(kd:DifferentiableAt ℝ F.k (φ (s,0)))
    (init:∀ᶠ u in 𝓝 s,φ (u,0)=β u∧planeD 0 φ (u,0)=deriv β u)
    (orth:∀ᶠ z in 𝓝 ((s,0):Plane),flatPair μ (planeD 0 φ z) (planeD 1 φ z)=0)
    (c:ℝ)(acc:HasDerivAt (deriv β)
       (c•deriv β s+conformalAcceleration μ F.k (β s) (deriv β s)) s):
    orbitD 1 (fun z=>areaMetric μ F (φ z) (planeD 0 φ z) (planeD 0 φ z)) (s,0)=0 := by
  let z:Plane:=(s,0)
  let S:=planeD 0 φ z
  let W:=planeD 1 φ z
  let p:=φ z
  let M:=planeD 0 (planeD 1 φ) z
  have dS:=(planeD_regular reg 0).differentiableAt (by norm_num)
  have dW:=(planeD_regular reg 1).differentiableAt (by norm_num)
  have sz:S=deriv β s:=init.self_of_nhds.2
  have pz:p=β s:=init.self_of_nhds.1
  have dS0:planeD 0 (planeD 0 φ) z=c•S+conformalAcceleration μ F.k p S:=by
    have D:=planeD_space_section dS
    have E:(fun r=>planeD 0 φ (r,0))=ᶠ[𝓝 s] deriv β:=init.mono fun r h=>h.2
    have H:=D.congr_of_eventuallyEq E.symm
    rw [sz,pz]
    exact H.unique acc
  have O0:flatPair μ S W=0:=orth.self_of_nhds
  have OD:orbitD 0 (fun z=>flatPair μ (planeD 0 φ z) (planeD 1 φ z)) z=0:=by
    change directional (planarBasis 0) _ z=0
    have E:(fun z=>flatPair μ (planeD 0 φ z) (planeD 1 φ z))=ᶠ[𝓝 z] (fun _=>0):=orth
    rw [directional_congr _ E,directional_const]
  rw [direction_flat_pair μ 0 dS dW,dS0,normal_acceleration_pair hm c O0] at OD
  change directional W F.k p*flatPair μ S S+flatPair μ S M=0 at OD
  have sym:flatPair μ M S=flatPair μ S M:=by unfold flatPair;ring
  have E:(fun z=>areaMetric μ F (φ z) (planeD 0 φ z) (planeD 0 φ z))=
      (fun z=>conformalAreaPair μ F.k (φ z) (planeD 0 φ z) (planeD 0 φ z)):=by
    funext z
    simp [conformalAreaPair,smul_eq_mul,areaMetric,areaScale]
  rw [E,direction_flow_pair μ 1 (reg.differentiableAt (by norm_num)) kd dS dS,planeD_mixed reg]
  change Real.exp (2*F.k p)*(2*directional W F.k p*flatPair μ S S+flatPair μ M S+flatPair μ S M)=0
  rw [sym]
  have H:2*directional W F.k p*flatPair μ S S+flatPair μ S M+flatPair μ S M=0:=by linarith only [OD]
  rw [H,mul_zero]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
