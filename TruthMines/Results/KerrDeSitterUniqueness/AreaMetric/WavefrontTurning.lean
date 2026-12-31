module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalAreaSpeed
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WavefrontInversion
import Mathlib.Tactic

/-! # Actual local optical turning law

The local angle and the geodesic equation are both recovered from the
true smooth variation. Its local inverse transports the normal
velocity and its acceleration; therefore the turning identity holds
on an open neighborhood, as required for differentiating it. -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open Comparison Bochner
local notation "Plane" => (ℝ × ℝ)

def conformalAcceleration (μ:ℝ)(b:Plane→ℝ)(p V:Plane):Plane:=
  -(2*directional V b p)•V+(μ^2*V.1^2+V.2^2)•
    (μ⁻¹^2*orbitD 0 b p,orbitD 1 b p)

theorem normal_coordinate_geodesic_condition {μ:ℝ}(hm:μ≠0){b θ:Plane→ℝ}{p:Plane}
    (hb:DifferentiableAt ℝ b p)(hθ:DifferentiableAt ℝ θ p)
    (acc:let N:=fun q=>framePlane (normalFrame μ b θ q)
      fderiv ℝ N p (N p)=conformalAcceleration μ b p (N p)):
    let N:=normalFrame μ b θ
    ∀j:OrbitSlot,frameD N (fun x=>N x j) p+
      (∑ i,∑ n,N p i*N p n*horizontalΓ (conformalBase μ b) p j i n)=0 := by
  dsimp only
  let N:=fun q=>framePlane (normalFrame μ b θ q)
  have dN:DifferentiableAt ℝ N p:=
    ((frame_component_differentiable μ hb hθ 0).2).prodMk
      ((frame_component_differentiable μ hb hθ 1).2)
  have X: fderiv ℝ (fun q=>(N q).1) p=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ N p):=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p dN.hasFDerivAt).fderiv
  have Y: fderiv ℝ (fun q=>(N q).2) p=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ N p):=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p dN.hasFDerivAt).fderiv
  have A:fderiv ℝ N p (N p)=conformalAcceleration μ b p (N p):=acc
  have D : directional (N p) b p=(N p).1*orbitD 0 b p+(N p).2*orbitD 1 b p:=by
    unfold directional
    conv_lhs=>rw [show N p=(N p).1•planarBasis 0+(N p).2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul]
    rfl
  intro j
  rw [frameD_directional]
  change directional (N p) (fun x=>normalFrame μ b θ x j) p+_ =0
  fin_cases j
  · change (fderiv ℝ (fun q=>(N q).1) p) (N p)+_ =0
    rw [X,ContinuousLinearMap.comp_apply,A]
    change (conformalAcceleration μ b p (N p)).1+_=0
    unfold conformalAcceleration
    rw [D]
    norm_num [Fin.sum_univ_two,horizontal_conformal_symbol hm hb,conformalSymbols,N,framePlane]
    <;> field_simp [hm] <;> ring
  · change (fderiv ℝ (fun q=>(N q).2) p) (N p)+_ =0
    rw [Y,ContinuousLinearMap.comp_apply,A]
    change (conformalAcceleration μ b p (N p)).2+_=0
    unfold conformalAcceleration
    rw [D]
    norm_num [Fin.sum_univ_two,horizontal_conformal_symbol hm hb,conformalSymbols,N,framePlane]
    <;> field_simp [hm] <;> ring

/-- The actual family supplies a local optical turning law in the
original area frame, and the same local angle represents its
normal velocity multiplied by the positive optical lapse. -/
theorem wavefront_geodesic_angle {μ:ℝ}(hm:μ≠0){k l:Plane→ℝ}{Φ:Plane→Plane}{z:Plane}
    (reg:ContDiffAt ℝ 3 Φ z)(hk:ContDiffAt ℝ 2 k (Φ z))(hl:ContDiffAt ℝ 2 l (Φ z))
    (regular:planeD 0 Φ z≠0)
    (unit:∀ᶠ x in 𝓝 z,conformalAreaPair μ (fun p=>k p-l p) (Φ x) (planeD 1 Φ x) (planeD 1 Φ x)=1)
    (orth:conformalAreaPair μ (fun p=>k p-l p) (Φ z) (planeD 0 Φ z) (planeD 1 Φ z)=0)
    (geo:∀ᶠ w in 𝓝 z,planeD 1 (planeD 1 Φ) w=conformalAcceleration μ (fun p=>k p-l p) (Φ w) (planeD 1 Φ w)):
    ∃θ:Plane→ℝ,ContDiffAt ℝ 2 θ (Φ z) ∧
      (planeD 1 Φ=ᶠ[𝓝 z] fun w=>Real.exp (l (Φ w))•framePlane (normalFrame μ k θ (Φ w))) ∧
      ((fun p=>frameD (normalFrame μ k θ) θ p+frameD (tangentFrame μ k θ) k p)
        =ᶠ[𝓝 (Φ z)] frameD (tangentFrame μ k θ) l) := by
  let b:=fun p=>k p-l p
  obtain ⟨θ,I,hθ,hI,RI,E⟩:=wavefront_actual_local_angle hm reg (hk.sub hl) regular unit orth
  let N:=fun p=>framePlane (normalFrame μ b θ p)
  have LI:∀ᶠ w in 𝓝 z,I (Φ w)=w:=E.mono (fun w hw=>hw.1)
  have Iz:I (Φ z)=z:=LI.self_of_nhds
  have IT:Tendsto I (𝓝 (Φ z)) (𝓝 z):=by
    have h:=hI.continuousAt.tendsto;rw [Iz] at h;exact h
  have vel:planeD 1 Φ=ᶠ[𝓝 z] fun w=>N (Φ w):=by
    filter_upwards [E] with w hw
    exact Prod.ext hw.2.1 hw.2.2
  have scale(p:Plane):N p=Real.exp (l p)•framePlane (normalFrame μ k θ p):=by
    have e:Real.exp (-b p)=Real.exp (l p)*Real.exp (-k p):=by
      rw [←Real.exp_add];congr 1;dsimp [b];ring
    ext <;> simp [N,framePlane,normalFrame,e,smul_eq_mul] <;> ring
  refine ⟨θ,hθ,vel.trans (Eventually.of_forall fun w=>scale (Φ w)),?_⟩
  filter_upwards [RI, IT.eventually geo,IT.eventually vel,IT.eventually vel.eventuallyEq_nhds,
    IT.eventually ((reg.of_le (by norm_num:(2:ℕ∞ω)≤3)).eventually (by norm_num)),
    (hk.of_le (by norm_num:(1:ℕ∞ω)≤2)).eventually (by norm_num),
    (hl.of_le (by norm_num:(1:ℕ∞ω)≤2)).eventually (by norm_num),
    (hθ.of_le (by norm_num:(1:ℕ∞ω)≤2)).eventually (by norm_num)] with p rI pg pv pe preg pk pl pt
  have hbd: DifferentiableAt ℝ b p:=(pk.sub pl).differentiableAt (by norm_num)
  have htd:=pt.differentiableAt (by norm_num)
  apply optical_normal_condition hm (pk.differentiableAt (by norm_num)) htd (pl.differentiableAt (by norm_num))
  apply normal_coordinate_geodesic_condition hm hbd htd
  change fderiv ℝ N p (N p)=conformalAcceleration μ b p (N p)
  have dN:DifferentiableAt ℝ N p:=
    ((frame_component_differentiable μ hbd htd 0).2).prodMk
      ((frame_component_differentiable μ hbd htd 1).2)
  have dV:=(planeD_regular preg 1).differentiableAt (by norm_num)
  have dΦ:=preg.differentiableAt (by norm_num)
  have C: fderiv ℝ (fun w=>N (Φ w)) (I p)=(fderiv ℝ N p).comp (fderiv ℝ Φ (I p)) :=
    (show HasFDerivAt N (fderiv ℝ N p) (Φ (I p)) by rw [rI];exact dN.hasFDerivAt).comp (I p) dΦ.hasFDerivAt |>.fderiv
  have fEq:=pe.fderiv_eq (𝕜:=ℝ)
  have M:=planeD_eq_fderiv 1 dV
  rw [fEq,C,ContinuousLinearMap.comp_apply,←planeD_eq_fderiv 1 dΦ] at M
  change planeD 1 Φ (I p)=N (Φ (I p)) at pv
  rw [rI] at pv
  rw [pv] at M
  change planeD 1 (planeD 1 Φ) (I p)=conformalAcceleration μ b (Φ (I p)) (planeD 1 Φ (I p)) at pg
  rw [rI,pv] at pg
  exact M.symm.trans pg

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
