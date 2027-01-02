/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalExpansionFocusing
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalExpansionFocusing
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
import Mathlib.Tactic

/-! # True lapse-normal derivatives on the actual varied meridian

The parameters are those of the smooth optical geodesic family; the local
angle is recovered by the native inverse theorem, not supplied as an
extra hypothesis. The true weighted arclength is the ordinary area speed
of the native comparison fields.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

/-- Actual area per unit azimuth and meridional parameter. -/
def lapseFlowDensity (S : Space) (W : GlobalTwist S) (φ : OrbitPlane→OrbitPlane)
    (z : OrbitPlane) : ℝ :=
  areaSpeed S.μ (comparisonFields S W) (φ z) (planeD 0 φ z)

def lapseFlowSquaredSpeed (S : Space) (W : GlobalTwist S) (φ : OrbitPlane→OrbitPlane)
    (z : OrbitPlane) : ℝ :=
  squaredMeridianSpeed S.μ (comparisonFields S W) φ z

/-- Mean curvature over the lapse, as a scalar on the true parameter strip.
The pointwise theorem identifies it with the geometric shape trace. -/
def lapseFlowExpansion (S : Space) (W : GlobalTwist S) (φ : OrbitPlane→OrbitPlane)
    (z : OrbitPlane) : ℝ :=
  orbitD 1 (lapseFlowSquaredSpeed S W φ) z /
    (2 * (S.U (φ z))^2 * lapseFlowSquaredSpeed S W φ z)

def lapseFlowMean (S : Space) (W : GlobalTwist S) (φ : OrbitPlane→OrbitPlane)
    (z : OrbitPlane) : ℝ := S.U (φ z)*lapseFlowExpansion S W φ z

/-- The physical unit normal from the actual velocity. -/
def lapseFlowNormal (S : Space) (φ : OrbitPlane→OrbitPlane) (z : OrbitPlane) (i : OrbitSlot) : ℝ :=
  (if i=0 then (planeD 1 φ z).1 else (planeD 1 φ z).2)/S.U (φ z)

def lapseFlowAngular (S : Space) (φ : OrbitPlane→OrbitPlane) (z : OrbitPlane) : ℝ :=
  (∑ i:OrbitSlot,lapseFlowNormal S φ z i*orbD i S.V (φ z))/S.V (φ z)

def lapseFlowSecondFormSq (S : Space) (W : GlobalTwist S) (φ : OrbitPlane→OrbitPlane)
    (z : OrbitPlane) : ℝ :=
  (lapseFlowMean S W φ z-lapseFlowAngular S φ z)^2+(lapseFlowAngular S φ z)^2

def lapseFlowTwistNormal (S : Space) (W : GlobalTwist S) (φ : OrbitPlane→OrbitPlane)
    (z : OrbitPlane) : ℝ :=
  ∑ i:OrbitSlot,spatialTwistB S W (φ z) i*lapseFlowNormal S φ z i

private theorem lapseFlow_frame_scale (S : Space) (W : GlobalTwist S) (θ : OrbitPlane→ℝ)
    {q : OrbitPlane} (hp : q∈Exterior) (i : OrbitSlot) :
    S.V q*tangentFrame S.μ (comparisonFields S W).k θ q i=lapseTangent S θ q i ∧
    S.V q*normalFrame S.μ (comparisonFields S W).k θ q i=lapseNormal S θ q i := by
  have V0 := V_pos S hp
  have E : Real.exp (-(comparisonFields S W).k q)=Real.exp (-S.a q)/S.V q := by
    change Real.exp (-(S.a q+Real.log (S.V q)))=_
    rw [show -(S.a q+Real.log (S.V q)) = -S.a q-Real.log (S.V q) by ring,
      Real.exp_sub,Real.exp_log V0]
  constructor
  · simp only [lapseTangent,tangentFrame,E]
    fin_cases i <;> norm_num <;> field_simp [V0.ne',S.μ_pos.ne']
  · simp only [lapseNormal,normalFrame,E]
    fin_cases i <;> norm_num <;> field_simp [V0.ne',S.μ_pos.ne']

private theorem lapseFlow_weighted_curvature (S : Space) (W : GlobalTwist S)
    (θ : OrbitPlane→ℝ) {q : OrbitPlane} (hp : q∈Exterior) :
    S.V q*(frameD (normalFrame S.μ (comparisonFields S W).k θ) (comparisonFields S W).k q -
      frameD (tangentFrame S.μ (comparisonFields S W).k θ) θ q) =
      lapseMeanCurvature S θ q := by
  let F:=comparisonFields S W
  have sn(f:OrbitPlane→ℝ): S.V q*frameD (normalFrame S.μ F.k θ) f q =
      frameD (lapseNormal S θ) f q := by
    unfold frameD
    rw [mul_add,←mul_assoc,←mul_assoc,(lapseFlow_frame_scale S W θ hp 0).2,
      (lapseFlow_frame_scale S W θ hp 1).2]
  have st(f:OrbitPlane→ℝ): S.V q*frameD (tangentFrame S.μ F.k θ) f q =
      frameD (lapseTangent S θ) f q := by
    unfold frameD
    rw [mul_add,←mul_assoc,←mul_assoc,(lapseFlow_frame_scale S W θ hp 0).1,
      (lapseFlow_frame_scale S W θ hp 1).1]
  have hs (i:OrbitSlot):orbitD i F.k q=orbitD i S.a q+orbitD i (fun p=>Real.log (S.V p)) q :=
    directional_add_real _ (S.a_smooth.differentiable (by simp) q)
      (((V_smooth S).differentiable (by simp) q).log (V_pos S hp).ne')
  have hn : frameD (lapseNormal S θ) F.k q =
      frameD (lapseNormal S θ) S.a q+frameD (lapseNormal S θ) S.V q/S.V q := by
    have l:=frameD_log (lapseNormal S θ) ((V_smooth S).differentiable (by simp) q) (V_pos S hp)
    simp only [frameD,hs] at l ⊢
    linear_combination l
  change S.V q*(frameD (normalFrame S.μ F.k θ) F.k q-
    frameD (tangentFrame S.μ F.k θ) θ q)=_
  rw [mul_sub,sn,st,hn]
  unfold lapseMeanCurvature lapseMeridianCurvature lapseAngularCurvature
  ring

private theorem lapseFlow_orth_optical (S : Space) (W : GlobalTwist S) {p v w : OrbitPlane}
    (hp : p∈Exterior)
    (ho : conformalAreaPair S.μ (fun q=>S.a q-Real.log (S.U q)) p v w=0) :
    areaMetric S.μ (comparisonFields S W) p v w=0 := by
  let F:=comparisonFields S W
  have ρ0 : 0<orbitRadius F p := mul_pos (U_pos S hp) (V_pos S hp)
  rw [optical_pair_comparison ρ0]
  have h : F.k p-Real.log (orbitRadius F p)=S.a p-Real.log (S.U p) := by
    change S.a p+Real.log (S.V p)-Real.log (S.U p*S.V p)=_
    rw [Real.log_mul (U_pos S hp).ne' (V_pos S hp).ne']
    ring
  unfold conformalAreaPair at ho ⊢
  simp only [smul_apply,smul_eq_mul,h]
  rw [show Real.exp (2*(S.a p-Real.log (S.U p))) * flatAreaPair S.μ v w = 0 from ho,mul_zero]

private theorem lapseFlow_mean_diff (S : Space) {θ : OrbitPlane→ℝ} {q : OrbitPlane}
    (hq : q∈Exterior) (hθ : ContDiffAt ℝ 2 θ q) :
    DifferentiableAt ℝ (lapseMeanCurvature S θ) q := by
  have ha : ContDiffAt ℝ 2 S.a q := S.a_smooth.contDiffAt.of_le (by simp)
  have hk : DifferentiableAt ℝ (lapseMeridianCurvature S θ) q :=
    kappa_differentiable ha hθ
  have dN (i:OrbitSlot) := (frame_component_differentiable S.μ
    (ha.differentiableAt (by simp)) (hθ.differentiableAt (by simp)) i).2
  have dV (i:OrbitSlot):DifferentiableAt ℝ (orbitD i S.V) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) ((V_smooth S).contDiffAt.of_le (by simp))).differentiableAt (by simp)
  have nv : DifferentiableAt ℝ (frameD (lapseNormal S θ) S.V) q :=
    ((dN 0).mul (dV 0)).add ((dN 1).mul (dV 1))
  have ang : DifferentiableAt ℝ (lapseAngularCurvature S θ) q := by
    have vi : DifferentiableAt ℝ (fun x=>(S.V x)⁻¹) q :=
      (hasDerivAt_inv (V_pos S hq).ne').differentiableAt.comp q ((V_smooth S).differentiable (by simp) q)
    unfold lapseAngularCurvature
    simp only [div_eq_mul_inv]
    exact nv.mul vi
  exact hk.add ang

/-- The exact pointwise geometry of the true optical normal variation.
All local geodesic hypotheses are supplied by the compact optical flow. -/
theorem lapseFlow_pointwise (S : Space) (W : GlobalTwist S)
    {φ : OrbitPlane→OrbitPlane} {z : OrbitPlane}
    (hp : φ z∈Exterior) (reg : ContDiffAt ℝ 3 φ z) (nz : planeD 0 φ z≠0)
    (unit : ∀ᶠ x in 𝓝 z, conformalAreaPair S.μ (fun p=>S.a p-Real.log (S.U p))
      (φ x) (planeD 1 φ x) (planeD 1 φ x)=1)
    (orth : ∀ᶠ x in 𝓝 z, conformalAreaPair S.μ (fun p=>S.a p-Real.log (S.U p))
      (φ x) (planeD 0 φ x) (planeD 1 φ x)=0)
    (geo : ∀ᶠ x in 𝓝 z,planeD 1 (planeD 1 φ) x=
      conformalAcceleration S.μ (fun p=>S.a p-Real.log (S.U p)) (φ x) (planeD 1 φ x)) :
    HasDerivAt (fun t=>lapseFlowExpansion S W φ (z.1,t))
      (-lapseFlowSecondFormSq S W φ z-2*(lapseFlowTwistNormal S W φ z)^2) z.2 ∧
    HasDerivAt (fun t=>lapseFlowDensity S W φ (z.1,t))
      (S.U (φ z)*lapseFlowMean S W φ z*lapseFlowDensity S W φ z) z.2 ∧
    (∃θ:OrbitPlane→ℝ, ContDiffAt ℝ 2 θ (φ z) ∧
      lapseFlowNormal S φ z=lapseNormal S θ (φ z) ∧
      lapseFlowMean S W φ z=lapseMeanCurvature S θ (φ z) ∧
      lapseFlowSecondFormSq S W φ z=lapseSecondFormSq S θ (φ z) ∧
      HasDerivAt (fun t=>S.U (φ (z.1,t)))
        (S.U (φ z)*frameD (lapseNormal S θ) S.U (φ z)) z.2 ∧
      HasDerivAt (fun t=>lapseFlowMean S W φ (z.1,t))
        (-lapseSurfaceLap S θ S.U (φ z)-
          (lapseNormalRicci S θ (φ z)+lapseSecondFormSq S θ (φ z))*S.U (φ z)) z.2) := by
  let q:=φ z
  let F:=comparisonFields S W
  let E:=lapseFlowSquaredSpeed S W φ
  let R:=lapseFlowExpansion S W φ
  let l:=fun p=>Real.log (S.U p)
  have dA : ContDiffAt ℝ 2 S.a q := S.a_smooth.contDiffAt.of_le (by simp)
  have dU : ContDiffAt ℝ 2 S.U q := (U_smooth S).contDiffAt.of_le (by simp)
  have U0:=U_pos S hp
  obtain ⟨θ,hθ,vel,turn⟩:=wavefront_geodesic_angle S.μ_pos.ne' reg dA (dU.log U0.ne')
    nz unit orth.self_of_nhds geo
  let N:=lapseNormal S θ
  let NA:=normalFrame S.μ F.k θ
  let TA:=tangentFrame S.μ F.k θ
  let H:=lapseMeanCurvature S θ
  have im : ∀ᶠ w in 𝓝 z,φ w∈Exterior :=
    reg.continuousAt.tendsto.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have velH : planeD 1 φ=ᶠ[𝓝 z] fun w=>S.U (φ w)•framePlane (N (φ w)) := by
    filter_upwards [vel,im] with w h hw
    exact h.trans (by rw [Real.exp_log (U_pos S hw)])
  have velA : planeD 1 φ=ᶠ[𝓝 z] fun w=>orbitRadius F (φ w)•framePlane (NA (φ w)) := by
    filter_upwards [velH,im] with w v hw
    rw [v]
    have e : framePlane (N (φ w))=S.V (φ w)•framePlane (NA (φ w)) := by
      apply Prod.ext
      · exact (lapseFlow_frame_scale S W θ hw 0).2.symm
      · exact (lapseFlow_frame_scale S W θ hw 1).2.symm
    rw [e,smul_smul]
    rfl
  have Eq : ∀ᶠ w in 𝓝 z, orbitD 1 E w=2*S.U (φ w)*H (φ w)*E w := by
    filter_upwards [reg.eventually (by norm_num),reg.continuousAt.tendsto.eventually (hθ.eventually (by norm_num)),
      im,velA.eventuallyEq_nhds,orth] with w rw' θw hw vw ow
    have v0 := V_pos S hw
    have u0 := U_pos S hw
    have kd : DifferentiableAt ℝ F.k (φ w) :=
      (S.a_smooth.differentiable (by simp) _).add
        (((V_smooth S).differentiable (by simp) _).log v0.ne')
    have ρd : DifferentiableAt ℝ (orbitRadius F) (φ w) :=
      ((U_smooth S).differentiable (by simp) _).mul ((V_smooth S).differentiable (by simp) _)
    have ow' : areaMetric S.μ F (φ w) (planeD 0 φ w) (planeD 1 φ w)=0 :=
      lapseFlow_orth_optical S W hw ow
    rw [vw.self_of_nhds,metric_pair_comparison,map_smul,smul_eq_mul] at ow'
    have Q : areaMetric S.μ F (φ w) (planeD 0 φ w) (framePlane (NA (φ w)))=0 := by
      rw [metric_pair_comparison]
      exact (mul_eq_zero.mp ow').resolve_left (mul_pos u0 v0).ne'
    have d := optical_area_speed_jet S.μ_pos.ne' (θ:=θ) (ρ:=orbitRadius F)
      (rw'.of_le (by norm_num)) kd ρd (θw.differentiableAt (by norm_num)) vw Q
    change orbitD 1 E w=2*orbitRadius F (φ w)*
      (frameD NA F.k (φ w)-frameD TA θ (φ w))*E w at d
    calc orbitD 1 E w = _ := d
      _ = _ := by
        change 2*(S.U (φ w)*S.V (φ w))*(frameD NA F.k (φ w)-frameD TA θ (φ w))*E w=_
        rw [show 2*(S.U (φ w)*S.V (φ w))*(frameD NA F.k (φ w)-frameD TA θ (φ w))=
          2*S.U (φ w)*(S.V (φ w)*(frameD NA F.k (φ w)-frameD TA θ (φ w))) by ring,
          lapseFlow_weighted_curvature S W θ hw]
  have Ep : 0 < E z := squared_speed_positive S.μ_pos.ne' nz
  have Epos : ∀ᶠ w in 𝓝 z,0<E w :=
    (planeD_regular (reg.of_le (by norm_num)) 0).continuousAt.eventually (eventually_ne_nhds nz) |>.mono
      (fun w hw=>squared_speed_positive S.μ_pos.ne' hw)
  have R_eq : R=ᶠ[𝓝 z] fun w=>H (φ w)/S.U (φ w) := by
    filter_upwards [Eq,im,Epos] with w he hw ep
    change orbitD 1 E w/(2*(S.U (φ w))^2*E w)=_
    rw [he]
    field_simp [(U_pos S hw).ne',ep.ne']
  have Hd := lapseFlow_mean_diff S hp hθ
  have Ud := (U_smooth S).differentiable (by simp) q
  have φd := reg.differentiableAt (by norm_num)
  have hscale (f:OrbitPlane→ℝ): directional (planeD 1 φ z) f q =
      S.U q*frameD N f q := by
    rw [velH.self_of_nhds,frameD_directional]
    change directional (S.U q•framePlane (N q)) f q=_
    unfold directional
    rw [map_smul]
    rfl
  have HdP : HasDerivAt (fun t=>H (φ (z.1,t)))
      (S.U q*frameD N H q) z.2 := by
    have A := Hd.hasFDerivAt.comp_hasDerivAt z.2 (planeD_time_section φd)
    change HasDerivAt _ (directional (planeD 1 φ z) H q) z.2 at A
    rw [hscale] at A
    exact A
  have UdP : HasDerivAt (fun t=>S.U (φ (z.1,t)))
      (S.U q*frameD N S.U q) z.2 := by
    have A := Ud.hasFDerivAt.comp_hasDerivAt z.2 (planeD_time_section φd)
    change HasDerivAt _ (directional (planeD 1 φ z) S.U q) z.2 at A
    rw [hscale] at A
    exact A
  have R_slice : (fun t=>R (z.1,t))=ᶠ[𝓝 z.2] fun t=>H (φ (z.1,t))/S.U (φ (z.1,t)) := by
    have t : Tendsto (fun t:ℝ=>(z.1,t)) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact t.eventually R_eq
  have H_eq : lapseFlowMean S W φ z=H q := by
    unfold lapseFlowMean
    rw [show lapseFlowExpansion S W φ z=H q/S.U q from R_eq.self_of_nhds]
    change S.U q*(H q/S.U q)=H q
    have hq0 : S.U q≠0 := U0.ne'
    field_simp [hq0]
  have N_eq : lapseFlowNormal S φ z=N q := by
    funext i
    fin_cases i <;> simp [lapseFlowNormal,velH.self_of_nhds,framePlane,smul_eq_mul,U0.ne',q]
  have Ang : lapseFlowAngular S φ z=lapseAngularCurvature S θ q := by
    unfold lapseFlowAngular lapseAngularCurvature
    rw [N_eq]
    simp [Fin.sum_univ_two,frameD,N,q]
  have II_eq : lapseFlowSecondFormSq S W φ z=lapseSecondFormSq S θ q := by
    rw [lapseFlowSecondFormSq,H_eq,Ang]
    dsimp only [H,lapseSecondFormSq,lapseMeanCurvature]
    ring
  have B_eq : 2*(lapseFlowTwistNormal S W φ z)^2=lapseNormalSubstatic S θ q := by
    rw [lapseFlowTwistNormal,N_eq,lapseNormal_substatic_eq S W hp]
  have Hrate:=lapseNormal_mean_rate S hp hθ turn
  have Jac:=lapseNormal_jacobi S hp (hθ.differentiableAt (by simp))
  have Rder : HasDerivAt (fun t=>R (z.1,t))
      (-lapseFlowSecondFormSq S W φ z-2*(lapseFlowTwistNormal S W φ z)^2) z.2 := by
    have A:HasDerivAt (fun t=>H (φ (z.1,t))/S.U (φ (z.1,t))) _
      z.2:=HdP.div UdP U0.ne'
    convert A.congr_of_eventuallyEq R_slice using 1
    rw [II_eq,B_eq,show S.U q*frameD N H q=_
      from Hrate,Jac]
    field_simp [U0.ne']
    ring
  have Hslice : (fun t=>lapseFlowMean S W φ (z.1,t))=ᶠ[𝓝 z.2] fun t=>H (φ (z.1,t)) := by
    have t : Tendsto (fun t:ℝ=>(z.1,t)) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    filter_upwards [t.eventually R_eq,t.eventually im] with u he hu
    change S.U (φ (z.1,u))*R (z.1,u)=_
    rw [he]
    field_simp [(U_pos S hu).ne']
  refine ⟨Rder,?_,θ,hθ,N_eq,H_eq,II_eq,UdP,?_⟩
  · have kd : DifferentiableAt ℝ F.k q :=
      (S.a_smooth.differentiable (by simp) q).add
        (((V_smooth S).differentiable (by simp) q).log (V_pos S hp).ne')
    have Ed : DifferentiableAt ℝ E z := by
      have K := kd.comp z φd
      have B := (planeD_regular (reg.of_le (by norm_num)) 0).differentiableAt (by norm_num)
      have D : DifferentiableAt ℝ
          (fun w=>Real.exp (2*F.k (φ w))*(S.μ^2*(planeD 0 φ w).1*(planeD 0 φ w).1+
            (planeD 0 φ w).2*(planeD 0 φ w).2)) z :=
        (K.const_mul 2).exp.mul (((B.fst.const_mul (S.μ^2)).mul B.fst).add (B.snd.mul B.snd))
      convert D using 1
      funext w
      simp only [E,lapseFlowSquaredSpeed,squaredMeridianSpeed,metric_pair_comparison,
        conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,F]
    have Eder:=orbitD_time_section Ed
    have dd := (Real.hasDerivAt_sqrt Ep.ne').comp z.2 Eder
    have den_eq : lapseFlowDensity S W φ=ᶠ[𝓝 z] fun w=>Real.sqrt (E w) := by
      filter_upwards [im] with w hw
      have sq := areaSpeed_sq S.μ F (V_pos S hw) (planeD 0 φ w)
      change (lapseFlowDensity S W φ w)^2=E w at sq
      rw [←sq]
      exact (Real.sqrt_sq (show 0≤lapseFlowDensity S W φ w from areaSpeed_nonneg S.μ F _ _)).symm
    have den_slice : (fun t=>lapseFlowDensity S W φ (z.1,t))=ᶠ[𝓝 z.2]
        fun t=>Real.sqrt (E (z.1,t)) := by
      have t : Tendsto (fun t:ℝ=>(z.1,t)) (𝓝 z.2) (𝓝 z) :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto
      exact t.eventually den_eq
    convert dd.congr_of_eventuallyEq den_slice using 1
    rw [Eq.self_of_nhds, H_eq, den_eq.self_of_nhds]
    have E0:=Real.sqrt_pos.2 Ep
    field_simp [E0.ne']
    rw [Real.sq_sqrt Ep.le]
  · rw [←Hrate]
    exact HdP.congr_of_eventuallyEq Hslice

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
