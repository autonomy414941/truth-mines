/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSplitCoordinateTransport
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedScalarJetLimit
import Mathlib.Tactic

/-! Actual scalar and substatic equations in an admitted transverse
split chart. The equations are transported from the same represented
cylinder; no diagonal curvature calculation, separation equation or
extension of the positive lapse is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Function Matrix
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def splitCoordinateLapseRatio (g:OrbitPlane→OrbitMatrix)(U V:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  splitCoordinateTrace g U p/U p+splitCoordinateDot g U V p/(U p*V p)

def splitCoordinateTwistB (V Y:OrbitPlane→ℝ)(p:OrbitPlane)(i:OrbitSlot):ℝ:=
  orbitD i Y p/(2*(V p)^2)

def splitCoordinateTwistSq (g:OrbitPlane→OrbitMatrix)(V Y:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  splitCoordinateDot g Y Y p/(4*(V p)^4)

def splitCoordinateSubstaticBase (g:OrbitPlane→OrbitMatrix)(U V:OrbitPlane→ℝ)
    (p:OrbitPlane)(i j:OrbitSlot):ℝ:=
  splitCoordinateRicci g p i j-splitCoordinateHess g V p i j/V p-
    splitCoordinateHess g U p i j/U p+splitCoordinateLapseRatio g U V p*g p i j

def splitCoordinateSubstaticAngular (g:OrbitPlane→OrbitMatrix)(U V:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  -splitCoordinateTrace g V p/V p-splitCoordinateDot g U V p/(U p*V p)+splitCoordinateLapseRatio g U V p

private theorem packed_lap {f:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z):
    conformalLaplacian 1 (f∘microscopicEuclidean) (euclideanPlane z)=Δ f z:=by
  rw [euclidean_laplacian_eq_partial_sum hf,Fin.sum_univ_two]
  change 1⁻¹^2*orbitD 0 (orbitD 0 (f∘microscopicEuclidean)) (euclideanPlane z)+
    orbitD 1 (orbitD 1 (f∘microscopicEuclidean)) (euclideanPlane z)=_
  rw [show orbitD 0 (orbitD 0 (f∘microscopicEuclidean)) (euclideanPlane z)=_ from packed_second_jet hf 0 0,
    show orbitD 1 (orbitD 1 (f∘microscopicEuclidean)) (euclideanPlane z)=_ from packed_second_jet hf 1 1]
  norm_num

private theorem packed_dot {f h:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z)(hh:ContDiffAt ℝ ∞ h z):
    conformalDot 1 (f∘microscopicEuclidean) (h∘microscopicEuclidean) (euclideanPlane z)=physicalGradientDot f h z:=by
  unfold physicalGradientDot
  rw [Fin.sum_univ_two]
  change 1⁻¹^2*(orbitD 0 (f∘microscopicEuclidean) (euclideanPlane z)*
    orbitD 0 (h∘microscopicEuclidean) (euclideanPlane z))+
    orbitD 1 (f∘microscopicEuclidean) (euclideanPlane z)*
    orbitD 1 (h∘microscopicEuclidean) (euclideanPlane z)=_
  rw [show orbitD 0 (f∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hf 0,
    show orbitD 0 (h∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hh 0,
    show orbitD 1 (f∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hf 1,
    show orbitD 1 (h∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hh 1]
  norm_num

private theorem packed_smooth {f:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z):
    ContDiffAt ℝ ∞ (f∘microscopicEuclidean) (euclideanPlane z):=
  (show ContDiffAt ℝ ∞ f (microscopicEuclidean (euclideanPlane z)) by
    rw [microscopicEuclidean_leftInv];exact hf).comp _ microscopicEuclidean_smooth.contDiffAt

private theorem packed_lap_mul {f h:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z)(hh:ContDiffAt ℝ ∞ h z):
    Δ (fun w=>f w*h w) z=h z*Δ f z+f z*Δ h z+2*physicalGradientDot f h z:=by
  have E:=AreaMetric.lap_mul 1 ((packed_smooth hf).of_le (by simp)) ((packed_smooth hh).of_le (by simp))
  change conformalLaplacian 1 ((fun w=>f w*h w)∘microscopicEuclidean) (euclideanPlane z)=_ at E
  rw [packed_lap (hf.mul hh),packed_lap hf,packed_lap hh,packed_dot hf hh] at E
  simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using E

private theorem packed_dot_mul_left {f h k:E₂→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f z)(hh:ContDiffAt ℝ ∞ h z)(hk:ContDiffAt ℝ ∞ k z):
    physicalGradientDot (fun w=>f w*h w) k z=h z*physicalGradientDot f k z+f z*physicalGradientDot h k z:=by
  have E:=AreaMetric.dot_mul_left 1 (h:=k∘microscopicEuclidean)
    ((packed_smooth hf).differentiableAt (by simp)) ((packed_smooth hh).differentiableAt (by simp))
  change conformalDot 1 ((fun w=>f w*h w)∘microscopicEuclidean) (k∘microscopicEuclidean) (euclideanPlane z)=_ at E
  rw [packed_dot (hf.mul hh) hk,packed_dot hf hk,packed_dot hh hk] at E
  simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using E

private theorem packed_dot_log {f h:E₂→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f z)(hh:ContDiffAt ℝ ∞ h z)(hp:0<h z):
    physicalGradientDot f (fun w=>Real.log (h w)) z=(h z)⁻¹*physicalGradientDot f h z:=by
  have ha:0<(h∘microscopicEuclidean) (euclideanPlane z):=by
    simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using hp
  have E:=AreaMetric.dot_chain_right 1 (f∘microscopicEuclidean)
    ((packed_smooth hh).differentiableAt (by simp)) (Real.hasDerivAt_log ha.ne')
  change conformalDot 1 (f∘microscopicEuclidean)
    ((fun w=>Real.log (h w))∘microscopicEuclidean) (euclideanPlane z)=_ at E
  rw [packed_dot hf (hh.log hp.ne'),packed_dot hf hh] at E
  simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using E

private theorem packed_dot_comm (f h:E₂→ℝ)(z:E₂):
    physicalGradientDot f h z=physicalGradientDot h f z:=by
  simp only [physicalGradientDot,mul_comm]

private theorem packed_lap_log {f:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z)(hp:0<f z):
    Δ (fun w=>Real.log (f w)) z= -(f z^2)⁻¹*physicalGradientDot f f z+(f z)⁻¹*Δ f z:=by
  have ha:0<(f∘microscopicEuclidean) (euclideanPlane z):=by
    simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using hp
  have H:∀ᶠ s in 𝓝 ((f∘microscopicEuclidean) (euclideanPlane z)),
      HasDerivAt Real.log s⁻¹ s:=
    (eventually_ne_nhds ha.ne').mono fun s hs=>Real.hasDerivAt_log hs
  have E:=AreaMetric.lap_chain 1 (φ':=fun s:ℝ=>s⁻¹) ((packed_smooth hf).of_le (by simp))
    H (hasDerivAt_inv ha.ne')
  change conformalLaplacian 1 ((fun w=>Real.log (f w))∘microscopicEuclidean) (euclideanPlane z)=_ at E
  rw [packed_lap (hf.log hp.ne'),packed_dot hf hf,packed_lap hf] at E
  simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using E

private theorem physical_twistSq_dot (σ V Y:E₂→ℝ)(z:E₂)(hV:0<V z):
    physicalSubstaticTwistSq σ V Y z=physicalSubstaticDot σ Y Y z/(4*(V z)^4):=by
  unfold physicalSubstaticTwistSq physicalSubstaticTwistB physicalSubstaticDot physicalGradientDot
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  field_simp [hV.ne',Real.exp_ne_zero]
  ring

private theorem translated_hyperbolic_twist_energy (V Y:E₂→ℝ)(z:E₂)(hV:0<V z):
    (∑ i:Fin 2,(hyperbolicZ (fun w=>Real.log (V w)) Y i z)^2)=physicalGradientDot Y Y z/(4*V z^4):=by
  have E:Real.exp (-2*Real.log (V z))=(V z^2)⁻¹:=by
    rw [show -2*Real.log (V z)= -(Real.log (V z)+Real.log (V z)) by ring,Real.exp_neg,Real.exp_add,Real.exp_log hV,pow_two]
  simp only [hyperbolicZ,E,Fin.sum_univ_two,physicalGradientDot]
  field_simp [hV.ne']
  ring

/-- The physical lapse trace ratio follows from the original density
and log-axial scalar equations. It is not an extra substatic premise. -/
theorem translated_physical_lapse_ratio_of_scalar {Λ J:ℝ}(v:Fin 4→E₂→ℝ){z:E₂}
    (hU:ContDiffAt ℝ ∞ (v 0) z)(hV:ContDiffAt ℝ ∞ (translatedCylinderAxial v) z)
    (hUp:0<v 0 z)(hVp:0<translatedCylinderAxial v z)
    (hEq:translatedScalarSystemAt Λ (translatedCylinderRho v) (translatedCylinderP v)
      (translatedCylinderQ v) (translatedCylinderTwist J v) z):
    physicalSubstaticLapseRatio (v 2) (v 0) (translatedCylinderAxial v) z=
      2*physicalSubstaticTwistSq (v 2) (translatedCylinderAxial v) (translatedCylinderTwist J v) z-Λ := by
  let U:=v 0
  let V:=translatedCylinderAxial v
  let Y:=translatedCylinderTwist J v
  let ρ:=translatedCylinderRho v
  let P:=translatedCylinderP v
  let Q:=translatedCylinderQ v
  let E:=∑ i:Fin 2,(hyperbolicZ P Y i z)^2
  have hρ:ContDiffAt ℝ ∞ ρ z:=hU.mul hV
  have hP:ContDiffAt ℝ ∞ P z:=hV.log hVp.ne'
  have QP:Q z-P z=v 2 z:=by simp [Q,translatedCylinderQ,P]
  have hR:Δ ρ z= -2*(Λ*Real.exp (2*(v 2 z)))*ρ z:=by
    have H:=hEq.1
    change Δ ρ z= -2*(Λ*Real.exp (2*(Q z-P z)))*ρ z at H
    rwa [QP] at H
  have HP:Δ P z= -physicalGradientDot ρ P z/ρ z-2*E-Λ*Real.exp (2*v 2 z):=by
    have H:=hEq.2.1
    change Δ P z= -physicalGradientDot ρ P z/ρ z-2*E-Λ*Real.exp (2*(Q z-P z)) at H
    rwa [QP] at H
  have Dρ:Δ ρ z=V z*Δ U z+U z*Δ V z+2*physicalGradientDot U V z:=packed_lap_mul hU hV
  have DρV:physicalGradientDot ρ V z=V z*physicalGradientDot U V z+U z*physicalGradientDot V V z:=
    packed_dot_mul_left hU hV hV
  have DρP:physicalGradientDot ρ P z=(V z)⁻¹*physicalGradientDot ρ V z:=packed_dot_log hρ hV hVp
  have DP:Δ P z= -(V z^2)⁻¹*physicalGradientDot V V z+(V z)⁻¹*Δ V z:=packed_lap_log hV hVp
  have ρval:ρ z=U z*V z:=rfl
  have up:0<U z:=hUp
  have vp:0<V z:=hVp
  rw [DρP,DρV,DP,ρval] at HP
  rw [Dρ,ρval] at hR
  have HV:Δ V z/V z+physicalGradientDot U V z/(U z*V z)= -2*E-Λ*Real.exp (2*v 2 z):=by
    linear_combination (norm:= (field_simp [up.ne',vp.ne'];ring)) HP
  have HU:Δ U z/U z+physicalGradientDot U V z/(U z*V z)=2*E-Λ*Real.exp (2*v 2 z):=by
    linear_combination (norm:= (field_simp [up.ne',vp.ne'];ring)) (1/(U z*V z))*hR-HV
  have EE:E=physicalGradientDot Y Y z/(4*V z^4):=translated_hyperbolic_twist_energy V Y z vp
  have eT:physicalSubstaticTwistSq (v 2) V Y z=E/Real.exp (2*v 2 z):=by
    rw [physical_twistSq_dot _ _ _ _ vp,EE,physicalSubstaticDot]
    ring
  change physicalSubstaticLapseRatio (v 2) U V z=2*physicalSubstaticTwistSq (v 2) V Y z-Λ
  rw [eT]
  unfold physicalSubstaticLapseRatio physicalSubstaticTrace physicalSubstaticDot
  linear_combination (norm:= (field_simp [up.ne',vp.ne',Real.exp_ne_zero];ring)) (1/Real.exp (2*v 2 z))*HU

namespace ActualTranslatedCylinderMinimumMeridian.TransverseSplitChartData
variable {η Λ J a0 A:ℝ}{M:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A}
variable {X:Set ℝ}{Φ:OrbitPlane→OrbitPlane}{u:ℝ→ℝ}
variable (C:M.TransverseSplitChartData X Φ u)
include C
local notation "O" => (Set.prod (Ioo (-1:ℝ) 1) X)
local notation "Ψ" => (transverseSplitMap Φ)
local notation "G" => (conformalBase 1 (M.v 2∘microscopicEuclidean))
local notation "g" => M.transverseSplitMetric
local notation "jac" => (Coordinate.jacobian planarBasis transverseCoordinateProj Ψ)
local notation "pull" => (transversePackedPull Φ)

private theorem native_point {p:OrbitPlane}(hp:p∈O):
    microscopicEuclidean (Ψ p)∈nativeCornerStrip 0 Real.pi:=(C.image hp).2

private theorem sigma_regular (hη:0<η){p:OrbitPlane}(hp:p∈O):
    ContDiffAt ℝ ∞ (M.v 2) (microscopicEuclidean (Ψ p)):=
  (M.member.1 2).contDiffAt ((nativeCornerStrip_open _ _).mem_nhds
    ⟨by have H:=(C.image hp).2.1;change -η<(Ψ p).2;linarith,
      by have H:=(C.image hp).2.2;change (Ψ p).2<Real.pi+η;linarith⟩)

theorem packed_trace_transport {f:E₂→ℝ}(hη:0<η){p:OrbitPlane}(hp:p∈O)
    (hf:ContDiffAt ℝ ∞ f (microscopicEuclidean (Ψ p))):
    splitCoordinateTrace g (pull f) p=physicalSubstaticTrace (M.v 2) f (microscopicEuclidean (Ψ p)):=by
  let z:=microscopicEuclidean (Ψ p)
  have h:=packed_smooth hf
  rw [microscopicEuclidean_plane] at h
  rw [show pull f=(f∘microscopicEuclidean)∘Ψ from rfl,C.transverse_trace_pullback hp (h.of_le (by simp))]
  have E:=packed_splitCoordinateTrace (C.sigma_regular hη hp) hf
  rwa [microscopicEuclidean_plane] at E

theorem packed_dot_transport {f h:E₂→ℝ}{p:OrbitPlane}(hp:p∈O)
    (hf:ContDiffAt ℝ ∞ f (microscopicEuclidean (Ψ p)))(hh:ContDiffAt ℝ ∞ h (microscopicEuclidean (Ψ p))):
    splitCoordinateDot g (pull f) (pull h) p=physicalSubstaticDot (M.v 2) f h (microscopicEuclidean (Ψ p)):=by
  have F:=packed_smooth hf
  have H:=packed_smooth hh
  rw [microscopicEuclidean_plane] at F H
  rw [show pull f=(f∘microscopicEuclidean)∘Ψ from rfl,show pull h=(h∘microscopicEuclidean)∘Ψ from rfl,
    C.transverse_dot_pullback hp (F.differentiableAt (by simp)) (H.differentiableAt (by simp))]
  have E:=packed_splitCoordinateDot (σ:=M.v 2) hf hh
  rwa [microscopicEuclidean_plane] at E

theorem packed_hess_transport {f:E₂→ℝ}(hη:0<η){p:OrbitPlane}(hp:p∈O)
    (hf:ContDiffAt ℝ ∞ f (microscopicEuclidean (Ψ p)))(i j:OrbitSlot):
    splitCoordinateHess g (pull f) p i j=
      ∑ a:OrbitSlot,∑ b:OrbitSlot,physicalSubstaticHess (M.v 2) f (microscopicEuclidean (Ψ p)) a b*
        jac p a i*jac p b j:=by
  have h:=packed_smooth hf
  rw [microscopicEuclidean_plane] at h
  rw [show pull f=(f∘microscopicEuclidean)∘Ψ from rfl,C.transverse_hess_pullback hp (h.of_le (by simp))]
  have E(a b:OrbitSlot):=packed_splitCoordinateHess (C.sigma_regular hη hp) hf a b
  simp_rw [microscopicEuclidean_plane] at E
  simp only [E]

theorem packed_ricci_transport (hη:0<η){p:OrbitPlane}(hp:p∈O)(i j:OrbitSlot):
    splitCoordinateRicci g p i j=
      ∑ a:OrbitSlot,∑ b:OrbitSlot,physicalSubstaticRicci (M.v 2) (microscopicEuclidean (Ψ p)) a b*
        jac p a i*jac p b j:=by
  rw [C.transverse_ricci_pullback hp]
  have E(a b:OrbitSlot):=packed_splitCoordinateRicci (C.sigma_regular hη hp) a b
  simp_rw [microscopicEuclidean_plane] at E
  simp only [E]

theorem packed_twistB_transport {V Y:E₂→ℝ}{p:OrbitPlane}(hp:p∈O)
    (hY:ContDiffAt ℝ ∞ Y (microscopicEuclidean (Ψ p)))(i:OrbitSlot):
    splitCoordinateTwistB (pull V) (pull Y) p i=
      ∑ a:OrbitSlot,jac p a i*physicalSubstaticTwistB V Y (microscopicEuclidean (Ψ p)) a:=by
  let z:=microscopicEuclidean (Ψ p)
  have h:=packed_smooth hY
  rw [microscopicEuclidean_plane] at h
  have E(a:OrbitSlot):=packed_first_jet hY a
  simp_rw [microscopicEuclidean_plane] at E
  unfold splitCoordinateTwistB physicalSubstaticTwistB
  change orbitD i ((Y∘microscopicEuclidean)∘Ψ) p/(2*(V z)^2)=_
  rw [C.transverse_first_pullback hp (h.differentiableAt (by simp)),Finset.sum_div]
  simp only [E]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Native scalar/substatic and lapse-ratio equations of the same
actual family member, in the genuine principal split metric. Here
the twist retains its physical sign; the chart's twist identity gives
the negative signed transverse profile used by the classifier. -/
theorem scalar_substatic_transport (hη:0<η)(ha0:0≤a0){p:OrbitPlane}(hp:p∈O):
    let U:=pull (M.v 0)
    let V:=pull (translatedCylinderAxial M.v)
    let Y:=pull (translatedCylinderTwist J M.v)
    let ρ:=pull (translatedCylinderRho M.v)
    let P:=pull (translatedCylinderP M.v)
    let Q:=pull (translatedCylinderQ M.v)
    let B2:=splitCoordinateTwistSq g V Y p
    (0<U p∧0<V p∧0<ρ p)∧
    splitCoordinateTrace g ρ p= -2*Λ*ρ p∧
    splitCoordinateTrace g P p= -splitCoordinateDot g ρ P p/ρ p-2*B2-Λ∧
    splitCoordinateTrace g Q p= -splitCoordinateDot g P P p-B2-Λ∧
    splitCoordinateTrace g Y p= -splitCoordinateDot g ρ Y p/ρ p+4*splitCoordinateDot g P Y p∧
    splitCoordinateLapseRatio g U V p=2*B2-Λ∧
    (∀i j:OrbitSlot,splitCoordinateSubstaticBase g U V p i j=
      2*splitCoordinateTwistB V Y p i*splitCoordinateTwistB V Y p j)∧
    splitCoordinateSubstaticAngular g U V p=4*B2 := by
  let z:=microscopicEuclidean (Ψ p)
  let U:=M.v 0
  let V:=translatedCylinderAxial M.v
  let Y:=translatedCylinderTwist J M.v
  let ρ:=translatedCylinderRho M.v
  let P:=translatedCylinderP M.v
  let Q:=translatedCylinderQ M.v
  let σ:=M.v 2
  let U':=pull U
  let V':=pull V
  let Y':=pull Y
  let ρ':=pull ρ
  let P':=pull P
  let Q':=pull Q
  let B2:=splitCoordinateTwistSq g V' Y' p
  let E:=∑ i:Fin 2,(hyperbolicZ P Y i z)^2
  have hz:z∈nativeCornerStrip 0 Real.pi:=C.native_point hp
  have hs:z∈nativeCornerStrip (-η) (Real.pi+η):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  have fs(i:Fin 4):ContDiffAt ℝ ∞ (M.v i) z:=
    (M.member.1 i).contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hs)
  have U0:0<U z:=by
    change 0<U' p
    rw [show U' p=M.splitAlpha p.1*u p.2 from C.lapse p hp]
    exact mul_pos (M.splitAlpha_positive p.1) (C.time_pos p.2 hp.2)
  have V0:0<V z:=by
    change 0<V' p
    rw [show V' p=M.meridianAxial (transverseAreaInverse p.1) from C.axial p hp]
    exact M.meridianAxial_pos (transverseAreaInverse_interior hp.1)
  have ρ0:0<ρ z:=mul_pos U0 V0
  have sine:ContDiff ℝ ∞ (fun w:E₂=>Real.sin (w 1)):=
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.sin
  have regU:ContDiffAt ℝ ∞ U z:=fs 0
  have regV:ContDiffAt ℝ ∞ V z:=(fs 1).mul sine.contDiffAt
  have regY:ContDiffAt ℝ ∞ Y z:=
    ((referenceTwist_smooth J).comp euclideanPlane.contDiff).contDiffAt.add
      ((sine.pow 4).contDiffAt.mul (fs 3))
  have regρ:ContDiffAt ℝ ∞ ρ z:=regU.mul regV
  have regP:ContDiffAt ℝ ∞ P z:=regV.log V0.ne'
  have regQ:ContDiffAt ℝ ∞ Q z:=regP.add (fs 2)
  obtain ⟨hsc,hsub,_⟩:=actualTranslatedCylinderLimitFamily_equations hη ha0 M.member
  have scalar:translatedScalarSystemAt Λ ρ P Q Y z:=(hsc z hz).2
  have sub:physicalSubstaticSystemAt σ U V Y z:=hsub z hz
  have Hratio:=translated_physical_lapse_ratio_of_scalar (Λ:=Λ) (J:=J) M.v regU regV U0 V0 scalar
  have Tρ:=C.packed_trace_transport hη hp regρ
  have TP:=C.packed_trace_transport hη hp regP
  have TQ:=C.packed_trace_transport hη hp regQ
  have TY:=C.packed_trace_transport hη hp regY
  have TU:=C.packed_trace_transport hη hp regU
  have TV:=C.packed_trace_transport hη hp regV
  have DρP:=C.packed_dot_transport hp regρ regP
  have DρY:=C.packed_dot_transport hp regρ regY
  have DPY:=C.packed_dot_transport hp regP regY
  have DPP:=C.packed_dot_transport hp regP regP
  have DYY:=C.packed_dot_transport hp regY regY
  have DUV:=C.packed_dot_transport hp regU regV
  have B2eq:B2=physicalSubstaticTwistSq σ V Y z:=by
    unfold B2 splitCoordinateTwistSq
    rw [DYY,physical_twistSq_dot σ V Y z V0]
    rfl
  have Eeq:physicalSubstaticTwistSq σ V Y z=E/Real.exp (2*σ z):=by
    have EE:E=physicalGradientDot Y Y z/(4*V z^4):=translated_hyperbolic_twist_energy V Y z V0
    rw [physical_twistSq_dot σ V Y z V0,EE]
    unfold physicalSubstaticDot
    ring
  have B2E:B2=E/Real.exp (2*σ z):=B2eq.trans Eeq
  have ratio:splitCoordinateLapseRatio g U' V' p=physicalSubstaticLapseRatio σ U V z:=by
    unfold splitCoordinateLapseRatio physicalSubstaticLapseRatio
    rw [TU,DUV]
    rfl
  have QP:Q z-P z=σ z:=by simp [Q,translatedCylinderQ,P,σ]
  have hρeq:=scalar.1
  have hPeq:=scalar.2.1
  have hQeq:=scalar.2.2.1
  have hYeq:=scalar.2.2.2
  change Δ ρ z= -2*(Λ*Real.exp (2*(Q z-P z)))*ρ z at hρeq
  change Δ P z= -physicalGradientDot ρ P z/ρ z-2*E-Λ*Real.exp (2*(Q z-P z)) at hPeq
  change Δ Q z= -physicalGradientDot P P z-E-Λ*Real.exp (2*(Q z-P z)) at hQeq
  rw [QP] at hρeq hPeq hQeq
  change (0<U' p∧0<V' p∧0<ρ' p)∧
    splitCoordinateTrace g ρ' p= -2*Λ*ρ' p∧
    splitCoordinateTrace g P' p= -splitCoordinateDot g ρ' P' p/ρ' p-2*B2-Λ∧
    splitCoordinateTrace g Q' p= -splitCoordinateDot g P' P' p-B2-Λ∧
    splitCoordinateTrace g Y' p= -splitCoordinateDot g ρ' Y' p/ρ' p+4*splitCoordinateDot g P' Y' p∧
    splitCoordinateLapseRatio g U' V' p=2*B2-Λ∧
    (∀i j:OrbitSlot,splitCoordinateSubstaticBase g U' V' p i j=
      2*splitCoordinateTwistB V' Y' p i*splitCoordinateTwistB V' Y' p j)∧
    splitCoordinateSubstaticAngular g U' V' p=4*B2
  refine ⟨⟨U0,V0,ρ0⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Tρ,physicalSubstaticTrace,hρeq]
    change _= -2*Λ*ρ z
    field_simp [Real.exp_ne_zero]
    ring
  · rw [TP,DρP,B2E,physicalSubstaticTrace,physicalSubstaticDot,hPeq]
    change _= -(physicalGradientDot ρ P z/Real.exp (2*σ z))/ρ z-2*(E/Real.exp (2*σ z))-Λ
    field_simp [Real.exp_ne_zero,ρ0.ne']
    simp only [σ,z]
    ring
  · rw [TQ,DPP,B2E,physicalSubstaticTrace,physicalSubstaticDot,hQeq]
    field_simp [Real.exp_ne_zero]
    simp only [σ,z]
    ring
  · rw [TY,DρY,DPY,physicalSubstaticTrace,physicalSubstaticDot,hYeq]
    change _= -(physicalGradientDot ρ Y z/Real.exp (2*σ z))/ρ z+
      4*(physicalGradientDot P Y z/Real.exp (2*σ z))
    field_simp [Real.exp_ne_zero,ρ0.ne']
    simp only [σ,z]
  · rw [ratio,B2eq]
    exact Hratio
  · intro i j
    have B(a:OrbitSlot):=C.packed_twistB_transport (V:=V) hp regY a
    have HV(i j:OrbitSlot):=C.packed_hess_transport hη hp regV i j
    have HU(i j:OrbitSlot):=C.packed_hess_transport hη hp regU i j
    have R(i j:OrbitSlot):=C.packed_ricci_transport hη hp i j
    have Gij:g p i j=∑ a:OrbitSlot,∑ b:OrbitSlot,physicalSubstaticMetric σ z a b*jac p a i*jac p b j:=by
      have H:=congr_fun (congr_fun (C.metric_pullback p hp) i) j
      rw [Coordinate.pullback_entry] at H
      refine H.trans ?_
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      have E:conformalBase 1 (σ∘microscopicEuclidean) (Ψ p) a b=physicalSubstaticMetric σ z a b:=by
        fin_cases a <;> fin_cases b <;> simp [conformalBase,Ernst.CircularNative.sym2,physicalSubstaticMetric,z]
      rw [E]
    unfold splitCoordinateSubstaticBase
    rw [R,HV,HU,ratio,Gij,B,B]
    rw [show V' p=V z by rfl,show U' p=U z by rfl]
    simp only [Fin.sum_univ_two]
    have H00:=sub.1 0 0
    have H01:=sub.1 0 1
    have H10:=sub.1 1 0
    have H11:=sub.1 1 1
    unfold physicalSubstaticBase at H00 H01 H10 H11
    linear_combination (jac p 0 i*jac p 0 j)*H00+(jac p 0 i*jac p 1 j)*H01+
      (jac p 1 i*jac p 0 j)*H10+(jac p 1 i*jac p 1 j)*H11
  · rw [splitCoordinateSubstaticAngular,TV,DUV,ratio,B2eq]
    exact sub.2

end ActualTranslatedCylinderMinimumMeridian.TransverseSplitChartData
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
