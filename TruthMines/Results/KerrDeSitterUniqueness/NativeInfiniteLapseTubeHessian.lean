/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeInfiniteStripOpticalFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseFrameExpansion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeHessian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseFrameExpansion
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeConnection
import Mathlib.Tactic

/-! The true infinite-strip normal tube has the same physical mixed
connection and Hessian identities as the finite normal tube, with
the model parameter replaced by the literal unit-modulus packed
coefficients.  Leaf invariance is an explicit input. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def infiniteTubeOpen (δ:ℝ):Set OrbitPlane:=Ioo 0 1×ˢIoo (-δ) δ

def infiniteTubeMetric (a:OrbitPlane→ℝ)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane)(i j:OrbitSlot):ℝ:=
  conformalAreaPair 1 a (φ z) (planeD i φ z) (planeD j φ z)

def infiniteTubeGammaPair (a:OrbitPlane→ℝ)(p A B:OrbitPlane):OrbitPlane:=
  (∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*tubeSlot B j*horizontalΓ (conformalBase 1 a) p 0 i j,
   ∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*tubeSlot B j*horizontalΓ (conformalBase 1 a) p 1 i j)

def infiniteTubeCovVelocity (a:OrbitPlane→ℝ)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane)(i j:OrbitSlot):OrbitPlane:=
  planeD i (planeD j φ) z+infiniteTubeGammaPair a (φ z) (planeD i φ z) (planeD j φ z)

def infiniteTubeMixedVelocity (a:OrbitPlane→ℝ)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane):OrbitPlane:=
  infiniteTubeCovVelocity a φ z 0 1

def infiniteTubeHessPair (a f:OrbitPlane→ℝ)(p A B:OrbitPlane):ℝ:=
  ∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*orbitHess (conformalBase 1 a) f i j p*tubeSlot B j

private theorem infiniteTubeGammaPair_left (a:OrbitPlane→ℝ){p:OrbitPlane}(ha:DifferentiableAt ℝ a p)(A B:OrbitPlane):
    flatPair 1 (infiniteTubeGammaPair a p A B) A=
      directional B a p*flatPair 1 A A:=by
  rw [directional_components]
  simp [infiniteTubeGammaPair,flatPair,tubeSlot,Fin.sum_univ_two,
    horizontal_conformal_symbol (by norm_num : (1:ℝ)≠0) ha,AreaMetric.conformalSymbols]
  ring

private theorem infiniteTubeGammaPair_right (a:OrbitPlane→ℝ){p:OrbitPlane}(ha:DifferentiableAt ℝ a p)(A B:OrbitPlane):
    flatPair 1 (infiniteTubeGammaPair a p A B) B=
      directional A a p*flatPair 1 B B:=by
  rw [directional_components]
  simp [infiniteTubeGammaPair,flatPair,tubeSlot,Fin.sum_univ_two,
    horizontal_conformal_symbol (by norm_num : (1:ℝ)≠0) ha,AreaMetric.conformalSymbols]
  ring

theorem infiniteTubeMixedVelocity_left (a:OrbitPlane→ℝ){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z)(ha:DifferentiableAt ℝ a (φ z)):
    orbitD 1 (fun w=>infiniteTubeMetric a φ w 0 0) z =
      2*Real.exp (2*a (φ z))*flatPair 1 (infiniteTubeMixedVelocity a φ z) (planeD 0 φ z) := by
  have d:=direction_flow_pair 1 1 (v:=planeD 0 φ) (w:=planeD 0 φ)
    (reg.differentiableAt (by norm_num)) ha
    ((planeD_regular reg 0).differentiableAt (by norm_num))
    ((planeD_regular reg 0).differentiableAt (by norm_num))
  change orbitD 1 (fun w=>infiniteTubeMetric a φ w 0 0) z=_ at d
  rw [d,planeD_mixed reg]
  have C:=infiniteTubeGammaPair_left a ha (planeD 0 φ z) (planeD 1 φ z)
  unfold infiniteTubeMixedVelocity infiniteTubeCovVelocity
  unfold flatPair at C ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  linear_combination -2*Real.exp (2*a (φ z))*C

theorem infiniteTubeMixedVelocity_right (a:OrbitPlane→ℝ){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z)(ha:DifferentiableAt ℝ a (φ z)):
    orbitD 0 (fun w=>infiniteTubeMetric a φ w 1 1) z =
      2*Real.exp (2*a (φ z))*flatPair 1 (infiniteTubeMixedVelocity a φ z) (planeD 1 φ z) := by
  have d:=direction_flow_pair 1 0 (v:=planeD 1 φ) (w:=planeD 1 φ)
    (reg.differentiableAt (by norm_num)) ha
    ((planeD_regular reg 1).differentiableAt (by norm_num))
    ((planeD_regular reg 1).differentiableAt (by norm_num))
  change orbitD 0 (fun w=>infiniteTubeMetric a φ w 1 1) z=_ at d
  rw [d]
  have C:=infiniteTubeGammaPair_right a ha (planeD 0 φ z) (planeD 1 φ z)
  unfold infiniteTubeMixedVelocity infiniteTubeCovVelocity
  unfold flatPair at C ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  linear_combination -2*Real.exp (2*a (φ z))*C


theorem infiniteTube_hessian_chain (a:OrbitPlane→ℝ){f:OrbitPlane→ℝ}{φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (hf:ContDiffAt ℝ 2 f (φ z))(hφ:ContDiffAt ℝ 2 φ z)(i j:OrbitSlot):
    orbitD i (orbitD j (fun w=>f (φ w))) z =
      infiniteTubeHessPair a f (φ z) (planeD i φ z) (planeD j φ z) +
        directional (infiniteTubeCovVelocity a φ z i j) f (φ z) := by
  let A:=planeD i φ z
  let B:=planeD j φ
  let g0:=fun w=>orbitD 0 f (φ w)
  let g1:=fun w=>orbitD 1 f (φ w)
  have hfd:=hf.differentiableAt (by norm_num)
  have hφd:=hφ.differentiableAt (by norm_num)
  have dB: DifferentiableAt ℝ B z:=(planeD_regular hφ j).differentiableAt (by norm_num)
  have dG(k:OrbitSlot):DifferentiableAt ℝ (orbitD k f) (φ z):=
    (directional_contDiffAt (n:=1) (planarBasis k) hf).differentiableAt (by norm_num)
  have d0:DifferentiableAt ℝ g0 z:=(dG 0).comp z hφd
  have d1:DifferentiableAt ℝ g1 z:=(dG 1).comp z hφd
  have e:orbitD j (fun w=>f (φ w))=ᶠ[𝓝 z] fun w=>(B w).1*g0 w+(B w).2*g1 w:=by
    filter_upwards [hφ.eventually (by norm_num),hφ.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with w hw fw
    rw [tube_scalar_chain (fw.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num)),
      directional_components]
  have G0:orbitD i g0 z=A.1*orbitD 0 (orbitD 0 f) (φ z)+A.2*orbitD 1 (orbitD 0 f) (φ z):=by
    rw [tube_scalar_chain (dG 0) hφd,directional_components]
  have G1:orbitD i g1 z=A.1*orbitD 0 (orbitD 1 f) (φ z)+A.2*orbitD 1 (orbitD 1 f) (φ z):=by
    rw [tube_scalar_chain (dG 1) hφd,directional_components]
  have dP:=directional_add_real (planarBasis i) (dB.fst.mul d0) (dB.snd.mul d1)
  have dL:=directional_mul_real (planarBasis i) dB.fst d0
  have dR:=directional_mul_real (planarBasis i) dB.snd d1
  have D:orbitD i (fun w=>(B w).1*g0 w+(B w).2*g1 w) z =
      (planeD i B z).1*g0 z+(B z).1*orbitD i g0 z+
       ((planeD i B z).2*g1 z+(B z).2*orbitD i g1 z) := by
    change directional (planarBasis i) (fun w=>(B w).1*g0 w+(B w).2*g1 w) z=_
    change directional (planarBasis i) (fun w=>(B w).1*g0 w+(B w).2*g1 w) z=
      directional (planarBasis i) (fun w=>(B w).1*g0 w) z+
      directional (planarBasis i) (fun w=>(B w).2*g1 w) z at dP
    rw [dP]
    change directional (planarBasis i) (fun w=>(B w).1*g0 w) z=
      directional (planarBasis i) (fun w=>(B w).1) z*g0 z+(B z).1*directional (planarBasis i) g0 z at dL
    change directional (planarBasis i) (fun w=>(B w).2*g1 w) z=
      directional (planarBasis i) (fun w=>(B w).2) z*g1 z+(B z).2*directional (planarBasis i) g1 z at dR
    rw [dL,dR]
    rfl
  have E:orbitD i (orbitD j (fun w=>f (φ w))) z =
      orbitD i (fun w=>(B w).1*g0 w+(B w).2*g1 w) z := by
    unfold orbitD
    rw [e.fderiv_eq]
  rw [E,D,G0,G1,directional_components]
  simp [infiniteTubeHessPair,infiniteTubeCovVelocity,infiniteTubeGammaPair,tubeSlot,Fin.sum_univ_two,orbitHess,A,B,g0,g1]
  ring


/-- The invariants supplied by local minimizing-leaf rigidity are kept
as literal hypotheses; this chapter does not establish that rigidity.
The equation is on the actual packed image, and all tube coefficients
use the actual coordinate derivatives. -/
structure InfiniteLapseTubeData (σ U V Y:E₂→ℝ)(O:Set E₂)(β:ℝ→OrbitPlane)
    (φ:OrbitPlane→OrbitPlane)(δ:ℝ):Prop where
  open_set:IsOpen O
  sigma_smooth:ContDiffOn ℝ ∞ σ O
  lapse_smooth:ContDiffOn ℝ ∞ U O
  axial_smooth:ContDiffOn ℝ ∞ V O
  twist_smooth:ContDiffOn ℝ ∞ Y O
  optical:InfiniteStripOpticalFamily (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p))) β φ δ
  image:MapsTo (microscopicEuclidean∘φ) (infiniteTubeOpen δ) O
  positive:∀z∈infiniteTubeOpen δ,0<U (microscopicEuclidean (φ z))∧0<V (microscopicEuclidean (φ z))
  substatic:∀z∈infiniteTubeOpen δ,physicalSubstaticSystemAt σ U V Y (microscopicEuclidean (φ z))
  leaf_metric:∀z∈infiniteTubeOpen δ,infiniteTubeMetric (σ∘microscopicEuclidean) φ z 0 0=
    infiniteTubeMetric (σ∘microscopicEuclidean) φ (z.1,0) 0 0
  leaf_axial:∀z∈infiniteTubeOpen δ,V (microscopicEuclidean (φ z))=V (microscopicEuclidean (φ (z.1,0)))
  leaf_twist:∀z∈infiniteTubeOpen δ,Y (microscopicEuclidean (φ z))=Y (microscopicEuclidean (φ (z.1,0)))

variable {σ U V Y:E₂→ℝ}{O:Set E₂}{β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (D:InfiniteLapseTubeData σ U V Y O β φ δ)
include D
local notation "a" => (σ∘microscopicEuclidean)
local notation "u" => (U∘microscopicEuclidean)
local notation "v" => (V∘microscopicEuclidean)
local notation "y" => (Y∘microscopicEuclidean)
local notation "G" => (infiniteTubeMetric a φ)

theorem InfiniteLapseTubeData.regular {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    ContDiffAt ℝ 2 φ z:=
  (D.optical.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).of_le (by norm_num)

theorem InfiniteLapseTubeData.field_regular {f:E₂→ℝ}(hf:ContDiffOn ℝ ∞ f O)
    {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):ContDiffAt ℝ ∞ (f∘microscopicEuclidean) (φ z):=by
  have hs:ContDiffAt ℝ ∞ f (microscopicEuclidean (φ z)):=
    hf.contDiffAt (D.open_set.mem_nhds (D.image hz))
  exact hs.comp (φ z) microscopicEuclidean_smooth.contDiffAt

theorem InfiniteLapseTubeData.pull_regular {f:E₂→ℝ}(hf:ContDiffOn ℝ ∞ f O)
    {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):ContDiffAt ℝ 2 (f∘microscopicEuclidean∘φ) z:=
  ((D.field_regular hf hz).of_le (by simp)).comp z (D.regular hz)

theorem InfiniteLapseTubeData.metric_orth {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    G z 0 1=0∧G z 1 0=0∧G z 1 1=(u (φ z))^2:=by
  have h:=D.optical.unit z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have o:=D.optical.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have up:0<u (φ z):=(D.positive z hz).1
  have E:Real.exp (2*(a (φ z)-Real.log (u (φ z))))=
      Real.exp (2*a (φ z))/(u (φ z))^2:=by
    rw [show 2*(a (φ z)-Real.log (u (φ z)))=2*a (φ z)-2*Real.log (u (φ z)) by ring,
      Real.exp_sub,show 2*Real.log (u (φ z))=(2:ℕ)*Real.log (u (φ z)) by norm_num,
      Real.exp_nat_mul,Real.exp_log up]
  change conformalAreaPair 1 (fun p=>a p-Real.log (u p)) (φ z) (planeD 1 φ z) (planeD 1 φ z)=1 at h
  change conformalAreaPair 1 (fun p=>a p-Real.log (u p)) (φ z) (planeD 0 φ z) (planeD 1 φ z)=0 at o
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,E] at h o
  unfold infiniteTubeMetric
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
  constructor
  · field_simp [up.ne'] at o
    linear_combination o
  constructor
  · field_simp [up.ne'] at o
    linear_combination o
  · field_simp [up.ne'] at h
    linear_combination h

theorem InfiniteLapseTubeData.metric_ss_pos {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):0<G z 0 0:=
  conformalAreaPair_positive (by norm_num) a (φ z) _
    (D.optical.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)

omit D in
private theorem infiniteTubeMetric_diff (b:OrbitPlane→ℝ){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z)(hb:DifferentiableAt ℝ b (φ z))(i j:OrbitSlot):
    DifferentiableAt ℝ (fun w=>infiniteTubeMetric b φ w i j) z:=by
  have A:=(planeD_regular reg i).differentiableAt (by norm_num)
  have B:=(planeD_regular reg j).differentiableAt (by norm_num)
  have H:=(hb.comp z (reg.differentiableAt (by norm_num))).const_mul 2
  exact H.exp.mul (((A.fst.const_mul ((1:ℝ)^2)).mul B.fst).add (A.snd.mul B.snd))

omit D in
/-- Vanishing mixed time derivative from literal leaf constancy. -/
private theorem infiniteTube_time_deriv_zero {f:OrbitPlane→ℝ}{δ:ℝ}{z:OrbitPlane}
    (hz:z∈infiniteTubeOpen δ)(hf:DifferentiableAt ℝ f z)
    (hc:∀w∈infiniteTubeOpen δ,f w=f (w.1,0)):orbitD 1 f z=0:=by
  have d:=orbitD_time_section hf
  have e:HasDerivAt (fun t=>f (z.1,t)) 0 z.2:=
    (hasDerivAt_const z.2 (f (z.1,0))).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 z.2,t∈Ioo (-δ) δ from isOpen_Ioo.mem_nhds hz.2).mono
        (fun t ht=>hc (z.1,t) ⟨hz.1,ht⟩))
  exact d.unique e

theorem InfiniteLapseTubeData.mixed_velocity {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    infiniteTubeMixedVelocity a φ z=
      (orbitD 0 (u∘φ) z/u (φ z))•planeD 1 φ z:=by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let C:=infiniteTubeMixedVelocity a φ z
  let U0:=u (φ z)
  let Us:=orbitD 0 (u∘φ) z
  let e:=Real.exp (2*a (φ z))
  have up:0<U0:=(D.positive z hz).1
  have ep:0<e:=Real.exp_pos _
  have reg:=D.regular hz
  have ha: DifferentiableAt ℝ a (φ z):=(D.field_regular D.sigma_smooth hz).differentiableAt (by simp)
  have hss:0<e*flatPair 1 A A:=D.metric_ss_pos hz
  obtain ⟨hST,_,hTT⟩:=D.metric_orth hz
  change e*flatPair 1 A B=0 at hST
  change e*flatPair 1 B B=U0^2 at hTT
  have hA:0<flatPair 1 A A:=(mul_pos_iff.mp hss).resolve_right (fun x=>ep.not_gt x.1) |>.2
  have hB:0<flatPair 1 B B:=(mul_pos_iff.mp (hTT.trans_gt (sq_pos_of_pos up))).resolve_right
    (fun x=>ep.not_gt x.1) |>.2
  have ho:flatPair 1 A B=0:=(mul_eq_zero.mp hST).resolve_left ep.ne'
  have dss:orbitD 1 (fun w=>G w 0 0) z=0:=
    infiniteTube_time_deriv_zero hz (infiniteTubeMetric_diff a reg ha 0 0) D.leaf_metric
  have dtt:orbitD 0 (fun w=>G w 1 1) z=2*U0*Us:=by
    have E:(fun w=>G w 1 1)=ᶠ[𝓝 z] fun w=>u (φ w)^2:=
      (show ∀ᶠ w in 𝓝 z,w∈infiniteTubeOpen δ from
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono fun w hw=>(D.metric_orth hw).2.2
    have ud:DifferentiableAt ℝ (u∘φ) z:=
      (D.field_regular D.lapse_smooth hz).differentiableAt (by simp) |>.comp z (reg.differentiableAt (by norm_num))
    unfold orbitD
    rw [E.fderiv_eq]
    change directional (planarBasis 0) (fun w=>(u∘φ) w^2) z=_
    rw [directional_sq_real _ ud]
    rfl
  rw [infiniteTubeMixedVelocity_left a reg ha] at dss
  rw [infiniteTubeMixedVelocity_right a reg ha] at dtt
  change 2*e*flatPair 1 C A=0 at dss
  change 2*e*flatPair 1 C B=2*U0*Us at dtt
  have ca:flatPair 1 C A=0:=(mul_eq_zero.mp dss).resolve_left (mul_ne_zero (by norm_num) ep.ne')
  have cb:flatPair 1 C B=Us/U0*flatPair 1 B B:=by
    field_simp [up.ne']
    apply mul_left_cancel₀ ep.ne'
    linear_combination U0/2*dtt-Us*hTT
  exact tube_flat_pair_unique (by norm_num) hA hB ho ca cb

theorem InfiniteLapseTubeData.mixed_hessian_V {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    infiniteTubeHessPair a v (φ z) (planeD 0 φ z) (planeD 1 φ z)=0:=by
  have d(w:OrbitPlane)(hw:w∈infiniteTubeOpen δ):orbitD 1 (v∘φ) w=0:=
    infiniteTube_time_deriv_zero hw
      ((D.pull_regular D.axial_smooth hw).differentiableAt (by norm_num)) D.leaf_axial
  have e:orbitD 1 (v∘φ)=ᶠ[𝓝 z] fun _=>0:=
    (show ∀ᶠ w in 𝓝 z,w∈infiniteTubeOpen δ from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono d
  have E:orbitD 0 (orbitD 1 (v∘φ)) z=0:=by
    unfold orbitD
    rw [e.fderiv_eq]
    simp
  have reg:=D.regular hz
  have hv:=D.field_regular D.axial_smooth hz
  have H:=infiniteTube_hessian_chain a (hv.of_le (by simp)) reg 0 1
  change orbitD 0 (orbitD 1 (v∘φ)) z= _+directional (infiniteTubeMixedVelocity a φ z) v (φ z) at H
  rw [D.mixed_velocity hz] at H
  have vB:directional (planeD 1 φ z) v (φ z)=0:=
    (tube_scalar_chain (hv.differentiableAt (by simp)) (reg.differentiableAt (by norm_num)) 1).symm.trans (d z hz)
  have H0:directional ((orbitD 0 (u∘φ) z/u (φ z))•planeD 1 φ z) v (φ z)=0:=by
    unfold directional at *
    rw [map_smul,vB,smul_zero]
  rw [E,H0,add_zero] at H
  exact H.symm

theorem InfiniteLapseTubeData.mixed_hessian_U {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    infiniteTubeHessPair a u (φ z) (planeD 0 φ z) (planeD 1 φ z)=0:=by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let p:=φ z
  let q:=microscopicEuclidean p
  have hq:q∈O:=D.image hz
  have u0:U q≠0:=(D.positive z hz).1.ne'
  have v0:V q≠0:=(D.positive z hz).2.ne'
  have ho:flatPair 1 A B=0:=
    (mul_eq_zero.mp (D.metric_orth hz).1).resolve_left (Real.exp_ne_zero _)
  have hRic:(∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*physicalSubstaticRicci σ q i j*tubeSlot B j)=0:=by
    simp only [physicalSubstaticRicci,Fin.sum_univ_two,tubeSlot]
    norm_num
    unfold flatPair at ho
    linear_combination -(Δ σ q)*ho
  have hG:(∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*physicalSubstaticMetric σ q i j*tubeSlot B j)=0:=by
    simp only [physicalSubstaticMetric,Fin.sum_univ_two,tubeSlot]
    norm_num
    unfold flatPair at ho
    linear_combination Real.exp (2*σ q)*ho
  have dy:orbitD 1 (y∘φ) z=0:=
    infiniteTube_time_deriv_zero hz
      ((D.pull_regular D.twist_smooth hz).differentiableAt (by norm_num)) D.leaf_twist
  have hdy:directional B y p=0:=
    (tube_scalar_chain ((D.field_regular D.twist_smooth hz).differentiableAt (by simp))
      ((D.regular hz).differentiableAt (by norm_num)) 1).symm.trans dy
  have b:(∑j:OrbitSlot,physicalSubstaticTwistB V Y q j*tubeSlot B j)=0:=by
    rw [directional_components] at hdy
    have FY(i:OrbitSlot):partialDeriv i Y q=orbitD i y p:=
      (retainedPacked_orbD_at ((D.twist_smooth.contDiffAt (D.open_set.mem_nhds hq)).differentiableAt (by simp)) i).symm
    simp only [physicalSubstaticTwistB,Fin.sum_univ_two,tubeSlot,FY]
    norm_num
    field_simp [v0]
    linarith only [hdy]
  have hV(i j:OrbitSlot):physicalSubstaticHess σ V q i j=orbitHess (conformalBase 1 a) v i j p:=
    physicalSubstaticHess_packed D.open_set D.sigma_smooth D.axial_smooth hq i j
  have hU(i j:OrbitSlot):physicalSubstaticHess σ U q i j=orbitHess (conformalBase 1 a) u i j p:=
    physicalSubstaticHess_packed D.open_set D.sigma_smooth D.lapse_smooth hq i j
  have E(i j:OrbitSlot):physicalSubstaticBase σ U V q i j=
      2*physicalSubstaticTwistB V Y q i*physicalSubstaticTwistB V Y q j:=(D.substatic z hz).1 i j
  have EQ:
      (∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*physicalSubstaticRicci σ q i j*tubeSlot B j)
      -infiniteTubeHessPair a v p A B/V q-infiniteTubeHessPair a u p A B/U q+
      physicalSubstaticLapseRatio σ U V q*(∑i:OrbitSlot,∑j:OrbitSlot,tubeSlot A i*physicalSubstaticMetric σ q i j*tubeSlot B j)=
      2*(∑i:OrbitSlot,tubeSlot A i*physicalSubstaticTwistB V Y q i)*
        (∑j:OrbitSlot,physicalSubstaticTwistB V Y q j*tubeSlot B j):=by
    unfold physicalSubstaticBase at E
    simp only [hV,hU] at E
    simp only [infiniteTubeHessPair,Fin.sum_univ_two]
    linear_combination (norm:= (field_simp [u0,v0];ring)) tubeSlot A 0*tubeSlot B 0*E 0 0+
      tubeSlot A 0*tubeSlot B 1*E 0 1+tubeSlot A 1*tubeSlot B 0*E 1 0+tubeSlot A 1*tubeSlot B 1*E 1 1
  change _-infiniteTubeHessPair a v (φ z) (planeD 0 φ z) (planeD 1 φ z)/V q-_+_=_ at EQ
  rw [hRic,D.mixed_hessian_V hz,hG,b,zero_div,sub_zero,mul_zero,mul_zero,add_zero,zero_sub,neg_eq_zero] at EQ
  exact (div_eq_zero_iff.mp EQ).resolve_right u0

/-- The lapse mixed rate is an actual derivative of the original
pulled-back lapse, not an independent equation. -/
theorem InfiniteLapseTubeData.lapse_mixed_rate {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    orbitD 0 (orbitD 1 (u∘φ)) z=orbitD 0 (u∘φ) z/u (φ z)*orbitD 1 (u∘φ) z:=by
  have reg:=D.regular hz
  have hu:=D.field_regular D.lapse_smooth hz
  have H:=infiniteTube_hessian_chain a (hu.of_le (by simp)) reg 0 1
  change orbitD 0 (orbitD 1 (u∘φ)) z=_+directional (infiniteTubeMixedVelocity a φ z) u (φ z) at H
  rw [D.mixed_hessian_U hz,zero_add,D.mixed_velocity hz] at H
  have e:orbitD 1 (u∘φ) z=directional (planeD 1 φ z) u (φ z):=
    tube_scalar_chain (hu.differentiableAt (by simp)) (reg.differentiableAt (by norm_num)) 1
  rw [H,e]
  unfold directional
  rw [map_smul]
  rfl

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
