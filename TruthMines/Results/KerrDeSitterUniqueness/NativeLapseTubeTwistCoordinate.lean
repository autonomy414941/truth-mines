/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeCoordinate
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeTrace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! # The conformal coordinate as a function of the actual twist

At a noncritical native twist point in the rigid tube, the twist
derivative along the leaf cannot vanish: its normal derivative is
already zero and the actual coordinate tangent and normal span the
physical plane. The inverse function theorem gives a local function
of twist whose pullback is the conformal meridional coordinate.
The actual orbit geometry makes this function harmonic. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def tubeInitialTwist {S:Space}(W:GlobalTwist S)(φ:OrbitPlane→OrbitPlane)(s:ℝ):ℝ :=
  W.Y (φ (s,0))

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.tube_initial_twist_regular {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ 2 (tubeInitialTwist W φ) s := by
  have r:ContDiffAt ℝ 2 (fun t=>φ (t,0)) s :=
    ((F.regular (s,0) ⟨Ioo_subset_Icc_self hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩).of_le
      (by norm_num:(2:ℕ∞ω)≤3)).comp s (contDiffAt_id.prodMk contDiffAt_const)
  exact (W.smooth.contDiffAt.of_le (by simp)).comp s r

variable (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
variable (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
  ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
include hc hm

/-- The input here is precisely the native noncritical-twist
conclusion of §6.1, in the physical orbit coordinates. -/
theorem LapseNormalFamily.tube_initial_twist_deriv_ne {s:ℝ}(hs:s∈Ioo 0 1)
    (hn:¬(orbD 0 W.Y (φ (s,0))=0∧orbD 1 W.Y (φ (s,0))=0)):
    deriv (tubeInitialTwist W φ) s≠0 := by
  let z:OrbitPlane:=(s,0)
  have hz:z∈Ioo 0 1×ˢIoo (-δ) δ:=⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let p:=φ z
  let a:=Real.exp (2*S.a p)
  have a0:0<a:=Real.exp_pos _
  have reg:ContDiffAt ℝ 2 φ z:=(F.regular z ⟨Ioo_subset_Icc_self hs,hz.2⟩).of_le (by norm_num)
  have M:=F.tube_metric_orth hz
  have hss:0<a*flatPair S.μ A A:=(F.tube_metric_ss W hz).1
  have htt:a*flatPair S.μ B B=(S.U p)^2:=M.2.2
  have u0:0<S.U p:=U_pos S (F.interiorImage hz)
  have hA:0<flatPair S.μ A A:=(mul_pos_iff.mp hss).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have hB:0<flatPair S.μ B B:=(mul_pos_iff.mp (htt.trans_gt (sq_pos_of_pos u0))).resolve_right
    (fun x=>a0.not_gt x.1) |>.2
  have ho:flatPair S.μ A B=0:=(mul_eq_zero.mp M.1).resolve_left a0.ne'
  have R:=(F.minimum_rigidity W hc hm).2 z hz
  have yd:=(W.smooth.differentiable (by simp) p).hasFDerivAt
  have t:=planeD_time_section (reg.differentiableAt (by norm_num))
  have dt:=yd.comp_hasDerivAt z.2 t
  have b0:directional B W.Y p=0:=dt.unique
    (F.normal_invariants W hz R.2.2.2 R.2.2.1).2
  have dt':=yd.comp_hasDerivAt s (planeD_space_section (reg.differentiableAt (by norm_num)))
  have ad:deriv (tubeInitialTwist W φ) s=directional A W.Y p:=dt'.deriv
  intro h
  have h0:directional A W.Y p=0:=ad.symm.trans h
  apply hn
  constructor
  · change directional (planarBasis 0) W.Y p=0
    rw [tube_directional_from_pair S p A B (planarBasis 0) W.Y hA hB ho b0,h0,mul_zero]
  · change directional (planarBasis 1) W.Y p=0
    rw [tube_directional_from_pair S p A B (planarBasis 1) W.Y hA hB ho b0,h0,mul_zero]

/-- In a neighborhood of every noncritical point of a true minimizing
normal strip, construct a real scalar function of the original twist.
Its derivative is nonzero, its pullback is the conformal meridional
coordinate and its composition with the physical twist is harmonic
on an actual open neighborhood in the orbit plane. -/
theorem LapseNormalFamily.tube_twist_harmonic_coordinate
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ)
    (hn:∀ p∈Exterior,¬(orbD 0 W.Y p=0∧orbD 1 W.Y p=0)):
    ∃ G:ℝ→ℝ, ContDiffAt ℝ 2 G (W.Y (φ z)) ∧
      deriv G (W.Y (φ z))≠0 ∧
      ((fun w=>G (W.Y (φ w)))=ᶠ[𝓝 z] fun w=>tubeEta S φ w.1) ∧
      (∀ᶠ p in 𝓝 (φ z),lap S.μ (fun q=>G (W.Y q)) p=0) := by
  let y:=tubeInitialTwist W φ
  let η:=tubeEta S φ
  let s:=z.1
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have hinit:(s,0)∈Ioo (0:ℝ) 1×ˢIoo (-δ) δ:=⟨hz.1,h0⟩
  have reg:ContDiffAt ℝ 2 y s:=F.tube_initial_twist_regular W hz.1
  have ny:deriv y s≠0:=F.tube_initial_twist_deriv_ne W hc hm hz.1 (hn _ (F.interiorImage hinit))
  have d:HasDerivAt y (deriv y s) s:=(reg.differentiableAt (by norm_num)).hasDerivAt
  let D:=d.hasFDerivAt_equiv ny
  let I:=reg.localInverse D (by norm_num)
  have IL:∀ᶠ r in 𝓝 s,I (y r)=r:=(reg.hasStrictFDerivAt' D (by norm_num)).eventually_left_inverse
  have I0:I (y s)=s:=IL.self_of_nhds
  have IC:ContDiffAt ℝ 2 I (y s):=reg.to_localInverse D (by norm_num)
  let G:=fun v=>η (I v)
  have ηs:ContDiffAt ℝ 2 η s:=F.tube_eta_regular hz.1
  have GC:ContDiffAt ℝ 2 G (y s):=by
    have A:ContDiffAt ℝ 2 η (I (y s)):=I0.symm ▸ ηs
    exact A.comp _ IC
  have y0:W.Y (φ z)=y s:=(F.tube_metric_rigid W hc hm hz).2.2
  have Ge:(fun r=>G (y r))=ᶠ[𝓝 s] η:=IL.mono (fun r hr=>congrArg η hr)
  have gd:HasDerivAt G (deriv G (y s)) (y s):=(GC.differentiableAt (by norm_num)).hasDerivAt
  have Gd:=gd.comp s d
  have ηd:=F.tube_eta_derivative hz.1
  have E:deriv G (y s)*deriv y s=tubeEtaSpeed S φ s:=
    Gd.unique (ηd.congr_of_eventuallyEq Ge)
  have speed0:0<tubeEtaSpeed S φ s:=div_pos
    (Real.sqrt_pos.mpr (F.tube_initial_metric_pos hz.1)) (F.tube_initial_lapse_pos hz.1)
  have nG:deriv G (y s)≠0:=by
    intro h
    rw [h,zero_mul] at E
    exact speed0.ne' E.symm
  have win:∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ:=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  have Eqp:(fun w=>G (W.Y (φ w)))=ᶠ[𝓝 z] fun w=>η w.1:=by
    filter_upwards [win,continuous_fst.continuousAt.tendsto.eventually Ge] with w hw he
    rw [(F.tube_metric_rigid W hc hm hw).2.2]
    exact he
  have GC':ContDiffAt ℝ 2 G (W.Y (φ z)):=y0.symm ▸ GC
  let f:=fun q=>G (W.Y q)
  have fc:ContDiffAt ℝ 2 f (φ z):=GC'.comp _ (W.smooth.contDiffAt.of_le (by simp))
  have harm:∀ᶠ w in 𝓝 z,lap S.μ f (φ w)=0:=by
    filter_upwards [win,Eqp.eventuallyEq_nhds,
      (F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).continuousAt.tendsto.eventually (fc.eventually (by norm_num))] with w hw he hfc
    exact F.tube_eta_harmonic W hc hm hw hfc he
  have rz:=F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  obtain ⟨J,Js,Jleft,Jright⟩:=wavefront_local_inverse rz
    (F.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
    (F.unit z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩) (F.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  have J0:J (φ z)=z:=Jleft.self_of_nhds
  have jT:=Js.continuousAt.tendsto
  rw [J0] at jT
  have hf:∀ᶠ p in 𝓝 (φ z),lap S.μ f p=0:=by
    filter_upwards [jT.eventually harm,Jright] with p hp e
    rwa [e] at hp
  exact ⟨G,GC',y0.symm ▸ nG,Eqp,hf⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
