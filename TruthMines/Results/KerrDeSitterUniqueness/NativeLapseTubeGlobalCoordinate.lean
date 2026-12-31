/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeTwistCoordinate
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphInversion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # One conformal coordinate on the entire twist range

The true initial meridian is smooth, and the noncritical twist and
vanishing normal component make its twist function one-to-one.
The primitive of sqrt(g_ss)/β extends continuously to the compact
leaf and is smooth in its interior.  A single inverse on the closed
twist image therefore gives a single continuous function, smooth on
the open image. Its composition with the native twist is harmonic
locally at every interior point of the actual tube. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F
variable (hβ:∀s∈Icc 0 1,ContDiffAt ℝ ∞ β s)

include hβ in
theorem LapseNormalFamily.tube_initial_metric_smooth {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ ∞ (tubeInitialMetric S φ) s := by
  let v:=deriv β
  have b:=hβ s (Ioo_subset_Icc_self hs)
  have d:ContDiffAt ℝ ∞ v s:=b.derivWithin (by simp)
  have H:ContDiffAt ℝ ∞ (fun t=>S.a (β t)) s:=(S.a_smooth.contDiffAt).comp s b
  have Z:ContDiffAt ℝ ∞ (fun t=>conformalAreaPair S.μ S.a (β t) (v t) (v t)) s:=
    (contDiffAt_const.mul H).exp.mul (((contDiffAt_const.mul d.fst).mul d.fst).add (d.snd.mul d.snd))
  apply Z.congr_of_eventuallyEq
  filter_upwards [show ∀ᶠ r in 𝓝 s,r∈Ioo 0 1 from isOpen_Ioo.mem_nhds hs] with r hr
  unfold tubeInitialMetric lapseTubeMetric
  rw [(F.initial r (Ioo_subset_Icc_self hr)).1,(F.initial r (Ioo_subset_Icc_self hr)).2]

include hβ in
theorem LapseNormalFamily.tube_initial_lapse_smooth {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ ∞ (tubeInitialLapse S φ) s := by
  apply ((U_smooth S).contDiffAt.comp s (hβ s (Ioo_subset_Icc_self hs))).congr_of_eventuallyEq
  filter_upwards [show ∀ᶠ r in 𝓝 s,r∈Ioo 0 1 from isOpen_Ioo.mem_nhds hs] with r hr
  unfold tubeInitialLapse tubeLapse
  rw [(F.initial r (Ioo_subset_Icc_self hr)).1]
  rfl

include hβ in
theorem LapseNormalFamily.tube_initial_twist_smooth {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ ∞ (tubeInitialTwist W φ) s := by
  apply (W.smooth.contDiffAt.comp s (hβ s (Ioo_subset_Icc_self hs))).congr_of_eventuallyEq
  filter_upwards [show ∀ᶠ r in 𝓝 s,r∈Ioo 0 1 from isOpen_Ioo.mem_nhds hs] with r hr
  unfold tubeInitialTwist
  rw [(F.initial r (Ioo_subset_Icc_self hr)).1]
  rfl

include hβ in
theorem LapseNormalFamily.tube_eta_smooth {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ ∞ (tubeEta S φ) s := by
  have speed(r:ℝ)(hr:r∈Ioo 0 1):ContDiffAt ℝ ∞ (tubeEtaSpeed S φ) r:=
    ((F.tube_initial_metric_smooth hβ hr).sqrt (F.tube_initial_metric_pos hr).ne').div
      (F.tube_initial_lapse_smooth hβ hr) (F.tube_initial_lapse_pos hr).ne'
  have C:ContDiffOn ℝ ∞ (tubeEta S φ) (Ioo 0 1):=by
    apply contDiffOn_infty.2
    intro n
    cases n with
    | zero =>
      exact contDiffOn_zero.2 (fun r hr=>(F.tube_eta_derivative hr).continuousAt.continuousWithinAt)
    | succ n =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun r hr=>(F.tube_eta_derivative hr).differentiableAt.differentiableWithinAt,by simp,
        (show ContDiffOn ℝ n (tubeEtaSpeed S φ) (Ioo 0 1) from
          fun r hr=>((speed r hr).of_le (by simp)).contDiffWithinAt).congr
            (fun r hr=>(F.tube_eta_derivative hr).deriv)⟩
  exact C.contDiffAt (isOpen_Ioo.mem_nhds hs)

/-- The primitive has finite continuous endpoint limits on the actual
compact leaf, where the initial lapse is positive. -/
theorem LapseNormalFamily.tube_eta_continuous_closed
    (hbx:∀s∈Icc 0 1,(β s).1∈Ioo 0 Real.pi):
    ContinuousOn (tubeEta S φ) (Icc 0 1) := by
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have pos(s:ℝ)(hs:s∈Icc 0 1):0<tubeInitialLapse S φ s:=by
    unfold tubeInitialLapse tubeLapse
    rw [(F.initial s hs).1]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (hbx s hs).1 (hbx s hs).2) (uProfile_pos S _)
  have C:ContinuousOn (tubeEtaSpeed S φ) (Icc 0 1):=by
    intro s hs
    have reg:ContDiffAt ℝ 2 φ (s,0):=(F.regular (s,0) ⟨hs,h0⟩).of_le (by norm_num)
    have c:ContinuousAt (fun r:ℝ=>(r,(0:ℝ))) s:=
      (continuous_id.prodMk continuous_const).continuousAt
    have gC:ContinuousAt (tubeInitialMetric S φ) s:=
      ContinuousAt.comp (f:=fun r:ℝ=>(r,(0:ℝ))) (x:=s) (lapseTubeMetric_diff S reg 0 0).continuousAt c
    have bC:ContinuousAt (tubeInitialLapse S φ) s:=
      ContinuousAt.comp (f:=fun r:ℝ=>(r,(0:ℝ))) (x:=s)
        ((U_smooth S).continuous.continuousAt.comp reg.continuousAt) c
    exact (gC.sqrt.div bC (pos s hs).ne').continuousWithinAt
  have I:IntervalIntegrable (tubeEtaSpeed S φ) volume 0 1:=C.intervalIntegrable_of_Icc zero_le_one
  have H:=intervalIntegral.continuousOn_primitive_interval' I (a:=(1/2:ℝ))
    (show (1/2:ℝ)∈uIcc 0 1 from by rw [uIcc_of_le zero_le_one];norm_num)
  rw [uIcc_of_le zero_le_one] at H
  exact H

variable (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
variable (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
  ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
include hc hm

omit hc hm in
private theorem tube_twist_continuous_closed :
    ContinuousOn (tubeInitialTwist W φ) (Icc 0 1) := by
  intro s hs
  have c:ContinuousAt (fun r:ℝ=>(r,(0:ℝ))) s:=(continuous_id.prodMk continuous_const).continuousAt
  exact (ContinuousAt.comp (f:=fun r:ℝ=>(r,(0:ℝ))) (x:=s)
    (W.smooth.continuous.continuousAt.comp (F.regular (s,0)
      ⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩).continuousAt) c).continuousWithinAt

theorem LapseNormalFamily.tube_twist_inj_closed
    (hn:∀ p∈Exterior,¬(orbD 0 W.Y p=0∧orbD 1 W.Y p=0)):
    InjOn (tubeInitialTwist W φ) (Icc 0 1) := by
  let y:=tubeInitialTwist W φ
  have C:=tube_twist_continuous_closed W F
  have nd(s:ℝ)(hs:s∈Ioo 0 1):deriv y s≠0:=
    F.tube_initial_twist_deriv_ne W hc hm hs
      (hn _ (F.interiorImage (show (s,0)∈Ioo 0 1×ˢIoo (-δ) δ from
        ⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩)))
  have aux(a b:ℝ)(ha:a∈Icc 0 1)(hb:b∈Icc 0 1)(h:a<b)(e:y a=y b):False:=by
    obtain ⟨r,hr,he⟩:=exists_deriv_eq_zero h
      (C.mono (Icc_subset_Icc ha.1 hb.2)) e
    exact nd r ⟨ha.1.trans_lt hr.1,hr.2.trans_le hb.2⟩ he
  intro a ha b hb he
  rcases lt_trichotomy a b with h|h|h
  · exact (aux a b ha hb h he).elim
  · exact h
  · exact (aux b a hb ha h he.symm).elim

omit F hc hm in
private theorem continuous_inverse_compact_interval {y η:ℝ→ℝ}
    (yc:ContinuousOn y (Icc 0 1))(ec:ContinuousOn η (Icc 0 1))
    (inj:InjOn y (Icc 0 1)):
    ContinuousOn (fun t=>η (invFunOn y (Icc 0 1) t)) (y '' Icc 0 1) := by
  let K:=Icc (0:ℝ) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (show IsCompact K from isCompact_Icc)
  let f:K→(y '' K):=fun s=>⟨y s,⟨s,s.property,rfl⟩⟩
  have bij:Function.Bijective f:=by
    constructor
    · intro a b h
      apply Subtype.ext
      exact inj a.property b.property (congrArg Subtype.val h)
    · intro t
      obtain ⟨r,hr,e⟩:=t.property
      exact ⟨⟨r,hr⟩,Subtype.ext e⟩
  have fc:Continuous f:=
    (continuousOn_iff_continuous_domRestrict.mp yc).subtype_mk _
  let E:K≃ₜ(y '' K):=(Equiv.ofBijective f bij).toHomeomorphOfContinuousClosed fc fc.isClosedMap
  have H:Continuous (fun t:y '' K=>η (E.symm t).val):=
    (continuousOn_iff_continuous_domRestrict.mp ec).comp E.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  apply H.congr
  intro t
  have e:y (E.symm t).val=t.val:=congrArg Subtype.val (E.apply_symm_apply t)
  have L:invFunOn y K (y (E.symm t).val)=(E.symm t).val:=
    inj.leftInvOn_invFunOn (E.symm t).property
  rw [e] at L
  change η (E.symm t).val=η (invFunOn y K t.val)
  rw [L]

include hβ in
/-- One and the same scalar on the complete initial twist image, with
finite endpoint values and smooth restriction to the open image.
It is the actual conformal coordinate throughout the normal tube,
and its physical twist composition is locally harmonic everywhere
in that tube. -/
theorem LapseNormalFamily.tube_global_twist_coordinate
    (hbx:∀s∈Icc 0 1,(β s).1∈Ioo 0 Real.pi)
    (hn:∀ p∈Exterior,¬(orbD 0 W.Y p=0∧orbD 1 W.Y p=0)):
    ∃ G:ℝ→ℝ,
      ContinuousOn G (tubeInitialTwist W φ '' Icc 0 1) ∧
      (∀s∈Icc 0 1,G (tubeInitialTwist W φ s)=tubeEta S φ s) ∧
      (∀s∈Ioo 0 1,ContDiffAt ℝ ∞ G (tubeInitialTwist W φ s)∧
        deriv G (tubeInitialTwist W φ s)≠0) ∧
      ∀z∈Ioo 0 1×ˢIoo (-δ) δ,
        G (W.Y (φ z))=tubeEta S φ z.1 ∧
        (∀ᶠ p in 𝓝 (φ z),lap S.μ (fun q=>G (W.Y q)) p=0) := by
  let y:=tubeInitialTwist W φ
  let η:=tubeEta S φ
  let I:=invFunOn y (Icc 0 1)
  let G:=fun t=>η (I t)
  have inj:=F.tube_twist_inj_closed W hc hm hn
  have yc:=tube_twist_continuous_closed W F
  have ec:=F.tube_eta_continuous_closed hbx
  have Iinv(s:ℝ)(hs:s∈Icc 0 1):I (y s)=s:=inj.leftInvOn_invFunOn hs
  have Ge(s:ℝ)(hs:s∈Icc 0 1):G (y s)=η s:=congrArg η (Iinv s hs)
  have nd(s:ℝ)(hs:s∈Ioo 0 1):deriv y s≠0:=
    F.tube_initial_twist_deriv_ne W hc hm hs
      (hn _ (F.interiorImage (show (s,0)∈Ioo 0 1×ˢIoo (-δ) δ from
        ⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩)))
  have Sg(s:ℝ)(hs:s∈Ioo 0 1):ContDiffAt ℝ ∞ G (y s)∧deriv G (y s)≠0:=by
    have ys:=F.tube_initial_twist_smooth W hβ hs
    have es:=F.tube_eta_smooth hβ hs
    let J:=invFunOn y (Ioo 0 1)
    have oj:InjOn y (Ioo 0 1):=inj.mono Ioo_subset_Icc_self
    have Jinv(r:ℝ)(hr:r∈Ioo 0 1):J (y r)=r:=oj.leftInvOn_invFunOn hr
    have JC:= (inverse_graph_on_image isOpen_Ioo hs oj ys (nd s hs)).1
    have eq:I=ᶠ[𝓝 (y s)] J:=by
      rw [←(ys.hasStrictDerivAt (by simp)).map_nhds_eq (nd s hs)]
      change ∀ᶠ r in 𝓝 s,I (y r)=J (y r)
      exact (show ∀ᶠ r in 𝓝 s,r∈Ioo 0 1 from isOpen_Ioo.mem_nhds hs).mono
        (fun r hr=>(Iinv r (Ioo_subset_Icc_self hr)).trans (Jinv r hr).symm)
    have IC:ContDiffAt ℝ ∞ I (y s):=JC.congr_of_eventuallyEq eq
    have C:ContDiffAt ℝ ∞ G (y s):=by
      have E:ContDiffAt ℝ ∞ η (I (y s)):=(Iinv s (Ioo_subset_Icc_self hs)).symm ▸ es
      exact E.comp _ IC
    have e:(fun r=>G (y r))=ᶠ[𝓝 s] η:=
      (show ∀ᶠ r in 𝓝 s,r∈Ioo 0 1 from isOpen_Ioo.mem_nhds hs).mono
        (fun r hr=>Ge r (Ioo_subset_Icc_self hr))
    have E:=((C.differentiableAt (by simp)).hasDerivAt.comp s
      ((ys.differentiableAt (by simp)).hasDerivAt)).unique
      ((F.tube_eta_derivative hs).congr_of_eventuallyEq e)
    have sp:0<tubeEtaSpeed S φ s:=div_pos
      (Real.sqrt_pos.mpr (F.tube_initial_metric_pos hs)) (F.tube_initial_lapse_pos hs)
    refine ⟨C,?_⟩
    intro h
    rw [h,zero_mul] at E
    exact sp.ne' E.symm
  refine ⟨G,continuous_inverse_compact_interval yc ec inj,Ge,Sg,?_⟩
  intro z hz
  have win:∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ:=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  have Eqp:(fun w=>G (W.Y (φ w)))=ᶠ[𝓝 z] fun w=>η w.1:=
    win.mono (fun w hw=>by
      change G (W.Y (φ w))=η w.1
      rw [(F.tube_metric_rigid W hc hm hw).2.2]
      exact Ge w.1 (Ioo_subset_Icc_self hw.1))
  refine ⟨Eqp.self_of_nhds,?_⟩
  let f:=fun q=>G (W.Y q)
  have GC:ContDiffAt ℝ ∞ G (W.Y (φ z)):=
    (F.tube_metric_rigid W hc hm hz).2.2.symm ▸ (Sg z.1 hz.1).1
  have fc:ContDiffAt ℝ 2 f (φ z):=(GC.of_le (by simp)).comp _ (W.smooth.contDiffAt.of_le (by simp))
  have harm:∀ᶠ w in 𝓝 z,lap S.μ f (φ w)=0:=by
    filter_upwards [win,Eqp.eventuallyEq_nhds,
      (F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).continuousAt.tendsto.eventually (fc.eventually (by norm_num))] with w hw he hfc
    exact F.tube_eta_harmonic W hc hm hw hfc he
  obtain ⟨J,Js,Jleft,Jright⟩:=wavefront_local_inverse (F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
    (F.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
    (F.unit z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩) (F.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  have jT:=Js.continuousAt.tendsto
  rw [Jleft.self_of_nhds] at jT
  filter_upwards [jT.eventually harm,Jright] with p hp e
  rwa [e] at hp


/-- The noncritical twist has one constant derivative sign on the
whole open initial leaf, so its continuous closed-leaf extension
has exactly the intervening interval as its image. -/
theorem LapseNormalFamily.tube_twist_range
    (hn:∀ p∈Exterior,¬(orbD 0 W.Y p=0∧orbD 1 W.Y p=0)):
    tubeInitialTwist W φ '' Icc 0 1 = uIcc (tubeInitialTwist W φ 0) (tubeInitialTwist W φ 1) ∧
    tubeInitialTwist W φ '' Ioo 0 1 =
      Ioo (min (tubeInitialTwist W φ 0) (tubeInitialTwist W φ 1))
        (max (tubeInitialTwist W φ 0) (tubeInitialTwist W φ 1)) := by
  let y:=tubeInitialTwist W φ
  let m:ℝ:=1/2
  have mI:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  have C:=tube_twist_continuous_closed W F
  have nd(s:ℝ)(hs:s∈Ioo 0 1):deriv y s≠0:=
    F.tube_initial_twist_deriv_ne W hc hm hs
      (hn _ (F.interiorImage (show (s,0)∈Ioo 0 1×ˢIoo (-δ) δ from
        ⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩)))
  have D:ContinuousOn (deriv y) (Ioo 0 1):=
    fun s hs=>((F.tube_initial_twist_regular W hs).derivWithin (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  have sub(s:ℝ)(hs:s∈Ioo 0 1):uIcc m s⊆Ioo 0 1:=by
    rcases le_total m s with h|h
    · rw [uIcc_of_le h];exact fun r hr=>⟨mI.1.trans_le hr.1,hr.2.trans_lt hs.2⟩
    · rw [uIcc_of_ge h];exact fun r hr=>⟨hs.1.trans_le hr.1,hr.2.trans_lt mI.2⟩
  have noz(s:ℝ)(hs:s∈Ioo 0 1): (0:ℝ)∉uIcc (deriv y m) (deriv y s):=by
    intro h
    obtain ⟨r,hr,e⟩:=(intermediate_value_uIcc (D.mono (sub s hs))) h
    exact nd r (sub s hs hr) e
  have h0:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have h1:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  rcases lt_or_gt_of_ne (nd m mI) with neg|pos
  · have mon:StrictAntiOn y (Icc 0 1):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) C
      intro s hs
      rw [interior_Icc] at hs
      by_contra! h
      apply noz s hs
      rw [uIcc_of_le (neg.le.trans h)]
      exact ⟨neg.le,h⟩
    have e:y 1<y 0:=mon h0 h1 zero_lt_one
    rw [uIcc_of_ge e.le,min_eq_right e.le,max_eq_left e.le]
    exact ⟨C.image_Icc_of_antitoneOn zero_le_one mon.antitoneOn,
      C.image_Ioo_of_strictAntiOn zero_le_one mon⟩
  · have mon:StrictMonoOn y (Icc 0 1):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) C
      intro s hs
      rw [interior_Icc] at hs
      by_contra! h
      apply noz s hs
      rw [uIcc_of_ge (h.trans pos.le)]
      exact ⟨h,pos.le⟩
    have e:y 0<y 1:=mon h0 h1 zero_lt_one
    rw [uIcc_of_le e.le,min_eq_left e.le,max_eq_right e.le]
    exact ⟨C.image_Icc_of_monotoneOn zero_le_one mon.monotoneOn,
      C.image_Ioo_of_strictMonoOn zero_le_one mon⟩

/-- For the two polar endpoints the actual image endpoints are the
normalized Komar twist values, not freely chosen boundary data. -/
theorem LapseNormalFamily.tube_twist_range_axes
    (hn:∀ p∈Exterior,¬(orbD 0 W.Y p=0∧orbD 1 W.Y p=0))
    (edge0:(φ (0,0)).2=0)(edge1:(φ (1,0)).2=Real.pi):
    tubeInitialTwist W φ '' Icc 0 1 = uIcc (-4*W.J) (4*W.J) ∧
    tubeInitialTwist W φ '' Ioo 0 1 = Ioo (min (-4*W.J) (4*W.J)) (max (-4*W.J) (4*W.J)) := by
  have e0:tubeInitialTwist W φ 0= -4*W.J:=by
    unfold tubeInitialTwist
    rw [show φ (0,0)=((φ (0,0)).1,0) from Prod.ext rfl edge0,W.axisLeft]
  have e1:tubeInitialTwist W φ 1=4*W.J:=by
    unfold tubeInitialTwist
    rw [show φ (1,0)=((φ (1,0)).1,Real.pi) from Prod.ext rfl edge1,W.axisRight]
  have E:=F.tube_twist_range W hc hm hn
  rwa [e0,e1] at E

omit hc hm in
theorem LapseNormalFamily.tube_eta_strict_mono
    (hbx:∀s∈Icc 0 1,(β s).1∈Ioo 0 Real.pi):
    StrictMonoOn (tubeEta S φ) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (F.tube_eta_continuous_closed hbx)
  intro s hs
  rw [interior_Icc] at hs
  rw [(F.tube_eta_derivative hs).deriv]
  exact div_pos (Real.sqrt_pos.mpr (F.tube_initial_metric_pos hs)) (F.tube_initial_lapse_pos hs)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
