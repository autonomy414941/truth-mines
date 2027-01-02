/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGraphCharacteristicReflection
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalRectangularStrip
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! # Uniform inversion of the actual characteristic projection

At time zero the polar projection is the identity. Compactness
provides one short time interval with strictly positive label
derivative and positive graph value. The reflected endpoints
remain fixed; monotonicity and the ordinary inverse function
theorem then give the actual smooth graph over the polar interval. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def graphProjectionDomain (δ:ℝ):Set OrbitPlane := Ioo (-1/2) (Real.pi+1/2)×ˢIoo (-δ) δ
def graphProjectionClosed (δ:ℝ):Set OrbitPlane := Icc (-1/2) (Real.pi+1/2)×ˢIoo (-δ) δ
def graphProjection (X:OrbitPlane→GraphCharState)(z:OrbitPlane):OrbitPlane :=
  (graphCharY X z,z.2)

theorem GraphCharacteristicFamily.project_initial_rate
    {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{ε:ℝ}
    (F:GraphCharacteristicFamily H α X ε){s:ℝ}
    (hs:s∈Ioo (-1) (Real.pi+1)):
    orbitD 0 (graphCharY X) (s,0)=1:=by
  have z0:(s,0)∈graphCharSource ε:=⟨Ioo_subset_Icc_self hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have reg:=(F.regular (s,0) z0).snd.fst
  have e:(fun r=>graphCharY X (r,0))=ᶠ[𝓝 s] id:=
    (show ∀ᶠ r in 𝓝 s,r∈Ioo (-1) (Real.pi+1) from isOpen_Ioo.mem_nhds hs).mono
      fun r hr=>by change (X (r,0)).2.1=r;rw [F.initial r (Ioo_subset_Icc_self hr)];rfl
  exact (tube_scalar_space_section (reg.differentiableAt (by simp))).unique
    ((hasDerivAt_id s).congr_of_eventuallyEq e)

theorem GraphCharacteristicFamily.shrink_projection
    {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{ε:ℝ}
    (F:GraphCharacteristicFamily H α X ε)(ha:∀ s,0<α s)
    {cap:ℝ}(cap0:0<cap):
    ∃ δ:ℝ,0<δ∧δ≤ε∧
      ∀z∈graphProjectionClosed δ,0<orbitD 0 (graphCharY X) z ∧
        0<graphCharV X z ∧ |z.2*graphCharV X z|<cap := by
  let O:=Ioo (-1:ℝ) (Real.pi+1)×ˢIoo (-ε) ε
  let A:=orbitD 0 (graphCharY X)
  let B:=graphCharV X
  let U:=O∩A⁻¹' Ioi 0
  let V:=U∩B⁻¹' Ioi 0
  let W:=V∩(fun z:OrbitPlane=>z.2*B z)⁻¹' Ioo (-cap) cap
  have Oo:IsOpen O:=isOpen_Ioo.prod isOpen_Ioo
  have r(z:OrbitPlane)(hz:z∈O):ContDiffAt ℝ ∞ X z:=F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have C:ContinuousOn A O:=fun z hz=>
    (directional_contDiffAt (n:=1) (planarBasis 0) ((r z hz).snd.fst.of_le (by simp))).continuousAt.continuousWithinAt
  have D:ContinuousOn B O:=fun z hz=>(r z hz).snd.snd.fst.continuousAt.continuousWithinAt
  have Uo:IsOpen U:=C.isOpen_inter_preimage Oo isOpen_Ioi
  have Vo:IsOpen V:=(D.mono inter_subset_left).isOpen_inter_preimage Uo isOpen_Ioi
  have Wo:IsOpen W:=((continuous_snd.continuousOn.mul D).mono
    (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage Vo isOpen_Ioo
  have H:Icc (-1/2:ℝ) (Real.pi+1/2)×ˢ({0}:Set ℝ)⊆W:=by
    intro z hz
    have zs:z.1∈Ioo (-1) (Real.pi+1):=⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    have z0:z.2=0:=hz.2
    have e:z=(z.1,0):=Prod.ext rfl z0
    refine ⟨⟨⟨⟨zs,?_⟩,?_⟩,?_⟩,?_⟩
    · rw [z0];exact ⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
    · change 0<A z
      rw [e];exact (F.project_initial_rate zs).trans_gt zero_lt_one
    · change 0<B z
      rw [e]
      change 0<(X (z.1,0)).2.2.1
      rw [F.initial _ (Ioo_subset_Icc_self zs)]
      exact ha z.1
    · change z.2*B z∈Ioo (-cap) cap
      rw [z0,zero_mul]
      exact ⟨neg_lt_zero.mpr cap0,cap0⟩
  obtain ⟨d,d0,hsub⟩:=compact_time_strip Wo H
  let δ:=min d ε
  refine ⟨δ,lt_min d0 F.time_pos,min_le_right _ _,?_⟩
  intro z hz
  have hw: z∈W:=hsub ⟨hz.1,⟨(neg_le_neg (min_le_left _ _)).trans_lt hz.2.1,
    hz.2.2.trans_le (min_le_left _ _)⟩⟩
  exact ⟨hw.1.1.2,hw.1.2,abs_lt.mpr hw.2⟩

private theorem graphProjection_local_inverse {X:OrbitPlane→GraphCharState}{z:OrbitPlane}
    (reg:ContDiffAt ℝ ∞ X z)(hy:0<orbitD 0 (graphCharY X) z):
    ∃ I:OrbitPlane→OrbitPlane,ContDiffAt ℝ ∞ I (graphProjection X z) ∧
      (∀ᶠ w in 𝓝 z,I (graphProjection X w)=w) ∧
      (∀ᶠ w in 𝓝 (graphProjection X z),graphProjection X (I w)=w) := by
  let Ψ:=graphProjection X
  let Y:=graphCharY X
  have R:ContDiffAt ℝ ∞ Ψ z:=reg.snd.fst.prodMk contDiffAt_snd
  have D:=R.differentiableAt (by simp)
  let L:=fderiv ℝ Ψ z
  have df0:L (planarBasis 0)=(orbitD 0 Y z,0):=by
    have h:=planeD_eq_fderiv 0 D
    change planeD 0 Ψ z=L (planarBasis 0) at h
    rw [←h]
    unfold planeD
    change (orbitD 0 Y z,orbitD 0 Prod.snd z)=_
    unfold orbitD
    rw [fderiv_snd]
    rfl
  have df1:L (planarBasis 1)=(orbitD 1 Y z,1):=by
    have h:=planeD_eq_fderiv 1 D
    change planeD 1 Ψ z=L (planarBasis 1) at h
    rw [←h]
    unfold planeD
    change (orbitD 1 Y z,orbitD 1 Prod.snd z)=_
    unfold orbitD
    rw [fderiv_snd]
    rfl
  have eqL(w:OrbitPlane):L w=w.1•(orbitD 0 Y z,0)+w.2•(orbitD 1 Y z,1):=by
    conv_lhs => rw [show w=w.1•planarBasis 0+w.2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul,df0,df1]
  have ker(w:OrbitPlane)(h:L w=0):w=0:=by
    rw [eqL] at h
    have h2:=congrArg Prod.snd h
    have w2:w.2=0:=by simpa using h2
    have h1:=congrArg Prod.fst h
    have w1:w.1=0:=by
      simp [w2] at h1
      exact h1.resolve_right hy.ne'
    exact Prod.ext w1 w2
  have inj:Injective L:=by
    intro u v h
    exact sub_eq_zero.mp (ker (u-v) (by rw [map_sub,h,sub_self]))
  let e:OrbitPlane≃L[ℝ]OrbitPlane:=(LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have eq:e.toContinuousLinearMap=L:=by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have DD:HasFDerivAt Ψ e.toContinuousLinearMap z:=eq.symm ▸ D.hasFDerivAt
  exact ⟨R.localInverse DD (by simp),R.to_localInverse DD (by simp),
    (R.hasStrictFDerivAt' DD (by simp)).eventually_left_inverse,
    (R.hasStrictFDerivAt' DD (by simp)).eventually_right_inverse⟩

theorem GraphCharacteristicFamily.projection_inverse
    {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{ε δ:ℝ}
    (F:GraphCharacteristicFamily H α X ε)(dε:δ≤ε)
    (hpos:∀z∈graphProjectionClosed δ,0<orbitD 0 (graphCharY X) z)
    (hedge:∀t∈Ioo (-δ) δ, graphCharY X (0,t)=0∧graphCharY X (Real.pi,t)=Real.pi):
    ∃ I:OrbitPlane→OrbitPlane,
      (∀w∈graphProjectionDomain δ,I (graphProjection X w)=w)∧
      (∀w∈graphProjectionDomain δ,ContDiffAt ℝ ∞ I (graphProjection X w))∧
      (∀z∈Icc 0 Real.pi×ˢIoo (-δ) δ,
        I z∈graphProjectionDomain δ ∧ graphProjection X (I z)=z) := by
  let O:=graphProjectionDomain δ
  let Ψ:=graphProjection X
  let Y:=graphCharY X
  have sub:graphProjectionClosed δ⊆graphCharSource ε:=fun z hz=>
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
      (neg_le_neg dε).trans_lt hz.2.1,hz.2.2.trans_le dε⟩
  have subO:O⊆graphProjectionClosed δ:=fun w hw=>⟨Ioo_subset_Icc_self hw.1,hw.2⟩
  have Oo:IsOpen O:=isOpen_Ioo.prod isOpen_Ioo
  have mon(t:ℝ)(ht:t∈Ioo (-δ) δ):StrictMonoOn (fun s=>Y (s,t)) (Icc (-1/2) (Real.pi+1/2)):=by
    have r(s:ℝ)(hs:s∈Icc (-1/2) (Real.pi+1/2)):ContDiffAt ℝ ∞ (fun v=>Y (v,t)) s:=by
      have R:ContDiffAt ℝ ∞ Y (s,t):=(F.regular (s,t) (sub ⟨hs,ht⟩)).snd.fst
      exact ContDiffAt.comp (f:=fun r:ℝ=>(r,t)) (g:=Y) s R (contDiffAt_id.prodMk contDiffAt_const)
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs=>(r s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have R:DifferentiableAt ℝ Y (s,t):=
      ((F.regular (s,t) (sub ⟨Ioo_subset_Icc_self hs,ht⟩)).snd.fst.differentiableAt (by simp))
    have D:=tube_scalar_space_section R
    rw [D.deriv]
    exact hpos _ ⟨Ioo_subset_Icc_self hs,ht⟩
  have inj:InjOn Ψ O:=by
    intro x hx y hy h
    have t:=congrArg (fun q:OrbitPlane=>q.2) h
    change x.2=y.2 at t
    have H0:=congrArg (fun q:OrbitPlane=>q.1) h
    change Y x=Y y at H0
    have H: Y (x.1,x.2)=Y (y.1,x.2):=by
      rw [t]
      change Y (x.1,y.2)=Y y
      rw [←t]
      exact H0
    have s: x.1=y.1:=(mon x.2 hx.2).injOn (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hy.1) H
    exact Prod.ext s t
  let I:=invFunOn Ψ O
  have left:∀w∈O,I (Ψ w)=w:=fun w hw=>inj.leftInvOn_invFunOn hw
  refine ⟨I,left,?_,?_⟩
  · intro w hw
    obtain ⟨J,Js,Jl,Jr⟩:=graphProjection_local_inverse (F.regular w (sub (subO hw))) (hpos w (subO hw))
    have J0:J (Ψ w)=w:=Jl.self_of_nhds
    have Jt:=Js.continuousAt.tendsto
    rw [J0] at Jt
    have e:I=ᶠ[𝓝 (Ψ w)] J:=by
      filter_upwards [Jr,Jt.eventually (show ∀ᶠ a in 𝓝 w,a∈O from Oo.mem_nhds hw)] with a ha hw'
      have EQ:=left (J a) hw'
      change Ψ (J a)=a at ha
      rwa [ha] at EQ
    exact Js.congr_of_eventuallyEq e
  · intro z hz
    have edge:=hedge z.2 hz.2
    have C:ContinuousOn (fun s=>Y (s,z.2)) (Icc 0 Real.pi):=by
      intro s hs
      have h:s∈Icc (-1/2) (Real.pi+1/2):=⟨by linarith [hs.1],by linarith [hs.2]⟩
      have R:ContDiffAt ℝ ∞ Y (s,z.2):=(F.regular (s,z.2) (sub ⟨h,hz.2⟩)).snd.fst
      exact (ContDiffAt.comp (f:=fun r:ℝ=>(r,z.2)) (g:=Y) s R (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
    have hy:z.1∈Icc (Y (0,z.2)) (Y (Real.pi,z.2)):=by
      change z.1∈Icc (graphCharY X (0,z.2)) (graphCharY X (Real.pi,z.2))
      rw [edge.1,edge.2]
      exact hz.1
    obtain ⟨s,hs,eq⟩:=intermediate_value_Icc Real.pi_pos.le C hy
    have hw:(s,z.2)∈O:=⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hz.2⟩
    have pe:Ψ (s,z.2)=z:=Prod.ext eq rfl
    have hl:=left (s,z.2) hw
    rw [pe] at hl
    exact ⟨hl.symm ▸ hw,by rw [hl];exact pe⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
