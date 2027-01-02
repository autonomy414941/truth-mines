/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseNormalInvariants
import Mathlib.Tactic

/-! The limiting leaf at an already admitted native affine time.
The old true tube invariants extend to the endpoint of its time
interval, including the two axes. The tangential metric never
degenerates there, and the limiting arc still meets the axes with
strictly positive transverse derivative. No new phase admission or
continuation of the normal family is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => OrbitPlane
local notation "Ω" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))
local notation "K" => (Icc (0:ℝ) 1)
local notation "Ki" => (Ioo (0:ℝ) 1)

private theorem closure_const_value {α:Type*}[TopologicalSpace α][T2Space α]
    {f:ℝ→α}{a:α}{I:Set ℝ}{t:ℝ}(ht:t∈closure I)(hf:ContinuousAt f t)
    (he:∀s∈I,f s=a):f t=a:=by
  let : (𝓝[I] t).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp ht
  have E:f=ᶠ[𝓝[I] t] fun _=>a:=(show ∀ᶠ s in 𝓝[I] t,s∈I from self_mem_nhdsWithin).mono he
  exact tendsto_nhds_unique hf.continuousWithinAt
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ=>a) (𝓝[I] t) (𝓝 a)).congr' E.symm)

private theorem flow_pair_continuousAt {b:Plane→ℝ}{φ:Plane→Plane}{z:Plane}
    (hb:ContinuousAt b (φ z))(hs:ContDiffAt ℝ 2 φ z)(i j:OrbitSlot):
    ContinuousAt (fun w=>conformalAreaPair 1 b (φ w) (planeD i φ w) (planeD j φ w)) z:=by
  have di:ContinuousAt (planeD i φ) z:=(planeD_regular hs i).continuousAt
  have dj:ContinuousAt (planeD j φ) z:=(planeD_regular hs j).continuousAt
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,one_pow,one_mul]
  exact (Real.continuous_exp.continuousAt.comp ((show ContinuousAt (fun _ : Plane=>(2:ℝ)) z from continuousAt_const).mul
    (hb.comp hs.continuousAt))).mul ((di.fst.mul dj.fst).add (di.snd.mul dj.snd))

section Fields
variable {σ U V Y:E₂→ℝ}{φ:Plane→Plane}
local notation "σp" => (σ∘microscopicEuclidean)
local notation "Up" => (U∘microscopicEuclidean)
local notation "Vp" => (V∘microscopicEuclidean)
local notation "Yp" => (Y∘microscopicEuclidean)
local notation "b" => (fun p=>σp p-Real.log (Up p))
local notation "AF" => (infiniteLapseComparisonFields σ U V Y)
local notation "l" => (infiniteLapseFlowDensity σ U V Y φ)
local notation "H" => (infiniteLapseFlowMean σ U V Y φ)
local notation "G" => (fun z=>conformalAreaPair 1 σp (φ z) (planeD 0 φ z) (planeD 0 φ z))

private theorem flow_density_continuousAt {z:Plane}
    (ha:ContinuousAt σp (φ z))(hv:ContinuousAt Vp (φ z))
    (hs:ContDiffAt ℝ 2 φ z):ContinuousAt l z:=by
  have d:ContinuousAt (planeD 0 φ) z:=(planeD_regular hs 0).continuousAt
  unfold infiniteLapseFlowDensity areaSpeed completionDensity infiniteLapseComparisonFields
  simp only [one_mul]
  exact (((hv.comp hs.continuousAt).mul (Real.continuous_exp.continuousAt.comp (ha.comp hs.continuousAt))).abs).mul
    ((d.fst.pow 2).add (d.snd.pow 2)).sqrt

private theorem flow_mean_continuousAt {z:Plane}
    (ha:ContDiffAt ℝ 2 σp (φ z))(hu:ContDiffAt ℝ 2 Up (φ z))
    (hv:ContDiffAt ℝ 2 Vp (φ z))(hφ:ContDiffAt ℝ 3 φ z)
    (upos:0<Up (φ z))(vpos:0<Vp (φ z))(nz:planeD 0 φ z≠0):
    ContinuousAt H z:=by
  have k:ContDiffAt ℝ 2 (AF).k (φ z):=ha.add (hv.log vpos.ne')
  have d:ContDiffAt ℝ 2 (planeD 0 φ) z:=
    (directional_contDiffAt (n:=2) (planarBasis 0) hφ.fst).prodMk
      (directional_contDiffAt (n:=2) (planarBasis 0) hφ.snd)
  have q:ContDiffAt ℝ 2 (infiniteLapseFlowSquaredSpeed σ U V Y φ) z:=by
    unfold infiniteLapseFlowSquaredSpeed squaredMeridianSpeed areaMetric areaScale
    exact ((contDiffAt_const.mul (k.comp z (hφ.of_le (by norm_num)))).exp).mul
      (((contDiffAt_const.mul d.fst).mul d.fst).add (d.snd.mul d.snd))
  have qpos:0 < infiniteLapseFlowSquaredSpeed σ U V Y φ z:=squared_speed_positive one_ne_zero nz
  have uc:ContinuousAt (fun w=>Up (φ w)) z:=hu.continuousAt.comp hφ.continuousAt
  unfold infiniteLapseFlowMean infiniteLapseFlowExpansion
  exact uc.mul ((directional_contDiffAt (n:=1) (planarBasis 1) q).continuousAt.div
    ((continuousAt_const.mul (uc.pow 2)).mul q.continuousAt)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 upos.ne')) qpos.ne'))

variable (σ U V Y φ)

/-- Endpoint data of the same prescribed affine family; no values
of the family are chosen or redefined. -/
structure InfiniteLapseEndpointLeaf (J:Set ℝ)(τ D:ℝ):Prop where
  smooth : ContDiffOn ℝ ∞ (fun s=>φ (s,τ)) J
  closedImage : MapsTo (fun s=>φ (s,τ)) K infiniteAreaStrip
  interiorImage : MapsTo (fun s=>φ (s,τ)) Ki Ω
  axisEndpoints : (φ (0,τ)).2=0∧(φ (1,τ)).2=Real.pi
  tangent_nonzero : ∀s∈K,deriv (fun r=>φ (r,τ)) s≠0
  tangent_positive : ∀s∈K,0<G (s,τ)
  vertical_zero : (planeD 1 φ (0,τ)).2=0∧(planeD 1 φ (1,τ)).2=0
  transverse : (deriv (fun s=>φ (s,τ)) 0).1=0∧0<(deriv (fun s=>φ (s,τ)) 0).2∧
    (deriv (fun s=>φ (s,τ)) 1).1=0∧0<(deriv (fun s=>φ (s,τ)) 1).2
  unit : ∀s∈K,conformalAreaPair 1 b (φ (s,τ)) (planeD 1 φ (s,τ)) (planeD 1 φ (s,τ))=1
  orth : ∀s∈K,conformalAreaPair 1 b (φ (s,τ)) (planeD 0 φ (s,τ)) (planeD 1 φ (s,τ))=0
  invariants : ∀s∈K,G (s,τ)=G (s,0)∧Vp (φ (s,τ))=Vp (φ (s,0))∧
    Yp (φ (s,τ))=Yp (φ (s,0))∧l (s,τ)=l (s,0)
  mean_zero : ∀s∈Ki,H (s,τ)=0
  length_eq : (∫s in (0:ℝ)..1,areaSpeed 1 AF (φ (s,τ)) (deriv (fun r=>φ (r,τ)) s))=D

variable {σ U V Y φ}

set_option linter.unusedSectionVars false in
/-- Once the actual native time is admitted in a joint smooth
neighborhood, all four old invariants and initial criticality are
preserved at the limiting leaf. The true closed and principal image,
nonzero tangent, and orthogonal positive transverse velocities
follow, not from a new geodesic but from the original family. -/
theorem infiniteLapseFlow_endpoint_leaf {β:ℝ→Plane}{δ D τ ε:ℝ}{I J:Set ℝ}{O:Set Plane}
    (seed:InfiniteStripOpticalFamily b β φ δ)
    (Io:IsOpen I)(hτ:τ∈closure I)(Jo:IsOpen J)(Jsub:K⊆J)(hε:0<ε)
    (newSmooth:ContDiffOn ℝ ∞ φ (J×ˢIoo (τ-ε) (τ+ε)))
    (Oo:IsOpen O)(Osub:infiniteAreaStrip⊆O)
    (ss:ContDiffOn ℝ ∞ σp O)(us:ContDiffOn ℝ ∞ Up O)
    (vs:ContDiffOn ℝ ∞ Vp O)(ys:ContDiffOn ℝ ∞ Yp O)
    (upos:∀p∈infiniteAreaStrip,0<Up p)(vpos:∀p∈Ω,0<Vp p)
    (vaxis:∀p∈infiniteAreaStrip,p.2=0∨p.2=Real.pi→Vp p=0)
    (oldSmooth:∀z∈K×ˢI,ContDiffAt ℝ 3 φ z)
    (oldClosed:MapsTo φ (K×ˢI) infiniteAreaStrip)
    (oldAxes:∀t∈I,(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi)
    (oldUnit:∀z∈K×ˢI,conformalAreaPair 1 b (φ z) (planeD 1 φ z) (planeD 1 φ z)=1)
    (oldOrth:∀z∈K×ˢI,conformalAreaPair 1 b (φ z) (planeD 0 φ z) (planeD 1 φ z)=0)
    (oldInvariant:∀z∈Ki×ˢI,G z=G (z.1,0)∧Vp (φ z)=Vp (φ (z.1,0))∧
      Yp (φ z)=Yp (φ (z.1,0))∧l z=l (z.1,0)∧H z=0)
    (hβlen:(∫s in (0:ℝ)..1,areaSpeed 1 AF (β s) (deriv β s))=D):
    InfiniteLapseEndpointLeaf σ U V Y φ J τ D:=by
  let W:=J×ˢIoo (τ-ε) (τ+ε)
  have Wo:IsOpen W:=Jo.prod isOpen_Ioo
  have T:τ∈Ioo (τ-ε) (τ+ε):=⟨by linarith,by linarith⟩
  have R(s:ℝ)(hs:s∈K):ContDiffAt ℝ 3 φ (s,τ):=
    (newSmooth.contDiffAt (Wo.mem_nhds ⟨Jsub hs,T⟩)).of_le (by simp)
  have c0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr seed.time_pos,seed.time_pos⟩
  have R0(s:ℝ)(hs:s∈K):ContDiffAt ℝ 3 φ (s,0):=seed.regular (s,0) ⟨hs,c0⟩
  have C0(s:ℝ)(hs:s∈K):φ (s,0)∈infiniteAreaStrip:=seed.closedImage ⟨hs,c0⟩
  let βb:=fun s:ℝ=>φ (s,τ)
  have Bs:ContDiffOn ℝ ∞ βb J:=newSmooth.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs=>⟨hs,T⟩)
  have closedAt(s:ℝ)(hs:s∈K):φ (s,τ)∈infiniteAreaStrip:=by
    let :(𝓝[I] τ).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hτ
    have E:ContinuousAt (fun t=>φ (s,t)) τ:=
      (R s hs).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact (isClosed_univ.prod isClosed_Icc).mem_of_tendsto E.continuousWithinAt
      ((show ∀ᶠ t in 𝓝[I] τ,t∈I from self_mem_nhdsWithin).mono
        (fun t ht=>oldClosed ⟨hs,ht⟩))
  have sc(s t:ℝ)(h:ContDiffAt ℝ 3 φ (s,t))(hp:φ (s,t)∈infiniteAreaStrip):
      ContinuousAt G (s,t)∧ContinuousAt (Vp∘φ) (s,t)∧ContinuousAt (Yp∘φ) (s,t)∧
      ContinuousAt l (s,t):=by
    have S:ContinuousAt σp (φ (s,t)):=(ss.contDiffAt (Oo.mem_nhds (Osub hp))).continuousAt
    have V':ContinuousAt Vp (φ (s,t)):=(vs.contDiffAt (Oo.mem_nhds (Osub hp))).continuousAt
    have Y':ContinuousAt Yp (φ (s,t)):=(ys.contDiffAt (Oo.mem_nhds (Osub hp))).continuousAt
    exact ⟨flow_pair_continuousAt S (h.of_le (by norm_num)) 0 0,V'.comp h.continuousAt,
      Y'.comp h.continuousAt,flow_density_continuousAt S V' (h.of_le (by norm_num))⟩
  have extendS {f:Plane→ℝ}{t:ℝ}
      (hf:∀s∈K,ContinuousAt f (s,t))(hg:∀s∈K,ContinuousAt f (s,0))
      (eq:∀s∈Ki,f (s,t)=f (s,0)):∀s∈K,f (s,t)=f (s,0):=by
    have z:EqOn (fun s=>f (s,t)) (fun s=>f (s,0)) Ki:=eq
    exact z.of_subset_closure
      (fun s hs=>((hf s hs).comp (f:=fun r:ℝ=>(r,t)) (x:=s) (show ContinuousAt (fun r:ℝ=>(r,t)) s from continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      (fun s hs=>((hg s hs).comp (f:=fun r:ℝ=>(r,(0:ℝ))) (x:=s) (show ContinuousAt (fun r:ℝ=>(r,(0:ℝ))) s from continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)])
  have eqOld(t:ℝ)(ht:t∈I)(s:ℝ)(hs:s∈K):
      G (s,t)=G (s,0)∧Vp (φ (s,t))=Vp (φ (s,0))∧
      Yp (φ (s,t))=Yp (φ (s,0))∧l (s,t)=l (s,0):=by
    have a(r:ℝ)(hr:r∈K):=sc r t (oldSmooth (r,t) ⟨hr,ht⟩) (oldClosed ⟨hr,ht⟩)
    have e(r:ℝ)(hr:r∈K):=sc r 0 (R0 r hr) (C0 r hr)
    exact ⟨extendS (fun r hr=>(a r hr).1) (fun r hr=>(e r hr).1)
      (fun r hr=>(oldInvariant (r,t) ⟨hr,ht⟩).1) s hs,
      extendS (f:=Vp∘φ) (fun r hr=>(a r hr).2.1) (fun r hr=>(e r hr).2.1)
        (fun r hr=>(oldInvariant (r,t) ⟨hr,ht⟩).2.1) s hs,
      extendS (f:=Yp∘φ) (fun r hr=>(a r hr).2.2.1) (fun r hr=>(e r hr).2.2.1)
        (fun r hr=>(oldInvariant (r,t) ⟨hr,ht⟩).2.2.1) s hs,
      extendS (fun r hr=>(a r hr).2.2.2) (fun r hr=>(e r hr).2.2.2)
        (fun r hr=>(oldInvariant (r,t) ⟨hr,ht⟩).2.2.2.1) s hs⟩
  have inv(s:ℝ)(hs:s∈K):G (s,τ)=G (s,0)∧Vp (φ (s,τ))=Vp (φ (s,0))∧
      Yp (φ (s,τ))=Yp (φ (s,0))∧l (s,τ)=l (s,0):=by
    have E:=sc s τ (R s hs) (closedAt s hs)
    have fc:ContinuousAt (fun t:ℝ=>(s,t)) τ:=continuousAt_const.prodMk continuousAt_id
    exact ⟨closure_const_value (f:=fun t=>G (s,t)) hτ (E.1.comp fc) (fun t ht=>(eqOld t ht s hs).1),
      closure_const_value (f:=fun t=>Vp (φ (s,t))) hτ (E.2.1.comp fc) (fun t ht=>(eqOld t ht s hs).2.1),
      closure_const_value (f:=fun t=>Yp (φ (s,t))) hτ (E.2.2.1.comp fc) (fun t ht=>(eqOld t ht s hs).2.2.1),
      closure_const_value (f:=fun t=>l (s,t)) hτ (E.2.2.2.comp fc) (fun t ht=>(eqOld t ht s hs).2.2.2)⟩
  have Gpos(s:ℝ)(hs:s∈K):0<G (s,τ):=by
    rw [(inv s hs).1]
    exact conformalAreaPair_positive one_ne_zero σp (φ (s,0)) _ (seed.tangent_nonzero (s,0) ⟨hs,c0⟩)
  have nz(s:ℝ)(hs:s∈K):planeD 0 φ (s,τ)≠0:=by
    intro h
    have P:=Gpos s hs
    dsimp only at P
    simp [h] at P
  have interior(s:ℝ)(hs:s∈Ki):φ (s,τ)∈Ω:=by
    have Hc:=closedAt s (Ioo_subset_Icc_self hs)
    have V0:0<Vp (φ (s,τ)):=by
      rw [(inv s (Ioo_subset_Icc_self hs)).2.1]
      exact vpos _ (seed.interiorImage ⟨hs,c0⟩)
    exact ⟨mem_univ _,⟨lt_of_le_of_ne Hc.2.1 (fun he=>V0.ne' (vaxis _ Hc (Or.inl he.symm))),
      lt_of_le_of_ne Hc.2.2 (fun he=>V0.ne' (vaxis _ Hc (Or.inr he)))⟩⟩
  have axes:(φ (0,τ)).2=0∧(φ (1,τ)).2=Real.pi:=by
    exact ⟨closure_const_value hτ ((R 0 ⟨le_rfl,zero_le_one⟩).continuousAt.snd.comp
      (continuousAt_const.prodMk continuousAt_id)) (fun t ht=>(oldAxes t ht).1),
      closure_const_value hτ ((R 1 ⟨zero_le_one,le_rfl⟩).continuousAt.snd.comp
      (continuousAt_const.prodMk continuousAt_id)) (fun t ht=>(oldAxes t ht).2)⟩
  have axisD(t:ℝ)(ht:t∈I): (planeD 1 φ (0,t)).2=0∧(planeD 1 φ (1,t)).2=0:=by
    have E0:(fun v:ℝ=>(φ (0,v)).2)=ᶠ[𝓝 t] fun _=>0:=
      (show ∀ᶠ v in 𝓝 t,v∈I from Io.mem_nhds ht).mono (fun v hv=>(oldAxes v hv).1)
    have E1:(fun v:ℝ=>(φ (1,v)).2)=ᶠ[𝓝 t] fun _=>Real.pi:=
      (show ∀ᶠ v in 𝓝 t,v∈I from Io.mem_nhds ht).mono (fun v hv=>(oldAxes v hv).2)
    have D0:HasDerivAt (fun v:ℝ=>(φ (0,v)).2) (planeD 1 φ (0,t)).2 t:=
      (planeD_time_section ((oldSmooth (0,t) ⟨⟨le_rfl,zero_le_one⟩,ht⟩).differentiableAt
        (by norm_num))).snd
    have D1:HasDerivAt (fun v:ℝ=>(φ (1,v)).2) (planeD 1 φ (1,t)).2 t:=
      (planeD_time_section ((oldSmooth (1,t) ⟨⟨zero_le_one,le_rfl⟩,ht⟩).differentiableAt
        (by norm_num))).snd
    exact ⟨D0.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq E0),
      D1.unique ((hasDerivAt_const t Real.pi).congr_of_eventuallyEq E1)⟩
  have vzero:(planeD 1 φ (0,τ)).2=0∧(planeD 1 φ (1,τ)).2=0:=by
    exact ⟨closure_const_value hτ ((planeD_regular ((R 0 ⟨le_rfl,zero_le_one⟩).of_le
      (by norm_num)) 1).continuousAt.snd.comp (continuousAt_const.prodMk continuousAt_id))
      (fun t ht=>(axisD t ht).1),
      closure_const_value hτ ((planeD_regular ((R 1 ⟨zero_le_one,le_rfl⟩).of_le
      (by norm_num)) 1).continuousAt.snd.comp (continuousAt_const.prodMk continuousAt_id))
      (fun t ht=>(axisD t ht).2)⟩
  have bCont(s:ℝ)(hs:s∈K):ContinuousAt b (φ (s,τ)):=
    (ss.contDiffAt (Oo.mem_nhds (Osub (closedAt s hs)))).continuousAt.sub
      ((us.contDiffAt (Oo.mem_nhds (Osub (closedAt s hs)))).continuousAt.log (upos _ (closedAt s hs)).ne')
  have unit(s:ℝ)(hs:s∈K):conformalAreaPair 1 b (φ (s,τ)) (planeD 1 φ (s,τ)) (planeD 1 φ (s,τ))=1:=
    closure_const_value (f:=fun t=>conformalAreaPair 1 b (φ (s,t)) (planeD 1 φ (s,t)) (planeD 1 φ (s,t))) hτ ((flow_pair_continuousAt (bCont s hs) ((R s hs).of_le
      (by norm_num)) 1 1).comp (continuousAt_const.prodMk continuousAt_id))
        (fun t ht=>oldUnit (s,t) ⟨hs,ht⟩)
  have orth(s:ℝ)(hs:s∈K):conformalAreaPair 1 b (φ (s,τ)) (planeD 0 φ (s,τ)) (planeD 1 φ (s,τ))=0:=
    closure_const_value (f:=fun t=>conformalAreaPair 1 b (φ (s,t)) (planeD 0 φ (s,t)) (planeD 1 φ (s,t))) hτ ((flow_pair_continuousAt (bCont s hs) ((R s hs).of_le
      (by norm_num)) 0 1).comp (continuousAt_const.prodMk continuousAt_id))
        (fun t ht=>oldOrth (s,t) ⟨hs,ht⟩)
  have d(s:ℝ)(hs:s∈K):HasDerivAt βb (planeD 0 φ (s,τ)) s:=
    planeD_space_section ((R s hs).differentiableAt (by norm_num))
  have vert(s:ℝ)(hs:s∈K)(a:(planeD 1 φ (s,τ)).2=0):
      (planeD 0 φ (s,τ)).1=0∧(planeD 0 φ (s,τ)).2≠0:=by
    have E:=unit s hs
    have O':=orth s hs
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,one_pow,one_mul,
      a,mul_zero,add_zero] at E O'
    have h:(planeD 1 φ (s,τ)).1≠0:=by
      intro h
      rw [h,zero_mul,mul_zero] at E
      norm_num at E
    have hx: (planeD 0 φ (s,τ)).1=0:=
      (mul_eq_zero.mp ((mul_eq_zero.mp O').resolve_left (Real.exp_ne_zero _))).resolve_right h
    exact ⟨hx,fun hy=>nz s hs (Prod.ext hx hy)⟩
  have z0:(0:ℝ)∈K:=⟨le_rfl,zero_le_one⟩
  have z1:(1:ℝ)∈K:=⟨zero_le_one,le_rfl⟩
  have dy0:0≤(planeD 0 φ (0,τ)).2:=by
    have D0:HasDerivAt (fun s=>(βb s).2) (planeD 0 φ (0,τ)).2 0:=(d 0 z0).snd
    have L:=(hasDerivAt_iff_tendsto_slope_left_right.mp D0).2
    apply le_of_tendsto_of_tendsto tendsto_const_nhds L
    filter_upwards [show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioi 0 from self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs h1
    have h:=closedAt s ⟨hs.le,h1.le⟩
    rw [slope_def_field,show (βb 0).2=0 from axes.1,sub_zero,sub_zero]
    exact div_nonneg h.2.1 hs.le
  have dy1:0≤(planeD 0 φ (1,τ)).2:=by
    have D1:HasDerivAt (fun s=>(βb s).2) (planeD 0 φ (1,τ)).2 1:=(d 1 z1).snd
    have L:=(hasDerivAt_iff_tendsto_slope_left_right.mp D1).1
    apply le_of_tendsto_of_tendsto tendsto_const_nhds L
    filter_upwards [show ∀ᶠ s in 𝓝[<] (1:ℝ),s∈Iio 1 from self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs h0
    have h:=closedAt s ⟨h0.le,hs.le⟩
    rw [slope_def_field,show (βb 1).2=Real.pi from axes.2]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr h.2.2) (sub_nonpos.mpr hs.le)
  have Hzero(s:ℝ)(hs:s∈Ki):H (s,τ)=0:=by
    have p:=closedAt s (Ioo_subset_Icc_self hs)
    have o:=Oo.mem_nhds (Osub p)
    have hc:ContinuousAt H (s,τ):=flow_mean_continuousAt
      ((ss.contDiffAt o).of_le (by simp)) ((us.contDiffAt o).of_le (by simp))
      ((vs.contDiffAt o).of_le (by simp)) (R s (Ioo_subset_Icc_self hs))
      (upos _ p) (vpos _ (interior s hs)) (nz s (Ioo_subset_Icc_self hs))
    exact closure_const_value (f:=fun t=>H (s,t)) hτ (hc.comp (continuousAt_const.prodMk continuousAt_id))
      (fun t ht=>(oldInvariant (s,t) ⟨hs,ht⟩).2.2.2.2)
  have V0:=vert 0 z0 vzero.1
  have V1:=vert 1 z1 vzero.2
  refine ⟨Bs,closedAt,interior,axes,fun s hs=>by rw [(d s hs).deriv];exact nz s hs,
    Gpos,vzero,?_,unit,orth,inv,Hzero,?_⟩
  · rw [(d 0 z0).deriv,(d 1 z1).deriv]
    exact ⟨V0.1,lt_of_le_of_ne dy0 V0.2.symm,V1.1,lt_of_le_of_ne dy1 V1.2.symm⟩
  · rw [←hβlen]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    change areaSpeed 1 AF (φ (s,τ)) (deriv βb s)=areaSpeed 1 AF (β s) (deriv β s)
    rw [(d s hs).deriv]
    change l (s,τ)=areaSpeed 1 AF (β s) (deriv β s)
    rw [(inv s hs).2.2.2]
    unfold infiniteLapseFlowDensity
    rw [(seed.initial s hs).1,(seed.initial s hs).2]

end Fields
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
