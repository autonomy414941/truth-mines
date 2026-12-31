/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedCompactTube
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanEstimate

/-!
# Genuine positive normalized radial inverse on a prepared piece

Compactness is used on one complete generator strip, not on
the full time-saturated cylinder. The actual metric periodicity
and the scaled-frame Gram formula extend positivity to every
generator time. The radius is then shrunk uniformly.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartCalibration_D_time_shift {Γ:E4→ℝ} (s:ℝ) {z:E}
    (hf:DifferentiableAt ℝ (c.chartCalibration Γ) (z+s • e 0)) (i:I) :
    D i (c.chartCalibration Γ) (z+s • e 0)=D i (c.chartCalibration Γ) z := by
  let F:=c.chartCalibration Γ
  let T:=fun y:E=>y+s • e 0
  have ht:DifferentiableAt ℝ T z:=differentiableAt_id.add (differentiableAt_const _)
  have he:F∘T=F:=funext (c.chartCalibration_add_time Γ s)
  have h:=fderiv_comp z hf ht
  have ht':fderiv ℝ T z=ContinuousLinearMap.id ℝ E:=by
    change fderiv ℝ (fun y:E=>id y+s • e 0) z=_
    rw [fderiv_add_const,fderiv_id]
  rw [he,ht',ContinuousLinearMap.comp_id] at h
  exact congrArg (fun L:E→L[ℝ]ℝ=>L (e i)) h.symm

lemma radialCylinder_time_shift {U:Set E} {R:ℝ}
    (htrans:∀ z:E,∀ s:ℝ,z∈U↔z+s • e 0∈U)
    {z:E} (hz:z∈radialCylinder U R) (s:ℝ) :
    z+s • e 0∈radialCylinder U R := by
  have he:radialScale 0 (z+s • e 0)=radialScale 0 z+s • e 0:=by
    rw [radialScale_zero_eq_horizonProject,radialScale_zero_eq_horizonProject,horizonProject_time]
  exact ⟨he.symm ▸ (htrans (radialScale 0 z) s).mp hz.1,by simpa [e] using hz.2⟩

lemma chartScaledBlock_periodic_of_radial_ne_zero {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ z:E,∀ s:ℝ,z∈U↔z+s • e 0∈U)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) :
    c.chartScaledBlock g Γ (z+HorizonShell4.period Ω • e 0)=c.chartScaledBlock g Γ z := by
  let P:=HorizonShell4.period Ω
  let z':=z+P • e 0
  have hz':z'∈radialCylinder U R:=c.radialCylinder_time_shift htrans hz P
  have hr':z' 1=z 1:=by simp [z',e]
  have hΓ:=c.chartCalibration_add_time Γ P z
  have hsm:=c.chartCalibration_smooth hg.smooth_Γ hsub
  have hD(i:I):D i (c.chartCalibration Γ) z'=D i (c.chartCalibration Γ) z:=
    c.chartCalibration_D_time_shift P
      ((hsm.contDiffAt ((radialCylinder_open hU R).mem_nhds hz')).differentiableAt (by simp)) i
  have hF(i:I):c.chartScaledFrame Γ z' i=c.chartScaledFrame Γ z i := by
    unfold chartScaledFrame
    rw [hr']
    simp only [z',hΓ,hD]
  have hM:c.metric g z'=c.metric g z := by
    change c.metric g (z+P • e 0)=_
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add P) z]
    exact c.spacetimeInverse_periodic hg.toGaussianNullVacuumData4 hΩ (hsub hz)
  ext i j
  rw [c.chartScaledBlock_is_gram hg hU hsub hz' (hr' ▸ hr),
    c.chartScaledBlock_is_gram hg hU hsub hz hr,hM,hF,hF]

end NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

structure PositiveCylinder (Γ:E4→ℝ) where
  U:Set E
  R:ℝ
  open_U:IsOpen U
  contains_base:p.baseSpacetime i⊆U
  R_pos:0<R
  R_le:R≤A.R
  sub:radialCylinder U R⊆radialCylinder A.U A.R
  time_invariant:∀ z:E,∀ v:ℝ,z∈U↔z+v • e 0∈U
  positive:∀ z∈radialCylinder U R,0<((p.chart i).chartScaledBlock g Γ z)⁻¹ 1 1

namespace PositiveCylinder
variable {A} {Γ:E4→ℝ} (B:A.PositiveCylinder Γ)

def asPreparedPiece:p.PreparedPiece (g:=g) Ω i where
  P:=A.P
  periodic:=A.periodic
  U:=B.U
  open_U:=B.open_U
  contains_base:=B.contains_base
  R:=B.R
  eta:=A.eta
  R_pos:=B.R_pos
  R_le:=B.R_le.trans A.R_le
  eta_pos:=A.eta_pos
  sub:=B.sub.trans A.sub
  overlap:=fun s hs=>B.sub.trans (A.overlap s hs)
  maps:=fun s hs z hz=>A.maps s hs (B.sub hz)
  time_invariant:=B.time_invariant

def compactTube:Set E := B.asPreparedPiece.compactTube

lemma compactTube_compact:IsCompact B.compactTube:=B.asPreparedPiece.compactTube_compact

lemma compactTube_sub: B.compactTube⊆radialCylinder B.U B.R:=
  B.asPreparedPiece.compactTube_sub_piece

lemma spacetime_sub:radialCylinder B.U B.R⊆(p.chart i).spacetimeDomain :=
  B.sub.trans (A.sub.trans A.P.W_sub)

lemma time_flow(s:ℝ)(z:E):z∈B.U↔HorizonShell4.vTranslationFlow s z∈B.U:=by
  rw [HorizonShell4.vTranslationFlow_eq_add]
  exact B.time_invariant z s

/-- The actual compact tube also controls the log domain of the
*shrunk* cylinder, not merely that of the larger prepared frame. -/
theorem exists_logTail {δ:ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) :
    ∃ t₀:ℝ,0≤t₀ ∧ ∀ b∈p.baseSpacetime i,∀ v∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω),
      ∀ t:ℝ,t≥t₀ → ∀ sgn:ℝ,sgn=1∨sgn= -1→
      let z:=b+v • e 0+t • e 1
      z∈(p.chart i).chartLogDomain Γ B.U B.R ∧
        (p.chart i).chartAffineFromLog Γ sgn z∈B.compactTube :=by
  let c:=p.chart i
  obtain ⟨t₀,ht₀,hTail⟩:=B.asPreparedPiece.exists_logTail hg
  refine ⟨t₀,ht₀,?_⟩
  intro b hb v hv t ht sgn hs z
  obtain ⟨_,hK⟩:=hTail b hb v hv t ht sgn hs
  have hb1: b 1=0:=(p.baseSpacetime_zero i hb).2
  have hz0:radialScale 0 z=b+v • e 0:=by
    funext a
    by_cases ha:a=1
    · subst a;simp [hb1,e]
    · rw [radialScale_other 0 _ ha];simp [z,e,ha]
  have hzU:radialScale 0 z∈B.U:=by rw [hz0];exact (B.time_invariant b v).mp (B.contains_base hb)
  have hF:=B.compactTube_sub hK
  have hΓ0:0<c.chartCalibration Γ (radialScale 0 z):=
    c.chartCalibration_pos hg B.spacetime_sub
      ⟨by simpa using hzU,by simpa using B.R_pos⟩
  have hΓ:0<c.chartCalibration Γ z:=by rwa [c.chartCalibration_radialScale Γ 0 z] at hΓ0
  refine ⟨⟨hzU,?_⟩,hK⟩
  have hr:|(c.chartAffineFromLog Γ sgn z) 1|<B.R:=hF.2
  rw [c.chartAffineFromLog_radial,abs_mul,abs_mul,show |sgn|=1 by rcases hs with rfl|rfl <;> norm_num,
    one_mul,abs_of_pos hΓ,abs_of_pos (Real.exp_pos _)] at hr
  exact hr

end PositiveCylinder

/-- Construct a time-saturated genuinely positive cylinder from the
actual compact angular support. -/
theorem exists_positiveCylinder {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) :
    Nonempty (A.PositiveCylinder Γ) := by
  let c:=p.chart i
  let P:=HorizonShell4.period Ω
  have hP:0<P:=HorizonShell4.period_pos hΩ
  have hsub:radialCylinder A.U A.R⊆c.spacetimeDomain:=A.sub.trans A.P.W_sub
  have htrans(s:ℝ)(z:E):z∈A.U↔HorizonShell4.vTranslationFlow s z∈A.U:=by
    rw [HorizonShell4.vTranslationFlow_eq_add]
    exact A.time_invariant z s
  let Ktime:Set E:=(fun x:E×ℝ=>x.1+x.2 • e 0) '' (p.baseSpacetime i×ˢ Icc (0:ℝ) P)
  have hKtime:IsCompact Ktime:=
    ((p.baseSpacetime_compact i).prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))
  have hKsub:Ktime⊆radialCylinder A.U A.R:=by
    rintro z ⟨⟨b,v⟩,⟨hb,_⟩,rfl⟩
    have hbase: b∈radialCylinder A.U A.R := by
      refine ⟨?_,?_⟩
      · have he:radialScale 0 b=b:=by simp [radialScale,(p.baseSpacetime_zero i hb).2]
        rw [he];exact A.contains_base hb
      · simpa [(p.baseSpacetime_zero i hb).2] using A.R_pos
    exact c.radialCylinder_time_shift A.time_invariant hbase v
  have hK0(z:E)(hz:z∈Ktime):z 1=0:=by
    rcases hz with ⟨⟨b,v⟩,⟨hb,_⟩,rfl⟩
    simp [e,(p.baseSpacetime_zero i hb).2]
  obtain ⟨ε,hε,hεpos⟩:=c.chartScaledPrincipal_positive_tube hg hΩ A.open_U hsub htrans hKtime hKsub hK0
  let O:=radialCylinder A.U A.R
  let F:E→ℝ:=fun y=>(c.chartScaledBlock g Γ y)⁻¹ 1 1
  let T:=O∩F⁻¹' Ioi (0:ℝ)
  have hF:ContinuousOn F O :=
    (regularMatrix_inverse_smooth (radialCylinder_open A.open_U A.R)
      (c.chartScaledBlock_smooth hg A.open_U hsub)
      (fun z hz=>(c.chartScaledBlock_det_neg hg hsub hz).ne) 1 1).continuousOn
  have hTo:IsOpen T:=hF.isOpen_inter_preimage (radialCylinder_open A.open_U A.R) isOpen_Ioi
  let H:=fun x:(ℝ×ℝ)×E=>x.2+x.1.1 • e 0+x.1.2 • e 1
  have hH:Continuous H:=(continuous_snd.add ((continuous_fst.comp continuous_fst).smul continuous_const)).add
    ((continuous_snd.comp continuous_fst).smul continuous_const)
  let Ivr:=Icc (0:ℝ) P×ˢ Icc (-ε) ε
  have hprod: Ivr×ˢ p.baseSpacetime i⊆H⁻¹' T := by
    rintro ⟨⟨v,r⟩,b⟩ ⟨⟨hv,hr⟩,hb⟩
    exact hεpos _ ⟨(b,v),⟨hb,hv⟩,rfl⟩ r hr
  obtain ⟨V,B,hVo,hBo,hIV,hKB,htube⟩:=generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc) (p.baseSpacetime_compact i) (hTo.preimage hH) hprod
  let U:=A.U∩(fun z:E=>embed4 0 (proj4 z))⁻¹' B
  let R:=min ε A.R
  have hU:IsOpen U:=A.open_U.inter (hBo.preimage (contDiff_embed4.continuous.comp (continuous_const.prodMk continuous_proj4)))
  have hbase:p.baseSpacetime i⊆U := by
    intro b hb
    refine ⟨A.contains_base hb,?_⟩
    change embed4 0 (proj4 b)∈B
    rw [←(p.baseSpacetime_zero i hb).1,embed4_proj4]
    exact hKB hb
  have hR:0<R:=lt_min hε A.R_pos
  have hRle:R≤A.R:=min_le_right _ _
  have hsubset:radialCylinder U R⊆radialCylinder A.U A.R := fun z hz=>⟨hz.1.1,hz.2.trans_le hRle⟩
  have htime(z:E)(v:ℝ):z∈U↔z+v • e 0∈U:=by
    change z∈A.U ∧ embed4 0 (proj4 z)∈B↔(z+v • e 0)∈A.U ∧ embed4 0 (proj4 (z+v • e 0))∈B
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add v) z]
    simp only [HorizonShell4.vTranslationFlow,proj4_embed4]
    rw [←HorizonShell4.vTranslationFlow_eq_add]
    exact and_congr_left' (A.time_invariant z v)
  refine ⟨⟨U,R,hU,hbase,hR,hRle,hsubset,htime,?_⟩⟩
  intro z hz
  have hzO:=hsubset hz
  by_cases hr:z 1=0
  · exact c.chartScaledInverse_radial_horizon_pos hg hΩ A.open_U hsub htrans hzO hr
  · let b:=embed4 0 (proj4 (radialScale 0 z))
    have hb:b∈B:=hz.1.2
    have hRε:|z 1|<ε:=hz.2.trans_le (min_le_left _ _)
    let n:=⌊z 0/P⌋
    let v:=z 0-(n:ℝ)*P
    have hn: (n:ℝ)≤z 0/P:=Int.floor_le _
    have hn': z 0/P<(n:ℝ)+1:=Int.lt_floor_add_one _
    have hv:v∈Icc (0:ℝ) P:=by
      have h1: (n:ℝ)*P≤z 0:=(le_div_iff₀ hP).mp hn
      have h2:z 0<((n:ℝ)+1)*P:=(div_lt_iff₀ hP).mp hn'
      exact ⟨by unfold v;linarith,by unfold v;nlinarith⟩
    have hpv:(b+v • e 0+z 1 • e 1)∈T:=
      htube ⟨hIV ⟨hv,(abs_le.mp hRε.le)⟩,hb⟩
    have he:b+v • e 0+z 1 • e 1=embed4 v (proj4 z):=by
      funext a
      refine Fin.cases ?_ (fun a=>?_) a
      · simp [b,e]
      · refine Fin.cases ?_ (fun j=>?_) a
        · change radialScale 0 z 1+v*e 0 1+z 1*e 1 1=z 1
          simp [radialScale,e]
        · have hj0:j.succ.succ≠(0:I):=by fin_cases j <;> decide
          have hj1:j.succ.succ≠(1:I):=by fin_cases j <;> decide
          change radialScale 0 z j.succ.succ+v*e 0 j.succ.succ+z 1*e 1 j.succ.succ=z j.succ.succ
          rw [radialScale_other 0 _ hj1]
          simp [e,hj0,hj1]
    rw [he] at hpv
    have htime0 (t:ℝ):embed4 t (proj4 z)∈O:=by
      have he':embed4 t (proj4 z)=z+(t-z 0) • e 0:=by
        funext a
        refine Fin.cases ?_ (fun j=>?_) a
        · simp [e]
        · simp [e,proj4,Fin.succ_ne_zero]
      rw [he'];exact c.radialCylinder_time_shift A.time_invariant hzO _
    have hper:Function.Periodic (fun t=>c.chartScaledBlock g Γ (embed4 t (proj4 z))) P :=by
      intro t
      have he':embed4 (t+P) (proj4 z)=embed4 t (proj4 z)+P • e 0:=by
        funext a;refine Fin.cases ?_ (fun j=>?_) a
        · simp [e]
        · change z j.succ=z j.succ+P*e 0 j.succ
          simp [e]
      rw [he']
      exact c.chartScaledBlock_periodic_of_radial_ne_zero hg hΩ A.open_U hsub A.time_invariant (htime0 t) hr
    have hEq:c.chartScaledBlock g Γ (embed4 v (proj4 z))=c.chartScaledBlock g Γ z:=by
      simpa only [embed4_proj4] using hper.sub_int_mul_eq (x:=z 0) n
    exact hEq ▸ hpv.2

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
