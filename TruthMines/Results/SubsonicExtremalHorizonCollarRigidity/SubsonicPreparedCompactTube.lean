/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedAngularPiece
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogSystem

/-!
# Compact regular tube covering the logarithmic tail of a chart piece

The finite angular support, one complete signed generator strip,
and a closed strictly smaller affine radius interval form a
compact actual regular cylinder. The calibration is bounded on
the compact radius-zero base. For a sufficiently large
logarithmic radius, both signed affine coordinate maps of the
whole angular support lie in this same compact tube. This
supplies the uniform background and polynomial-moment hypotheses
of the actual wave/transport estimates.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def compactTube:Set E :=
  (fun z:E×(ℝ×ℝ)=>z.1+z.2.1 • e 0+z.2.2 • e 1) ''
    (p.baseSpacetime i×ˢ (Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω)×ˢ
      Icc (-A.R/2) (A.R/2)))

lemma compactTube_compact:IsCompact A.compactTube :=by
  unfold compactTube
  exact ((p.baseSpacetime_compact i).prod (isCompact_Icc.prod isCompact_Icc)).image
    ((continuous_fst.add ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const))

lemma compactTube_sub_piece: A.compactTube⊆radialCylinder A.U A.R :=by
  rintro z ⟨⟨b,v,r⟩,⟨hb,_,hr⟩,rfl⟩
  have hb1: b 1=0:=(p.baseSpacetime_zero i hb).2
  have h0:radialScale 0 (b+v • e 0+r • e 1)=b+v • e 0:=by
    funext a
    by_cases ha:a=1
    · subst a;simp [hb1,e]
    · rw [radialScale_other 0 _ ha];simp [e,ha]
  refine ⟨?_,?_⟩
  · rw [h0]
    exact (A.time_invariant b v).mp (A.contains_base hb)
  · have hrad:(b+v • e 0+r • e 1) 1=r:=by simp [hb1,e]
    change |(b+v • e 0+r • e 1) 1|<A.R
    rw [hrad,abs_lt]
    exact ⟨by linarith [hr.1,A.R_pos],by linarith [hr.2,A.R_pos]⟩

lemma compactTube_sub: A.compactTube⊆A.P.W :=
  A.compactTube_sub_piece.trans A.sub

theorem exists_logTail {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) :
    ∃ t₀:ℝ,0≤t₀ ∧ ∀ b∈p.baseSpacetime i,∀ v∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω),
      ∀ t:ℝ,t≥t₀ → ∀ sgn:ℝ,sgn=1∨sgn= -1→
      let z:=b+v • e 0+t • e 1
      z∈A.P.logDomain Γ ∧
        (p.chart i).chartAffineFromLog Γ sgn z∈A.compactTube :=by
  let c:=p.chart i
  have hKW:p.baseSpacetime i⊆A.P.W:=by
    intro b hb
    have hrad:radialScale 0 b=b:=by simp [radialScale,(p.baseSpacetime_zero i hb).2]
    apply A.sub
    change radialScale 0 b∈A.U ∧ |b 1|<A.R
    rw [hrad,(p.baseSpacetime_zero i hb).2,abs_zero]
    exact ⟨A.contains_base hb,A.R_pos⟩
  obtain ⟨M,hM⟩:=(p.baseSpacetime_compact i).exists_bound_of_continuousOn
    ((c.chartCalibration_smooth hg.smooth_Γ A.P.W_sub).continuousOn.mono hKW)
  let B:=max 1 M
  have htend:Tendsto (fun t:ℝ=>B*Real.exp (-t)) atTop (𝓝 0):=by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul B
  obtain ⟨T,hT⟩:=eventually_atTop.mp (htend.eventually (gt_mem_nhds (show 0<A.R/2 by linarith [A.R_pos])))
  refine ⟨max T 0,le_max_right _ _,?_⟩
  intro b hb v hv t ht sgn hs
  let z:=b+v • e 0+t • e 1
  let r:=sgn*c.chartCalibration Γ b*Real.exp (-t)
  have hb0: b 0=0:=(p.baseSpacetime_zero i hb).1
  have hb1: b 1=0:=(p.baseSpacetime_zero i hb).2
  have hG:c.chartCalibration Γ z=c.chartCalibration Γ b:=by
    unfold z
    rw [c.chartCalibration_add_radial,c.chartCalibration_add_time]
  have hpos:=c.chartCalibration_pos hg A.P.W_sub (hKW hb)
  have hbound:c.chartCalibration Γ b≤B:=by
    calc
      _=‖c.chartCalibration Γ b‖:=by rw [Real.norm_eq_abs,abs_of_pos hpos]
      _≤M:=hM b hb
      _≤B:=le_max_right _ _
  have hsmall:c.chartCalibration Γ b*Real.exp (-t)<A.R/2:=
    (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_lt (hT t (le_max_left _ _ |>.trans ht))
  have habs:|r|=c.chartCalibration Γ b*Real.exp (-t):=by
    unfold r
    rw [abs_mul,abs_mul,show |sgn|=1 by rcases hs with rfl|rfl <;> norm_num,one_mul,
      abs_of_pos hpos,abs_of_pos (Real.exp_pos _)]
  have hr:r∈Icc (-A.R/2) (A.R/2):=by
    have h:=abs_lt.mp (habs.symm ▸ hsmall)
    exact ⟨by linarith [h.1],h.2.le⟩
  have hv':sgn*v∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω):=by
    rcases hs with rfl|rfl
    · simpa only [one_mul] using hv
    · rw [neg_one_mul]
      exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have he:c.chartAffineFromLog Γ sgn z=b+(sgn*v) • e 0+r • e 1:=by
    funext a
    refine Fin.cases ?_ (fun b' =>?_) a
    · simp [z,hb0,e]
    · refine Fin.cases ?_ (fun j=>?_) b'
      · rw [show (0:I4).succ=(1:I) by decide,c.chartAffineFromLog_radial,hG]
        have hz1:z 1=t:=by simp [z,hb1,e]
        simp [hz1,hb1,e,r]
      · rw [c.chartAffineFromLog_angular _ _ _ (by fin_cases j <;> decide) (by fin_cases j <;> decide)]
        simp [z,e,show j.succ.succ≠(0:I) by fin_cases j <;> decide,
          show j.succ.succ≠(1:I) by fin_cases j <;> decide]
  have hz0:radialScale 0 z=b+v • e 0:=by
    funext a
    by_cases ha:a=1
    · subst a;simp [hb1,e]
    · rw [radialScale_other 0 _ ha];simp [z,e,ha]
  have hzP:radialScale 0 z∈A.P.U:=by
    have hbV:b+v • e 0∈radialCylinder A.U A.R:=by
      refine ⟨?_,?_⟩
      · have he':radialScale 0 (b+v • e 0)=b+v • e 0:=by
          have hrad:(b+v • e 0) 1=0:=by simp [hb1,e]
          simp [radialScale,hrad]
        rw [he'];exact (A.time_invariant b v).mp (A.contains_base hb)
      · simpa [hb1,e] using A.R_pos
    have h:radialScale 0 (b+v • e 0)∈A.P.U:=(A.sub hbV).1
    rwa [show radialScale 0 (b+v • e 0)=radialScale 0 z by
      rw [hz0];simp [radialScale,hb1,e]] at h
  refine ⟨⟨hzP,?_⟩,?_⟩
  · change c.chartCalibration Γ z*Real.exp (-z 1)<A.P.R
    rw [hG,show z 1=t by simp [z,hb1,e]]
    exact hsmall.trans_le (by linarith [A.R_pos,A.R_le])
  · rw [he]
    exact ⟨(b,sgn*v,r),⟨hb,hv',hr⟩,rfl⟩

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
