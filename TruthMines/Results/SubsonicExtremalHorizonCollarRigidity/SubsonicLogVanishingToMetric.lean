/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFiniteCollarExtraction
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogSourceEnergy

/-!
# From vanishing logarithmic energy to the physical collar

The positive calibration has a positive minimum on the compact
section. Thus a fixed logarithmic tail threshold gives a
strictly positive affine radius. Each nonzero signed affine
radius in that interval is the image of the actual logarithmic
coordinate map, with the correct generator reversal on the
negative side. Vanishing of the entire differentiated energy
forces every inverse-basis generator derivative to vanish, and
the actual reference-Gram argument gives the chart metric
generator derivative. Combined with the finite cover this is the
frozen physical collar conclusion.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem logTail_to_piece_time_zero {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {T:ℝ}
    (hTail:∀ b∈p.baseSpacetime i,∀ v:ℝ,∀ t>T,∀ sgn:ℝ,sgn=1∨sgn= -1→
      A.P.logFieldEnergy Γ sgn (b+v • e 0+t • e 1)=0):
    ∃ rᵢ>0,∀ q∈p.supportSection i,∀ r:ℝ,|r|<rᵢ → |r|<p.radius → r≠0 →
      ∀ v:ℝ,∀ a b:I,
      D 0 (fun y=>(p.chart i).metric g y a b)
        (embed4 v ((p.chart i).coord (S.normalRay r q)))=0 :=by
  obtain ⟨qmin,hqmin,hmin⟩:=S.compact_section.exists_isMinOn S.connected_section.nonempty
    (hg.smooth_Γ.continuousOn.mono (fun _ h=>h.1))
  let m:=Γ qmin
  have hm:0<m:=hg.pos_Γ qmin hqmin
  let ρ:=min A.R (m*Real.exp (-T))
  have hρ:0<ρ:=lt_min A.R_pos (mul_pos hm (Real.exp_pos _))
  refine ⟨ρ,hρ,?_⟩
  intro q hq r hr hp hr0 v a b
  let c:=p.chart i
  let b₀:=embed4 0 (c.coord q)
  have hb₀:b₀∈p.baseSpacetime i:=⟨c.coord q,⟨q,hq,rfl⟩,rfl⟩
  have hb0:b₀ 0=0:=rfl
  have hb1:b₀ 1=0:=(p.baseSpacetime_zero i hb₀).2
  have hΓq:0<Γ q:=hg.pos_Γ q hq.1
  have hmq:m≤Γ q:=hmin hq.1
  let sgn:=if 0<r then (1:ℝ) else -1
  have hs:sgn=1∨sgn= -1:=by unfold sgn;split <;> simp
  have hss:sgn*sgn=1:=by rcases hs with h|h <;> rw [h] <;> norm_num
  have hsr:sgn*|r|=r:=by
    unfold sgn
    split
    · rw [abs_of_pos ‹0<r›,one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt ‹¬0<r›) hr0),neg_one_mul,neg_neg]
  let t:=Real.log (Γ q/|r|)
  have hrad:|r|<m*Real.exp (-T):=hr.trans_le (min_le_right _ _)
  have htop:T<t:=by
    unfold t
    apply (Real.lt_log_iff_exp_lt (div_pos hΓq (abs_pos.mpr hr0))).2
    apply (lt_div_iff₀ (abs_pos.mpr hr0)).2
    have he:=mul_lt_mul_of_pos_left hrad (Real.exp_pos T)
    rw [Real.exp_neg] at he
    have hh:Real.exp T*(m*(Real.exp T)⁻¹)=m:=by
      rw [mul_comm (m:ℝ),←mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]
    exact he.trans_eq hh |>.trans_le hmq
  let z:=b₀+(sgn*v) • e 0+t • e 1
  let w:=b₀+v • e 0+r • e 1
  have hG:c.chartCalibration Γ b₀=Γ q:=by
    unfold NormalChart4.chartCalibration NormalChart4.horizonSectionPoint b₀
    have hrad0:radialScale 0 (embed4 0 (c.coord q))=embed4 0 (c.coord q):=by
      simp [radialScale,hb1,b₀]
    rw [hrad0,proj4_embed4,c.coord.left_inv (p.supportSection_in_source i hq)]
  have hGz:c.chartCalibration Γ z=Γ q:=by
    unfold z
    rw [c.chartCalibration_add_radial,c.chartCalibration_add_time,hG]
  have hsz:z 1=t:=by simp [z,hb1,e]
  have hrt:sgn*Γ q*Real.exp (-t)=r:=by
    rw [Real.exp_neg,show Real.exp t=Γ q/|r| from Real.exp_log (div_pos hΓq (abs_pos.mpr hr0))]
    calc
      _=sgn*|r|:=by field_simp [hΓq.ne',abs_ne_zero.mpr hr0]
      _=_:=hsr
  have hmap:c.chartAffineFromLog Γ sgn z=w:=by
    funext j
    refine Fin.cases ?_ (fun l=>?_) j
    · simp [z,w,hb0,e,←mul_assoc,hss]
    · refine Fin.cases ?_ (fun l=>?_) l
      · rw [show (0:I4).succ=(1:I) by decide,c.chartAffineFromLog_radial,hGz,hsz,hrt]
        simp [w,hb1,e]
      · rw [c.chartAffineFromLog_angular _ _ _ (by fin_cases l <;> decide) (by fin_cases l <;> decide)]
        simp [z,w,e,show l.succ.succ≠(0:I) by fin_cases l <;> decide,
          show l.succ.succ≠(1:I) by fin_cases l <;> decide]
  have hw:w∈radialCylinder A.U A.R:=by
    refine ⟨?_,?_⟩
    · have hbase:radialScale 0 w=b₀+v • e 0:=by
        funext j
        by_cases hj:j=1
        · subst j;simp [hb1,e]
        · rw [radialScale_other 0 _ hj];simp [w,e,hj]
      rw [hbase]
      exact (A.time_invariant b₀ v).mp (A.contains_base hb₀)
    · change |w 1|<A.R
      have he:w 1=r:=by simp [w,hb1,e]
      rw [he]
      exact hr.trans_le (min_le_left _ _)
  have hwV:w∈A.P.V:=⟨A.sub hw,by simpa [w,hb1,e] using hr0⟩
  have hE:=hTail b₀ hb₀ (sgn*v) t htop sgn hs
  unfold PreparedRadialFrame.logFieldEnergy PreparedRadialFrame.logVariation at hE
  rw [show c.chartAffineFromLog Γ sgn (b₀+(sgn*v) • e 0+t • e 1)=w from hmap] at hE
  have hL(a b:I):A.P.variation Γ w (.invBasis a b)=0:=by
    have h:=Finset.single_le_sum (s:=Finset.univ)
      (f:=fun a:SubsonicVariationIndex=>(A.P.variation Γ w a)^2)
      (fun a _=>sq_nonneg _) (mem_univ (SubsonicVariationIndex.invBasis a b))
    rw [hE] at h
    nlinarith only [h,sq_nonneg (A.P.variation Γ w (.invBasis a b))]
  have hzmetric:=A.P.metric_D0_zero_of_inverseBasis hg hΩ hwV hL a b
  have he:w=embed4 v (c.coord (S.normalRay r q)):=by
    have hqcoord:c.coord q=Fin.cases 0 (fun a:Fin 3=>q (c.index.succAbove a)):=by
      rw [c.fromNormal,←S.normalCoordinates_normalRay c.index hq.1
        (show |(0:ℝ)|<S.r₀ from by simpa using S.rad_pos)]
      simp [HorizonShell4.normalRay]
    rw [show c.coord (S.normalRay r q)=Fin.cases r (fun a:Fin 3=>q (c.index.succAbove a)) from
      by rw [c.fromNormal];exact S.normalCoordinates_normalRay c.index hq.1 (hp.trans_le p.rad_le)]
    unfold w b₀
    rw [hqcoord]
    funext j
    refine Fin.cases ?_ (fun a=>?_) j
    · simp [e]
    · refine Fin.cases ?_ (fun b=>?_) a
      · simp [e]
        rw [show (1:I)=(0:I4).succ by decide,embed4_succ_coord,embed4_succ_coord]
        simp
      · simp [e,show b.succ.succ≠(0:I) by fin_cases b <;> decide,
          show b.succ.succ≠(1:I) by fin_cases b <;> decide]
  rwa [he] at hzmetric

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
