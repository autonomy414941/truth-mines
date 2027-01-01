/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TemporalGeometricChord
import all TruthMines.Results.YangMills4DMassGap.TemporalGeometricChord
public import TruthMines.Results.YangMills4DMassGap.RenyiAngleActualWilson
import Mathlib.Tactic

/-! # The connected thermal Fourier chord on the actual lattice

The positive paired Lehmann expansion is used only on nonoverlapping
positions. All three contact coefficients disappear from the chord
comparison, without requiring any bounds on them.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Finset
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

private theorem paired_power_chord {N:ℕ}(hN:4≤N)(he:Even N)
    {z:ℂ}(hz:‖z‖=1)(hp:z^N=1){a b:ℝ}(ha:0≤a)(hb:0≤b):
    0≤∑t∈Icc 2 (N-2),(a^(N-t-2)*b^(t-2)+b^(N-t-2)*a^(t-2))*temporalChordWeight z t:=by
  wlog hab:b≤a generalizing a b
  · have H:=this hb ha (le_of_not_ge hab)
    simpa only [add_comm] using H
  obtain ⟨q,hq,hq1,hbq⟩:∃q:ℝ,0≤q∧q≤1∧b=a*q:=by
    by_cases h:a=0
    · exact ⟨1,by norm_num,le_rfl,by rw [h,mul_one];linarith⟩
    · have hap:0<a:=lt_of_le_of_ne ha (Ne.symm h)
      exact ⟨b/a,div_nonneg hb ha,(div_le_one hap).mpr hab,by field_simp⟩
  have H:=mul_nonneg (pow_nonneg ha (N-4)) (temporal_paired_geometric_chord hN he hz hp hq hq1)
  rw [mul_sum] at H
  refine H.trans_eq (sum_congr rfl fun t ht=>?_)
  have ht':2≤t∧t≤N-2:=mem_Icc.mp ht
  rw [hbq]
  simp only [mul_pow]
  have hpow:a^(N-t-2)*a^(t-2)=a^(N-4):=by
    rw [←pow_add,show N-t-2+(t-2)=N-4 by omega]
  calc
    _=(a^(N-t-2)*a^(t-2))*(q^(t-2)+q^(N-t-2))*temporalChordWeight z t:=by rw [hpow];ring
    _=_:=by ring

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem pair_weight_chord (T:ThermalTransfer H) {p:ℕ}(hp:4≤p)(he:Even p)
    (J:H→L[ℂ]H)(hJ:IsSelfAdjoint J){z:ℂ}(hz:‖z‖=1)(hzp:z^p=1)
    (i j:T.Index):
    0≤∑t∈Icc 2 (p-2),(T.weight p 1 (t-1) J (i,j)+T.weight p 1 (t-1) J (j,i))*temporalChordWeight z t:=by
  let a:=T.value i
  let b:=T.value j
  let d:=‖⟪T.basis j,J (T.basis i)⟫_ℂ‖^2
  let Z:=T.Z p
  have hd:0≤d:=sq_nonneg _
  have hZ:0<Z:=T.pos p (by omega)
  have hNorm:‖⟪T.basis i,J (T.basis j)⟫_ℂ‖=‖⟪T.basis j,J (T.basis i)⟫_ℂ‖:=by
    rw [←J.adjoint_inner_left,hJ.adjoint_eq,norm_inner_symm]
  have heq:(∑t∈Icc 2 (p-2),(T.weight p 1 (t-1) J (i,j)+T.weight p 1 (t-1) J (j,i))*temporalChordWeight z t)=
      (a*b*d/Z)*(∑t∈Icc 2 (p-2),(a^(p-t-2)*b^(t-2)+b^(p-t-2)*a^(t-2))*temporalChordWeight z t):=by
    rw [mul_sum]
    refine sum_congr rfl fun t ht=>?_
    have ht':2≤t∧t≤p-2:=mem_Icc.mp ht
    simp only [ThermalTransfer.weight,hNorm]
    change (a^(p-(2*1+(t-1)))/Z*b^(t-1)*d+
      b^(p-(2*1+(t-1)))/Z*a^(t-1)*d)*temporalChordWeight z t=_
    rw [show p-(2*1+(t-1))=p-t-2+1 by omega,
      show t-1=t-2+1 by omega]
    simp only [pow_succ]
    ring
  rw [heq]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (T.nonneg i) (T.nonneg j)) hd) hZ.le)
    (paired_power_chord hp he hz hzp (T.nonneg i) (T.nonneg j))

private theorem paired_hasSum_finite_nonneg {ι:Type*}(I:Finset ℕ)
    (w:ℕ→ι→ℝ)(c:ℕ→ℝ)(σ:ι≃ι)
    (hs:∀t∈I,HasSum (w t) (c t))
    (hp:∀i:ι,0≤∑t∈I,(w t i+w t (σ i))):
    0≤∑t∈I,c t:=by
  let F:ι→ℝ:=fun i=>∑t∈I,w t i
  let s:ℝ:=∑t∈I,c t
  have hF:HasSum F s:=hasSum_sum (s:=I) hs
  have hswap:HasSum (fun i:ι=>F (σ i)) s:=σ.hasSum_iff.mpr hF
  have hn(i:ι):0≤F i+F (σ i):=by
    unfold F
    rw [←sum_add_distrib]
    exact hp i
  have h:0≤s+s:=(hF.add hswap).nonneg hn
  change 0≤s
  linarith only [h]

private theorem noncontact_chord_nonneg (T:ThermalTransfer H) {p:ℕ}(hp:4≤p)(he:Even p)
    (J:H→L[ℂ]H)(hJ:IsSelfAdjoint J)(C:ℕ→ℝ)
    (hC:∀t∈Icc 2 (p-2),C t=(T.pair p 1 (t-1) J).re)
    {z:ℂ}(hz:‖z‖=1)(hzp:z^p=1):
    0≤∑t∈Icc 2 (p-2),C t*temporalChordWeight z t:=by
  let w:ℕ→T.Index×T.Index→ℝ:=fun t ij=>T.weight p 1 (t-1) J ij*temporalChordWeight z t
  let c:ℕ→ℝ:=fun t=>C t*temporalChordWeight z t
  have hs:∀t∈Icc 2 (p-2),HasSum (w t) (c t):=by
    intro t ht
    have ht':2≤t∧t≤p-2:=mem_Icc.mp ht
    have hh:2*1+(t-1)<p:=by omega
    have hSum:HasSum (T.weight p 1 (t-1) J) (C t):=by
      rw [hC t ht]
      exact (T.lehmann hh J).1
    exact hSum.mul_right _
  have hn:∀ij:T.Index×T.Index,0≤∑t∈Icc 2 (p-2),(w t ij+w t (Equiv.prodComm T.Index T.Index ij)):=by
    intro ij
    have hEq:(∑t∈Icc 2 (p-2),(w t ij+w t (Equiv.prodComm T.Index T.Index ij)))=
        ∑t∈Icc 2 (p-2),(T.weight p 1 (t-1) J ij+T.weight p 1 (t-1) J (ij.2,ij.1))*temporalChordWeight z t:=by
      refine sum_congr rfl (fun t _=>?_)
      change T.weight p 1 (t-1) J ij*temporalChordWeight z t+
        T.weight p 1 (t-1) J (ij.2,ij.1)*temporalChordWeight z t=_
      ring
    rw [hEq]
    exact pair_weight_chord T hp he J hJ hz hzp ij.1 ij.2
  exact paired_hasSum_finite_nonneg _ w c (Equiv.prodComm T.Index T.Index) hs hn

/-- Actual Lehmann positive mixture for a self-adjoint insertion.
The connected version below simply chooses the centered insertion. -/
theorem thermal_pair_fourier_chord (T:ThermalTransfer H) {p:ℕ}(hp:4≤p)(he:Even p)
    (J:H→L[ℂ]H)(hJ:IsSelfAdjoint J)(C:ℕ→ℝ)
    (hC:∀t∈Icc 2 (p-2),C t=(T.pair p 1 (t-1) J).re)
    {z:ℂ}(hz:‖z‖=1)(hzp:z^p=1):
    temporalFourierSum p C z≤(1+z.re)/2*temporalFourierSum p C 1+
      (1-z.re)/2*temporalFourierSum p C (-1):=by
  have H:=noncontact_chord_nonneg T hp he J hJ C hC hz hzp
  have hc:=temporalChordWeight_contact hp he hz hzp
  have hfilt:(range p).filter (fun t=>2≤t∧t≤p-2)=Icc 2 (p-2):=by
    ext t;simp only [mem_filter,mem_range,mem_Icc];omega
  have hAll:(∑t∈Icc 2 (p-2),C t*temporalChordWeight z t)=
      ∑t∈range p,C t*temporalChordWeight z t:=by
    rw [←hfilt,sum_filter]
    refine sum_congr rfl fun t ht=>?_
    by_cases h:2≤t∧t≤p-2
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have hv:t<p:=mem_range.mp ht
      have hzero:temporalChordWeight z t=0:=by
        rcases (show t=0∨t=1∨t=p-1 by omega) with h'|h'|h'
        · rw [h'];exact hc.1
        · rw [h'];exact hc.2.1
        · rw [h'];exact hc.2.2
      rw [hzero,mul_zero]
  rw [hAll] at H
  have hSum:(∑t∈range p,C t*temporalChordWeight z t)=
      (1+z.re)/2*temporalFourierSum p C 1+
      (1-z.re)/2*temporalFourierSum p C (-1)-temporalFourierSum p C z:=by
    unfold temporalFourierSum
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun t _=>?_
    simp only [temporalChordWeight,one_pow,Complex.one_re]
    ring
  rw [hSum] at H
  linarith only [H]

private theorem real_mean_center_selfAdjoint (T:ThermalTransfer H)(p:ℕ)(A:H→L[ℂ]H)
    (hA:IsSelfAdjoint A)(m:ℝ)(hm:T.mean p 1 A=(m:ℂ)):
    IsSelfAdjoint (T.center p 1 A):=by
  show star (T.center p 1 A)=T.center p 1 A
  unfold ThermalTransfer.center
  rw [hm]
  simp [hA.star_eq,T.positive.isSelfAdjoint.star_eq]

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal RenyiAngle
open MeasureTheory
variable {S:Fin 3→ℕ}[∀i,NeZero (S i)] {N p:ℕ}[NeZero p]
local notation "Box"=> (Fin.cons p S:Fin 4→ℕ)
variable [∀ i : Fin 4, NeZero ((Fin.cons p S : Fin 4→ℕ) i)]

/-- Fourier comparison for the actual finite Wilson covariance, with
the actual nonoverlap realization already proved for its slab score. -/
theorem originalScore_fourier_chord {b:ℝ}(hb:0<b)(hp:4≤p)(he:Even p)
    {z:ℂ}(hz:‖z‖=1)(hzp:z^p=1):
    let C:=fun t:ℕ=>originalScoreCovariance (N:=N) (S:=S) b (t:ZMod p)
    temporalFourierSum p C z≤(1+z.re)/2*temporalFourierSum p C 1+
      (1-z.re)/2*temporalFourierSum p C (-1):=by
  let T:=transfer N S hb.le
  let A:=insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
  let C:=fun t:ℕ=>originalScoreCovariance (N:=N) (S:=S) b (t:ZMod p)
  have hA:IsSelfAdjoint A:=inserted_slabScore_selfAdjoint hb
  let m:=∫U,originalSlabScore 0 U ∂wilsonMeasure N Box b
  have hm:T.mean p 1 A=(m:ℂ):=
    originalSlabScore_mean_eq (p:=p) (N:=N) (S:=S) hb (by omega)
  have hJ:IsSelfAdjoint (T.center p 1 A):=real_mean_center_selfAdjoint T p A hA m hm
  have hC:∀t∈Icc 2 (p-2),C t=(T.pair p 1 (t-1) (T.center p 1 A)).re:=by
    intro t ht
    have ht':2≤t∧t≤p-2:=mem_Icc.mp ht
    let j:Fin p:=⟨t,by omega⟩
    have hj:ZMod.finEquiv p j=(t:ZMod p):=by
      apply ZMod.val_injective p
      have H:(ZMod.finEquiv p j).val=j.val:=by cases p with
        | zero=>exact Fin.elim0 j
        | succ n=>rfl
      rw [H,ZMod.val_natCast_of_lt (by omega)]
    have H:=originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb j (by dsimp [j];omega)
      (by dsimp [j];omega)
    change T.covariance p 1 (t-1) A=(_:ℂ) at H
    rw [hj] at H
    change C t=(T.covariance p 1 (t-1) A).re
    rw [H,Complex.ofReal_re]
  exact thermal_pair_fourier_chord T hp he (T.center p 1 A) hJ C hC hz hzp

end TruthMines.Results.YangMills4DMassGap
