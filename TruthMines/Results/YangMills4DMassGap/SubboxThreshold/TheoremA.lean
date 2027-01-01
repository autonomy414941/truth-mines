/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.CertificateSmall
public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.CertificateWide0
public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.CertificateWide1
public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.CertificateWide2
public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.CertificateWide3
public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.CertificateWide4

/-! # The exact subbox closure and its actual growing-cube consumers

The original printed 0.0154 five-step value was a rounded display,
not an upper bound. The certified 0.01541 upper bound suffices for the
finite limiting threshold criterion. The 0.00511 one-step bound is
retained exactly. All conclusions concern actual dyadic boxes.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory WilsonThermal WilsonTransfer
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.GrowingCube

namespace TruthMines.Results.YangMills4DMassGap.SubboxThreshold

private theorem ratio_cube_eq (N d t:ℕ)[NeZero d][NeZero t]{β:ℝ}(hb:0≤β)
    (c:SectionSizes)(hc:∀j,(c j:ℕ)=2*t):
    subboxRatio N d hb t c=Real.exp (wilsonTwoBoxAlpha N (d*t) hb):=by
  have hS:scaledSpatial d c=twoBoxStage (d*t) 0:=by
    funext j
    rw [twoBoxStage_zero]
    change d*(c j:ℕ)=2*(d*t)
    rw [hc]
    ring
  unfold subboxRatio subboxZ
  rw [Z_eq,Z_eq,wilsonTwoBoxAlpha_partition]
  have hp:0<partitionFunction N (Fin.cons (d*t) (twoBoxStage (d*t) 0)) β^2/
      partitionFunction N (Fin.cons (2*(d*t)) (twoBoxStage (d*t) 0)) β:=
    div_pos (pow_pos (partitionFunction_pos N _ β) _) (partitionFunction_pos N _ β)
  rw [Real.exp_log hp]
  rw [partitionFunction_congr (congrArg (Fin.cons (d*t)) hS) β]
  have hdim:(Fin.cons (d*(2*t)) (scaledSpatial d c):Fin 4→ℕ)=Fin.cons (2*(d*t)) (twoBoxStage (d*t) 0):=by
    rw [hS]
    congr 1;ring
  rw [partitionFunction_congr hdim β]

private theorem ratio_seed_eq (N d:ℕ)[NeZero d]{β:ℝ}(hb:0≤β):
    subboxRatio N d hb 4 ![8,8,8]=Real.exp (wilsonTwoBoxAlpha N (4*d) hb):=by
  have h:=ratio_cube_eq N d 4 hb ![8,8,8] (by intro i;fin_cases i <;> rfl)
  simpa only [Nat.mul_comm d 4] using h

private theorem ratio_end_eq (N d:ℕ)[NeZero d]{β:ℝ}(hb:0≤β):
    subboxRatio N d hb 8 ![16,16,16]=Real.exp (wilsonTwoBoxAlpha N (8*d) hb):=by
  have h:=ratio_cube_eq N d 8 hb ![16,16,16] (by intro i;fin_cases i <;> rfl)
  simpa only [Nat.mul_comm d 8] using h

private theorem next_seed_eq (N d:ℕ)[NeZero d]{β:ℝ}(hb:0≤β):
    subboxRatio N (2*d) hb 4 ![8,8,8]=subboxRatio N d hb 8 ![16,16,16]:=by
  rw [ratio_seed_eq,ratio_end_eq]
  simp only [←Nat.mul_assoc]

theorem wilson_subbox_small_step (N L:ℕ)[NeZero L]{β:ℝ}(hb:0≤β)
    (h4:4∣L)(hα:wilsonTwoBoxAlpha N L hb≤(23/1000:ℝ)):
    wilsonTwoBoxAlpha N (2*L) hb≤(511/100000:ℝ):=by
  obtain ⟨d,rfl⟩:=h4
  have hdp:0<d:=by have hL:=NeZero.pos (4*d);omega
  have : NeZero d:=⟨hdp.ne'⟩
  have hin:subboxRatio N d hb 4 ![8,8,8]≤(255816634887/250000000000:ℝ):=by
    rw [ratio_seed_eq]
    have hα':wilsonTwoBoxAlpha N (4*d) hb≤(23/1000:ℝ):=hα
    have h₁:=Real.exp_le_exp.mpr hα'
    have h₂:=Real.exp_bound' (x:=23/1000) (by norm_num) (by norm_num) (n:=12) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h₂
    exact h₁.trans (h₂.trans (by norm_num))
  have h:=small_ratio N d hb hin
  rw [ratio_end_eq] at h
  have hex:=Real.sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤511/100000) 5
  have hcomp:(502561132571/500000000000:ℝ)≤∑i∈range 5,(511/100000:ℝ)^i/i.factorial:=by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hh:=Real.exp_le_exp.mp (h.trans (hcomp.trans hex))
  simpa only [←Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using hh

theorem wilson_subbox_five_step (N L:ℕ)[NeZero L]{β:ℝ}(hb:0≤β)
    (h4:4∣L)(hα:wilsonTwoBoxAlpha N L hb≤(3/50:ℝ)):
    wilsonTwoBoxAlpha N (2^5*L) hb≤(1541/100000:ℝ):=by
  obtain ⟨d,rfl⟩:=h4
  have hdp:0<d:=by have hL:=NeZero.pos (4*d);omega
  have : NeZero d:=⟨hdp.ne'⟩
  have hin:subboxRatio N d hb 4 ![8,8,8]≤(530918273273/500000000000:ℝ):=by
    rw [ratio_seed_eq]
    have hα':wilsonTwoBoxAlpha N (4*d) hb≤(3/50:ℝ):=hα
    have h₁:=Real.exp_le_exp.mpr hα'
    have h₂:=Real.exp_bound' (x:=3/50) (by norm_num) (by norm_num) (n:=12) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h₂
    exact h₁.trans (h₂.trans (by norm_num))
  have h₀:=wide0_ratio N d hb hin
  have hs₁:subboxRatio N (2*d) hb 4 ![8,8,8]≤(106094071349/100000000000:ℝ):=(next_seed_eq N d hb).symm ▸ h₀
  have h₁:=wide1_ratio N (2*d) hb hs₁
  have hs₂:subboxRatio N (2*(2*d)) hb 4 ![8,8,8]≤(1058414148277/1000000000000:ℝ):=(next_seed_eq N (2*d) hb).symm ▸ h₁
  have h₂:=wide2_ratio N (2*(2*d)) hb hs₂
  have hs₃:subboxRatio N (2*(2*(2*d))) hb 4 ![8,8,8]≤(525875745661/500000000000:ℝ):=(next_seed_eq N (2*(2*d)) hb).symm ▸ h₂
  have h₃:=wide3_ratio N (2*(2*(2*d))) hb hs₃
  have hs₄:subboxRatio N (2*(2*(2*(2*d)))) hb 4 ![8,8,8]≤(518487670213/500000000000:ℝ):=(next_seed_eq N (2*(2*(2*d))) hb).symm ▸ h₃
  have h:=wide4_ratio N (2*(2*(2*(2*d)))) hb hs₄
  rw [ratio_end_eq] at h
  have hex:=Real.sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤1541/100000) 5
  have hcomp:(1015523202601/1000000000000:ℝ)≤∑i∈range 5,(1541/100000:ℝ)^i/i.factorial:=by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hh:=Real.exp_le_exp.mp (h.trans (hcomp.trans hex))
  simpa only [←Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using hh

/-- The requested strong uniform growing-cube gap now follows from
the original 0.023 seed, on the actual multiples-of-four periods. -/
theorem actual_strong_gap_of_weak_seed (N L:ℕ)[NeZero L]{β:ℝ}(hb:0≤β)
    (h4:4∣L)(hα:wilsonTwoBoxAlpha N L hb≤(23/1000:ℝ))(k:ℕ):
    let p:=2^(k+1)*L
    let m:ℝ:=(Real.log 72+(169/200)*(2:ℝ)^(k+1))/(p:ℝ)
    (169/200:ℝ)/(L:ℝ)<m ∧
    wilsonTwoBoxAlpha N p hb≤(1/36:ℝ)*Real.exp (-(169/200)*(2:ℝ)^(k+1)) ∧
    actualCubeGap N p hb m :=by
  have hs:=wilson_subbox_small_step N L hb h4 hα
  exact wilson_growingCube_strong_gap N L hb (wilsonTwoBoxTail_of_strong_alpha N (2*L) hb hs) k

/-- The now-proved five-step propagation supplies the previously missing
Theorem 1 hypothesis, with the conservative exact 0.01541 threshold. -/
theorem growingLogPurity_five_step (N L:ℕ)[NeZero L](h4:4∣L)
    (n:ℕ){t:ℝ}(ht:0<t)(hα:growingLogPurity N L n t<3/50)
    (m:ℕ)(hm:n+5≤m):
    growingLogPurity N L m t≤23/1000:=by
  have hdiv(k:ℕ):4∣2^k*L:=dvd_mul_of_dvd_right h4 _
  have hα':wilsonTwoBoxAlpha N (2^n*L) ht.le≤(3/50:ℝ):=by
    rw [←growingLogPurity_eq_twoBoxAlpha N L n ht.le]
    exact hα.le
  have h0:=wilson_subbox_five_step N (2^n*L) ht.le (hdiv n) hα'
  have hbase:growingLogPurity N L (n+5) t≤23/1000:=by
    rw [growingLogPurity_eq_twoBoxAlpha N L (n+5) ht.le]
    have he:2^(n+5)*L=2^5*(2^n*L):=by rw [pow_add];ring
    simpa only [he] using h0.trans (by norm_num : (1541/100000:ℝ)≤23/1000)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hm
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    have hαj:wilsonTwoBoxAlpha N (2^(n+5+j)*L) ht.le≤(23/1000:ℝ):=by
      rw [←growingLogPurity_eq_twoBoxAlpha N L (n+5+j) ht.le]
      exact ih (by omega)
    have hs:=wilson_subbox_small_step N (2^(n+5+j)*L) ht.le (hdiv _) hαj
    rw [growingLogPurity_eq_twoBoxAlpha N L _ ht.le]
    have he:2^(n+5+(j+1))*L=2*(2^(n+5+j)*L):=by rw [show n+5+(j+1)=n+5+j+1 by omega,pow_succ];ring
    simpa only [he] using hs.trans (by norm_num : (511/100000:ℝ)≤23/1000)

theorem actual_growing_threshold_isLeast (N L:ℕ)[NeZero L](h4:4∣L)
    (b:ℕ→ℝ){B:ℝ}(hB:0<B)(hLUB:IsLUB (range b) B)(hmono:Monotone b)
    (hprefix:∀n t,0≤t→t≤b n→ growingLogPurity N L n t≤23/1000)
    (hmax:∀n t,0≤t→(∀x,0≤x→x≤t→ growingLogPurity N L n x≤23/1000)→t≤b n):
    IsLeast {t:ℝ|0<t∧∀n,3/50≤growingLogPurity N L n t} B :=
  growing_threshold_isLeast N L b hB hLUB hmono hprefix hmax
    (fun n _t ht hα m hm=>growingLogPurity_five_step N L h4 n ht hα m hm)

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
