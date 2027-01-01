/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.SpectralGap
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

/-! # Sharp two-level transfer-purity gap

Positive transfer and the attained top mode are the genuine
hypotheses. The strict purity cutoff below log 2 selects the small
branch; no estimate for energy insertion matrix elements follows.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.GrowingCube
namespace TruthMines.Results.YangMills4DMassGap.SharpGap

def sharpExponent (alpha:ℝ):ℝ:=Real.arcosh (1/(Real.exp alpha-1))

theorem twoBoxRatio_cosh {q:ℝ}(hq:0<q):
    twoBoxRatio q=1/Real.cosh (-Real.log q):=by
  unfold twoBoxRatio
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_log hq,neg_neg,Real.exp_log hq]
  field_simp [hq.ne']

theorem small_excess_arcosh {q alpha:ℝ}(hq:0≤q)(hq1:q<1)
    (ha:0<alpha)(ha2:Real.exp alpha<2)
    (h:twoBoxRatio q≤Real.exp alpha-1):
    q≤Real.exp (-sharpExponent alpha):=by
  by_cases hz:q=0
  · rw [hz]; positivity
  have hp:0<q:=lt_of_le_of_ne hq (Ne.symm hz)
  have hd:0<Real.exp alpha-1:=by rw [sub_pos,←Real.exp_zero];exact Real.exp_lt_exp.mpr ha
  have hdelta:Real.exp alpha-1<1:=by linarith
  have hc:0<Real.cosh (-Real.log q):=Real.cosh_pos _
  rw [twoBoxRatio_cosh hp] at h
  have hcos:1/(Real.exp alpha-1)≤Real.cosh (-Real.log q):=
    (div_le_iff₀ hd).mpr (by linarith [(div_le_iff₀ hc).mp h])
  have hlog:0≤-Real.log q:=neg_nonneg.mpr (Real.log_nonpos hq hq1.le)
  have hh:sharpExponent alpha≤-Real.log q:=by
    unfold sharpExponent
    rw [←Real.arcosh_cosh hlog]
    exact (Real.arcosh_le_arcosh (by positivity) hc).mpr hcos
  rw [←Real.exp_log hp]
  exact Real.exp_le_exp.mpr (by linarith)

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/-- The true entire excited trace is in the small branch, and the
sharp inverse then bounds all positive excited energies. -/
theorem thermal_excess_arcosh (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    (htop:∀j,T.value j≤T.value i){p:ℕ}(hp:0<p){alpha:ℝ}
    (ha:0<alpha)(ha2:Real.exp alpha<2)(hα:thermalBoxAlpha T p≤alpha):
    T.excess p i≤Real.exp (-sharpExponent alpha):=by
  have hR:1+T.defect p≤Real.exp alpha:=by
    rw [←thermalBoxAlpha_exp T hp]
    exact Real.exp_le_exp.mpr hα
  have hq:=T.excess_nonneg hi hp
  have hD:=T.excess_le_defect hi htop hp
  have hq1:T.excess p i<1:=by linarith
  have hphi:twoBoxPhi (T.excess p i)≤Real.exp alpha:=(thermal_phi_le_ratio T hi hp).trans hR
  apply small_excess_arcosh hq hq1 ha ha2
  rw [twoBoxPhi_eq] at hphi
  linarith

theorem thermal_arcosh_gap (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    (htop:∀j,T.value j≤T.value i){p:ℕ}(hp:0<p){alpha:ℝ}
    (ha:0<alpha)(ha2:Real.exp alpha<2)(hα:thermalBoxAlpha T p≤alpha):
    (∀j,j≠i→T.value j≤Real.exp (-sharpExponent alpha/(p:ℝ))*T.value i) ∧
    spectrum ℝ (vacuumRestriction T.op (T.basis i)) ⊆
      Icc 0 (Real.exp (-sharpExponent alpha/(p:ℝ))*T.value i) ∧
    ∀j,j≠i→0<T.value j→sharpExponent alpha/(p:ℝ)≤ -Real.log (T.value j/T.value i):=
  thermal_gap_of_exp_tail T hi hp (thermal_excess_arcosh T hi htop hp ha ha2 hα)

theorem wilson_arcosh_gap (N L:ℕ)[NeZero L]{β alpha:ℝ}(hb:0≤β)
    (ha:0<alpha)(ha2:Real.exp alpha<2)(hα:wilsonTwoBoxAlpha N L hb≤alpha):
    actualCubeGap N L hb (sharpExponent alpha/(L:ℝ)):=by
  apply actualCubeGap_of_tail N L hb
  have hp:0<(L:ℝ):=by exact_mod_cast (NeZero.pos L)
  rw [div_mul_cancel₀ _ hp.ne']
  exact thermal_excess_arcosh _ (wilsonTop_pos N _ hb) (wilsonTop_max N _ hb) (NeZero.pos L) ha ha2 hα

/-- A sufficient rational comparison for the inverse hyperbolic
cosine, with an upper and a lower exponential bracket. -/
private theorem sharpExponent_ge_of_brackets {alpha g lo hi ea:ℝ}
    (ha:0<alpha)(hg:0≤g)(hlo:0<lo)(he1:lo≤Real.exp g)(he2:Real.exp g≤hi)
    (he:Real.exp alpha≤ea)(_hea:1≤ea)
    (h:(ea-1)*((hi+1/lo)/2)≤1):
    g≤sharpExponent alpha:=by
  have hd:0<Real.exp alpha-1:=by rw [sub_pos,←Real.exp_zero];exact Real.exp_lt_exp.mpr ha
  have hc:Real.cosh g≤(hi+1/lo)/2:=by
    rw [Real.cosh_eq,Real.exp_neg,one_div]
    exact div_le_div_of_nonneg_right (add_le_add he2 (inv_anti₀ hlo he1)) (by norm_num)
  have H:Real.cosh g*(Real.exp alpha-1)≤1:=by
    calc
      _≤((hi+1/lo)/2)*(Real.exp alpha-1):=mul_le_mul_of_nonneg_right hc hd.le
      _≤((hi+1/lo)/2)*(ea-1):=mul_le_mul_of_nonneg_left (sub_le_sub_right he 1)
        ((Real.cosh_pos g).le.trans hc)
      _≤1:=by simpa [mul_comm] using h
  unfold sharpExponent
  rw [←Real.arcosh_cosh hg]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).mpr ((le_div_iff₀ hd).mpr H)

theorem sharpExponent_006 : (34754505885/10000000000:ℝ)≤sharpExponent (600/10000) := by
  have hbaseLo:(154408472463059165/100000000000000000:ℝ)≤Real.exp ((34754505885/10000000000:ℝ)/8):=by
    have H:=Real.sum_le_exp_of_nonneg (x:=(34754505885/10000000000:ℝ)/8) (by norm_num) 20
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  have hbaseHi:Real.exp ((34754505885/10000000000:ℝ)/8)≤(154408472463059166/100000000000000000:ℝ):=by
    have H:=Real.exp_bound' (x:=(34754505885/10000000000:ℝ)/8) (by norm_num) (by norm_num) (n:=20) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  have he:Real.exp (34754505885/10000000000:ℝ)=Real.exp ((34754505885/10000000000:ℝ)/8)^8:=by
    rw [←Real.exp_nat_mul];norm_num
  have hLo:(323123848459306/10000000000000:ℝ)≤Real.exp (34754505885/10000000000:ℝ):=by
    rw [he]
    exact (by norm_num : (323123848459306/10000000000000:ℝ)≤(154408472463059165/100000000000000000:ℝ)^8).trans
      (pow_le_pow_left₀ (by norm_num) hbaseLo 8)
  have hHi:Real.exp (34754505885/10000000000:ℝ)≤(323123848459309/10000000000000:ℝ):=by
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hbaseHi 8).trans (by norm_num)
  have hα:Real.exp (600/10000:ℝ)≤(106183654654535963/100000000000000000:ℝ):=by
    have H:=Real.exp_bound' (x:=(600/10000:ℝ)) (by norm_num) (by norm_num) (n:=16) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  exact sharpExponent_ge_of_brackets (by norm_num) (by norm_num) (by norm_num) hLo hHi hα (by norm_num) (by norm_num)

theorem sharpExponent_004 : (38915396995/10000000000:ℝ)≤sharpExponent (400/10000) := by
  have hbaseLo:(162651951080790534/100000000000000000:ℝ)≤Real.exp ((38915396995/10000000000:ℝ)/8):=by
    have H:=Real.sum_le_exp_of_nonneg (x:=(38915396995/10000000000:ℝ)/8) (by norm_num) 20
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  have hbaseHi:Real.exp ((38915396995/10000000000:ℝ)/8)≤(162651951080790535/100000000000000000:ℝ):=by
    have H:=Real.exp_bound' (x:=(38915396995/10000000000:ℝ)/8) (by norm_num) (by norm_num) (n:=20) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  have he:Real.exp (38915396995/10000000000:ℝ)=Real.exp ((38915396995/10000000000:ℝ)/8)^8:=by
    rw [←Real.exp_nat_mul];norm_num
  have hLo:(489862525969204/10000000000000:ℝ)≤Real.exp (38915396995/10000000000:ℝ):=by
    rw [he]
    exact (by norm_num : (489862525969204/10000000000000:ℝ)≤(162651951080790534/100000000000000000:ℝ)^8).trans
      (pow_le_pow_left₀ (by norm_num) hbaseLo 8)
  have hHi:Real.exp (38915396995/10000000000:ℝ)≤(489862525969207/10000000000000:ℝ):=by
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hbaseHi 8).trans (by norm_num)
  have hα:Real.exp (400/10000:ℝ)≤(104081077419238823/100000000000000000:ℝ):=by
    have H:=Real.exp_bound' (x:=(400/10000:ℝ)) (by norm_num) (by norm_num) (n:=16) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  exact sharpExponent_ge_of_brackets (by norm_num) (by norm_num) (by norm_num) hLo hHi hα (by norm_num) (by norm_num)

theorem sharpExponent_00232 : (44449900013/10000000000:ℝ)≤sharpExponent (232/10000) := by
  have hbaseLo:(174302785968035466/100000000000000000:ℝ)≤Real.exp ((44449900013/10000000000:ℝ)/8):=by
    have H:=Real.sum_le_exp_of_nonneg (x:=(44449900013/10000000000:ℝ)/8) (by norm_num) 20
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  have hbaseHi:Real.exp ((44449900013/10000000000:ℝ)/8)≤(174302785968035467/100000000000000000:ℝ):=by
    have H:=Real.exp_bound' (x:=(44449900013/10000000000:ℝ)/8) (by norm_num) (by norm_num) (n:=20) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  have he:Real.exp (44449900013/10000000000:ℝ)=Real.exp ((44449900013/10000000000:ℝ)/8)^8:=by
    rw [←Real.exp_nat_mul];norm_num
  have hLo:(851990259535628/10000000000000:ℝ)≤Real.exp (44449900013/10000000000:ℝ):=by
    rw [he]
    exact (by norm_num : (851990259535628/10000000000000:ℝ)≤(174302785968035466/100000000000000000:ℝ)^8).trans
      (pow_le_pow_left₀ (by norm_num) hbaseLo 8)
  have hHi:Real.exp (44449900013/10000000000:ℝ)≤(851990259535631/10000000000000:ℝ):=by
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hbaseHi 8).trans (by norm_num)
  have hα:Real.exp (232/10000:ℝ)≤(102347121332182214/100000000000000000:ℝ):=by
    have H:=Real.exp_bound' (x:=(232/10000:ℝ)) (by norm_num) (by norm_num) (n:=16) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith
  exact sharpExponent_ge_of_brackets (by norm_num) (by norm_num) (by norm_num) hLo hHi hα (by norm_num) (by norm_num)

end TruthMines.Results.YangMills4DMassGap.SharpGap
end
