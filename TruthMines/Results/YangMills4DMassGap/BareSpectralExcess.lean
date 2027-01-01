/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryWilson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # One-sided excess of the normalized excited spectrum

Every sequence includes its genuine leading unit weight separately.
The reference and candidate excited weights are matched on a common
label set, with zeroes allowed for padding. No eigenvector matching
or lower bound on the first gap alone is used. Summability is part of
the actual finite-volume thermal data.
-/

@[expose] public noncomputable section
open Set Filter Finset
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.SpectralExcess
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge

structure Weights (ι:Type*) where
  weight : ι→ℝ
  nonneg : ∀ i,0≤weight i
  le_one : ∀ i,weight i≤1
  summable : Summable weight

variable {ι:Type*}

def Weights.x (W:Weights ι):ℝ:=∑' i,W.weight i
def Weights.y (W:Weights ι):ℝ:=∑' i,(W.weight i)^2
def Weights.S (W:Weights ι):ℝ:=1+W.x
def Weights.P (W:Weights ι):ℝ:=1+W.y
def Weights.defect (W:Weights ι):ℝ:=2*Real.log W.S-Real.log W.P

theorem Weights.square_summable (W:Weights ι):Summable (fun i=>(W.weight i)^2):=
  Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>by nlinarith [W.nonneg i,W.le_one i,mul_nonneg (W.nonneg i) (sub_nonneg.mpr (W.le_one i))]) W.summable

theorem Weights.x_nonneg (W:Weights ι):0≤W.x:=tsum_nonneg W.nonneg
theorem Weights.y_nonneg (W:Weights ι):0≤W.y:=tsum_nonneg fun _=>sq_nonneg _
theorem Weights.S_ge (W:Weights ι):1≤W.S:=by unfold Weights.S;linarith [W.x_nonneg]
theorem Weights.P_ge (W:Weights ι):1≤W.P:=by unfold Weights.P;linarith [W.y_nonneg]
theorem Weights.S_pos (W:Weights ι):0<W.S:=zero_lt_one.trans_le W.S_ge
theorem Weights.P_pos (W:Weights ι):0<W.P:=zero_lt_one.trans_le W.P_ge

theorem Weights.weight_le_x (W:Weights ι)(i:ι):W.weight i≤W.x:=
  le_hasSum W.summable.hasSum i (fun j _=>W.nonneg j)

theorem Weights.y_le_x (W:Weights ι):W.y≤W.x:=by
  exact hasSum_le (fun i=>by nlinarith [mul_nonneg (W.nonneg i) (sub_nonneg.mpr (W.le_one i))])
    W.square_summable.hasSum W.summable.hasSum

theorem Weights.y_le_x_sq (W:Weights ι):W.y≤W.x^2:=by
  have h:=hasSum_le (fun i=>show W.weight i^2≤W.weight i*W.x by
    rw [pow_two];exact mul_le_mul_of_nonneg_left (W.weight_le_x i) (W.nonneg i))
    W.square_summable.hasSum (W.summable.hasSum.mul_right W.x)
  simpa only [Weights.x,Weights.y,pow_two] using h

theorem Weights.exp_defect_half (W:Weights ι):
    Real.exp (W.defect/2)=W.S/Real.sqrt W.P:=by
  unfold Weights.defect
  rw [show (2*Real.log W.S-Real.log W.P)/2=Real.log W.S-Real.log W.P/2 by ring,
    ←Real.log_sqrt W.P_pos.le,Real.exp_sub,Real.exp_log W.S_pos,
    Real.exp_log (Real.sqrt_pos.2 W.P_pos)]

theorem Weights.exp_defect (W:Weights ι):Real.exp W.defect=W.S^2/W.P:=by
  unfold Weights.defect
  rw [Real.exp_sub,show 2*Real.log W.S=Real.log W.S+Real.log W.S by ring,
    Real.exp_add,Real.exp_log W.S_pos,Real.exp_log W.P_pos,pow_two]

theorem Weights.S_le_exp_defect (W:Weights ι):W.S≤Real.exp W.defect:=by
  rw [W.exp_defect]
  apply (le_div_iff₀ W.P_pos).mpr
  exact (mul_le_mul_of_nonneg_left (show W.P≤W.S by unfold Weights.S Weights.P;linarith [W.y_le_x]) W.S_pos.le).trans_eq (by ring)

theorem Weights.defect_nonneg (W:Weights ι):0≤W.defect:=by
  apply Real.exp_le_exp.mp
  rw [Real.exp_zero]
  exact W.S_ge.trans W.S_le_exp_defect

/-- Both scalar bounds of (8.2), before numerical rounding. -/
theorem Weights.scalar_bounds (W:Weights ι):
    2*Real.log (1+W.x)-Real.log (1+min W.x (W.x^2))≤W.defect ∧
    W.defect≤2*Real.log (1+W.x):=by
  have hy:W.y≤min W.x (W.x^2):=le_min W.y_le_x W.y_le_x_sq
  have h:=Real.log_le_log W.P_pos (show W.P≤1+min W.x (W.x^2) by unfold Weights.P;linarith)
  have hp:0≤Real.log W.P:=Real.log_nonneg W.P_ge
  unfold Weights.defect Weights.S
  constructor <;> linarith

theorem Weights.sufficient_trace_threshold (W:Weights ι){tau:ℝ}
    (h:W.x<Real.exp (tau/2)-1):W.defect<tau:=by
  have hS:W.S<Real.exp (tau/2):=by unfold Weights.S;linarith
  have hL:=Real.log_lt_log W.S_pos hS
  rw [Real.log_exp] at hL
  have hU:=W.scalar_bounds.2
  change W.defect≤2*Real.log W.S at hU
  linarith

/-- Inverse of the exact scalar purity lower bound, expressed via
the already certified two-box root. Algebraically this is
(exp tau-1)/(1+sqrt(1-(exp tau-1)^2)), i.e. the source's equivalent
formula in exp(-tau). -/
def necessaryTraceThreshold (tau:ℝ):ℝ:=
  TruthMines.Results.YangMills4DMassGap.ContinuumBridge.twoBoxRoot (Real.exp (tau/4)-1)

theorem Weights.necessary_trace_threshold (W:Weights ι){tau:ℝ}
    (htau:tau<Real.log 2)(h:W.defect<tau):W.x<necessaryTraceThreshold tau:=by
  have h0:0<tau:=W.defect_nonneg.trans_lt h
  have hE:Real.exp tau<2:=by simpa [Real.exp_log] using Real.exp_lt_exp.mpr htau
  have hx:W.x<1:=by
    have hs:=W.S_le_exp_defect.trans_lt ((Real.exp_lt_exp.mpr h).trans hE)
    unfold Weights.S at hs
    linarith
  let z:=Real.exp (tau/4)-1
  have hz:twoBoxS z=Real.exp tau-1:=by
    unfold twoBoxS z
    rw [show 1+(Real.exp (tau/4)-1)=Real.exp (tau/4) by ring,←Real.exp_nat_mul]
    congr 1
    ring
  have hp:1≤Real.exp tau:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr h0.le
  have hS0:0≤twoBoxS z:=by rw [hz];linarith
  have hS1:twoBoxS z≤1:=by rw [hz];linarith
  have hmem:=twoBoxRoot_mem hS0 hS1
  have hphi:twoBoxPhi W.x≤Real.exp W.defect:=by
    rw [W.exp_defect]
    unfold twoBoxPhi Weights.S
    exact div_le_div_of_nonneg_left (sq_nonneg _) W.P_pos (by unfold Weights.P;linarith [W.y_le_x_sq])
  have hroot:twoBoxPhi (twoBoxRoot z)=Real.exp tau:=by rw [twoBoxPhi_eq,twoBoxRatio_root hS0 hS1,hz];ring
  have HH:twoBoxPhi W.x<twoBoxPhi (twoBoxRoot z):=by rw [hroot];exact hphi.trans_lt (Real.exp_lt_exp.mpr h)
  unfold necessaryTraceThreshold
  change W.x<twoBoxRoot z
  by_contra! hnot
  exact HH.not_ge (twoBoxPhi_strictMono.monotoneOn hmem ⟨W.x_nonneg,hx.le⟩ hnot)

/-- The actual one-sided error, and the complementary lost weights. -/
def excess (B W:Weights ι):ℝ:=∑' i,max (B.weight i-W.weight i) 0
def deficit (B W:Weights ι):ℝ:=excess W B

theorem excess_summable (B W:Weights ι):Summable (fun i=>max (B.weight i-W.weight i) 0):=
  Summable.of_nonneg_of_le (fun _=>le_max_right _ _)
    (fun i=>max_le (by linarith [W.nonneg i]) (B.nonneg i)) B.summable

theorem excess_nonneg (B W:Weights ι):0≤excess B W:=tsum_nonneg fun _=>le_max_right _ _

theorem deficit_nonneg (B W:Weights ι):0≤deficit B W:=excess_nonneg W B

theorem sum_identity (B W:Weights ι):B.S=W.S+excess B W-deficit B W:=by
  have hpt(i:ι):B.weight i-W.weight i=max (B.weight i-W.weight i) 0-max (W.weight i-B.weight i) 0:=by
    rcases le_total (W.weight i) (B.weight i) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)];ring
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)];ring
  have h:(∑' i, (B.weight i-W.weight i))=(∑' i, (max (B.weight i-W.weight i) 0-max (W.weight i-B.weight i) 0)):=tsum_congr hpt
  rw [B.summable.tsum_sub W.summable,(excess_summable B W).tsum_sub (excess_summable W B)] at h
  unfold Weights.S Weights.x deficit excess
  linarith

def overlap (B W:Weights ι):ℝ:=1+∑' i,W.weight i*B.weight i

theorem overlap_summable (B W:Weights ι):Summable (fun i=>W.weight i*B.weight i):=
  Summable.of_nonneg_of_le (fun i=>mul_nonneg (W.nonneg i) (B.nonneg i))
    (fun i=>by simpa using mul_le_mul_of_nonneg_left (B.le_one i) (W.nonneg i)) W.summable

/-- Cauchy–Schwarz for the actual infinite sums, with the leading
unit mode included, proved by the converging finite-subset sums. -/
theorem overlap_le_sqrt (B W:Weights ι):overlap B W≤Real.sqrt B.P*Real.sqrt W.P:=by
  have hfin(s:Finset ι):
      (1+∑ i∈s,W.weight i*B.weight i)^2≤
        (1+∑ i∈s,(B.weight i)^2)*(1+∑ i∈s,(W.weight i)^2):=by
    have hcs:=Finset.sum_mul_sq_le_sq_mul_sq s W.weight B.weight
    have hh:=sum_le_sum (s:=s) (fun i _=>show 2*(W.weight i*B.weight i)≤
      (W.weight i)^2+(B.weight i)^2 by nlinarith [sq_nonneg (W.weight i-B.weight i)])
    rw [←mul_sum,sum_add_distrib] at hh
    nlinarith
  have hf:Tendsto (fun s:Finset ι=>∑ i∈s,W.weight i*B.weight i) atTop (𝓝 (∑' i,W.weight i*B.weight i)):=(overlap_summable B W).hasSum
  have hb:Tendsto (fun s:Finset ι=>∑ i∈s,(B.weight i)^2) atTop (𝓝 B.y):=B.square_summable.hasSum
  have hw:Tendsto (fun s:Finset ι=>∑ i∈s,(W.weight i)^2) atTop (𝓝 W.y):=W.square_summable.hasSum
  have hsq:overlap B W^2≤B.P*W.P:=le_of_tendsto_of_tendsto
    ((hf.const_add 1).pow 2) ((hb.const_add 1).mul (hw.const_add 1)) (Eventually.of_forall hfin)
  have hB:=Real.sq_sqrt B.P_pos.le
  have hW:=Real.sq_sqrt W.P_pos.le
  by_contra! hbad
  have hroot:0≤Real.sqrt B.P*Real.sqrt W.P:=by positivity
  have hprod:(Real.sqrt B.P*Real.sqrt W.P)^2=B.P*W.P:=by rw [mul_pow,hB,hW]
  have H:=pow_lt_pow_left₀ hbad hroot (by decide : 2≠0)
  rw [hprod] at H
  exact H.not_ge hsq

theorem overlap_lower (B W:Weights ι){wmax:ℝ}(hmax:∀i,W.weight i≤wmax)
    (_hmax0:0≤wmax):W.P-wmax*deficit B W≤overlap B W:=by
  have hpt(i:ι):W.weight i^2-wmax*max (W.weight i-B.weight i) 0≤W.weight i*B.weight i:=by
    rcases le_total (W.weight i) (B.weight i) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (W.nonneg i) (sub_nonneg.mpr h)]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hmax i)) (sub_nonneg.mpr h)]
  have H:=hasSum_le hpt
    (W.square_summable.hasSum.sub ((excess_summable W B).hasSum.mul_left wmax))
    (overlap_summable B W).hasSum
  unfold Weights.P Weights.y deficit excess overlap
  linarith

/-- Theorem 9.1. The comparison charges only excess excited weights.
The same actual reference normalization is retained in the sharp
coefficient 1/sqrt(P_w). -/
theorem sharp_excess_comparison (B W:Weights ι){wmax:ℝ}(hmax0:0≤wmax)
    (hmax:∀i,W.weight i≤wmax)(hsmall:wmax*(W.S+excess B W)≤W.P):
    Real.exp (B.defect/2)≤Real.exp (W.defect/2)+excess B W/Real.sqrt W.P:=by
  have hT:0<W.S+excess B W:=add_pos_of_pos_of_nonneg W.S_pos (excess_nonneg B W)
  have hD:=deficit_nonneg B W
  have hL:=overlap_lower B W hmax hmax0
  have hU:=overlap_le_sqrt B W
  have hM:=mul_le_mul_of_nonneg_right (hL.trans hU) hT.le
  have hC:=mul_le_mul_of_nonneg_right hsmall hD
  have hId:=sum_identity B W
  have hP:W.P*B.S≤(Real.sqrt B.P*Real.sqrt W.P)*(W.S+excess B W):=by
    calc
      _=W.P*(W.S+excess B W)-W.P*deficit B W:=by rw [hId];ring
      _≤(W.P-wmax*deficit B W)*(W.S+excess B W):=by nlinarith
      _≤_:=hM
  have hWroot:=Real.sqrt_pos.2 W.P_pos
  have hBroot:=Real.sqrt_pos.2 B.P_pos
  rw [B.exp_defect_half,W.exp_defect_half,←add_div]
  apply (div_le_div_iff₀ hBroot hWroot).mpr
  apply le_of_mul_le_mul_left ?_ hWroot
  rw [show Real.sqrt W.P*(B.S*Real.sqrt W.P)=W.P*B.S by nlinarith [Real.sq_sqrt W.P_pos.le]]
  convert hP using 1;ring

theorem sharp_excess_log_bound (B W:Weights ι){wmax:ℝ}(hmax0:0≤wmax)
    (hmax:∀i,W.weight i≤wmax)(hsmall:wmax*(W.S+excess B W)≤W.P):
    B.defect≤2*Real.log (Real.exp (W.defect/2)+excess B W):=by
  have h:=sharp_excess_comparison B W hmax0 hmax hsmall
  have hroot:1≤Real.sqrt W.P:=by
    rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt W.P_ge
  have hdiv:excess B W/Real.sqrt W.P≤excess B W:=(div_le_self (excess_nonneg B W) hroot)
  have hh:=Real.log_le_log (Real.exp_pos _) (h.trans (add_le_add le_rfl hdiv))
  rw [Real.log_exp] at hh
  linarith

private theorem exp_small : Real.exp (3/50:ℝ)<(11/10:ℝ):=by
  have h:=Real.exp_bound' (x:=3/50) (by norm_num) (by norm_num) (n:=5) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h.trans_lt (show (16591196059/15625000000:ℝ)<11/10 by norm_num)

/-- The small-defect condition is automatic for the exact strict
source budget at alpha < .060; the numerical constants are not
rounded upwards. -/
theorem small_defect_automatic (B W:Weights ι){a D:ℝ}
    (hW:W.defect≤a)(ha:a<(3/50:ℝ))(hD:excess B W≤D)
    (hbudget:D<Real.exp (3/100:ℝ)-Real.exp (a/2)):
    W.x*(W.S+excess B W)≤W.P:=by
  have hA:0≤a:=W.defect_nonneg.trans hW
  have hS:W.S<11/10:=W.S_le_exp_defect.trans_lt
    ((Real.exp_lt_exp.mpr (hW.trans_lt ha)).trans exp_small)
  have hx:0≤W.x:=W.x_nonneg
  have hx':W.x<1/10:=by unfold Weights.S at hS;linarith
  have hE:1≤Real.exp (a/2):=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  have hD':excess B W<1/10:=by
    have hh:Real.exp (3/100:ℝ)<11/10:=(Real.exp_lt_exp.mpr (by norm_num : (3/100:ℝ)<3/50)).trans exp_small
    linarith [hD.trans_lt hbudget]
  have hT:0≤W.S+excess B W:=add_nonneg W.S_pos.le (excess_nonneg B W)
  calc
    _≤(1/10:ℝ)*(12/10):=mul_le_mul hx'.le (by linarith) hT (by norm_num)
    _≤1:=by norm_num
    _≤W.P:=W.P_ge

theorem excess_threshold (B W:Weights ι){a D:ℝ}
    (hW:W.defect≤a)(ha:a<(3/50:ℝ))(hD:excess B W≤D)
    (hbudget:D<Real.exp (3/100:ℝ)-Real.exp (a/2)):
    B.defect≤2*Real.log (Real.exp (a/2)+D) ∧
      2*Real.log (Real.exp (a/2)+D)<(3/50:ℝ):=by
  have hsmall:=small_defect_automatic B W hW ha hD hbudget
  have h:=sharp_excess_log_bound B W W.x_nonneg W.weight_le_x hsmall
  have hsum:Real.exp (W.defect/2)+excess B W≤Real.exp (a/2)+D:=
    add_le_add (Real.exp_le_exp.mpr (by linarith)) hD
  have hpos:0<Real.exp (W.defect/2)+excess B W:=add_pos_of_pos_of_nonneg (Real.exp_pos _) (excess_nonneg B W)
  have hU:=Real.log_le_log hpos hsum
  have hL:=Real.log_lt_log (hpos.trans_le hsum) (show Real.exp (a/2)+D<Real.exp (3/100:ℝ) by linarith)
  rw [Real.log_exp] at hL
  exact ⟨h.trans (by linarith),by linarith⟩


/-- Conservative rational form of the sufficient trace threshold.
The decimal in the source rounds the exact exponential upwards, so
the sufficient bound uses the next lower decimal instead. -/
theorem sufficient_trace_060 (W:Weights ι)(h:W.x<(304545339/10000000000:ℝ)):
    W.defect<3/50:=by
  have H:=Real.sum_le_exp_of_nonneg (x:=3/100) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at H
  apply W.sufficient_trace_threshold
  norm_num
  linarith

/-- Conservative rational form of the necessary trace threshold:
the exact root lies strictly below the upward-rounded decimal. -/
theorem necessary_trace_060 (W:Weights ι)(h:W.defect<(3/50:ℝ)):
    W.x<(309478860/10000000000:ℝ):=by
  have hx:W.x<1:=by
    have hs:=W.S_le_exp_defect.trans_lt ((Real.exp_lt_exp.mpr h).trans exp_small)
    unfold Weights.S at hs
    linarith
  have hphi:twoBoxPhi W.x≤Real.exp W.defect:=by
    rw [W.exp_defect]
    unfold twoBoxPhi Weights.S
    exact div_le_div_of_nonneg_left (sq_nonneg _) W.P_pos (by unfold Weights.P;linarith [W.y_le_x_sq])
  have H:=Real.exp_bound' (x:=3/50) (by norm_num) (by norm_num) (n:=9) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at H
  have hc:Real.exp (3/50:ℝ)<twoBoxPhi (309478860/10000000000):=
    H.trans_lt (by norm_num [twoBoxPhi])
  have hh:=hphi.trans_lt ((Real.exp_lt_exp.mpr h).trans hc)
  by_contra! hnot
  exact hh.not_ge (twoBoxPhi_strictMono.monotoneOn (by norm_num) ⟨W.x_nonneg,hx.le⟩ hnot)

/-- The exact rational sufficient excess budget at a pure Wilson
defect of at most .040, as in equation (9.4). -/
theorem excess_budget_040_exact :
    (102531939/10000000000:ℝ)<Real.exp (3/100)-Real.exp (2/100):=by
  have hL:=Real.sum_le_exp_of_nonneg (x:=3/100) (by norm_num) 9
  have hU:=Real.exp_bound' (x:=2/100) (by norm_num) (by norm_num) (n:=9) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at hL hU
  linarith
end TruthMines.Results.YangMills4DMassGap.SpectralExcess
end
