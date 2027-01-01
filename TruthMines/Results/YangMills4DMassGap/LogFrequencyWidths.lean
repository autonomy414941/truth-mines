/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyBoxcar
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! # The logarithmic frequency window of the repeated boxcar

The original L/32 and L/(32r) widths, with r = ceil(10 log L),
are used at sufficiently large integer periods. Uniform mass
and Fourier bounds are derived from the exact product above.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

def boxcarRepeats (L:ℕ):ℕ:=⌈10*Real.log (L:ℝ)⌉₊
def boxcarLong (L:ℕ):ℕ:=L/32
def boxcarShort (L:ℕ):ℕ:=L/(32*boxcarRepeats L)

structure BoxcarWidths (L:ℕ):Prop where
  hL:64≤L
  long_pos:0<boxcarLong L
  short_pos:0<boxcarShort L
  repeats_pos:0<boxcarRepeats L
  support:boxcarLong L-1+boxcarRepeats L*(boxcarShort L-1)<L
  support_small:boxcarLong L-1+boxcarRepeats L*(boxcarShort L-1)≤L/8
  long_lower:(L:ℝ)≤64*(boxcarLong L:ℝ)
  short_lower:(L:ℝ)≤64*(boxcarRepeats L:ℝ)*(boxcarShort L:ℝ)
  repeat_lower:10*Real.log (L:ℝ)≤boxcarRepeats L
  repeat_upper:(boxcarRepeats L:ℝ)≤11*Real.log (L:ℝ)

theorem boxcarWidths_of_large {L:ℕ}(hL:64≤L)
    (hlog:1≤Real.log (L:ℝ))(hlogL:704*Real.log (L:ℝ)≤L):BoxcarWidths L:=by
  let r:=boxcarRepeats L
  have hrlo:10*Real.log (L:ℝ)≤(r:ℝ):=Nat.le_ceil _
  have hrhi:(r:ℝ)≤11*Real.log (L:ℝ):=by
    have H:=Nat.ceil_lt_add_one (show 0≤10*Real.log (L:ℝ) by linarith)
    change (r:ℝ)<10*Real.log (L:ℝ)+1 at H
    linarith
  have hr:0<r:=by exact_mod_cast (show 0<(r:ℝ) by linarith)
  have hLr:64*r≤L:=by exact_mod_cast (show (64:ℝ)*(r:ℝ)≤L by linarith)
  have hk:0<L/(32*r):=Nat.div_pos (by omega) (by positivity)
  have hm:0<L/32:=by omega
  have hshortNat:L≤64*r*(L/(32*r)):=by
    have H:=Nat.mod_add_div L (32*r)
    have H2:=Nat.mod_lt L (show 0<32*r by positivity)
    have H3:32*r≤(32*r)*(L/(32*r)):=Nat.le_mul_of_pos_right _ hk
    have hE:64*r*(L/(32*r))=(32*r)*(L/(32*r))+(32*r)*(L/(32*r)):=by ring
    omega
  have hprod:r*(L/(32*r))≤L/32:=by
    apply (Nat.le_div_iff_mul_le (by decide:0<32)).mpr
    calc
      _=(32*r)*(L/(32*r)):=by ring
      _≤L:=Nat.mul_div_le _ _
  have hsupport:L/32-1+r*(L/(32*r)-1)≤L/8:=by
    have H:=Nat.mul_le_mul_left r (Nat.sub_le (L/(32*r)) 1)
    omega
  refine ⟨hL,hm,hk,hr,?_,hsupport,?_,?_,hrlo,hrhi⟩
  · change L/32-1+r*(L/(32*r)-1)<L
    omega
  · change (L:ℝ)≤64*((L/32:ℕ):ℝ)
    exact_mod_cast (show L≤64*(L/32) by omega)
  · change (L:ℝ)≤64*(r:ℝ)*((L/(32*r):ℕ):ℝ)
    exact_mod_cast hshortNat

theorem eventually_boxcarWidths:∀ᶠ L:ℕ in atTop,BoxcarWidths L:=by
  have H: (fun x:ℝ=>Real.log x)=o[atTop] (fun x:ℝ=>x):=by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (r:=1) zero_lt_one
  have H' := H.bound (show 0<(1/704:ℝ) by norm_num)
  have ht:∀ᶠ L:ℕ in atTop,‖Real.log (L:ℝ)‖≤(1/704:ℝ)*‖(L:ℝ)‖:=
    tendsto_natCast_atTop_atTop.eventually H'
  have hl:∀ᶠ L:ℕ in atTop,1≤Real.log (L:ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (64:ℕ),ht,hl] with L hL ht hl
  apply boxcarWidths_of_large hL hl
  rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by positivity)] at ht
  linarith

def logBoxcarFourier (L n:ℕ):ℂ:=
  windowFourier L (boxcarLong L) (boxcarShort L) (boxcarRepeats L) (frequencyRoot L n)

theorem logBoxcar_norm_le_one {L:ℕ}(W:BoxcarWidths L)(n:ℕ):
    ‖logBoxcarFourier L n‖≤1:=windowFourier_norm_le_one W.long_pos W.short_pos W.support (frequencyRoot_norm L n)

theorem logBoxcar_low_bound {L n:ℕ}(W:BoxcarWidths L)(hn:0<n)(hnL:n<L):
    ‖logBoxcarFourier L n‖≤32/(foldedFrequency L n:ℝ):=by
  have hfold:0<foldedFrequency L n:=by unfold foldedFrequency;omega
  have hpos:0<(foldedFrequency L n:ℝ):=by exact_mod_cast hfold
  have hm:0<(boxcarLong L:ℝ):=by exact_mod_cast W.long_pos
  unfold logBoxcarFourier
  rw [boxcarWindow_fourier W.support,norm_mul,norm_pow]
  calc
    _≤‖boxcarCoefficient (boxcarLong L) (frequencyRoot L n)‖:=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (boxcarCoefficient_norm_le_one W.short_pos (frequencyRoot_norm L n)))
    _≤(L:ℝ)/(2*(boxcarLong L:ℝ)*(foldedFrequency L n:ℝ)):=
      boxcarCoefficient_frequency_bound W.long_pos hn hnL
    _≤_:=by
      apply (div_le_div_iff₀ (by positivity) hpos).mpr
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr W.long_lower)]

private theorem log_two_ge_three_fifths :(3/5:ℝ)≤Real.log 2:=by
  have H:=Real.exp_bound' (x:=(3/5:ℝ)) (by norm_num) (by norm_num) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  have he:Real.exp (3/5:ℝ)≤2:=H.trans (by norm_num)
  rw [←Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  exact Real.exp_le_exp.mp he

theorem logBoxcar_high_bound {L n:ℕ}(W:BoxcarWidths L)(hnL:n<L)
    (hn:(704:ℝ)*Real.log (L:ℝ)<foldedFrequency L n):
    ‖logBoxcarFourier L n‖≤1/(L:ℝ)^6:=by
  have hL:0<(L:ℝ):=by exact_mod_cast (show 0<L by have :=W.hL;omega)
  have hlog:0≤Real.log (L:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤L by have :=W.hL;omega))
  have hfold:0<(foldedFrequency L n:ℝ):=lt_of_le_of_lt (by positivity) hn
  have hn0:0<n:=by
    by_contra! h
    have H:n=0:=by omega
    simp [foldedFrequency,H] at hfold
  have hk:0<(boxcarShort L:ℝ):=by exact_mod_cast W.short_pos
  have Hcor:(L:ℝ)≤(boxcarShort L:ℝ)*(foldedFrequency L n:ℝ):=by
    have H:64*(boxcarRepeats L:ℝ)≤(foldedFrequency L n:ℝ):=by linarith [W.repeat_upper]
    nlinarith [W.short_lower,mul_nonneg hk.le (sub_nonneg.mpr H)]
  have Hk:‖boxcarCoefficient (boxcarShort L) (frequencyRoot L n)‖≤1/2:=
    (boxcarCoefficient_frequency_bound W.short_pos hn0 hnL).trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Hcor])
  unfold logBoxcarFourier
  rw [boxcarWindow_fourier W.support,norm_mul,norm_pow]
  calc
    _≤(1/2:ℝ)^boxcarRepeats L:=by
      exact (mul_le_of_le_one_left (by positivity) (boxcarCoefficient_norm_le_one W.long_pos
        (frequencyRoot_norm L n))).trans (pow_le_pow_left₀ (norm_nonneg _) Hk _)
    _=Real.exp (-((boxcarRepeats L:ℝ)*Real.log 2)):=by
      rw [←Real.exp_log (by norm_num : 0<(1/2:ℝ)),←Real.exp_nat_mul,Real.log_div (by norm_num) (by norm_num),Real.log_one]
      congr 1;ring
    _≤Real.exp (-(6*Real.log (L:ℝ))):=by
      apply Real.exp_le_exp.mpr
      have H:=mul_le_mul_of_nonneg_left log_two_ge_three_fifths (by positivity:(0:ℝ)≤boxcarRepeats L)
      linarith [W.repeat_lower,H]
    _=_:=by rw [Real.exp_neg,show (6:ℝ)*Real.log (L:ℝ)=(6:ℕ)*Real.log (L:ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_log hL,one_div]

def invSquareMass:ℝ:=∑' n:ℕ,1/(n:ℝ)^2

theorem invSquareMass_nonneg:0 ≤ invSquareMass:=tsum_nonneg (fun _=>by positivity)

theorem logBoxcar_weight_sum {L:ℕ}(W:BoxcarWidths L):
    ∑n:Fin L,‖logBoxcarFourier L n.val‖^2≤1+2048*invSquareMass:=by
  classical
  have hL:0<L:=by have :=W.hL;omega
  let a:Fin L:=⟨0,hL⟩
  let f:ℕ→ℝ:=fun n=>1/(n:ℝ)^2
  have hf:Summable f:=Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ))
  have hf0:∀n,0≤f n:=fun _=>by dsimp [f];positivity
  have hterm(n:Fin L):‖logBoxcarFourier L n.val‖^2≤
      (if n=a then 1 else 0)+1024*(f n.val+f (L-n.val)):=by
    by_cases hn:n=a
    · subst n
      simp only [ite_true]
      have H:=pow_le_one₀ (n:=2) (norm_nonneg _) (logBoxcar_norm_le_one W a.val)
      exact H.trans (le_add_of_nonneg_right (by positivity [hf0 a.val,hf0 (L-a.val)]))
    · have hn0:0<n.val:=by
        by_contra! h;apply hn;exact Fin.ext (by dsimp [a];omega)
      have h0:0<foldedFrequency L n.val:=by unfold foldedFrequency;omega
      have H:=pow_le_pow_left₀ (norm_nonneg _) (logBoxcar_low_bound W hn0 n.isLt) 2
      have H':(32/(foldedFrequency L n.val:ℝ))^2=1024*f (foldedFrequency L n.val):=by
        unfold f;ring
      rw [H'] at H
      rw [ite_eq_right hn,zero_add]
      apply H.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hs:n.val≤L-n.val
      · rw [foldedFrequency,min_eq_left hs];exact le_add_of_nonneg_right (hf0 _)
      · rw [foldedFrequency,min_eq_right (by omega)];exact le_add_of_nonneg_left (hf0 _)
  have H1:(∑n:Fin L,f n.val) ≤ invSquareMass:=by
    rw [Fin.sum_univ_eq_sum_range]
    exact hf.sum_le_tsum _ (fun _ _=>hf0 _)
  have H2:(∑n:Fin L,f (L-n.val)) ≤ invSquareMass:=by
    let g:Fin L→ℕ:=fun n=>L-n.val
    have hg:Function.Injective g:=by
      intro n m h
      apply Fin.ext
      dsimp [g] at h
      have hn:=n.isLt
      have hm:=m.isLt
      omega
    rw [←Finset.sum_image (fun x _ y _ h=>hg h)]
    exact hf.sum_le_tsum _ (fun _ _=>hf0 _)
  calc
    _≤∑n:Fin L,((if n=a then (1:ℝ) else 0)+1024*(f n.val+f (L-n.val))):=Finset.sum_le_sum fun n _=>hterm n
    _=1+1024*((∑n:Fin L,f n.val)+∑n:Fin L,f (L-n.val)):=by
      simp [Finset.sum_add_distrib,←Finset.mul_sum]
    _≤_:=by linarith [H1,H2]

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
