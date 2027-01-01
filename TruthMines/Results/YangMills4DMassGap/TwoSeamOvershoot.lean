/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # Explicit logarithmic overshoot and dyadic rounding

These are sufficient scales for an actually supplied boundary estimate.
They do not assert such an estimate or give a necessary physical scale. -/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

def overshootD (K lam q tau : ℝ) : ℝ :=
  max 1 (Real.log (2*K*lam^q/tau))

def overshootThreshold (K lam q tau : ℝ) : ℝ :=
  lam*(2*overshootD K lam q tau+2*q*Real.log (2*q))

theorem log_tangent_bound {x q : ℝ} (hx : 0<x) (hq : 0<q) :
    Real.log x≤x/(2*q)+Real.log (2*q)-1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (show 0<2*q by positivity))
  rw [Real.log_div hx.ne' (by positivity : 2*q≠0)] at h
  linarith

theorem overshootThreshold_pos {K lam q tau : ℝ} (hlam : 0<lam) (hq : 1≤q) :
    0<overshootThreshold K lam q tau := by
  have hD : 1≤overshootD K lam q tau := le_max_left _ _
  have hLog : 0≤Real.log (2*q) := Real.log_nonneg (by linarith)
  unfold overshootThreshold
  positivity

/-- The exact sufficient single-term threshold in Theorem 10.1. -/
theorem overshoot_term_le {K lam q tau L : ℝ} (hK : 0<K) (hlam : 0<lam)
    (hq : 1≤q) (htau : 0<tau) (hL : overshootThreshold K lam q tau≤L) :
    K*L^q*Real.exp (-L/lam)≤tau/2 := by
  let D := overshootD K lam q tau
  let x := L/lam
  have hxL : 0<L := (overshootThreshold_pos hlam hq).trans_le hL
  have hx : 0<x := div_pos hxL hlam
  have hx' : 2*D+2*q*Real.log (2*q)≤x := by
    apply (le_div_iff₀ hlam).mpr
    unfold overshootThreshold at hL
    dsimp [D];nlinarith only [hL]
  have h := log_tangent_bound hx (by linarith : 0<q)
  have hqH := mul_le_mul_of_nonneg_left h (by linarith : 0≤q)
  have hxalg : q*(x/(2*q))=x/2 := by field_simp
  have hqLog : q*Real.log x-x≤-D := by
    rw [mul_sub,mul_add,hxalg] at hqH
    linarith
  have hD : Real.log (2*K*lam^q/tau)≤D := le_max_right _ _
  have hD' : Real.log K+q*Real.log lam-Real.log (tau/2)≤D := by
    rw [Real.log_div (by positivity : 2*K*lam^q≠0) htau.ne',
      Real.log_mul (by positivity : 2*K≠0) (by positivity : lam^q≠0),
      Real.log_mul (by norm_num : (2:ℝ)≠0) hK.ne',Real.log_rpow hlam] at hD
    rw [Real.log_div htau.ne' (by norm_num : (2:ℝ)≠0)]
    linarith
  have hxLog : Real.log L=Real.log x+Real.log lam := by
    dsimp [x];rw [Real.log_div hxL.ne' hlam.ne'];ring
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity : K*L^q≠0) (Real.exp_pos _).ne',
    Real.log_mul hK.ne' (by positivity : L^q≠0),Real.log_rpow hxL,
    Real.log_exp,hxLog,show -L/lam=-x by simp [x,neg_div]]
  linarith [hqLog,hD']

theorem overshoot_zero_power_le {K lam tau L : ℝ} (hK : 0<K) (hlam : 0<lam)
    (htau : 0<tau) (hL : lam*max 0 (Real.log (2*K/tau))≤L) :
    K*Real.exp (-L/lam)≤tau/2 := by
  have he : Real.log (2*K/tau)≤L/lam :=
    (le_max_right _ _).trans ((le_div_iff₀ hlam).mpr (by nlinarith only [hL]))
  rw [Real.log_div (by positivity : 2*K≠0) htau.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) hK.ne'] at he
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hK.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_div htau.ne' (by norm_num : (2:ℝ)≠0),neg_div]
  linarith

theorem overshoot_two_term_bound {A K K' lam lam' q q' tau L : ℝ}
    (hK : 0<K) (hK' : 0<K') (hl : 0<lam) (hl' : 0<lam')
    (hq : 1≤q) (hq' : 1≤q') (ht : 0<tau)
    (hA : A≤K*L^q*Real.exp (-L/lam)+K'*L^q'*Real.exp (-L/lam'))
    (hL : max (overshootThreshold K lam q tau) (overshootThreshold K' lam' q' tau)≤L) :
    A≤tau := by
  linarith [overshoot_term_le hK hl hq ht ((le_max_left _ _).trans hL),
    overshoot_term_le hK' hl' hq' ht ((le_max_right _ _).trans hL)]

/-- A first available dyadic macro-scale costs at most a factor two
relative to the maximum of the requested continuous scale and the
smallest permitted torus. -/
theorem exists_dyadic_overshoot {base target : ℝ} (hb : 0<base) :
    ∃ n:ℕ,target≤base*2^n ∧ base*2^n≤2*max target base := by
  by_cases h : target≤base
  · refine ⟨0,by simpa using h,?_⟩
    simp only [pow_zero,mul_one]
    have := le_max_right target base
    linarith
  · have h1 : 1≤target/base := (le_div_iff₀ hb).mpr (by simpa using (le_of_not_ge h))
    obtain ⟨n,hn,hm⟩:=exists_nat_pow_near h1 (by norm_num : 1<(2:ℝ))
    refine ⟨n+1,?_ ,?_⟩
    · have h:= (div_lt_iff₀ hb).mp hm
      nlinarith only [h]
    · have h:= (le_div_iff₀ hb).mp hn
      rw [pow_succ]
      have hmax:= le_max_left target base
      nlinarith only [h,hmax]

/-- A quantified O(b xi) continuous scale, directly from the stated
logarithmic prefactor and correlation-length hypotheses. The remainder
in Theorem 10.1 needs its separately controlled threshold. -/
theorem overshoot_linear_correlation
    {q c tau Ck Cxi : ℝ} (hq : 1≤q) (hc : 0<c) (htau : 0<tau)
    (hCk : 0≤Ck) (hCxi : 0≤Cxi)
    (K xi : ℝ→ℝ)
    (hK : ∀ b≥1,0<K b) (hXi : ∀ b≥1,0<xi b)
    (hLogK : ∀ b≥1,Real.log (K b)≤Ck*b)
    (hLogXi : ∀ b≥1,Real.log (1+xi b)≤Cxi*b) :
    ∃ C>0,∀ b≥1,overshootThreshold (K b) (xi b/c) q tau≤C*b*xi b := by
  let D0 := 1+|Real.log 2|+|Real.log tau|+Ck+q*(Cxi+|Real.log c|)
  have hD0 : 0<D0 := by dsimp [D0];positivity
  refine ⟨(2*D0+2*q*Real.log (2*q))/c,?_ ,fun b hb=>?_⟩
  · have hLog : 0≤Real.log (2*q) := Real.log_nonneg (by linarith)
    positivity
  have hK0 := hK b hb
  have hX0 := hXi b hb
  have hlambda : 0<xi b/c := div_pos hX0 hc
  have hloglambda : Real.log (xi b/c) ≤ (Cxi+|Real.log c|)*b := by
    rw [Real.log_div hX0.ne' hc.ne']
    have h1 := (Real.log_le_log hX0 (by linarith : xi b≤1+xi b)).trans (hLogXi b hb)
    have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg (Real.log c))
    linarith [neg_le_abs (Real.log c)]
  have hlog : Real.log (2*K b*(xi b/c)^q/tau)≤D0*b := by
    rw [Real.log_div (by positivity : 2*K b*(xi b/c)^q≠0) htau.ne',
      Real.log_mul (by positivity : 2*K b≠0) (by positivity : (xi b/c)^q≠0),
      Real.log_mul (by norm_num : (2:ℝ)≠0) hK0.ne',Real.log_rpow hlambda]
    have h1:=mul_le_mul_of_nonneg_left hb (abs_nonneg (Real.log 2))
    have h2:=mul_le_mul_of_nonneg_left hb (abs_nonneg (Real.log tau))
    have h3:=mul_le_mul_of_nonneg_left hloglambda (by linarith : 0≤q)
    dsimp [D0]
    nlinarith only [h1,h2,h3,le_abs_self (Real.log 2),neg_le_abs (Real.log tau),hLogK b hb,hb]
  have hD : overshootD (K b) (xi b/c) q tau≤D0*b := by
    have hqTerm : 0≤q*(Cxi+|Real.log c|) := by positivity
    have h1 : 1≤D0 := by
      dsimp [D0]
      linarith [abs_nonneg (Real.log 2),abs_nonneg (Real.log tau)]
    exact max_le (h1.trans (by simpa using mul_le_mul_of_nonneg_left hb hD0.le)) hlog
  have hLog : 0≤Real.log (2*q) := Real.log_nonneg (by linarith)
  have hQ := mul_le_mul_of_nonneg_left hb (show 0≤2*q*Real.log (2*q) by positivity)
  unfold overshootThreshold
  have hMain:=mul_le_mul_of_nonneg_left (show 2*overshootD (K b) (xi b/c) q tau+
      2*q*Real.log (2*q)≤(2*D0+2*q*Real.log (2*q))*b by nlinarith only [hD,hQ]) hlambda.le
  convert hMain using 1
  ring

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
