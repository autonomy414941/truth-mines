/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoBoxWilsonContraction
public import TruthMines.Results.YangMills4DMassGap.RetainedDefectCrossover
import Mathlib.Tactic

/-! # Uniform dyadic tail for actual Wilson two-box defects

The recurrence is for the true excited tail, with the attained
top eigenvalue chosen separately on each spatial box. Its
iteration supplies the uniform tail in the compactified
subsequence criterion. Entry into the small region is not proved. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

theorem twoBox_iterate_majorant {u:ℕ→ℝ}{s:ℝ}
    (hs:s∈Ioo (1175/100000:ℝ) (12/1000))(hfix:twoBoxG s=s)
    (hu:∀ k,0≤u k)(h0:u 0≤11635/1000000)
    (hstep:∀ k,u k≤12/1000→u (k+1)≤twoBoxG (u k)):
    ∀ k,u k≤s*((11635/1000000)/s)^((2:ℕ)^k):=by
  let b:ℝ:=11635/1000000
  have hbs:b<s:=by dsimp [b];linarith [hs.1]
  have hb:0<b:=by norm_num [b]
  have hs0:0<s:=hb.trans hbs
  let q:=b/s
  have hq:0<q:=div_pos hb hs0
  have hq1:q≤1:=(div_le_one hs0).mpr hbs.le
  intro k
  change u k≤s*q^((2:ℕ)^k)
  induction k with
  | zero =>
    simp only [pow_zero,pow_one,q]
    calc
      u 0≤b:=h0
      _=s*(b/s):=by field_simp
  | succ k ih =>
    have hqp:q^((2:ℕ)^k)≤1:=by
      simpa using pow_le_pow_left₀ hq.le hq1 ((2:ℕ)^k)
    have huk:u k≤s:=ih.trans (by simpa using mul_le_mul_of_nonneg_left hqp hs0.le)
    have hG:=hstep k (huk.trans hs.2.le)
    have hU:=twoBoxG_quadratic hs hfix (hu k) huk
    have hratio:u k/s≤q^((2:ℕ)^k):=(div_le_iff₀ hs0).2 (by simpa [mul_comm] using ih)
    calc
      _≤twoBoxG (u k):=hG
      _≤s*(u k/s)^2:=hU
      _≤s*(q^((2:ℕ)^k))^2:=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hu k) hs0.le) hratio 2) hs0.le
      _=s*q^((2:ℕ)^(k+1)):=by rw [pow_succ (2:ℕ),pow_mul]

theorem wilsonTwoBoxTail_iterate (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)
    {s:ℝ}(hs:s∈Ioo (1175/100000:ℝ) (12/1000))(hfix:twoBoxG s=s)
    (h:wilsonTwoBoxAlpha N p hβ≤(23/1000:ℝ)):
    ∀ k:ℕ,wilsonTwoBoxTail N (2^k*p) hβ≤s*((11635/1000000)/s)^((2:ℕ)^k):=by
  let u:=fun k:ℕ=>wilsonTwoBoxTail N (2^k*p) hβ
  have hu:∀k,0≤u k:=fun _=>wilsonTwoBoxTail_nonneg _ _ hβ
  have h0:u 0≤11635/1000000:=by
    simpa [u] using wilsonTwoBoxTail_seed N p hβ h
  have hstep:∀k,u k≤12/1000→u (k+1)≤twoBoxG (u k):=by
    intro k hk
    have he:2^(k+1)*p=2*(2^k*p):=by rw [pow_succ];ring
    have H:=wilsonTwoBoxTail_step N (2^k*p) hβ ⟨hu k,hk⟩
    simpa only [u,he] using H
  exact twoBox_iterate_majorant hs hfix hu h0 hstep

/-- Uniform constants for the original real partition-function
defect, independent of rank, bare coupling, and starting scale. -/
theorem wilsonTwoBox_contraction_uniform :
    ∃ s c:ℝ,0<s ∧ 0<c ∧
      ∀ (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β),
      wilsonTwoBoxAlpha N p hβ≤(23/1000:ℝ)→
      ∀ k:ℕ,wilsonTwoBoxAlpha N (2^k*p) hβ≤2*s*Real.exp (-c*(2:ℝ)^k):=by
  obtain ⟨s,hs,hfix⟩:=exists_twoBoxBarrier
  let b:ℝ:=11635/1000000
  have hb:0<b:=by norm_num [b]
  have hbs:b<s:=by dsimp [b];linarith [hs.1]
  have hs0:=hb.trans hbs
  let c:=Real.log (s/b)
  have hc:0<c:=Real.log_pos ((one_lt_div hb).mpr hbs)
  refine ⟨s,c,hs0,hc,?_⟩
  intro N p _ β hβ h k
  have H:=wilsonTwoBoxTail_iterate N p hβ hs hfix h k
  have he:(b/s)^((2:ℕ)^k)=Real.exp (-c*(2:ℝ)^k):=by
    rw [show -c=Real.log (b/s) by
      dsimp [c]
      rw [←Real.log_inv,inv_div]]
    calc
      _=Real.exp ((((2:ℕ)^k:ℕ):ℝ)*Real.log (b/s)):=by
        rw [Real.exp_nat_mul,Real.exp_log (div_pos hb hs0)]
      _=_:=by congr 1;push_cast;ring
  change wilsonTwoBoxTail N (2^k*p) hβ≤s*(b/s)^((2:ℕ)^k) at H
  rw [he] at H
  exact (wilsonTwoBoxAlpha_le N (2^k*p) hβ).trans (by linarith only [H])

/-- The actual dyadic Wilson family has the paper's five-way
crossover at every fixed sequence of nonnegative couplings and
positive starting scales. This conclusion is an equivalence, not
an assertion that the entry condition holds. -/
theorem wilsonTwoBox_dyadic_five_conditions (N:ℕ)(P:ℕ→ℕ)[∀ n,NeZero (P n)]
    (β:ℕ→ℝ)(hβ:∀ n,0≤β n):
    let A:=fun n k=>wilsonTwoBoxAlpha N (2^k*P n) (hβ n)
    let B:=compactRetainedDefect A 0
    (DefectCommonEntry B retainedDefectThreshold↔DefectStrictLimsupEntry B retainedDefectThreshold) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectSubseqCrossover B retainedDefectThreshold) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectSubseqVanishing B) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectUniformVanishing B):=by
  obtain ⟨s,c,hs,hc,hTail⟩:=wilsonTwoBox_contraction_uniform
  apply actualRetainedDefect_five_conditions _ _ hc hs.le
  intro n p k hp hk h
  have H:=hTail N (2^p*P n) (hβ n) h k
  simpa only [pow_add,mul_assoc,mul_left_comm] using H

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
