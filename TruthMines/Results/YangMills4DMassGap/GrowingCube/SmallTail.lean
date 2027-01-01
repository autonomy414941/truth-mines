/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoBoxDyadicTail
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Sharp small-tail contraction of the actual dyadic Wilson boxes

The genuine three spatial doubling path and final temporal square
were already verified by the native two-box root recurrence. A
rational root certificate at the smaller input 0.0026 gives factor
72 uniformly below that point. The strong numerical rate uses an
explicit small-tail seed; it is not inferred merely from the weaker
0.023 log-defect threshold. -/

@[expose] public noncomputable section

open Set Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

/-- Exact rational three-root bound at the endpoint of the small region. -/
theorem twoBoxFactor_small_endpoint : twoBoxFactor (26/10000) ≤ (72:ℝ) := by
  let a:ℝ := 26/10000
  let b:ℝ := 5221/1000000
  let c:ℝ := 10527/1000000
  let d:ℝ := 2141/100000
  have A : twoBoxRoot a≤b := twoBoxRoot_le_of_ratio
    (by norm_num [a]) (by norm_num [b]) (by norm_num [a,b,twoBoxS,twoBoxRatio])
  have B : twoBoxRoot b≤c := twoBoxRoot_le_of_ratio
    (by norm_num [b]) (by norm_num [c]) (by norm_num [b,c,twoBoxS,twoBoxRatio])
  have C : twoBoxRoot c≤d := twoBoxRoot_le_of_ratio
    (by norm_num [c]) (by norm_num [d]) (by norm_num [c,d,twoBoxS,twoBoxRatio])
  obtain ⟨h0,h1,h2⟩ := twoBoxRoot_three_domain (y:=a) (by norm_num [a])
  have AB : twoBoxRoot (twoBoxRoot a)≤c :=
    (twoBoxRoot_strictMono.monotoneOn h1 (by norm_num [b]) A).trans B
  have ABC : twoBoxRoot (twoBoxRoot (twoBoxRoot a))≤d :=
    (twoBoxRoot_strictMono.monotoneOn h2 (by norm_num [c]) AB).trans C
  have hnon : 0≤twoBoxRoot (twoBoxRoot (twoBoxRoot a)) :=
    (twoBoxRoot_mem (twoBoxS_nonneg h2.1) (twoBoxS_small h2)).1
  have H : twoBoxG a≤d^2:=pow_le_pow_left₀ hnon ABC 2
  rw [twoBoxG_eq_factor] at H
  have hh : d^2 ≤ a^2*72 := by norm_num [a,d]
  exact le_of_mul_le_mul_left (H.trans hh) (by norm_num [a])

/-- Exact bound for the actual normalized scalar recurrence on its smaller
subregion. -/
theorem twoBoxG_small_le {y : ℝ} (hy : y∈Icc (0:ℝ) (26/10000)) :
    twoBoxG y ≤ 72*y^2 := by
  have he : y∈Icc (0:ℝ) (12/1000) := ⟨hy.1,hy.2.trans (by norm_num)⟩
  have hF := (twoBoxFactor_strictMono.monotoneOn he
    (by norm_num : (26/10000:ℝ)∈Icc 0 (12/1000)) hy.2).trans twoBoxFactor_small_endpoint
  rw [twoBoxG_eq_factor,mul_comm 72]
  exact mul_le_mul_of_nonneg_left hF (sq_nonneg _)

/-- The true small excited tail at spatial side 2p contracts quadratically
when the spatial side and the time period both double. -/
theorem wilsonTwoBoxTail_small_step (N p : ℕ) [NeZero p] {β : ℝ} (hβ : 0≤β)
    (h : wilsonTwoBoxTail N p hβ ≤ (26/10000:ℝ)) :
    wilsonTwoBoxTail N (2*p) hβ ≤ 72*(wilsonTwoBoxTail N p hβ)^2 := by
  have h0:=wilsonTwoBoxTail_nonneg N p hβ
  exact (wilsonTwoBoxTail_step N p hβ ⟨h0,h.trans (by norm_num)⟩).trans
    (twoBoxG_small_le ⟨h0,h⟩)

/-- The true rounded exponential comparison at the first enlarged box
in the strong-rate proof. -/
theorem smallTail_seed_exp : (72*(2562/1000000):ℝ) ≤ Real.exp (-(169/200)*2) := by
  let x : ℝ := 169/200
  have h := Real.exp_bound' (show 0≤x by norm_num [x]) (show x≤1 by norm_num [x])
    (n := 12) (by norm_num)
  have hh : Real.exp x ≤ (232802/100000:ℝ) := by
    norm_num [x,Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have hsq := pow_le_pow_left₀ (Real.exp_pos x).le hh 2
  change (72*(2562/1000000):ℝ) ≤ Real.exp (-x*2)
  rw [show -x*2=-(x+x) by ring,Real.exp_neg,Real.exp_add,← pow_two,← one_div]
  apply (le_div_iff₀ (pow_pos (Real.exp_pos x) _)).mpr
  exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (by norm_num)

/-- Once the actual tail at the first enlarged cube is at most 0.002562,
the sharp dyadic envelope holds at every further cube. -/
theorem wilsonTwoBoxTail_strong_iterate (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0≤β)
    (hseed : wilsonTwoBoxTail N (2*L) hβ ≤ (2562/1000000:ℝ)) :
    ∀ k:ℕ, wilsonTwoBoxTail N (2^(k+1)*L) hβ ≤ (1/72:ℝ)*
      Real.exp (-(169/200)*(2:ℝ)^(k+1)) := by
  let q (k:ℕ) := wilsonTwoBoxTail N (2^(k+1)*L) hβ
  have q0 (k:ℕ) : 0≤q k := wilsonTwoBoxTail_nonneg N _ hβ
  have hq0 : q 0 ≤ (2562/1000000:ℝ) := by simpa [q] using hseed
  have hstep (k:ℕ) (hk:q k≤(26/10000:ℝ)) : q (k+1)≤72*(q k)^2 := by
    have he : 2^(k+1+1)*L=2*(2^(k+1)*L) := by rw [pow_succ]; ring
    simpa only [q,he] using wilsonTwoBoxTail_small_step N (2^(k+1)*L) hβ hk
  have hmain (k:ℕ) : q k≤(2562/1000000:ℝ) ∧
      72*q k≤Real.exp (-(169/200)*(2:ℝ)^(k+1)) := by
    induction k with
    | zero =>
      refine ⟨hq0,?_⟩
      simpa only [zero_add,pow_one] using
        (mul_le_mul_of_nonneg_left hq0 (by norm_num : (0:ℝ)≤72)).trans smallTail_seed_exp
    | succ k ih =>
      have h := hstep k (ih.1.trans (by norm_num))
      have hm : 72*(q k)^2≤q k := by
        have hq:72*q k≤1:=by linarith [ih.1]
        nlinarith only [mul_le_mul_of_nonneg_right hq (q0 k)]
      refine ⟨h.trans (hm.trans ih.1),?_⟩
      calc
        _≤(72*q k)^2:=by nlinarith only [h]
        _≤(Real.exp (-(169/200)*(2:ℝ)^(k+1)))^2:=
          pow_le_pow_left₀ (by positivity [q0 k]) ih.2 _
        _=_:=by rw [pow_two,←Real.exp_add,pow_succ]; congr 1;ring
  intro k
  nlinarith only [(hmain k).2]

/-- An initial tail in the 0.0026 recurrence region is more than
sufficient to enter the first-box seed required by the strong envelope. -/
theorem first_enlarged_seed_of_small (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0≤β)
    (hsmall : wilsonTwoBoxTail N L hβ ≤ (26/10000:ℝ)) :
    wilsonTwoBoxTail N (2*L) hβ ≤ (2562/1000000:ℝ) :=
  (wilsonTwoBoxTail_small_step N L hβ hsmall).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wilsonTwoBoxTail_nonneg N L hβ)
      hsmall 2) (by norm_num : (0:ℝ)≤72)).trans (by norm_num))

end TruthMines.Results.YangMills4DMassGap.GrowingCube
