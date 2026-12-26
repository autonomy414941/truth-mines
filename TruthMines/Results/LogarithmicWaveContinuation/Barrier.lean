/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Statement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation

/-- Elementary second derivative test in the direction needed at upper contact. -/
private theorem upper_jet {f g : ℝ → ℝ} {d s : ℝ} (hs : IsLocalMax f s)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d s) : g s = 0 ∧ d ≤ 0 := by
  have h := hs.hasDerivAt_eq_zero (hf s)
  refine ⟨h, ?_⟩
  by_contra! hd
  have hp := (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)).eventually
    (lt_mem_nhds hd)
  have hm : ∀ᶠ t in 𝓝[>] s, f t ≤ f s := Filter.Eventually.filter_mono
    nhdsWithin_le_nhds hs
  obtain ⟨b,hb,hI⟩ := (nhdsGT_basis s).mem_iff.mp (hp.and hm)
  obtain ⟨t,hst,htb⟩ := exists_between hb
  have hft : f t ≤ f s := (hI (show t ∈ Ioo s b from ⟨hst,htb⟩)).2
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨x,⟨hx,hxt⟩,he⟩ := exists_hasDerivAt_eq_slope f g hst hc.continuousOn
    (fun y _ => hf y)
  have hpos : 0 < slope g s x := (hI (show x ∈ Ioo s b from ⟨hx,hxt.trans htb⟩)).1
  rw [slope_def_field, h, sub_zero, he] at hpos
  exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft) (sub_nonneg.mpr hst.le))
    (sub_nonneg.mpr hx.le))

def phase (A s l t : ℝ) : ℝ := l * exp (A*(s-t))

def cap (A s l t : ℝ) : ℝ := exp (-exp (phase A s l t))

private theorem phase_deriv (A s l t : ℝ) :
    HasDerivAt (phase A s l) (-A * phase A s l t) t := by
  have h := ((((hasDerivAt_id' t).const_sub s).const_mul A).exp).const_mul l
  convert h using 1 <;> try rfl
  unfold phase
  ring

private theorem cap_deriv (A s l t : ℝ) :
    HasDerivAt (cap A s l) (A * cap A s l t * (exp (phase A s l t) * phase A s l t)) t := by
  have h := ((phase_deriv A s l t).exp.neg).exp
  convert h using 1 <;> try rfl
  simp only [cap, Pi.neg_apply]
  ring

theorem contact_jet {H D : ℝ → ℝ} {A s l R J : ℝ}
    (hd : ∀ t, HasDerivAt H (D t) t) (hj : HasDerivAt D J s)
    (hs : s ∈ Ioo 0 R) (he : H s = exp (-exp l))
    (hc : ∀ t ∈ Icc 0 R, H t ≤ cap A s l t) :
    D s = A * H s * (exp l * l) ∧
    J ≤ A^2 * H s * ((exp l * l)^2 - exp l * l^2 - exp l * l) := by
  have hp : phase A s l s = l := by simp [phase]
  have hb : cap A s l s = H s := by rw [cap, hp, he]
  have hm : IsLocalMax (fun t => H t - cap A s l t) s := by
    apply IsMaxOn.isLocalMax _ (Icc_mem_nhds hs.1 hs.2)
    intro t ht
    dsimp
    rw [hb, sub_self]
    exact sub_nonpos.mpr (hc t ht)
  have h2 := ((cap_deriv A s l s).const_mul A).fun_mul
    ((phase_deriv A s l s).exp.fun_mul (phase_deriv A s l s))
  obtain ⟨e,p⟩ := upper_jet hm (fun t => (hd t).fun_sub (cap_deriv A s l t)) (hj.fun_sub h2)
  rw [hp,hb] at e p
  exact ⟨sub_eq_zero.mp e, by linear_combination p⟩


theorem log_large {h : ℝ} (hh : 16 ≤ h) : 1 ≤ log h := by
  rw [le_log_iff_exp_le (by linarith)]
  have ht : exp (1/2) ≤ 2 := by
    convert exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      using 1
    norm_num
  rw [show (1:ℝ) = 1/2+1/2 by norm_num, exp_add]
  nlinarith [exp_pos (1/2)]

/-- Minimize the rescaled double logarithm on a compact positive superlevel
set. The superlevel is chosen so that all omitted points satisfy the same bound. -/
theorem contact {H : ℝ → ℝ} {a A R : ℝ}
    (hc : Continuous H) (hz : H 0 = 0)
    (hb : ∀ t ∈ Icc 0 R, H t ≤ exp (-16))
    (ha : a ∈ Ioo 0 R) (hp : 0 < H a) (hA : 1 ≤ A)
    (he : log (-log (H a)) < A*(R-a)) :
    ∃ s ∈ Ioo 0 R, ∃ l : ℝ, 16 ≤ exp l ∧ 1 ≤ l ∧ H s = exp (-exp l) ∧
      ∀ t ∈ Icc 0 R, H t ≤ cap A s l t := by
  let f (t : ℝ) := exp (A*t) * log (-log (H t))
  let c := exp (-exp (f a))
  let S := Icc 0 R ∩ {t | c ≤ H t}
  have logH (t : ℝ) (ht : t ∈ Icc 0 R) (htp : 0 < H t) : 16 ≤ -log (H t) :=
    le_neg.mpr ((log_le_iff_le_exp htp).mpr (hb t ht))
  have hAa : 0 ≤ A := by linarith
  have hla := log_large (logH a (Ioo_subset_Icc_self ha) hp)
  have hfa : log (-log (H a)) ≤ f a :=
    le_mul_of_one_le_left (by linarith) (one_le_exp (mul_nonneg hAa ha.1.le))
  have haS : a ∈ S := by
    refine ⟨Ioo_subset_Icc_self ha, ?_⟩
    change exp (-exp (f a)) ≤ H a
    rw [← le_log_iff_exp_le hp, neg_le]
    exact (log_le_iff_le_exp (by linarith [logH a (Ioo_subset_Icc_self ha) hp])).mp hfa
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  have hpos (t : ℝ) (ht : t ∈ S) : 0 < H t := lt_of_lt_of_le (exp_pos _) ht.2
  have hneg (t : ℝ) (ht : t ∈ S) : 16 ≤ -log (H t) := logH t ht.1 (hpos t ht)
  have hcon : ContinuousOn f S :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hc.continuousOn.log (fun t ht => (hpos t ht).ne')).neg.log
        fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) (hneg t ht)))
  obtain ⟨s,hs,hmin⟩ := hS.exists_isMinOn ⟨a,haS⟩ hcon
  have hsa : f s ≤ f a := hmin haS
  let l := log (-log (H s))
  have hs0 : 0 < s := hs.1.1.lt_of_ne (by
    intro h
    have := hpos s hs
    rw [← h, hz] at this
    exact lt_irrefl _ this)
  have hl : 1 ≤ l := log_large (hneg s hs)
  have hsr : s < R := by
    refine hs.1.2.lt_of_ne ?_
    rintro rfl
    have h1 : exp (A*s) ≤ f s := le_mul_of_one_le_right (exp_pos _).le hl
    have h2 : log (-log (H a)) < exp (A*(s-a)) := by linarith [add_one_le_exp (A*(s-a))]
    have h3 := mul_lt_mul_of_pos_left h2 (exp_pos (A*a))
    rw [← exp_add, show A*a + A*(s-a) = A*s by ring] at h3
    exact (h1.trans hsa).not_gt h3
  have hel : exp l = -log (H s) := exp_log (by linarith [hneg s hs])
  refine ⟨s,⟨hs0,hsr⟩,l,by rw [hel]; exact hneg s hs,hl,?_,?_⟩
  · rw [hel, neg_neg, exp_log (hpos s hs)]
  intro t ht
  have hph : phase A s l t * exp (A*t) = f s := by
    rw [phase, mul_assoc, ← exp_add, show A*(s-t)+A*t = A*s by ring, mul_comm]
  by_cases h : c ≤ H t
  · have htS : t ∈ S := ⟨ht,h⟩
    have hle : phase A s l t ≤ log (-log (H t)) := by
      apply le_of_mul_le_mul_right _ (exp_pos (A*t))
      rw [hph, mul_comm (log _)]
      exact hmin htS
    rw [cap, ← log_le_iff_le_exp (hpos t htS), le_neg]
    exact (le_log_iff_exp_le (by linarith [hneg t htS])).mp hle
  · apply (le_of_not_ge h).trans
    rw [cap]
    exact exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr
      ((le_mul_of_one_le_right
        (show 0 ≤ phase A s l t from mul_nonneg (by linarith : 0 ≤ l) (exp_pos _).le)
        (one_le_exp (mul_nonneg hAa ht.1))).trans (hph.le.trans hsa))))

end TruthMines.Results.LogarithmicWaveContinuation
