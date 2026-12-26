module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The concentrating shear profile and its first derivatives -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

/-- A smooth shear pulse concentrates near `-v = x^4`.
At x = 0 the shear vanishes identically. -/
def κ : ℝ := 1/10000

def denom (p : Event) := p.2.1.1 ^ 4 + (-p.1)
def w (p : Event) := κ * p.2.1.1 * (-p.1) / denom p
def wv (p : Event) := -κ * p.2.1.1 ^ 5 / denom p ^ 2
def wx (p : Event) := κ * (-p.1) * (-p.1 - 3*p.2.1.1^4) / denom p ^ 2

def envelope (v : ℝ) := 1 + (-v) ^ (-3/4 : ℝ)

variable {p : Event}

lemma κpos : 0 < κ := by norm_num [κ]
lemma κle : κ ≤ 1 := by norm_num [κ]

lemma dpos (hp : p ∈ slab) : 0 < denom p :=
  add_pos_of_nonneg_of_pos (by positivity) (neg_pos.mpr hp.1.2)

lemma w_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ w p := by
  unfold w
  have hd : denom p ≠ 0 := (dpos hp).ne'
  unfold denom at *
  fun_prop (disch := assumption)

lemma wv_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ wv p := by
  unfold wv
  have hd : denom p ^ 2 ≠ 0 := pow_ne_zero 2 (dpos hp).ne'
  unfold denom at *
  fun_prop (disch := assumption)

lemma wx_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ wx p := by
  unfold wx
  have hd : denom p ^ 2 ≠ 0 := pow_ne_zero 2 (dpos hp).ne'
  unfold denom at *
  fun_prop (disch := assumption)

lemma w_diff (hp : p ∈ slab) (X : Event) :
    fderiv ℝ w p X = wv p * X.1 + wx p * X.2.1.1 := by
  have hd := dpos hp
  have e : (fun q => w q * denom q) =ᶠ[𝓝 p]
      fun q => κ * q.2.1.1 * (-q.1) := by
    have hc : Continuous denom := by unfold denom; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hd)] with q hq
    exact div_mul_cancel₀ _ (ne_of_gt hq)
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have hx := h.snd.fst.fst
  have hv := h.fst.neg
  have h1 := ((w_smooth hp).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((hx.pow 4).fun_add hv)
  have h2 := ((hasFDerivAt_const (𝕜 := ℝ) κ p).fun_mul hx).fun_mul hv
  have hh := DFunLike.congr_fun
    (h1.fderiv.symm.trans ((e.fderiv_eq (𝕜 := ℝ)).trans h2.fderiv)) X
  simp [w,denom] at hh
  unfold wv wx
  unfold denom at hd ⊢
  field_simp at hh ⊢
  linarith only [hh]

lemma w_small (hp : p ∈ slab) : |w p| ≤ κ := by
  have hx : |p.2.1.1| ≤ 1 := (norm_fst_le p.2.1).trans (disc_iff.mp hp.2.1)
  have hv := neg_pos.mpr hp.1.2
  rw [w,abs_div,abs_of_pos (dpos hp),abs_mul,abs_mul,abs_of_pos κpos,abs_of_pos hv]
  rw [div_le_iff₀ (dpos hp)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx κpos.le |>.trans_eq (mul_one _))
    (le_add_of_nonneg_left (by positivity)) hv.le κpos.le

lemma wx_small (hp : p ∈ slab) : |wx p| ≤ 1 := by
  have hd := dpos hp
  have hv := neg_pos.mpr hp.1.2
  have ha : |-p.1 - 3*p.2.1.1^4| ≤ 3 * denom p := by
    rw [abs_le,denom]
    constructor <;> linarith [show 0 ≤ p.2.1.1 ^ 4 by positivity]
  rw [wx,abs_div,abs_of_pos (sq_pos_of_pos hd),abs_mul,abs_mul,abs_of_pos κpos,abs_of_pos hv]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul (mul_le_mul_of_nonneg_left
    (show -p.1 ≤ denom p from le_add_of_nonneg_left (by positivity)) κpos.le) ha
    (abs_nonneg _) (mul_nonneg κpos.le hd.le)
  exact h.trans (by unfold κ; nlinarith only [sq_nonneg (denom p)])

lemma envelope_le {v : ℝ} (hv : v ∈ Ico (-1 : ℝ) 0) : 1 ≤ envelope v :=
  le_add_of_nonneg_right (Real.rpow_nonneg (neg_nonneg.mpr hv.2.le) _)

lemma envelope_cont : ContinuousOn envelope (Ico (-1 : ℝ) 0) :=
  fun _ hv => (continuousAt_const.add (continuousAt_id.neg.rpow_const
    (Or.inl (neg_pos.mpr hv.2).ne'))).continuousWithinAt

lemma envelope_integrable : IntegrableOn envelope (Ico (-1 : ℝ) 0) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (r := (-3/4:ℝ))
    (a := 1) (b := 0) (by norm_num)
  have ht := (IntervalIntegrable.iff_comp_neg (by simp)).mp hi
  rw [neg_zero] at ht
  exact (integrableOn_const (C := (1:ℝ)) (by simp)).add
    ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num) (by simp) (by simp)).mp ht)




lemma wv_abs (hp : p ∈ slab) : |wv p| = κ * |p.2.1.1|^5 / denom p ^ 2 := by
  rw [wv,abs_div,abs_mul,abs_neg,abs_of_pos κpos,abs_pow,
    abs_of_pos (sq_pos_of_pos (dpos hp))]

lemma wv_bound (hp : p ∈ slab) : |wv p| ≤ envelope p.1 := by
  have hd := dpos hp
  have hv := neg_pos.mpr hp.1.2
  have h4 : |p.2.1.1| ^ 4 ≤ denom p := by
    rw [Even.pow_abs (by decide : Even 4)]
    exact le_add_of_nonneg_right hv.le
  have hs : -p.1 ≤ denom p := le_add_of_nonneg_left (by positivity)
  rw [wv_abs hp]
  have hx : |p.2.1.1| ^ 5 ≤ denom p ^ (5/4 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_
    rw [← Real.rpow_mul_natCast hd.le,show (5/4:ℝ) * ↑(4 : ℕ) = ↑(5:ℕ) by norm_num,
      Real.rpow_natCast,← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h4 _
  calc
    _ ≤ denom p ^ (5/4 : ℝ) / denom p ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (mul_le_of_le_one_left (by positivity) κle).trans hx
    _ = denom p ^ (-3/4 : ℝ) := by
      rw [show (-3/4:ℝ) = (5/4:ℝ) - ↑(2:ℕ) by norm_num, Real.rpow_sub hd,
        Real.rpow_natCast]
    _ ≤ (-p.1) ^ (-3/4 : ℝ) := Real.rpow_le_rpow_of_nonpos hv hs (by norm_num)
    _ ≤ envelope p.1 := le_add_of_nonneg_left zero_le_one

/-- Unlike the common envelope, this bound is uniform in v along
each generator, including the exceptional generator x = 0. -/
lemma ray_bound (hp : p ∈ slab) :
    |wv p| ≤ κ * |p.2.1.1|^5 / (p.2.1.1^4)^2 := by
  rw [wv_abs hp]
  by_cases hx : p.2.1.1 = 0
  · simp [hx]
  have hd : p.2.1.1^4 ≤ denom p := le_add_of_nonneg_right (neg_pos.mpr hp.1.2).le
  have hκ := κpos
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hd 2)

end Concentration

end TruthMines.Results.WeakNullPatchEnergy

