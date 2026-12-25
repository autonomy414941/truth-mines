module

public import TruthMines.Results.IsingGap.GradientMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant coefficient of a difference is close to the slow-mode
moment times the gap. We first use flat weights to bound the moment error,
then use the same coefficient for all the translated weights. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def leading (f : Obs V) (i : V) := coeff (diff i f) ∅

def err (J : Bonds V) (f : Obs V) (i : V) : Obs V :=
  variance J i * diff i f - leading f i • (1 : Obs V)

variable [Nonempty V] {J : Bonds V} {f : Obs V} {e : ℝ} {W : Weight V}

theorem Slow.error_bound (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (hW : Controlled J W) (i : V) :
    mass W (err J f i) ≤ 1 / 10 * scaledMax f (site J f e) W * site J f e i := by
  have hw := hf.site_pos hJ he
  have hk := scaledMax_nonneg f hw hW
  have hb := square_multiplier hJ hW i (diff i f)
  rw [err, variance, sub_mul, one_mul, sub_right_comm]
  refine (mass_sub hW.nonneg _ _).trans ?_
  unfold leading
  linarith [hf.gradient_tail hJ h he hW i, mass_tail hW.nonneg (diff i f),
    scaledMax_bound f hw W i, mul_nonneg hk (hw i).le]

omit [Nonempty V] in
private theorem flat_bound (J : Bonds V) (g : Obs V) :
    |pairing J 1 g| ≤ pairing J 1 1 * mass (fun _ => 1) g := by
  rw [pairing, pairing, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro x _
  simp only [Pi.one_apply, mul_one, abs_mul, abs_of_pos (gibbs_pos J x)]
  exact mul_le_mul_of_nonneg_left (mass_flat _ x) (gibbs_pos J x).le

theorem Slow.flat_error (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (i : V) :
    |gap J * signal J f i - leading f i * pairing J 1 1| ≤
      pairing J 1 1 * (1 / 10 * scaledMax f (site J f e) (fun _ => 1) * site J f e i) := by
  have hh := flat_bound J (err J f i)
  rw [err, pair_sub, pair_scale, hf.signal_identity hJ] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hf.error_bound hJ h he (flat_controlled h) i) (pairing_nonneg _ _))


omit [Nonempty V] in
theorem partition_pos (J : Bonds V) : 0 < pairing J 1 1 :=
  pairing_pos J (one_ne_zero : (1 : Obs V) ≠ 0)

private theorem flat_max (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) :
    pairing J 1 1 * scaledMax f (site J f e) (fun _ => 1) ≤ 2 := by
  let K := scaledMax f (site J f e) (fun _ => 1)
  obtain ⟨i, hi⟩ := scaledMax_attained f (site J f e) (fun _ => 1)
  have hw := hf.site_pos hJ he i
  have hc := flat_controlled h
  have hh := hf.flat_error hJ h he i
  have ht := hf.gradient_tail hJ h he hc i
  have hb := mass_le_coeff_tail hc.nonneg rfl (diff i f)
  have hv := hf.signal_nonneg hJ i
  have hm := mul_le_mul_of_nonneg_right (gap_le_one hJ) hv
  have ha := mul_nonneg (gap_pos hJ).le hv
  have hs : signal J f i ≤ site J f e i := le_add_of_nonneg_right he.le
  have hp := partition_pos J
  have hc' : |leading f i| * pairing J 1 1 ≤ site J f e i +
      pairing J 1 1 * (1 / 10 * K * site J f e i) := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    apply abs_le.mpr
    change |_ - _| ≤ _ * (1 / 10 * K * _) at hh
    constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]
  have hi' : K * site J f e i = mass (fun _ => 1) (diff i f) := (eq_div_iff hw.ne').mp hi
  change _ ≤ 1 / 12 * K * _ at ht
  change _ ≤ |leading f i| + _ at hb
  apply (mul_le_mul_iff_left₀ hw).mp
  change pairing J 1 1 * K * _ ≤ _
  linarith [mul_le_mul_of_nonneg_right hb hp.le, mul_le_mul_of_nonneg_right ht hp.le,
    congrArg (fun z => z * pairing J 1 1) hi']

theorem Slow.leading_error (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (i : V) :
    |gap J * signal J f i - leading f i * pairing J 1 1| ≤ site J f e i / 5 := by
  refine (hf.flat_error hJ h he i).trans ?_
  linarith [mul_le_mul_of_nonneg_right (flat_max hf hJ h he) (hf.site_pos hJ he i).le]

theorem Slow.uniform_error (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (hW : Controlled J W) (h0 : W ∅ = 1) (i : V) :
    pairing J 1 1 * mass W (err J f i) ≤ site J f e i / 5 := by
  obtain ⟨j, hj⟩ := scaledMax_attained f (site J f e) W
  have hw := hf.site_pos hJ he j
  have hp := partition_pos J
  have hm : pairing J 1 1 * scaledMax f (site J f e) W ≤ 2 := by
    have hh := hf.leading_error hJ h he j
    have ht := hf.gradient_tail hJ h he hW j
    have hb := mass_le_coeff_tail hW.nonneg h0 (diff j f)
    have hv := hf.signal_nonneg hJ j
    have ha := mul_nonneg (gap_pos hJ).le hv
    have hs : signal J f j ≤ site J f e j := le_add_of_nonneg_right he.le
    have hc : |leading f j| * pairing J 1 1 ≤ 6 / 5 * site J f e j := by
      rw [← abs_of_pos hp, ← abs_mul]
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2,
        mul_le_mul_of_nonneg_right (gap_le_one hJ) hv]
    change _ ≤ |leading f j| + _ at hb
    apply (mul_le_mul_iff_left₀ hw).mp
    linarith [mul_le_mul_of_nonneg_right hb hp.le, mul_le_mul_of_nonneg_right ht hp.le,
      congrArg (fun z => z * pairing J 1 1) ((eq_div_iff hw.ne').mp hj)]
  refine (mul_le_mul_of_nonneg_left (hf.error_bound hJ h he hW i) hp.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right hm (hf.site_pos hJ he i).le]

end TruthMines.Results.IsingGap
