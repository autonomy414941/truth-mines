module

public import TruthMines.Results.IsingGap.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Heat-bath resampling preserves increasing observables. The argument
uses the two-point product rule and nonnegative bond strengths. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bias_increment {J : Bonds V} (hJ : Ferromagnetic J) (i j : V) (x : State V) :
    0 ≤ diff i (bias J j) x ∧ diff i (bias J j) x ≤ 2 * strength J j i := by
  have hs := hJ.strength_nonneg j i
  have hb : |bias J j x * bias J j (flipAt i x)| < 1 := by
    rw [abs_mul]
    simpa using mul_lt_mul_of_nonneg_of_pos (bias_abs J j x)
      (bias_abs J j (flipAt i x)).le (abs_nonneg _) zero_lt_one
  rw [diff_bias, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, refl]
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  have hm : 0 ≤ 1 - bias J j x * bias J j (flipAt i x) := by linarith
  refine ⟨mul_nonneg (by positivity) hm, ?_⟩
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul (div_le_self hs (by linarith [sq_nonneg (strength J j i)]))
    (by linarith) hm hs

omit [Fintype V] in
private theorem combination {f : Obs V} (hf : ∀ x, 0 ≤ f x) (k : V) (x : State V)
    {a : ℝ} (ha : |a| ≤ 1) : 0 ≤ avg k f x + a * diff k f x := by
  have hh : |a * spin k x| ≤ 1 := by simpa [abs_mul] using ha
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  rw [avg, diff_apply]
  linarith [mul_nonneg (show 0 ≤ 1 + a * spin k x by linarith) (hf x),
    mul_nonneg (show 0 ≤ 1 - a * spin k x by linarith) (hf (flipAt k x))]

theorem update_increasing {J : Bonds V} (hJ : Ferromagnetic J) (k : V)
    {f : Obs V} (hf : Increasing f) : Increasing (update J k f) := by
  intro i x
  by_cases he : i = k
  · subst k
    simp [diff_apply, update_flip hJ]
  have h : diff i (update J k f) =
      avg k (diff i f) + (avg i (bias J k) * diff k (diff i f) +
      diff i (bias J k) * avg i (diff k f)) := by
    have hu : diff i (avg k f) = avg k (diff i f) := by
      ext y
      simp only [avg, diff_apply, spin_other (Ne.symm he), flip_comm k i]
      ring
    have hd : diff i (update J k f) = diff i (avg k f) + diff i (bias J k * diff k f) := by
      ext y
      simp only [diff_apply, Pi.add_apply, update]
      ring
    rw [hd, hu, diff_product, diff_diff]
  rw [h, Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, ← add_assoc]
  apply add_nonneg
  · apply combination (hf i)
    unfold avg
    apply abs_le.mpr
    constructor <;> linarith [(abs_lt.mp (bias_abs J k x)).1, (abs_lt.mp (bias_abs J k x)).2,
      (abs_lt.mp (bias_abs J k (flipAt i x))).1, (abs_lt.mp (bias_abs J k (flipAt i x))).2]
  · exact mul_nonneg (bias_increment hJ i k x).1
      (div_nonneg (add_nonneg (hf _ _) (hf _ _)) (by norm_num))

theorem generator_odd (J : Bonds V) {f : Obs V} (hf : Antisymmetric f) :
    Antisymmetric (generator J f) := by
  intro x
  unfold Antisymmetric at hf
  simp only [generator, Finset.sum_apply, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [residual_apply, residual_apply, diff_apply, diff_apply, spin_rev, bias_rev,
    ← rev_flip, hf, hf]
  ring

end TruthMines.Results.IsingGap
