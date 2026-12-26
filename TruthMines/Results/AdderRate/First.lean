module

public import TruthMines.Results.AdderRate.Comparison
public import TruthMines.Results.AdderRate.Scores

/-!
# The biased partition estimate
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data Poly

def initialT : ℝ := -log (1-0.11)
def initialW : ℝ := 0.356199960
def initialV : ℝ := 0.967651779

theorem initialW_nonneg : 0 ≤ initialW := by norm_num [initialW]

private theorem biased_start :
    biased.t 0 = initialT ∧ biased.w.val 0 = initialW ∧ biased.V.val 0 = initialV := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Path.t, initialT, Path.p, biased, val_add, val_mul, val_frac, val_X]
  · norm_num [initialW, biased, Poly.val, Coeff.value]
  · norm_num [initialV, biased, Poly.val, Coeff.value]

private theorem biased_end :
    biased.p.val 1 = 0.565 ∧ biased.w.val 1 = 0 ∧ biased.V.val 1 = 0.625938531 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Path.p, biased, val_add, val_mul, val_frac, val_X]
  · norm_num [biased, Poly.val, Coeff.value]
  · norm_num [biased, Poly.val, Coeff.value]

private theorem terminal_count : log (2+exp (biased.t 1)) ≤ biased.rate 1 := by
  obtain ⟨hp,_,hv⟩ := biased_end
  have he : 2+exp (biased.t 1) = 2*(1-0.065)*exp (biased.t 1) := by
    rw [Path.t, hp, exp_neg, exp_log (by norm_num)]
    norm_num
  rw [he, log_mul (by norm_num) (exp_pos _).ne', log_exp, Path.rate, hv,
    log_mul (by norm_num) (by norm_num)]
  have hl := log_upper (x := 0.065) (by norm_num) (by norm_num)
  unfold lowLog at hl
  linarith only [hl,log_two_lt_d9]

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  {X : A → I → Letter 0} {Y : B → I → Letter 0}

theorem partition_no_field (b : I → ℝ) (t : ℝ) :
    partitionSum X Y b t 0 = ∑ z, exp (t*centers X Y z) := by
  simp [partitionSum, tilted]

theorem partition_zero (t w : ℝ) :
    partitionSum X Y (fun _ ↦ 0) t w = ∑ z, exp (t*centers X Y z) := by
  simp [partitionSum, tilted, fields, field]

private theorem packing (hd : Decodes X Y) (b : I → ℝ) (t : ℝ) :
    partitionSum X Y b t 0 ≤ (2+exp t)^Fintype.card I := by
  rw [partition_no_field]
  have h : ∑ j : Output 0, exp (t*center j) ≤ 2+exp t := by
    change ∑ j : Fin 3, exp (t*center (m:=0) j) ≤ _
    rw [Fin.sum_univ_three]
    norm_num [center,point,mid,Fin.ext_iff]
    linarith
  simp only [centers, mul_sum]
  exact pack_exp _ hd.inj (fun j ↦ t*center j) h

variable [Nonempty A] [Nonempty B]

private theorem terminal (hd : Decodes X Y) (b : I → ℝ) :
    log (partitionSum X Y b (biased.t 1) (biased.w.val 1)) ≤
      Fintype.card I * biased.rate 1 := by
  rw [biased_end.2.1]
  refine (log_le_log (partition_pos ..) (packing hd b _)).trans ?_
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left terminal_count (by positivity)

/-- The biased path gives an estimate uniform in all real fields, for use
on the reflected code of every nonempty rectangle of the second path. -/
theorem first_estimate (hd : Decodes X Y) (b : I → ℝ) :
    log (partitionSum X Y b initialT initialW) ≤ Fintype.card I * (initialV+initialT) := by
  have h := propagate X Y b hd biased_regular (fun _ ↦ biased_line) (terminal hd b)
  obtain ⟨ht,hw,hv⟩ := biased_start
  rwa [Path.rate,ht,hw,hv] at h

end TruthMines.Results.AdderRate
