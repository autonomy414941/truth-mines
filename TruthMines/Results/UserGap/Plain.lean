module

public import TruthMines.Results.UserGap.Codes

/-!
# An upper bound with negative slope in the tilted excess of constant columns
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {h n : ℕ} {R : Fin h → Type} [∀ i, Fintype (R i)] (X : Books R n)

private def test (t : ℝ) (s : Word h) (z : Messages R) :=
  (∑ j, score (readout (orient X s) z j)) - t*dev X z

omit [∀ i, Fintype (R i)] in
private theorem mean_test (t : ℝ) (z : Messages R) :
    (orientations h).mean (fun s ↦ test X t s z) =
      -(n * benchmark h)+(gain h-t)*dev X z := by
  simp only [test,readout,column_orient,Law.sub,Law.const,Law.sum_mean,orientation_mean,
    sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold dev constants
  ring

private theorem budget (hd : Decodes X) (t : ℝ) (s : Word h) :
    ∑ z, tilt X t z * exp (test X t s z) ≤ 1 := by
  have he (z) : tilt X t z * exp (test X t s z) =
      exp (∑ j, score (readout (orient X s) z j)) := by
    rw [tilt,test,← exp_add,add_sub_cancel]
  have hc : ∑ k : Count h, exp (score k) ≤ 1 := by
    simp only [score,exp_log (bin_pos _ (by norm_num : (0:ℝ)<1/2) (by norm_num)),sum_bin,
      le_refl]
  rw [sum_congr rfl fun z _ ↦ he z]
  simpa only [one_pow] using pack_exp _ (hd.orient s).inj score hc

def excess (t : ℝ) := ∑ z, tilt X t z * dev X z

variable [∀ i, Nonempty (R i)]

theorem plain (hd : Decodes X) (t : ℝ) :
    partition X t * (log (partition X t) - n*benchmark h) ≤
      -(gain h-t)*excess X t := by
  obtain ⟨s,hs⟩ := exists_above (orientations h) (fun s ↦ ∑ z, tilt X t z * test X t s z)
  have he := hs.trans (weighted_log (tilt X t) (test X t s)
    (fun _ ↦ (exp_pos _).le) (partition_pos X t) zero_lt_one (budget X hd t s))
  simp only [Law.sum_mean,Law.mul,mean_test,log_one,mul_add,sum_add_distrib,← sum_mul] at he
  have ht : ∑ z, tilt X t z * ((gain h-t)*dev X z) = (gain h-t)*excess X t := by
    rw [excess,mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm ..
  rw [ht] at he
  unfold partition
  linarith

end TruthMines.Results.UserGap
