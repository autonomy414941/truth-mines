module

public import TruthMines.Results.ErasureGap.MaskPrice
public import TruthMines.Core.InformationTheory.ExponentialPacking
import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Exponential penalties for uses outside the designated binary alphabets
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.ExponentialPacking

private theorem penalty_small :
    binaryPrice + 2 * exp (-6) + 8 * exp (-6)^2 ≤ exp 1.02765 := by
  have he : (400 : ℝ) ≤ exp 6 := by
    refine le_exp_of_log_le ?_
    have h := Grid.log_upper (n := 400) (d := 1) (x := 6000000000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at h
    exact h
  have hh : exp (-6) ≤ (400:ℝ)⁻¹ := by
    rw [exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  have hb : (11:ℝ)/4 ≤ binaryPrice := by
    refine le_exp_of_log_le ?_
    have h := Grid.log_upper (n := 11) (d := 4) (x := 1025793168) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at h
    linarith
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (1.02765-1.025793168))
    (show 0 ≤ binaryPrice from (exp_pos _).le)
  unfold binaryPrice at *
  rw [← exp_add,show (1.025793168:ℝ)+(1.02765-1.025793168) = 1.02765 by norm_num] at hu
  linarith [pow_le_pow_left₀ (exp_pos _).le hh 2]

variable {A B C I : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : A → I → C} {Y : B → I → C}

theorem penalty_sum (hd : Injective (output X Y)) (l r : I → C) :
    (∑ z : A × B, exp (-6 * (mistakes l r (X z.1) + mistakes l r (Y z.2)))) ≤
    exp (Fintype.card I * 1.02765) := by
  rw [exp_nat_mul]
  have hp : 0 ≤ binaryPrice := (exp_pos _).le
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) penalty_small _)
  rw [← price_sum,Fintype.sum_prod_type]
  simp only [mul_add,exp_add,← mul_sum,← sum_mul,layer_sum]
  rw [sum_mul_sum]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  have he := mul_le_mul_of_nonneg_right (count_layers hd l r u v)
    (by positivity : 0 ≤ exp (-6)^u.card * exp (-6)^v.card)
  convert he using 1
  ring

theorem penalty_log [Nonempty A] [Nonempty B] (hd : Injective (output X Y)) (l r : I → C) :
    log (Fintype.card (A × B)) ≤ Fintype.card I * 1.02765 +
      6 * (Law.uniform (A × B)).mean (fun z ↦ mistakes l r (X z.1) + mistakes l r (Y z.2)) := by
  have hh := uniform_log _ (exp_pos _) (penalty_sum hd l r)
  rw [Law.mul,log_exp] at hh
  linarith

end TruthMines.Results.ErasureGap
