/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Insertion

/-!
# The cost of a long insertion
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

namespace Family
variable (p : Family z k d t)
include p

lemma classical (hi : 1 ≤ i) : 1/2 ≤ v z t i ∧ v z t i ≤ 50001/100000 := by
  have r : Root z (2^(z+1)-1000*z-1) d t := ⟨p.toScale,Length.family p.large,p.root⟩
  have h := r.basic_bounds hi
  exact ⟨h.1,by linarith only [h,p.kd,p.pos]⟩

lemma classical_bounds (i : ℕ) : 1/2 ≤ v z t i ∧ v z t i ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with hi|hi
  · rw [hi,v_zero]; norm_num
  have h := p.classical hi
  exact ⟨h.1,by linarith⟩

lemma square_bound (m : ℕ) :
    solve z t (v z t) m ≤ 2 + m*(2501/10000:ℝ) := by
  have hh (i : ℕ) (hi : i ∈ Icc 1 m) :
      v z t i * v z t (m-i) ≤ 2501/10000 + if i=m then 1 else 0 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases h : i=m
    · simp [h]; linarith [(p.classical_bounds m).2]
    rw [ite_eq_right h]
    have hv := p.classical (show 1 ≤ m-i by omega)
    have hw := p.classical hl
    linarith only [mul_le_mul hw.2 hv.2 (by linarith) (by norm_num)]
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    sum_ite_eq'] at he
  rw [solve,applySeq,v_zero]
  split at he <;> linarith only [he,(p.classical_bounds m).2]

private lemma reduction (hi : k/4 < i) (hi' : i ≤ k) :
    1-i*d+1/250 ≤ (1-d)^i := by
  let a := i/2
  let b := i-a
  have hik := p.room
  have hu : k ≤ 12*a := by unfold a; omega
  have hv : k ≤ 12*b := by unfold b a; omega
  have h1 : (k:ℝ) ≤ 12*a := by exact_mod_cast hu
  have h2 : (k:ℝ) ≤ 12*b := by exact_mod_cast hv
  have h3 : (b:ℝ) ≤ k := by exact_mod_cast (show b ≤ k by unfold b; omega)
  have he : (a:ℝ)+b=i := by exact_mod_cast (show a+b=i by unfold b a; omega)
  have ha : 1/13 ≤ a*d := by
    linarith only [p.close,mul_le_mul_of_nonneg_right h1 p.pos.le]
  have hb : 1/13 ≤ b*d := by
    linarith only [p.close,mul_le_mul_of_nonneg_right h2 p.pos.le]
  have h4 : 0 ≤ 1+b*(-d) := by
    linarith only [mul_le_mul_of_nonneg_right h3 p.pos.le,p.close]
  have hd : -2 ≤ -d := by linarith [p.tiny]
  have hh := mul_le_mul (one_add_mul_le_pow hd a) (one_add_mul_le_pow hd b) h4
    (pow_nonneg (by linarith [p.tiny]) a)
  rw [← pow_add,show a+b=i by unfold a b; omega,← sub_eq_add_neg] at hh
  linarith only [hh,mul_le_mul ha hb (by norm_num) (by linarith),congrArg (fun x => x*d) he]

lemma long (hi : k/4 < i) (hi' : i ≤ j) (hj : j ≤ k) :
    share (initial z) k * solve z t (v z t) (j-i) ≤
      (1-d)^i * v z t j := by
  have hd := p.pos
  have he : (↑(j-i):ℝ) + i ≤ k := by exact_mod_cast (show j-i+i ≤ k by omega)
  have hh := mul_le_mul (p.reduction hi (hi'.trans hj)) (p.classical_bounds j).1
    (by norm_num) (pow_nonneg (by linarith [p.tiny]) i)
  have hv (r : ℕ) : 0 ≤ v z t r := scaled_nonneg _ p.t_pos.le _
  have hs : 0 ≤ solve z t (v z t) (j-i) :=
    add_nonneg (mul_nonneg (hv _) (hv _))
      (sum_nonneg fun _ _ => mul_nonneg (hv _) (hv _))
  have hx := mul_le_mul p.share_close.2 (p.square_bound (j-i)) hs (by positivity)
  linarith only [hx,hh,p.tiny,p.close,mul_le_mul_of_nonneg_right he hd.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
