module

public import TruthMines.Results.AdderRate.First

/-!
# Feeding a biased count in one orientation into the other
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data Poly TruthMines.Core.InformationTheory

section

variable {I A B : Type} [Fintype A] [Fintype B]
  (X : A → I → Letter 0) (Y : B → I → Letter 0) (p : Law (A × B))

/-- The expected signed disagreement after reflection is minus the original
output imbalance. Choosing it as the field extracts the square of that bias. -/
private def bias (i : I) := -p.mean (imbalance X Y i)

private def score (i : I) (z : A × B) : ℝ :=
  initialT * center (output X (reflect Y) z i) +
    initialW * field (bias X Y p i) (X z.1 i) (reflect Y z.2 i) - (initialT+initialW)

private theorem local_mean (hind : Independent p.w) (i : I) {l : ℝ}
    (hl : initialT + 2*initialW ≤ l) :
    p.mean (fun z ↦ -l*disagreement X Y i z) ≤ p.mean (score X Y p i) := by
  let g := p.mean (disagreement X Y i)
  let y := p.mean (imbalance X Y i)
  have hg : 0 ≤ g := p.mean_nonneg fun _ ↦ center_nonneg _
  have hid : 1-2*g ≤ y^2 := by
    unfold y
    rw [mean_identity _ _ _ hind]
    exact le_add_of_nonneg_right (sq_nonneg _)
  unfold score
  simp only [output, reflect, field, center_reflect, change_reflect, p.sub, p.add, p.mul,
    p.neg, p.const]
  change -l*g ≤ initialT*(1-g)+initialW*(2*(-y)*(-y)-(-y)^2)-(initialT+initialW)
  linarith only [mul_le_mul_of_nonneg_right hl hg, mul_le_mul_of_nonneg_left hid initialW_nonneg]

private theorem global_count [Fintype I] (hd : Decodes X Y) :
    ∑ z, exp (∑ i, score X Y p i z) ≤ exp (Fintype.card I*(initialV-initialW)) := by
  have hn : Nonempty (A × B) := by
    by_contra! h
    simpa using p.total
  obtain ⟨ha,hb⟩ := nonempty_prod.mp hn
  let b := bias X Y p
  let n : ℝ := Fintype.card I
  have h := first_estimate hd.flip b
  rw [log_le_iff_le_exp (partition_pos ..)] at h
  have he (z) : ∑ i, score X Y p i z =
      initialT*centers X (reflect Y) z + initialW*fields X (reflect Y) b z -
        n*(initialT+initialW) := by
    simp only [score, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul]
    rw [← mul_add]
    rfl
  simp only [he, exp_sub, div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [← exp_sub]
  unfold n
  congr 1
  ring

end

private theorem from_reflection (C l : ℝ) (hl : initialT + 2*initialW ≤ l) :
    Line (initialV-initialW) l C 0 := by
  intro I A B _ _ _ X Y hd b p hind
  refine ⟨fun z ↦ ∑ i, score X Y p i z,?_,?_⟩
  · simp only [zero_mul,zero_sub, ← neg_mul]
    simp only [centers, mul_sum, p.sum_mean]
    exact sum_le_sum fun i _ ↦ local_mean X Y p hind i hl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    zero_mul, add_zero, prod_const, card_univ, ← exp_nat_mul]
  exact global_count X Y p hd

private theorem no_tax (x : ℝ) : reflected.tax.val x = 0 := by
  have hw : reflected.w.deriv.val x = 0 := by
    change ((0:Poly).deriv).val x = 0
    rw [show (0:Poly).deriv = 0 by rfl]
    norm_num [val_nat]
  rw [Path.val_tax, hw]
  norm_num [reflected, val_nat]

theorem reflected_line (x : ℝ) :
    Line (reflected.B.val x) (reflected.slope.val x) (reflected.C.val x)
      (reflected.tax.val x) := by
  have hb : reflected.B.val x = initialV-initialW := by
    norm_num [reflected, initialV, initialW, val_frac]
  rw [no_tax,hb]
  apply from_reflection
  have hl := log_lower (x := 0.11) (by norm_num) (by norm_num)
  norm_num [initialT, initialW, reflected, val_add, val_frac, val_hi] at hl ⊢
  linarith

end TruthMines.Results.AdderRate
