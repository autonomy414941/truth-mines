import TruthMines.PolynomialPowerFree.Pullback
import TruthMines.PolynomialPowerFree.Excess
import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples

/-!
# Projecting polynomial values to primitive additive triples

Reduce (P(n), D - P(n), -D) by its common factor. Reduction preserves
P(n), since D is fixed. The excess of F(n) saves its full size in the
product radical, up to a constant depending on the cover.
-/

open Polynomial TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory UniqueFactorizationMonoid

noncomputable section

namespace PolynomialPowerFree

def value (F : ℤ[X]) (n : ℕ) : ℕ := (F.eval (n : ℤ)).natAbs

namespace Pullback

variable {F : ℤ[X]} (f : Pullback F)

def raw (n : ℕ) : Signed := (f.P.eval (n : ℤ), f.D - f.P.eval (n : ℤ), -f.D)

def triple (n : ℕ) : Signed := reduce (common (f.raw n)) (f.raw n)

lemma solution {n : ℕ} (ht : f.T.eval (n : ℤ) ≠ 0) : Solution (f.raw n) := by
  have hn : f.B * f.T.eval (n : ℤ) ^ f.w ≠ 0 := mul_ne_zero f.b_ne (pow_ne_zero _ ht)
  have hd := Polynomial.eval_dvd (x := (n : ℤ)) f.support
  rw [eval_mul, eval_sub, eval_C, eval_mul, eval_C, eval_pow] at hd
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero hn hd)
  exact ⟨by simp [raw], hl, sub_ne_zero.mpr (sub_ne_zero.mp hr).symm, neg_ne_zero.mpr f.d_ne⟩

lemma common_dvd {n : ℕ} (h : Solution (f.raw n)) :
    common (f.raw n) ∣ f.D.natAbs := by
  have hu : (common (f.raw n) : ℤ) * (f.triple n).2.2 = -f.D :=
    congrArg (fun u : Signed => u.2.2) (recover h)
  exact Int.natCast_dvd.mp (dvd_neg.mp ⟨_,hu.symm⟩)

lemma same_value {i j : ℕ} (hi : Solution (f.raw i)) (hj : Solution (f.raw j))
    (h : f.triple i = f.triple j) : f.P.eval (i : ℤ) = f.P.eval (j : ℤ) := by
  have h₁ : dilate (common (f.raw i)) (f.triple i) = f.raw i := recover hi
  have h₂ : dilate (common (f.raw j)) (f.triple j) = f.raw j := recover hj
  rw [h] at h₁
  have hn : (f.triple j).2.2 ≠ 0 := (primitive_reduce hj).1.2.2.2
  have he : common (f.raw i) = common (f.raw j) := by
    apply Int.ofNat_inj.mp
    apply mul_left_injective₀ hn
    exact (congrArg (fun u : Signed => u.2.2) h₁).trans
      (congrArg (fun u : Signed => u.2.2) h₂).symm
  rw [he, h₂] at h₁
  exact congrArg (fun u : Signed => u.1) h₁.symm

lemma heights {n : ℕ} (h : Solution (f.raw n)) :
    value f.P n ≤ f.D.natAbs * peak (f.triple n) ∧
      peak (f.triple n) ≤ value f.P n + f.D.natAbs := by
  have h₁ : peak (f.raw n) = common (f.raw n) * peak (f.triple n) := by
    rw [← peak_dilate, triple, recover h]
  constructor
  · exact (show value f.P n ≤ peak (f.raw n) from le_max_left ..).trans
      (h₁.trans_le (Nat.mul_le_mul_right _
        (Nat.le_of_dvd (Int.natAbs_pos.mpr f.d_ne) (f.common_dvd h))))
  · calc
      _ ≤ peak (f.raw n) := h₁.symm ▸ Nat.le_mul_of_pos_left _ (common_pos h)
      _ ≤ _ := by simp only [peak, raw, value]; omega

private lemma product_dvd {n : ℕ} (h : Solution (f.raw n)) :
    (f.triple n).1.natAbs * (f.triple n).2.1.natAbs * (f.triple n).2.2.natAbs ∣
      f.D.natAbs * f.B.natAbs * value f.T n ^ f.w := by
  have hd := Polynomial.eval_dvd (x := (n : ℤ)) f.support
  rw [eval_mul, eval_sub, eval_C, eval_mul, eval_C, eval_pow] at hd
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    ← Int.natAbs_neg (_ - _), neg_sub] at ht
  calc
    _ ∣ (f.raw n).1.natAbs * (f.raw n).2.1.natAbs * (f.raw n).2.2.natAbs := by
      conv_rhs => rw [← recover h]
      simp only [dilate, Int.natAbs_mul]
      exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_left _ _)
    _ ∣ _ := by
      simp only [raw, Int.natAbs_neg, value]
      rw [mul_comm _ f.D.natAbs, mul_assoc]
      exact mul_dvd_mul_left _ ht

lemma radical_gain {n : ℕ} (ht : f.T.eval (n : ℤ) ≠ 0) :
    productRad (f.triple n) * excess (value F n) ≤ f.D.natAbs * f.B.natAbs * value f.T n := by
  have hv : value f.T n ≠ 0 := (Int.natAbs_pos.mpr ht).ne'
  have hc : f.D.natAbs * f.B.natAbs ≠ 0 :=
    mul_ne_zero (Int.natAbs_pos.mpr f.d_ne).ne' (Int.natAbs_pos.mpr f.b_ne).ne'
  have hh : productRad (f.triple n) ≤ f.D.natAbs * f.B.natAbs * radical (value f.T n) := by
    rw [productRad, ABC.radical_eq]
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.radical_pos _))
    exact (radical_dvd_radical (f.product_dvd (f.solution ht))
      (mul_ne_zero hc (pow_ne_zero _ hv))).trans
      (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self radical_pow_dvd))
  calc
    _ ≤ _ := Nat.mul_le_mul_right (excess (value F n)) hh
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _
      (marked_le (Int.natAbs_dvd_natAbs.mpr (Polynomial.eval_dvd f.marked)) hv)

end Pullback
end PolynomialPowerFree
