module

public import TruthMines.Results.SevenQuadratics.Power
public import Mathlib.Analysis.PSeries

/-!
Numerical interpolation between polynomial loss for small offsets and
cubic second-moment decay for large offsets. The resulting majorant is a
summable product in the denominator and offset indices.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

lemma divisor_uniform {β : ℝ} (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q → (#q.divisors:ℝ) ≤ C * (q:ℝ)^β := by
  obtain ⟨d,hd⟩ := exists_nat_gt β⁻¹
  have hd' : 0 < d := by exact_mod_cast (inv_pos.mpr hb).trans hd
  obtain ⟨A,hA⟩ := divisor_power d hd'
  refine ⟨(A:ℝ)+1,by positivity,fun q hq ↦ ?_⟩
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ha : (A:ℝ) ≤ ((A:ℝ)+1)^d :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by simp) hd'.ne')
  have he : 1 ≤ β*d := by
    rw [← div_le_iff₀' hb,one_div]; exact hd.le
  apply le_of_pow_le_pow_left₀ hd'.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  calc
    _ ≤ (A:ℝ)*q := by exact_mod_cast hA q hq
    _ ≤ _ := mul_le_mul ha (Real.self_le_rpow_of_one_le hq' he) (by positivity) (by positivity)

variable {η β C D x y a t : ℝ} {d : ℕ}

lemma narrow_interp (hx : 1 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (he : β/2 + 4*β*((d:ℝ)+2) ≤ η)
    (h : y+1 ≤ x^(4*β)) (ha : a ≤ C * (y+1)^d / x^(1+η) * t) :
    a * (x^(1+β/2) * (y+1)^(5/4:ℝ)) ≤ C * t := by
  have hx' : 0 < x := by linarith
  have hy' : 1 ≤ y+1 := by linarith
  have h1 : (y+1)^(5/4:ℝ) ≤ (y+1)^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy' (by norm_num)
  have he' : (y+1)^d * (x^(1+β/2) * (y+1)^(5/4:ℝ)) ≤ x^(1+η) := by
    calc
      _ ≤ (y+1)^d * (x^(1+β/2) * (y+1)^2) := by gcongr
      _ = x^(1+β/2) * (y+1)^(d+2) := by rw [pow_add]; ring
      _ ≤ x^(1+β/2) * (x^(4*β))^(d+2) := by gcongr
      _ = x^(1+β/2 + 4*β*((d:ℝ)+2)) := by
        rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']; push_cast; rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left he' (mul_nonneg hc ht) using 1
  ring

lemma wide_interp (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (h : x^(4*β) ≤ y+1) (ha : x^2 * y^3 * a^2 ≤ D * x^β * t^2) :
    a * (x^(1+β/2) * (y+1)^(5/4:ℝ)) ≤ (8*D+1) * t := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have he : x^β * x^β * (y+1)^(5/2:ℝ) ≤ 8*y^3 := by
    have hg : x^β * x^β ≤ (y+1)^(1/2:ℝ) := by
      rw [← Real.rpow_add hx', show β+β = 4*β*(1/2) by ring,Real.rpow_mul hx'.le]
      exact Real.rpow_le_rpow (by positivity) h (by norm_num)
    calc
      _ ≤ (y+1)^(1/2:ℝ) * (y+1)^(5/2:ℝ) := by gcongr
      _ = (y+1)^3 := by
        rw [← Real.rpow_add (by positivity),show (1/2:ℝ)+5/2 = ((3:ℕ):ℝ) by norm_num,
          Real.rpow_natCast]
      _ ≤ (2*y)^3 := by gcongr; linarith
      _ = _ := by ring
  have hx2 : (x^(1+β/2))^2 = x^2 * x^β := by
    rw [← Real.rpow_mul_natCast hx'.le,show (1+β/2)*((2:ℕ):ℝ) = ((2:ℕ):ℝ)+β by push_cast;ring,
      Real.rpow_add hx',Real.rpow_natCast]
  have hy2 : ((y+1)^(5/4:ℝ))^2 = (y+1)^(5/2:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,hx2,hy2,mul_pow]
  apply le_of_mul_le_mul_left _ (pow_pos hy' 3)
  calc
    _ = x^2*y^3*a^2 * (x^β * (y+1)^(5/2:ℝ)) := by ring
    _ ≤ D * x^β * t^2 * (x^β * (y+1)^(5/2:ℝ)) := by gcongr
    _ = D * t^2 * (x^β * x^β * (y+1)^(5/2:ℝ)) := by ring
    _ ≤ D * t^2 * (8*y^3) := by gcongr
    _ = y^3 * (8*D * t^2) := by ring
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (8*D)]

def tailWeight (β : ℝ) (p : ℕ × ℕ) :=
  (1 / (p.1:ℝ)^(1+β/2)) * (1 / ((p.2:ℝ)+1)^(5/4:ℝ))

lemma tail_summable (hb : 0 < β) : Summable (tailWeight β) := by
  have h1 : Summable fun n : ℕ ↦ 1 / (n:ℝ)^(1+β/2) :=
    (Real.summable_one_div_nat_rpow (p := 1+β/2)).mpr (by linarith)
  have h2 : Summable fun n : ℕ ↦ 1 / ((n:ℝ)+1)^(5/4:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff
      (f := fun n : ℕ ↦ 1 / (n:ℝ)^(5/4:ℝ)) 1).mpr
      (Real.summable_one_div_nat_rpow (p := 5/4) |>.mpr (by norm_num))
  unfold tailWeight
  refine h1.mul_of_nonneg h2 ?_ ?_ <;> intro n <;> simp only [Pi.zero_apply] <;> positivity

end TruthMines.Results.SevenQuadratics
