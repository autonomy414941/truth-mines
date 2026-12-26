module

public import TruthMines.Results.PrimeRank.Split

/-! Exact fiber sizes in the split case. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open Finset
noncomputable section

variable {F : Type} [Field F] [Fintype F]

def size (a a' : F) : ℝ := ∑ z : G F, ∑ d, ind (Axis a a' z d)

theorem size_zero : size (0 : F) 0 =
    (Fintype.card F : ℝ) * (2 * Fintype.card F - 1) := by
  let q : ℝ := Fintype.card F
  rw [size,Fintype.sum_prod_type]
  refine (one_rest _ (q^2) q ?_ ?_).trans ?_
  · simp [Axis,q,sq]
  · intro b hb
    simp only [Axis,zero_mul,zero_add,mul_eq_zero,hb,false_or,true_and,
      sum_const,card_univ,nsmul_eq_mul,← mul_sum,single,mul_one]
    rfl
  · unfold q
    ring

theorem size_left {a : F} (h : a ≠ 0) : size a 0 = (Fintype.card F : ℝ)^2 := by
  have he (z : G F) (d : F) : Axis a 0 z d ↔ d = -(z.1*z.2)/a := by
    simp only [Axis,zero_mul,true_and,eq_div_iff h,add_eq_zero_iff_eq_neg]
    rw [mul_comm a d]
  simp only [size,he,single,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp [G,sq]

theorem size_right {a : F} (h : a ≠ 0) : size 0 a = (Fintype.card F : ℝ)^2 := by
  have he (b c d : F) : Axis 0 a (b,c) d ↔ c = 0 := by
    simp [Axis,h]
    aesop
  rw [size,Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,← mul_sum,single,mul_one,sq]

theorem size_both {a a' : F} (h : a ≠ 0) (h' : a' ≠ 0) :
    size a a' = (Fintype.card F : ℝ) := by
  have he (b c d : F) : Axis a a' (b,c) d ↔ c = 0 ∧ d = 0 := by
    by_cases hc : c = 0 <;> simp [Axis,h,h',hc]
  rw [size,Fintype.sum_prod_type]
  simp only [he,ind_and,← mul_sum,single,mul_one,sum_const,card_univ,nsmul_eq_mul]

end
end TruthMines.Results.PrimeRank
