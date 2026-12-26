module

public import TruthMines.Results.SubWeyl.Ray.Residues
public import TruthMines.Results.SubWeyl.Osc

/-!
# A perfect additive pairing on each residue ring

The second coordinate in the basis 1, √2 is integral on the ring.
Testing against 1 and √2 recovers the two integral coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight
open scoped ComplexConjugate

theorem wave_one_iff (x : ℝ) : wave x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold wave
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  have hp := Real.pi_pos.ne'
  have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  rw [show (n:ℂ) * (2 * π * Complex.I) = 2 * π * n * Complex.I by ring,
    mul_left_inj' Complex.I_ne_zero,mul_right_inj' (mul_ne_zero (by norm_num) hp')]
  exact_mod_cast Iff.rfl

variable (q : NonzeroIdeal)

def offset (z : R) :=
  (x₁ z / x₁ (gen q) - x₂ z / x₂ (gen q)) / (2 * √2)

theorem offset_add (z w : R) : offset q (z+w) = offset q z + offset q w := by
  simp only [offset,x₁,x₂,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,Int.cast_add]
  ring

theorem offset_neg (z : R) : offset q (-z) = -offset q z := by
  simp only [offset,x₁,x₂,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,Int.cast_neg]
  ring

theorem offset_multiple (z : R) : offset q (gen q*z) = z.im := by
  have h := (gen_inside q).ne
  rw [offset,x₁_mul,x₂_mul,mul_div_cancel_left₀ _ (x₁_ne h),
    mul_div_cancel_left₀ _ (x₂_ne h)]
  rw [div_eq_iff (by positivity)]
  unfold x₁ x₂
  ring

theorem offset_congr {z w : R}
    (h : Ideal.Quotient.mk q.val z = Ideal.Quotient.mk q.val w) :
    wave (offset q z) = wave (offset q w) := by
  obtain ⟨t,ht⟩ := (mk_eq q _ _).mp h
  rw [sub_eq_iff_eq_add.mp ht,offset_add,wave_add,offset_multiple,
    (wave_one_iff _).mpr ⟨_,rfl⟩,one_mul]

def pairing (r s : Res q) := wave (offset q (lift q r * lift q s))

theorem pairing_mk (z w : R) : pairing q (Ideal.Quotient.mk q.val z)
    (Ideal.Quotient.mk q.val w) = wave (offset q (z*w)) := by
  apply offset_congr
  rw [map_mul,lift_mk,lift_mk,map_mul]

theorem pairing_norm (r s : Res q) : ‖pairing q r s‖ = 1 := norm_wave _

theorem pairing_add (r s t : Res q) :
    pairing q r (s+t) = pairing q r s * pairing q r t := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_add,pairing_mk,pairing_mk,pairing_mk,mul_add,offset_add,wave_add]

theorem pairing_sub (r s t : Res q) :
    pairing q r t * conj (pairing q s t) = pairing q (r-s) t := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_sub,pairing_mk,pairing_mk,pairing_mk,sub_mul,sub_eq_add_neg,offset_add,
    offset_neg,wave_add,conj_wave]

theorem pairing_zero (r : Res q) : pairing q r 0 = 1 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_zero (Ideal.Quotient.mk q.val),pairing_mk,mul_zero]
  simp [offset,x₁,x₂]

theorem pairing_symm (r s : Res q) : pairing q r s = pairing q s r := by
  unfold pairing
  rw [mul_comm]

theorem pairing_faithful (r : Res q) (h : ∀ s, pairing q r s = 1) : r = 0 := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective r
  let d : R := ⟨0,1⟩
  have h₁ := h (Ideal.Quotient.mk q.val 1)
  have h₂ := h (Ideal.Quotient.mk q.val d)
  rw [pairing_mk,mul_one,wave_one_iff] at h₁
  rw [pairing_mk,wave_one_iff] at h₂
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨a,ha⟩ := h₂
  have hd : x₁ d = √2 := by simp [d,x₁]
  have hd' : x₂ d = -√2 := by simp [d,x₂]
  rw [offset,x₁_mul,x₂_mul,hd,hd',mul_div_right_comm (x₁ z),
    mul_div_right_comm (x₂ z),div_eq_iff (by positivity)] at ha
  rw [offset,div_eq_iff (by positivity)] at hb
  rw [← map_zero (Ideal.Quotient.mk q.val),mk_eq,sub_zero]
  refine ⟨⟨a,b⟩,eval_inj ?_⟩
  rw [eval_apply,eval_apply,x₁_mul]
  change x₁ z = _ * ((a:ℝ) + √2*b)
  have he : x₁ z / x₁ (gen q) = (a:ℝ) + √2*b := by
    apply mul_left_cancel₀ (by positivity : (2:ℝ)*√2 ≠ 0)
    linear_combination ha + √2*hb
  rw [mul_comm,← div_eq_iff (x₁_ne (gen_inside q).ne)]
  exact he

end TruthMines.Results.SubWeyl.Ray
