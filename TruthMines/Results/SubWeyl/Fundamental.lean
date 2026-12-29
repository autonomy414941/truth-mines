module

public import TruthMines.Results.SubWeyl.Euclidean

/-!
# Fundamental strip

For each nonzero ideal there is exactly one generator whose first
embedding lies in the half-open interval [1/(1+√2),1). The equality
case at its lower endpoint is essential for the unit ideal.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

open QuadraticAlgebra

attribute [local instance] domain

def fundamental : Rˣ :=
  Units.mkOfMulEqOne (⟨1,1⟩ : R) (⟨-1,1⟩ : R) (by
    apply QuadraticAlgebra.ext <;> norm_num)

theorem fundamental_val : x₁ (fundamental:R) = u₀ := by
  change (↑(1:ℤ):ℝ) + √2 * (↑(1:ℤ):ℝ) = 1+√2
  norm_num

theorem fundamental_zpow (n : ℤ) : x₁ (↑(fundamental^n):R) = u₀^n := by
  let f := Units.map eval.toMonoidHom
  change ((f (fundamental^n) : ℝˣ):ℝ) = u₀^n
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  exact congrArg (· ^ n) fundamental_val

theorem unit_norm (v : Rˣ) : |x₁ (v:R)| * |x₂ (v:R)| = 1 := by
  rw [← abs_mul,← prod_norm,← Int.cast_abs,
    Int.isUnit_iff_abs_eq.mp (isUnit_iff_norm_isUnit.mp v.isUnit),Int.cast_one]

theorem unit_small (v : Rˣ) (hl : u₀⁻¹ < x₁ (v:R)) (hr : x₁ (v:R) < u₀) :
    x₁ (v:R) = 1 := by
  have hp := lt_trans (inv_pos.mpr unit_pos) hl
  have hm := unit_norm v
  rw [abs_of_pos hp] at hm
  have hs : x₁ (v:R) + |x₂ (v:R)| < 2*√2 := by
    rw [unit_inv] at hl
    unfold u₀ at hr
    have ht := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hd : |(2*√2)*(v.val.im:ℝ)| < 2*√2 := by
    rw [show (2*√2)*(v.val.im:ℝ) = x₁ v.val - x₂ v.val by unfold x₁ x₂; ring]
    exact (abs_sub _ _).trans_lt (by rwa [abs_of_pos hp])
  have hp' : 0 < 2*√2 := by positivity
  rw [abs_mul,abs_of_pos hp'] at hd
  have hi : |v.val.im| < 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_left (hd.trans_eq (mul_one _).symm) hp'.le)
  have hi' : v.val.im = 0 := by
    have := abs_lt.mp hi
    omega
  have hv : x₂ (v:R) = x₁ (v:R) := by simp [x₁,x₂,hi']
  rw [hv,abs_of_pos hp] at hm
  nlinarith

def Inside (z : R) := u₀⁻¹ ≤ x₁ z ∧ x₁ z < 1

theorem Inside.pos {z : R} (h : Inside z) : 0 < x₁ z := (inv_pos.mpr unit_pos).trans_le h.1

theorem Inside.ne {z : R} (h : Inside z) : z ≠ 0 := by
  rintro rfl
  have := h.pos
  simp [x₁] at this

theorem unique_inside {z w : R} (hz : Inside z) (hw : Inside w)
    (he : Ideal.span {z} = Ideal.span {w}) : z = w := by
  obtain ⟨v,rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  obtain ⟨hl,hr⟩ := hw
  rw [x₁_mul] at hl hr
  have hm : x₁ (v:R) = 1 := by
    apply unit_small
    · apply lt_of_mul_lt_mul_left _ hz.pos.le
      exact (mul_lt_of_lt_one_left (inv_pos.mpr unit_pos) hz.2).trans_le hl
    · apply lt_of_mul_lt_mul_left _ hz.pos.le
      exact hr.trans_le (by simpa [unit_pos.ne'] using
        mul_le_mul_of_nonneg_right hz.1 unit_pos.le)
  apply eval_inj
  rw [eval_apply,eval_apply,x₁_mul,hm,mul_one]

theorem shift_inside (z : R) (hz : 0 < x₁ z) :
    ∃ n : ℤ, Inside (z * (fundamental^n:Rˣ).val) := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico (Real.log_pos unit_gt)
    (Real.log (x₁ z)) (-Real.log u₀)
  rw [mem_Ico,zsmul_eq_mul,neg_add_cancel] at hn
  have hp := zpow_pos unit_pos n
  refine ⟨n,?_⟩
  rw [Inside,x₁_mul,fundamental_zpow,← Real.log_le_log_iff (inv_pos.mpr unit_pos)
    (mul_pos hz hp),← Real.log_neg_iff (mul_pos hz hp),Real.log_inv,
    Real.log_mul hz.ne' hp.ne',Real.log_zpow]
  exact hn

theorem signed_inside {z : R} (hz : z ≠ 0) :
    ∃ w : R, (w = z ∨ w = -z) ∧ 0 < x₁ w := by
  rcases lt_or_gt_of_ne (x₁_ne hz) with h|h
  · exact ⟨-z,Or.inr rfl,by rw [← eval_apply,map_neg,eval_apply]; exact neg_pos.mpr h⟩
  · exact ⟨z,Or.inl rfl,h⟩

theorem representative (I : NonzeroIdeal) :
    ∃ z : R, Inside z ∧ Ideal.span {z} = I.val := by
  obtain ⟨z,hz⟩ := principal I.val
  have hn : z ≠ 0 := fun he => I.property (hz.trans (Ideal.span_singleton_eq_bot.mpr he))
  obtain ⟨w,hw,hp⟩ := signed_inside hn
  obtain ⟨n,hi⟩ := shift_inside w hp
  refine ⟨_,hi,?_⟩
  rw [Ideal.span_singleton_mul_right_unit (fundamental^n).isUnit,hz]
  rcases hw with rfl|rfl
  · rfl
  · exact Ideal.span_singleton_neg _

def gen (I : NonzeroIdeal) := (representative I).choose

theorem gen_inside (I : NonzeroIdeal) : Inside (gen I) := (representative I).choose_spec.1

theorem gen_span (I : NonzeroIdeal) : Ideal.span {gen I} = I.val :=
  (representative I).choose_spec.2

end TruthMines.Results.SubWeyl.DiscEight
