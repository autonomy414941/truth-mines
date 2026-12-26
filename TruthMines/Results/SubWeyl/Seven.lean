module

public import TruthMines.Results.SubWeyl.IdealCharacter
public import Mathlib.Data.ZMod.Basic

/-!
# Infinite order modulo every norm twist

Use the two ideals above seven. Equality of any positive powers
would force equality of the corresponding powers of the generators
up to a unit. At one of the two residue maps exactly one side vanishes.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

open QuadraticAlgebra

def splitLeft : R := ⟨3,1⟩
def splitRight : R := ⟨3,-1⟩

private def reduceSeven : R →+* ZMod 7 where
  toFun z := z.re + (3:ZMod 7)*z.im
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intro z w; simp; ring
  map_mul' := by
    intro z w
    simp only [re_mul,im_mul]
    push_cast
    have h : (3:ZMod 7)^2 = 2 := by decide
    linear_combination -(z.im : ZMod 7)*w.im * h

private theorem split_ne {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    splitLeft^n ≠ splitRight^n * (fundamental^k).val := by
  intro h
  have hl : reduceSeven splitLeft = 6 := by
    change ((↑(3:ℤ) : ZMod 7) + 3 * (↑(1:ℤ) : ZMod 7)) = _
    norm_num
  have hr : reduceSeven splitRight = 0 := by
    change ((↑(3:ℤ) : ZMod 7) + 3 * (↑(-1:ℤ) : ZMod 7)) = _
    norm_num
  have hh := congrArg reduceSeven h
  rw [map_mul,map_pow,map_pow,hl,hr,zero_pow hn,zero_mul] at hh
  have h6 : IsUnit (6:ZMod 7) := by
    rw [show (6:ZMod 7) = -1 by decide]
    exact isUnit_one.neg
  let : Nontrivial (ZMod 7) := ⟨0,1,by decide⟩
  exact (h6.pow n).ne_zero hh

private theorem relation (x y : ℝ) (n : ℕ)
    (he : absPower (beta u₀ n) x * absPower (-beta u₀ n) y =
      absPower (beta u₀ n) y * absPower (-beta u₀ n) x) :
    ∃ k : ℤ, (n:ℝ)*log x = n*log y + k*log u₀ := by
  simp only [absPower,Real.log_abs,← Complex.exp_add] at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h := congrArg Complex.im hk
  simp [beta,angleFreq] at h
  have ht := Real.log_pos unit_gt
  field_simp at h
  refine ⟨k,?_⟩
  nlinarith [pi_pos]

private theorem powers_separated {n : ℕ} (hn : n ≠ 0) :
    angle n splitLeft ≠ angle n splitRight := by
  intro he
  have e : x₂ splitLeft = x₁ splitRight := by simp [splitLeft,splitRight,x₁,x₂,sub_eq_add_neg]
  have e' : x₂ splitRight = x₁ splitLeft := by simp [splitLeft,splitRight,x₁,x₂]
  rw [angle,angle,e,e'] at he
  obtain ⟨k,hk⟩ := relation _ _ _ he
  have hx : 0 < x₁ splitLeft := by simp [x₁,splitLeft]; positivity
  have hy : 0 < x₁ splitRight := by
    norm_num [x₁,splitRight]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply split_ne hn k
  apply eval_inj
  rw [map_pow,map_mul,map_pow,eval_apply,eval_apply,eval_apply,fundamental_zpow]
  have hp := pow_pos hy n
  have hq := zpow_pos unit_pos k
  apply Real.log_injOn_pos (pow_pos hx n) (mul_pos hp hq)
  rw [Real.log_mul hp.ne' hq.ne',Real.log_pow,Real.log_pow,Real.log_zpow,hk]

theorem split_witness :
    ∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
      ∀ n : ℕ, n ≠ 0 → psi I ^ n ≠ psi J ^ n := by
  refine ⟨Ideal.span {splitLeft},Ideal.span {splitRight},?_,?_,?_⟩
  · rw [index_span]; norm_num [splitLeft,norm_def]
  · rw [index_span]; norm_num [splitRight,norm_def]
  intro n hn
  have hl : splitLeft ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    norm_num [splitLeft] at this
  have hr : splitRight ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    norm_num [splitRight] at this
  rw [← zpow_natCast,← zpow_natCast,psi_pow hl,psi_pow hr]
  exact powers_separated hn

end TruthMines.Results.SubWeyl.DiscEight
