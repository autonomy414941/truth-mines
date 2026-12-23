module

public import TruthMines.BiquadraticDicksonK3.Branch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The four critical lines and the two diagonals

In parameters for the covering curves, the four lines are exactly
the diagonal and the reciprocal diagonal. These also describe where
the two factors are related by the most immediate isomorphisms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] {b c : K}

def discriminant (b c : K) : K :=
  ((c+2)^2 - 4*b^2) * ((c-2)^2 - 4*b^2)

theorem good_iff (hb : b ≠ 0) : Good b c ↔ discriminant b c ≠ 0 := by
  have he : discriminant b c =
      ((2+b*2+c)*(2+b*(-2)+c))*((-2+b*2+c)*(-2+b*(-2)+c)) := by
    unfold discriminant
    ring
  rw [he, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff]
  have hp : (2:K)^2 = 4 := by norm_num
  have hn : (-2:K)^2 = 4 := by norm_num
  constructor
  · intro h
    exact ⟨⟨h.2 _ _ hp hp, h.2 _ _ hp hn⟩, h.2 _ _ hn hp, h.2 _ _ hn hn⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    refine ⟨hb, ?_⟩
    intro x y hx hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hp.symm) with rfl | rfl <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hp.symm) with rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

theorem good_example [CharZero K] : Good (1:K) 1 :=
  (good_iff one_ne_zero).mpr (by norm_num [discriminant])

namespace Parameters

variable (p : Parameters K)

theorem first_factor :
    (p.c+2)^2 - 4*p.b^2 = 16*(p.t-p.u)^2 / ((1-p.t)*(1-p.u))^2 := by
  have hn := p.one_t
  have hu := p.one_u
  unfold c b
  field_simp
  linear_combination -64*p.u*p.a_spec

theorem second_factor :
    (p.c-2)^2 - 4*p.b^2 = 16*(p.t*p.u-1)^2 / ((1-p.t)*(1-p.u))^2 := by
  have hn := p.one_t
  have hu := p.one_u
  unfold c b
  field_simp
  linear_combination -64*p.u*p.a_spec

theorem good_parameters [CharZero K] (hb : p.b ≠ 0) :
    Good p.b p.c ↔ p.t ≠ p.u ∧ p.t*p.u ≠ 1 := by
  have h : ((1-p.t)*(1-p.u))^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero p.one_t p.one_u)
  rw [good_iff hb, discriminant, p.first_factor, p.second_factor, mul_ne_zero_iff]
  simp [h, sub_ne_zero]

end Parameters


end TruthMines.BiquadraticDicksonK3
