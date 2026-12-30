module
public import TruthMines.Results.DistributedReadoutBarrier.OptimalAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The metric is positive and the propagation and corner use the prescribed norm budgets. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {n : ℕ} {A B x θ φ ψ G : ℝ}

public theorem sums_pos (n : ℕ) (y : ℕ → ℝ) : 0 ≤ sums n y :=
  sum_nonneg fun _ _ => by positivity

public theorem mass_end (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    a^2+b^2 ≤ mass n A x G a b y := by
  unfold mass
  have hp := mul_nonneg (div_pos h.gpos h.Apos).le (sums_pos n y)
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hp)

public theorem mass_zero (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    mass n A x G a b y = 0 ↔ a = 0 ∧ b = 0 ∧ ∀ i ≤ n, y i = 0 := by
  constructor
  · intro hm
    have h1 : a^2 + b^2 ≤ 0 := (mass_end h a b y).trans hm.le
    have ha : a = 0 := by nlinarith only [h1,sq_nonneg b]
    have hb : b = 0 := by nlinarith only [h1,sq_nonneg a]
    refine ⟨ha,hb,fun i hi => ?_⟩
    have hx := h.xpos
    have hg := div_pos h.gpos h.Apos
    have hq := sums_pos n y
    by_contra hy
    unfold mass at hm
    rcases hi.eq_or_lt with h' | h'
    · subst i
      have he : 0 < x^2*(y 0 ^ 2 + y n ^ 2) := by positivity
      linarith only [hm,he,sq_nonneg a,sq_nonneg b,mul_nonneg hg.le hq]
    have hi' : (y i)^2 + (y (i+1))^2 ≤ sums n y :=
      single_le_sum (f:=fun j => (y j)^2 + (y (j+1))^2)
        (fun _ _ => by positivity) (mem_range.mpr h')
    have he := (by positivity : 0 < (y i)^2 + (y (i+1))^2).trans_le hi'
    have hz : 0 < a^2 + b^2 + x^2*(y 0 ^ 2 + y n ^ 2) + G/A * sums n y :=
      add_pos_of_nonneg_of_pos (by positivity) (mul_pos hg he)
    exact hz.ne' hm
  · rintro ⟨rfl,rfl,hy⟩
    have hs : sums n y = 0 := by
      apply sum_eq_zero
      intro i hi
      have hk := mem_range.mp hi
      simp [hy i hk.le,hy (i+1) hk]
    simp [mass,hs,hy 0 (Nat.zero_le n),hy n le_rfl]

private theorem neighbor_sum (n : ℕ) (y : ℕ → ℝ) :
    |2*∑ i ∈ range n, y i * y (i+1)| ≤ sums n y := by
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [abs_le]
  constructor <;> nlinarith only [sq_nonneg (y i + y (i+1)),sq_nonneg (y i - y (i+1))]

public theorem hop_bound (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    |hops n A x G a b y| ≤ A * mass n A x G a b y := by
  have hp := h.Apos
  have he : A * mass n A x G a b y =
      A * (a^2+b^2+x^2*(y 0 ^ 2 + y n ^ 2)) + G*sums n y := by
    rw [mass,mul_add,← mul_assoc A (G/A),mul_div_cancel₀ _ hp.ne']
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp (neighbor_sum n y)).1 h.gpos.le
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (neighbor_sum n y)).2 h.gpos.le
  rw [hops,he,abs_le]
  constructor
  · linarith only [hl,mul_nonneg hp.le (sq_nonneg (a+x*y 0)),
      mul_nonneg hp.le (sq_nonneg (b+x*y n))]
  · linarith only [hu,mul_nonneg hp.le (sq_nonneg (a-x*y 0)),
      mul_nonneg hp.le (sq_nonneg (b-x*y n))]

public theorem sign_bound (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    |2*B*a*b| ≤ B * mass n A x G a b y := by
  have hm := mul_le_mul_of_nonneg_left (mass_end h a b y) h.Bpos.le
  rw [abs_le]
  constructor <;> linarith only [hm, mul_nonneg h.Bpos.le (sq_nonneg (a+b)),
    mul_nonneg h.Bpos.le (sq_nonneg (a-b))]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
