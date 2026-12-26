module

public import TruthMines.Results.SphericalPoints.ResidueSum

/-!
# A uniform count for spherical generalized Fermat equations

The main coefficient sums primitive real densities over charts, with
inverse stabilizer weights. The error grows at most polynomially in
the product of the three coefficients.
-/

@[expose] public section

open Finset Real
open TruthMines.Core.NumberTheory.Campana (sieveCost sieveCost_nonneg)

noncomputable section

namespace SphericalPoints

variable {s : Signature} {e : Equation} {X B : ℝ}

def leading (s : Signature) (e : Equation) :=
  ∑ a : Orbit s e, a.weight * a.rep.main

lemma leading_nonneg (s : Signature) (e : Equation) : 0 ≤ leading s e :=
  sum_nonneg fun a _ => mul_nonneg a.weight_pos.le a.rep.main_nonneg

lemma leading_pos (h : (solutions s e B).Nonempty) : 0 < leading s e := by
  obtain ⟨x,hx⟩ := h
  have hh := mem_solutions.mp hx
  obtain ⟨a,u,hu⟩ := Orbit.exists_rep hh.primitive (fun i => (hh.pos i).ne') hh.relation
  let X := max 1 B
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  have he : x ∈ solutions s e (X^s.m) := mem_solutions.mpr {hh with
    bound := hh.bound.trans ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) s.mpos.ne'))}
  have hp := a.rep.main_pos hX ⟨u,(a.rep.mem_points hX).mpr ⟨x,he,hu⟩⟩
  exact (mul_pos a.weight_pos hp).trans_le
    (single_le_sum (f := fun b : Orbit s e => b.weight*b.rep.main)
      (fun b _ => mul_nonneg b.weight_pos.le b.rep.main_nonneg) (mem_univ a))

namespace Small

def price (s : Signature) (e : Equation) :=
  (periodBound s e)^2 * (15/4*(2*((4*s.m+2:ℕ):ℝ)+1)*sieveCost*(radius s e)^2)

lemma price_mem (s : Signature) : price s ∈ (budget id).growth := by
  let w := budget (id : Equation → Equation)
  let c : ℝ := 15/4*(2*((4*s.m+2:ℕ):ℝ)+1)*sieveCost
  have hc : (fun _ : Equation => c) ∈ w.growth := w.bounded |c| (fun _ => le_rfl)
  exact w.growth.mul_mem (w.growth.pow_mem (periodBound_mem s) 2)
    (w.growth.mul_mem hc (w.growth.pow_mem (radius_mem s) 2))

lemma price_nonneg (s : Signature) (e : Equation) : 0 ≤ price s e := by
  have := sieveCost_nonneg
  unfold price
  positivity

lemma discrepancy_le (f : Small s e) :
    (periodBound s e)^2*f.domain.discrepancy ≤ price s e := by
  have := sieveCost_nonneg
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by have := f.domain.cost_pos; positivity)) (sq_nonneg _)
  change (radius s e)^(3/2:ℝ) ≤ (radius s e)^2
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (radius_ge ..) (by norm_num)

end Small

lemma orbit_error (a : Orbit s e) (hX : 0 < X) :
    |a.weight * #(a.rep.points X) - a.weight * a.rep.main * X^2| ≤
      Small.price s e * X^(3/2:ℝ) := by
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos a.weight_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) a.weight_le).trans
    ((a.rep.estimate hX).trans (mul_le_mul_of_nonneg_right a.rep.discrepancy_le
      (by positivity)))

theorem uniform_count (s : Signature) : ∃ k : ℕ, ∀ e : Equation, ∀ X : ℝ, 0 < X →
    |(#(solutions s e (X^s.m)) : ℝ) - leading s e * X^2| ≤ e.W^k * X^(3/2:ℝ) := by
  obtain ⟨b,hb⟩ := Small.price_mem s
  refine ⟨Small.countExp s + b,fun e X hX => ?_⟩
  rw [Orbit.count s e hX,leading,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum fun a _ => orbit_error a hX).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,pow_add]
  have hc : (Fintype.card (Orbit s e) : ℝ) ≤ e.W^Small.countExp s := by
    unfold Equation.W
    exact_mod_cast Orbit.card_le s e
  have hp : Small.price s e ≤ e.W^b := (le_abs_self _).trans (hb e)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hp (Small.price_nonneg ..)
    (by have := e.pos; positivity)) (by positivity)

end SphericalPoints
