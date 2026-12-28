module

public import TruthMines.Results.SphericalPoints.Divisors

/-!
# Counting primitive signed lattice vectors on a coset
-/

@[expose] public section

open Finset ArithmeticFunction TruthMines.Core.NumberTheory.Campana Real

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {m : ℕ} [NeZero m] (z : ZMod m × ZMod m) {X : ℝ}

private lemma refined_scaled (w : ClassPair m) {Y : ℝ} (hY : 0 < Y) :
    |(#(S.cell w Y) : ℝ) - S.area * (Y / m) ^ 2| ≤
      (15 * S.cost * S.R ^ (3 / 2 : ℝ)) * Y ^ (3 / 2 : ℝ) := by
  refine (S.refined w hY).trans_eq ?_
  rw [Real.mul_rpow S.pos.le hY.le]
  ring

def discrepancy : ℝ := 15/4*S.cost*sieveCost*S.R^(3/2:ℝ)

lemma discrepancy_nonneg : 0 ≤ S.discrepancy := by
  have := S.cost_pos
  have := S.pos
  have := sieveCost_nonneg
  unfold discrepancy
  positivity

def coefficient (m : ℕ) := density m * (S.area / m^2)

theorem primitive_error (hX : 0 < X) (hz : IsCoprime z.1 z.2) :
    |(#(S.primitive z X) : ℝ) - S.coefficient m * X^2| ≤
      S.discrepancy * X^(3/2:ℝ) := by
  have hK : 0 ≤ 15 * S.cost * S.R ^ (3 / 2 : ℝ) := by
    have := S.cost_pos; have := S.pos; positivity
  have he := coset_primitive_error (K := 15 * S.cost * S.R ^ (3 / 2 : ℝ))
    (fun d => #(S.multiples z X d)) (fun w Y => #(S.cell w Y))
    z hX hK (S.sieve z hX)
    (fun _ hd hc => S.multiples_eq z hX hd hc)
    (fun d hc => card_eq_zero.mpr <| by
      by_contra h
      exact hc (S.unit_of_multiple z hz (nonempty_iff_ne_empty.mpr h)))
    (fun w _ hY => S.refined_scaled w hY)
  rw [show S.coefficient m * X ^ 2 = density m * (S.area * (X / m) ^ 2) by
    unfold coefficient; ring]
  exact he.trans_eq (by unfold discrepancy; ring)

end SphericalPoints.Region
