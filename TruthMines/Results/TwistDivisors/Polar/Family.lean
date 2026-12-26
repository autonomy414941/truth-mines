module

public import TruthMines.Results.TwistDivisors.Growth.Bounds
public import TruthMines.Results.TwistDivisors.Local.Roots

/-! # The degree-forty family and its local spectrum -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Polar

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Data LocalTheory

variable {c : ℝ} {A : Step c} {L : ℕ}
variable (R : Realized 8 L A) (T : Realized 12 (L+8) A.neg)

lemma square_sum : Summable (fun p : Nat.Primes => (R.t p + T.t p) ^ 2 / (p : ℝ)) := by
  have hs := Nat.Primes.summable_rpow.mpr (by norm_num : (-(7/24 : ℝ))*2 + -1 < -1)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hs.mul_left 4)
  have hp := prime_pos p
  have ht : |R.t p + T.t p| ≤ 2 * rad p := (abs_add_le _ _).trans (by
    rw [two_mul]; exact add_le_add ((R.small p).weak le_rfl) ((T.small p).weak le_rfl))
  refine (div_le_div_of_nonneg_right ((sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) ht 2)) hp.le).trans_eq ?_
  rw [mul_pow,Real.rpow_add hp,Real.rpow_neg_one, Real.rpow_mul hp.le,
    Real.rpow_two, rad,div_eq_mul_inv]
  ring

lemma pair_euler (i : Twist) (s : ℂ) (hs : 2/3 < s.re) :
    ∃ w : ℂ, HasProd (fun p : Nat.Primes =>
        (localPoly R.t T.t p (i.χ p * (p : ℂ) ^ (-s)))⁻¹) w ∧ pair R T i s = arch L i s * w := by
  obtain ⟨u,hu,hu'⟩ := R.euler (by decide) i s hs
  obtain ⟨v,hv,hv'⟩ := T.euler (by decide) i s hs
  refine ⟨u*v,(hu.mul hv).congr_fun fun p => ?_,?_⟩
  · rw [localPoly, mul_inv];rfl
  rw [pair,Pi.mul_apply,hu',hv',mul_mul_mul_comm,G_product]

theorem full : FullTwists L R.t T.t (pair R T) where
  tempered p _ := LocalTheory.tempered ((R.small p).small le_rfl) ((T.small p).small le_rfl)
  diagonal := square_sum R T
  euler := pair_euler R T
  entire := pair_entire R T
  order := Growth.order R T
  strips := Growth.strips R T
  conjugate := pair_conjugate R T
  unit := gauss_unit
  equation := pair_equation R T

def Ready (L : ℕ) := Large (show 8 ≤ 8 by decide) L ∧ Large (show 8 ≤ 12 by decide) (L+8)

theorem eventually_ready : ∀ᶠ L in atTop, Ready L := by
  have h : Tendsto (fun L : ℕ => L+8) atTop atTop := tendsto_add_atTop_nat 8
  exact (large (show 8 ≤ 8 by decide)).and (h.eventually (large (show 8 ≤ 12 by decide)))

end TruthMines.Results.TwistDivisors.Polar
