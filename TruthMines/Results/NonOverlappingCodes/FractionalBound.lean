module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Fractional allocation of the nonlinear term in a split profile

A and B are lower bounds on the two count series. P is the available
mass in their product, U and V are the still unassigned portions. A
weight sequence W bounds every completion by distributing the cost
of U V in two directions in proportions a and b. The pure directions
recover the one-sided weight tests in the Leaps in Bounds research note.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes
namespace FractionalBound

open PowerSeries Finset

variable {A B P U V W : PowerSeries ℕ} {a b k n M : ℕ}

/-- The coefficient identities required up to and including degree n. -/
def Residual (n : ℕ) (A B P U V : PowerSeries ℕ) : Prop :=
  ∀ i ≤ n, coeff i (U + V) = coeff i (P + B*U + A*V + U*V)

/-- Coefficients in degrees below k vanish. -/
def Starts (k : ℕ) (U : PowerSeries ℕ) : Prop := ∀ j < k, coeff j U = 0

/-- For each branch, W covers linear propagation and its assigned share
of the mixed product. Everything is expressed in natural numbers. -/
def Covers (n k a b : ℕ) (B P W : PowerSeries ℕ) : Prop :=
  ∀ i, i + k ≤ n →
    (a+b)*coeff i (1 + B*W) + a*coeff i (P*W*W) ≤ (a+b)*coeff i W

lemma mul_congr {F G T : PowerSeries ℕ} (h : ∀ i ≤ n, coeff i F = coeff i G) :
    coeff n (F*T) = coeff n (G*T) := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  rw [h p.1 ((Nat.le_add_right _ _).trans_eq (mem_antidiagonal.mp hp))]

lemma mul_strict_le {F G T : PowerSeries ℕ} (h : ∀ i < n, coeff i F ≤ coeff i G)
    (ht : coeff 0 T = 0) : coeff n (F*T) ≤ coeff n (G*T) := by
  rw [coeff_mul, coeff_mul]
  apply sum_le_sum
  intro p hp
  have he := mem_antidiagonal.mp hp
  by_cases hx : p.2 = 0
  · simp [hx, ht]
  exact Nat.mul_le_mul_right _ (h p.1 (by omega))

lemma Covers.mul_le (h : Covers n k a b B P W) (hu : Starts k U) :
    (a+b) * (coeff n U + coeff n (B*U*W)) + a*coeff n (P*W*U*W) ≤
      (a+b) * coeff n (U*W) := by
  have e : coeff n ((C (a+b)*(1+B*W) + C a*(P*W*W))*U) ≤ coeff n ((C (a+b)*W)*U) := by
    rw [coeff_mul, coeff_mul]
    apply sum_le_sum
    intro p hp
    have he := mem_antidiagonal.mp hp
    rcases lt_or_ge p.2 k with ht|ht
    · simp [hu _ ht]
    apply Nat.mul_le_mul_right
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    exact h _ (by omega)
  rw [add_mul, mul_assoc (C _), mul_assoc (C _), mul_assoc (C _),
    map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, add_mul 1 (B*W), one_mul, map_add] at e
  rw [show B*W*U = B*U*W by ring, show P*W*W*U = P*W*U*W by ring, mul_comm W U] at e
  exact e

/-- Main fractional bound. A positive first residual degree lets the
induction use strictly earlier coefficients in both charging directions. -/
theorem residual_bound (hk : 0 < k) (hm : 0 < a+b) (hu : Starts k U) (hv : Starts k V)
    (r : Residual n A B P U V) (left : Covers n k a b B P W)
    (right : Covers n k b a A P W) : coeff n (U + V) ≤ coeff n (P*W) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have early (i : ℕ) (hi : i < n) : coeff i (U + V) ≤ coeff i (P*W) :=
      ih i hi (fun j hj => r j (by omega)) (fun j hj => left j (by omega))
        (fun j hj => right j (by omega))
    have crossU : coeff n (U*V*W) ≤ coeff n (P*W*U*W) := by
      have t := mul_strict_le (T := U*W) early (by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
          hu _ hk, zero_mul])
      rw [add_mul, map_add, show V*(U*W) = U*V*W by ring,
        show P*W*(U*W) = P*W*U*W by ring] at t
      exact (Nat.le_add_left _ _).trans t
    have crossV : coeff n (U*V*W) ≤ coeff n (P*W*V*W) := by
      have t := mul_strict_le (T := V*W) early (by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
          hv _ hk, zero_mul])
      rw [add_mul, map_add, show U*(V*W) = U*V*W by ring,
        show P*W*(V*W) = P*W*V*W by ring] at t
      exact (Nat.le_add_right _ _).trans t
    have e := mul_congr (T := W) r
    simp only [add_mul, map_add] at e
    rw [map_add]
    apply Nat.le_of_mul_le_mul_left _ hm
    linarith only [left.mul_le hu, right.mul_le hv, congrArg ((a+b)*·) e,
      Nat.mul_le_mul_left a crossU, Nat.mul_le_mul_left b crossV]

end FractionalBound

end TruthMines.NonOverlappingCodes
