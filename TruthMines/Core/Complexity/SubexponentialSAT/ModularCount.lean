module

public import TruthMines.Core.Complexity.SubexponentialSAT.IntegerGrouped
public import Mathlib.Algebra.Field.ZMod

/-! The integer jets interpolate the scaled original count polynomial.
Reducing every integer-ring operation modulo a prime allows bounded
modular arithmetic and interpolation of the actual scaled count. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ}
variable (F : ClauseIncidenceSystem V E I)
variable (L : IncidenceLayout F.variableOf F.clauseOf Q B α)

local notation "D" => localScale (α := α) (Q := Q)

/-- Globally scaled original integer count polynomial. -/
noncomputable def integerCountPolynomial (R : ℕ) : Polynomial ℤ :=
  scaledCountingPolynomial F (D R : ℤ) (integerPlacedBasis L R)

theorem integerCountPolynomial_map (R : ℕ) :
    (integerCountPolynomial F L R).map (Int.castRingHom ℚ) =
      C ((D R : ℚ) ^ Fintype.card I) * countingPolynomial F (placedBasis L R) := by
  unfold integerCountPolynomial
  have h := scaledCountingPolynomial_map F (D R : ℤ) (integerPlacedBasis L R) (placedBasis L R)
    (integerPlacedBasis_map L R)
  push_cast at h
  exact h

theorem integerCountPolynomial_degree (R : ℕ) :
    (integerCountPolynomial F L R).natDegree ≤ Fintype.card I * (2 * R) := by
  rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)),
    integerCountPolynomial_map]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact countingPolynomial_natDegree F _ _ (placedBasis_natDegree L R)

theorem integerCountPolynomial_eval_zero (R : ℕ) :
    (integerCountPolynomial F L R).eval 0 =
      (D R : ℤ) ^ Fintype.card I * (countAssignments F : ℤ) := by
  apply (Int.cast_injective (α := ℚ))
  rw [← show ((integerCountPolynomial F L R).map (Int.castRingHom ℚ)).eval 0 =
      (((integerCountPolynomial F L R).eval (0 : ℤ) : ℤ) : ℚ) from Polynomial.eval_zero_map _ _,
    integerCountPolynomial_map, Polynomial.eval_mul, Polynomial.eval_C,
    countingPolynomial_eval_zero F _ (placedBasis_eval_zero L R)]
  push_cast
  rfl

theorem integerSeparatedJet_exact (R : ℕ) (t : Fin Q) (j : ℕ) :
    integerSeparatedJet F L R t j =
      ((integerCountPolynomial F L R).taylor ((t.val : ℤ) + 1)).coeff j := by
  apply (Int.cast_injective (α := ℚ))
  rw [integerSeparatedJet_cast, separatedJet_eq F L R t j,
    ← show (((integerCountPolynomial F L R).taylor ((t.val : ℤ) + 1)).map
      (Int.castRingHom ℚ)).coeff j =
      (((integerCountPolynomial F L R).taylor ((t.val : ℤ) + 1)).coeff j : ℚ)
      from Polynomial.coeff_map _ _,
    Polynomial.map_taylor, integerCountPolynomial_map]
  rw [show (Int.castRingHom ℚ) ((t.val : ℤ) + 1) = (t.val : ℚ) + 1 by simp]
  rw [Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.coeff_C_mul]

/-- The interpolation nodes are distinct modulo every prime larger
than the constant number of nodes. -/
def modularNode (p Q : ℕ) (t : Fin Q) : ZMod p := (t.val : ZMod p) + 1

theorem modularNode_injective {p Q : ℕ} [NeZero p] (hp : Q ≤ p) :
    Function.Injective (modularNode p Q) := by
  intro s t h
  have he : (s.val : ZMod p) = (t.val : ZMod p) := add_right_cancel h
  exact Fin.ext (by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (s.isLt.trans_le hp),
      Nat.mod_eq_of_lt (t.isLt.trans_le hp)] using congrArg ZMod.val he)

/-- Recover the scaled count modulo p from the actual reduced jets.
No denominator inversion for the coefficient table is needed; it is
already cleared in the integer program. -/
noncomputable def modularCount (p R J : ℕ) [Fact p.Prime] : ZMod p :=
  (hasseInterpolate (modularNode p Q) J
    (fun t j => (integerSeparatedJet F L R t j.val : ZMod p))).eval 0

theorem modularCount_eq {p : ℕ} [Fact p.Prime] (hp : Q ≤ p)
    (R J : ℕ) (hJ : 0 < J) (hdeg : Fintype.card I * (2 * R) < Q * J) :
    modularCount F L p R J =
      (D R : ZMod p) ^ Fintype.card I * (countAssignments F : ZMod p) := by
  let P := (integerCountPolynomial F L R).map (Int.castRingHom (ZMod p))
  have hP : P.natDegree < Fintype.card (Fin Q) * J := by
    rw [Fintype.card_fin]
    exact (Polynomial.natDegree_map_le.trans (integerCountPolynomial_degree F L R)).trans_lt hdeg
  have hdata : (fun (t : Fin Q) (j : Fin J) =>
      (integerSeparatedJet F L R t j.val : ZMod p)) =
      fun t j => (P.taylor (modularNode p Q t)).coeff j.val := by
    funext t j
    rw [integerSeparatedJet_exact]
    rw [← show (((integerCountPolynomial F L R).taylor ((t.val : ℤ) + 1)).map
      (Int.castRingHom (ZMod p))).coeff j.val =
      (((integerCountPolynomial F L R).taylor ((t.val : ℤ) + 1)).coeff j.val : ZMod p)
      from Polynomial.coeff_map _ _, Polynomial.map_taylor]
    congr 2
    simp [modularNode, P]
  unfold modularCount
  rw [hdata, hasseInterpolate_eq _ (modularNode_injective hp) hJ P hP]
  dsimp [P]
  rw [Polynomial.eval_zero_map, integerCountPolynomial_eval_zero]
  simp

end TruthMines.Core.Complexity.SubexponentialSAT

