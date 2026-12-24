module

public import TruthMines.OddRadon.Pairing
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Residues over arbitrary coefficient rings

Extending the vanishing over the field of nodes to test rings allows
incidence calculations on families, including nonreduced bases.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K R : Type*} [Field K] [DecidableEq K] [CommRing R]
  {s : Finset K} {r : K → K} {P : R[X]} {c : K}

def residueWeight (s : Finset K) (t : K) : K :=
  (∏ a ∈ s.erase t, (t - a))⁻¹

def atNode (ι : K →+* R) (s : Finset K) (P : R[X]) (t : K) : R :=
  ι (residueWeight s t) * P.eval (ι t)

theorem monomial_zero (ι : K →+* R) (j : ℕ) (hj : j + 2 ≤ #s) :
    ∑ t ∈ s, ι (residueWeight s t) * (ι t) ^ j = 0 := by
  have hv := residue (s := s) (A := (X : K[X])^j) (by rw [natDegree_X_pow]; omega)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega)] at hv
  have h := congrArg ι hv
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_pow, eval_X, div_eq_mul_inv, map_mul, map_pow, residueWeight, mul_comm]

theorem residue_zero (ι : K →+* R) (hp : P.natDegree + 2 ≤ #s) :
    ∑ t ∈ s, atNode ι s P t = 0 := by
  calc
    _ = ∑ t ∈ s, ∑ j ∈ range (P.natDegree + 1),
        P.coeff j * (ι (residueWeight s t) * (ι t) ^ j) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [atNode, eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [← Finset.mul_sum, monomial_zero ι j (by omega : j + 2 ≤ #s), mul_zero]

theorem residue_linear (ι : K →+* R) (hp : P.natDegree + 3 ≤ #s) :
    ∑ t ∈ s, ι t * atNode ι s P t = 0 := by
  have hl : (X * P).natDegree + 2 ≤ #s := by
    have h := natDegree_mul_le (p := X) (q := P)
    have hx : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  rw [← residue_zero ι hl]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [atNode, atNode, eval_mul, eval_X, mul_left_comm (ι t)]

end

end TruthMines.OddRadon
