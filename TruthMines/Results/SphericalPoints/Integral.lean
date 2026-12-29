module

public import TruthMines.Results.SphericalPoints.Denominators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A common denominator depending only on the signature

The uniformity here includes the coefficients of the original equation,
the choice of primitive solution and the choice of integral tangent.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

def cast (x : Slot → ℤ) (i : Slot) : ℚ := x i

structure Integral (s : Signature) where
  A : Slot → ℤ
  F : Slot → ℚ[X]
  x : Slot → ℤ
  y : Slot → ℤ
  eqs : Identities s (cast A) F
  val : ∀ i, eval 0 (F i) = x i
  slope : ∀ i, eval 0 (derivative (F i)) = s.n i * (y i : ℚ)
  cop : IsCoprime (x .a) (x .b)

variable (s : Signature)

lemma Signature.le_m (i : Slot) : s.n i ≤ s.m :=
  (Nat.le_mul_of_pos_right _ (s.ppos i)).trans_eq (s.product i)

lemma bounded_coeff (i : Slot) (k : ℕ) :
    (fun t : Integral s => (t.F i).coeff k) ∈ boundedDen (Integral s) := by
  refine family (fun t : Integral s => t.eqs) (boundedDen_divides _)
    (fun j => boundedDen_int (fun t : Integral s => t.A j)) ?_ ?_ ?_ i k
  · intro j
    simp only [Integral.val]
    exact boundedDen_int (fun t : Integral s => t.x j)
  · intro j
    simpa only [Integral.slope, Int.cast_mul, Int.cast_natCast] using
      boundedDen_int (fun t : Integral s => s.n j * t.y j)
  · simpa only [Integral.val] using boundedDen_spans (fun t : Integral s => t.x) Integral.cop

theorem uniform_denominator :
    ∃ d : ℕ, 0 < d ∧ ∀ (t : Integral s) (i : Slot) (k : ℕ), Clears d ((t.F i).coeff k) := by
  let I := Slot × Fin (s.m+1)
  have he (j : I) : ∃ d : ℕ, 0 < d ∧ ∀ t : Integral s, Clears d ((t.F j.1).coeff j.2) :=
    bounded_coeff s j.1 j.2
  choose D hD h using he
  refine ⟨∏ j, D j, Finset.prod_pos (fun j _ => hD j), fun t i k => ?_⟩
  by_cases hk : k ≤ s.m
  · let j : I := (i,⟨k,Nat.lt_succ_of_le hk⟩)
    exact (h j t).dvd (dvd_prod_of_mem D (mem_univ j))
  · have hl := (t.eqs.degree i).trans (s.le_m i)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (t.F i).natDegree < k)]
    exact ⟨0,by simp⟩

def denom := (uniform_denominator s).choose

lemma denom_pos : 0 < denom s := (uniform_denominator s).choose_spec.1

lemma Integral.clears {s : Signature} (t : Integral s) (i : Slot) (k : ℕ) :
    Clears (denom s) ((t.F i).coeff k) :=
  (uniform_denominator s).choose_spec.2 t i k

end SphericalPoints
