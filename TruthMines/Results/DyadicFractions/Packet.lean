module

public import TruthMines.Results.DyadicFractions.Invariance

/-!
# Supports of arrays of minors

Under one backward step the polynomials are evaluated at the square,
mixed by the simultaneous digit change, and multiplied by a power
depending on the output bit pattern. A common shift of all degrees
has no effect on the arguments below.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {O : Type} {A : J → Prop} {t : K} {D : ℕ}

abbrev Packet (O J K : Type) [Field K] := O → Bits J → K[X]

def layerAt (P : Packet O J K) (o : O) (k : ℕ) (b : Bits J) := (P o b).coeff k

def Restricted (P : Packet O J K) := ∀ o k, Parity (layerAt P o k)

def Travels (t : K) (A : J → Prop) (P Q : Packet O J K) :=
  ∃ h : ℕ, ∀ o k b, (act A (shock t) *ᵥ layerAt P o k) b ≠ 0 →
    ∃ k', k' + h = 2*k + level b ∧ layerAt Q o k' b ≠ 0

/-- A bounded family closed under at least one backward step per member. -/
structure Family (t : K) (D : ℕ) (R : Set (Packet O J K)) : Prop where
  ordinary : Ordinary t
  degree : ∀ P ∈ R, ∀ o b, (P o b).natDegree ≤ D
  parity : ∀ P ∈ R, Restricted P
  step : ∀ P ∈ R, ∃ A Q, Q ∈ R ∧ Travels t A P Q

def score (r : J → ℝ) (k : ℕ) (b : Bits J) : ℝ :=
  2*k + ∑ j, signAt 1 (b j) (r j)

def past (A : J → Prop) (r : J → ℝ) (j : J) : ℝ := if A j then 0 else (1+r j)/2

theorem cost_zero (A : J → Prop) (r : J → ℝ) (b : Bits J) :
    cost A r 0 b = -cost A r 1 b := by
  rw [cost,cost,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  generalize b j = i
  fin_cases i <;> by_cases hj : A j <;> simp [signAt,hj]

theorem score_eq {b c : Bits J} (hc : Agree A b c) {k k' h : ℕ}
    (hk : k' + h = 2*k + level c) (r : J → ℝ) :
    score r k' c = 2 * score (past A r) k b + Fintype.card J - 2*h +
      cost A (fun j => 1+r j) 1 c := by
  have he : 2 * (level c : ℝ) + ∑ j, signAt 1 (c j) (r j) =
      2 * (∑ j, signAt 1 (b j) (past A r j)) + Fintype.card J +
        cost A (fun j => 1+r j) 1 c := by
    rw [show (Fintype.card J : ℝ) = ∑ _j : J, (1 : ℝ) by simp,level,Nat.cast_sum,
      Finset.mul_sum,Finset.mul_sum,cost,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : A j
    · generalize b j = i, c j = l
      fin_cases i <;> fin_cases l <;> simp [hj,past,signAt] <;> ring
    · rw [hc _ hj]
      generalize c j = l
      fin_cases l <;> simp [hj,past,signAt] <;> ring
  unfold score
  have ha : (k' : ℝ) + h = 2 * k + level c := by exact_mod_cast hk
  linarith

variable {R : Set (Packet O J K)} {P Q : Packet O J K}

theorem Family.bounds (f : Family t D R) (hp : P ∈ R) {o : O} {k : ℕ} {b : Bits J}
    (hb : layerAt P o k b ≠ 0) : k ≤ D :=
  (Polynomial.le_natDegree_of_ne_zero hb).trans (f.degree _ hp o b)

/-- Uniform upper bound on the difference of any two scores. -/
def Width (P : Packet O J K) (r : J → ℝ) (w : ℝ) :=
  ∀ o k b, layerAt P o k b ≠ 0 → ∀ o' k' b', layerAt P o' k' b' ≠ 0 →
    score r k b - score r k' b' ≤ w

end TruthMines.DyadicFractions
