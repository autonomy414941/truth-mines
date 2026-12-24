module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Annihilators for the residue pairing

We use multiplicative coordinates on the symmetric power of the line.
The argument applies to every reduced set of nodes, including the ones
left after imposing some of the critical values.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K}
  {a b : ℕ} {w r : K → K} {z : K} {A B : K[X]}

/-- Residue pairing for the reduced divisor of finite nodes. -/
def test (s : Finset K) (w : K → K) (A : K[X]) : K :=
  ∑ t ∈ s, w t * A.eval t / ∏ u ∈ s.erase t, (t-u)

/-- The coordinates of the lift of the flag to the moving chart. -/
def moving (r : K → K) (z t : K) : K := (r t + z)⁻¹

/-- Injectivity on the shorter side of a homogeneous multiplication pairing.
Polynomials of natural degree at most a represent binary forms of degree a. -/
def Separates (s : Finset K) (w : K → K) (a b : ℕ) : Prop :=
  ∀ A : K[X], A.natDegree ≤ a →
    (∀ B : K[X], B.natDegree ≤ b → test s w (A * B) = 0) → A = 0

omit [DecidableEq K] in
theorem degree_bound (h : A.natDegree < b) : A.degree < ↑b :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)


theorem residue (hA : A.natDegree < #s) :
    (∑ t ∈ s, A.eval t / ∏ u ∈ s.erase t, (t-u)) =
      A.coeff (#s - 1) :=
  (Lagrange.coeff_eq_sum (s := s) (v := id) Function.injective_id.injOn
    (degree_bound hA)).symm

theorem annihilator (hcard : b + 2 ≤ #s) (y : K → K)
    (h : ∀ P : K[X], P.natDegree ≤ b → test s y P = 0) :
    ∃ Q : K[X], Q.natDegree ≤ #s - b - 2 ∧ ∀ t ∈ s, Q.eval t = y t := by
  have hi : Set.InjOn id (s : Set K) := Function.injective_id.injOn
  let Q := Lagrange.interpolate s id y
  have heval : ∀ t ∈ s, Q.eval t = y t := fun t ht =>
    Lagrange.eval_interpolate_at_node y hi ht
  refine ⟨Q, ?_, heval⟩
  by_contra! hbig
  have hn : Q ≠ 0 := by
    intro hzero
    simp [hzero] at hbig
  have hdeg : Q.natDegree < #s := by
    have hq : Q.degree < ↑(#s) := Lagrange.degree_interpolate_lt _ hi
    rw [degree_eq_natDegree hn] at hq
    exact_mod_cast hq
  let d := #s - 1 - Q.natDegree
  have hd : d ≤ b := by dsimp [d]; omega
  have he : Q.natDegree + d = #s - 1 := by dsimp [d]; omega
  have hqX : (Q * X^d).natDegree < #s :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
  have H := h (X^d) (by rw [natDegree_X_pow]; exact hd)
  have hcoeff : (Q * X^d).coeff (#s - 1) = 0 := by
    rw [← residue hqX, ← H]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [eval_mul, heval t ht]
  rw [← he, coeff_mul_X_pow] at hcoeff
  exact leadingCoeff_ne_zero.mpr hn hcoeff

end

end TruthMines.OddRadon
