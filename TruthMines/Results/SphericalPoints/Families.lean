module

public import TruthMines.Results.SphericalPoints.Propagation

/-!
# Simultaneous control of a family of parametrizations

Apply the coefficient propagation argument over a ring of functions.
The parameter set can contain arbitrarily many equations, initial data
and normalized bases.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {ι R : Type*} [CommRing R]

def collect (n : ℕ) (f : ι → R[X]) : (ι → R)[X] :=
  ∑ i ∈ range (n+1), C (fun t => (f t).coeff i) * X^i

def atPoint (t : ι) : (ι → R) →+* R := Pi.evalRingHom (fun _ => R) t

theorem collect_eval {f : ι → R[X]} {n : ℕ} (h : ∀ t, (f t).natDegree ≤ n) (t : ι) :
    (collect n f).map (atPoint t) = f t := by
  rw [collect, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  exact ((f t).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (h t))).symm

lemma atPoint_ext {p q : (ι → R)[X]}
    (h : ∀ t, p.map (atPoint t) = q.map (atPoint t)) : p = q := by
  ext i t
  have he := congrArg (fun f => Polynomial.coeff f i) (h t)
  rw [coeff_map, coeff_map] at he
  exact he

lemma collect_coeff {f : ι → R[X]} {n : ℕ} (h : ∀ t, (f t).natDegree ≤ n) (k : ℕ) :
    (collect n f).coeff k = fun t => (f t).coeff k := by
  funext t
  change atPoint t ((collect n f).coeff k) = _
  rw [← coeff_map, collect_eval h]

variable {s : Signature} {A : ι → Slot → R} {F : ι → Slot → R[X]}

theorem collect_identities (h : ∀ t, Identities s (A t) (F t)) :
    Identities s (fun i t => A t i) (fun i => collect (s.n i) (fun t => F t i)) := by
  have hd (i : Slot) (t : ι) := (h t).degree i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [collect_coeff (hd i)]
    exact funext fun t => coeff_eq_zero_of_natDegree_lt ((hd i t).trans_lt hk)
  · intro i
    apply atPoint_ext
    intro t
    simp only [jac, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_C, Polynomial.map_pow, ← derivative_map, collect_eval (hd _)]
    exact (h t).jacobi i
  · intro i
    apply atPoint_ext
    intro t
    simp only [hes, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_one,
      ← derivative_map, collect_eval (hd _)]
    exact (h t).hessian i

theorem family (h : ∀ t, Identities s (A t) (F t)) {T : Subring (ι → R)}
    (hT : DividesNat T) (hA : ∀ i, (fun t => A t i) ∈ T)
    (hx : ∀ i, (fun t => eval 0 (F t i)) ∈ T)
    (hy : ∀ i, (fun t => eval 0 (derivative (F t i))) ∈ T)
    (hs : Spans T fun i t => eval 0 (F t i))
    (i : Slot) (k : ℕ) : (fun t => (F t i).coeff k) ∈ T := by
  have hd (j : Slot) (t : ι) := (h t).degree j
  rw [← collect_coeff (hd i)]
  refine (collect_identities h).propagate hT hA ?_ ?_ k i k (Nat.le_succ k)
  · simpa only [collect_coeff (hd _), coeff_zero_eq_eval_zero] using hs
  · intro j l hl
    rw [collect_coeff (hd j)]
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
    · simp only [coeff_zero_eq_eval_zero]
      exact hx j
    · simpa only [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero,
        zero_add, mul_one] using hy j

end SphericalPoints
