module

public import TruthMines.Results.SphericalPoints.Identities
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Specialization of the universal polynomial solution
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

namespace Identities

variable {R S : Type*} [CommRing R] [CommRing S]
variable {s : Signature} {A : Slot → R} {F : Slot → R[X]}

theorem map (h : Identities s A F) (f : R →+* S) :
    Identities s (fun i => f (A i)) (fun i => (F i).map f) := by
  refine ⟨fun i => natDegree_map_le.trans (h.degree i), ?_, ?_⟩
  · intro i
    simpa only [jac, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_natCast, derivative_map] using
      congrArg (Polynomial.map f) (h.jacobi i)
  · intro i
    simpa only [hes, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_one, derivative_map] using
      congrArg (Polynomial.map f) (h.hessian i)

end Identities

theorem universal (s : Signature) (l : Slot → ℚ) :
    ∃ F : Slot → ℚ[X], Identities s (shift l) F ∧ (∀ i, eval 0 (F i) = 1) ∧
      ∀ i, eval 0 (derivative (F i)) = s.n i * l i := by
  let R := MvPolynomial Slot ℚ
  let L : Slot → R := MvPolynomial.X
  let g (i : Slot) := -(L i)^2 - (s.n i - 1 : R)*(L i.next-L i)*(L i.prev-L i)
  let _ : Differential R := ⟨(MvPolynomial.mkDerivation ℚ g).restrictScalars ℤ⟩
  have h : System s L := by
    intro i
    exact MvPolynomial.mkDerivation_X ℚ g i
  have hs : ∀ i, ∃ F : R[X], Weight (s.n i * L i) F ∧ eval 0 F = 1 ∧
      F.natDegree ≤ s.n i := h.forms
  choose F hw h₀ hd using hs
  let f : R →+* ℚ := MvPolynomial.eval l
  have hx (i : Slot) : f (L i) = l i := MvPolynomial.eval_X _
  refine ⟨fun i => (F i).map f, ?_, ?_, ?_⟩
  · unfold shift
    simpa only [shift, map_sub, hx] using (h.identities F hw h₀ hd).map f
  · intro i
    rw [← map_zero f, eval_map_apply, h₀, map_one]
  · intro i
    rw [derivative_map, ← map_zero f, eval_map_apply, (hw i).initial, h₀,
      Derivation.map_one_eq_zero, zero_add, mul_one, map_mul, hx, map_natCast]

end SphericalPoints
