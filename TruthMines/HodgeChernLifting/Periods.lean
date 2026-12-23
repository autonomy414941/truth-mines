module

public import TruthMines.HodgeChernLifting.Transgression
import Mathlib.Tactic.NoncommRing

/-!
# Invariance of Chern periods under a degree-one correction

Take the trace on cochains coefficientwise in the variable for
holomorphic degree. The transgression theorem applies over this
polynomial ring.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open TruthMines.Core.Geometry.Hodge.PolynomialCylinder

variable {A B : Type*} [Ring A] [Ring B]

section Polynomial

open Polynomial

theorem pencil_apply (d e : A →+ A) (v : Polynomial A) :
    pencil d e v = coeffMap d v + X * coeffMap e v := rfl

theorem pencil_trace {s : A →+* A} {d e : A →+ A} {tr : A →+ B}
    (h : IsTrace s d tr) (h' : ∀ x, tr (e x) = 0) :
    IsTrace (mapRingHom s) (pencil d e) (coeffMap tr) where
  cyclic := h.polynomial.cyclic
  closed p := by
    have he : coeffMap tr (coeffMap e p) = 0 := by
      ext i
      simp only [coeff_coeffMap, h', coeff_zero]
    rw [pencil_apply, map_add, h.polynomial.closed, coeffMap_X_mul, he, mul_zero, add_zero]

theorem total_twist (d e : A →+ A) (f b c x : A) :
    twist (pencil d e) (total f b c) (C x) =
      total (twist d f x) (b + e x) c := by
  simp only [twist, pencil_apply, total, coeffMap_C, map_add, map_mul, mul_add]
  abel

private theorem unique_poly [HasUniqueDiv B] : HasUniqueDiv (Polynomial B) where
  nsmul_right_injective := by
    intro n hn a b h
    refine Polynomial.ext fun i => ?_
    apply nsmul_right_injective hn
    simpa only [coeff_smul] using congrArg (fun p : Polynomial B => p.coeff i) h

/-- Chern powers of the whole pencil are independent of the odd correction. -/
theorem IsCurved.pencil_invariant [HasUniqueDiv B] {s : A →+* A}
    {d e : A →+ A} {f b c : A} {tr : A →+ B}
    (h : IsCurved (mapRingHom s) (pencil d e) (total f b c))
    (htr : IsTrace s d tr) (he : ∀ y, tr (e y) = 0)
    {x : A} (hx : mapRingHom s (C x) = -C x) (j : ℕ) :
    coeffMap tr (total (twist d f x) (b + e x) c ^ j) =
      coeffMap tr (total f b c ^ j) := by
  let _ := unique_poly (B := B)
  rw [← total_twist]
  exact h.trace_twist_pow (pencil_trace htr he) hx j

end Polynomial

end TruthMines.HodgeChernLifting
