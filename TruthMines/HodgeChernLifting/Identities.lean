module

public import TruthMines.HodgeChernLifting.Transgression
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Compatibility identities for curvature and its first derivatives

Besides the Bianchi identities, the quadratic and cubic identities
are needed. They hold on the cochains, before taking cohomology and
without imposing the Maurer–Cartan equation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {R A : Type*} [Ring R] [CommRing A]
variable {s : R →+* R} {d : R →+ R} {f : R} {tr : R →+ A}

/-- Change a curved differential by an odd inner derivation. -/
def perturbed (s : R →+* R) (d : R →+ R) (x : R) : R →+ R :=
  d + AddMonoidHom.mulLeft x - (AddMonoidHom.mulRight x).comp s.toAddMonoidHom

theorem perturbed_apply (x u : R) : perturbed s d x u = d u + x*u - s u*x := rfl

theorem perturbed_odd {u : R} (hu : s u = -u) (x : R) :
    perturbed s d x u = d u + x*u + u*x := by
  rw [perturbed_apply, hu, neg_mul, sub_neg_eq_add]

theorem IsCurved.perturb (h : IsCurved s d f) {x : R} (hx : s x = -x) :
    IsCurved s (perturbed s d x) (twist d f x) where
  involutive := h.involutive
  odd u := by
    simp only [perturbed_apply, h.involutive, h.odd, map_add, map_sub, map_mul, hx]
    noncomm_ring
  leibniz u v := by
    simp only [perturbed_apply, h.leibniz, map_mul]
    noncomm_ring
  square u := by
    simp only [perturbed_apply, twist, map_sub, map_add, map_mul, h.leibniz, h.square,
      h.odd, hx, h.involutive]
    noncomm_ring
  even := h.twist_even hx
  bianchi := by rw [perturbed_apply, h.twist_bianchi hx, h.twist_even hx]; abel

theorem IsTrace.perturb (h : IsTrace s d tr) (H : IsCurved s d f) (x : R) :
    IsTrace s (perturbed s d x) tr where
  cyclic := h.cyclic
  closed u := by
    rw [perturbed_apply, map_sub, map_add, h.closed, zero_add, h.cyclic (s u) x,
      H.involutive, sub_self]

theorem IsTrace.anticommutator (h : IsTrace s d tr) {u : R} (hu : s u = -u) (v : R) :
    tr (u*v + v*u) = 0 := by
  rw [map_add, h.cyclic u, hu, mul_neg, map_neg, neg_add_cancel]

theorem IsTrace.trace_square (h : IsTrace s d tr) (h₂ : IsUnit (2:A))
    {u : R} (hu : s u = -u) : tr (u*u) = 0 := by
  apply h₂.mul_left_cancel
  simpa only [mul_zero, two_mul, map_add] using h.anticommutator hu u

/-- The quadratic coefficient in the closed trace of the curvature square. -/
theorem IsCurved.quadratic (h : IsCurved s d f) (T : IsTrace s d tr)
    {u : R} (hu : s u = -u) :
    2 * tr (f * (u*u)) + tr (d u * d u) = 0 := by
  have ht := T.closed (u * d u)
  rw [h.leibniz, h.square, hu, neg_mul, mul_sub, map_add, map_neg, map_sub, T.cyclic u (f*u),
    hu, mul_neg, map_neg, mul_assoc f, ← mul_assoc u u f, T.cyclic (u*u) f, map_mul s,
    hu, neg_mul_neg] at ht
  rw [two_mul]
  convert ht using 1
  abel

/-- The cubic coefficient is a constraint on the differential of a moving frame. -/
theorem IsCurved.cubic (h : IsCurved s d f) (T : IsTrace s d tr)
    (h₃ : IsUnit (3:A)) {u : R} (hu : s u = -u) :
    tr (d u * (u*u)) = 0 := by
  have ht := T.closed (u * (u*u))
  rw [h.leibniz, h.leibniz, hu, neg_mul, neg_mul, map_add, map_neg,
    T.cyclic u, hu, mul_neg, map_neg, neg_neg, add_mul, neg_mul, map_add, map_neg,
    mul_assoc (d u), mul_assoc u, T.cyclic u, hu, mul_neg, map_neg,
    neg_neg, mul_assoc] at ht
  apply h₃.mul_left_cancel
  rw [mul_zero, show (3:A) = 1+1+1 by norm_num, add_mul, add_mul, one_mul, add_assoc]
  exact ht

end TruthMines.HodgeChernLifting
