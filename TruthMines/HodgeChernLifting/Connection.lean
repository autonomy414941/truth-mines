module

public import TruthMines.HodgeChernLifting.Ambient
public import TruthMines.HodgeChernLifting.FirstVariation
import Mathlib.Tactic.Abel

/-!
# Mixed Chern traces in the two lifting steps

The curvature step uses the Hodge equation for the original pencil.
The tangent step only uses closedness and Bianchi, since at this
point the curvature already vanishes one order further.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open TruthMines.Core.Geometry.Hodge.PolynomialCylinder

open Polynomial IsLocalRing

variable {A R U W ι : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} {P : Ambient C R} {τ : R →ₗ[A] A} {b : R} {j : ℕ}

/-- A closed trace and a connection pencil through the prescribed curved
differential. The letter b denotes the mixed curvature. -/
structure Connection (P : Ambient C R) (τ : R →ₗ[A] A) (b : R) where
  e : R →ₗ[A] R
  c : R
  curved : IsCurved (mapRingHom P.s)
    (pencil P.D.toAddMonoidHom e.toAddMonoidHom) (total (P.two C.f) b c)
  trace : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom
  closed : ∀ z, τ (e z) = 0

namespace Connection

variable (L : Connection P τ b)

/-- Only the coefficient one below the middle of the (j+1)-st
power is needed for the j-th semiregularity map. -/
def hodge (j : ℕ) : Prop :=
  τ ((total (P.two C.f) b L.c ^ (j+1)).coeff j) = 0

theorem hodge_of_divides
    (h : X ^ (j+1) ∣ coeffMap τ.toAddMonoidHom (total (P.two C.f) b L.c ^ (j+1))) :
    L.hodge j := by
  have e := X_pow_dvd_iff.mp h j (Nat.lt_succ_self _)
  rw [coeff_coeffMap] at e
  exact e

private theorem constant_odd (u : U) :
    mapRingHom P.s (Polynomial.C (P.one u)) = -Polynomial.C (P.one u) := by
  rw [coe_mapRingHom, map_C, P.odd, map_neg]

def mixed (x : Option ι → U) := b + L.e (P.one (x none))

private theorem even_part (x : Option ι → U) :
    mapRingHom P.s (total 0 (L.mixed x) L.c) = total 0 (L.mixed x) L.c := by
  have h := L.curved.twist_even (constant_odd (P := P) (x none))
  rw [total_twist, ← P.object_eq] at h
  have he := (P.perturbed_curved x).even
  change mapRingHom P.s (total (P.two (C.error x none)) (L.mixed x) L.c) = _ at h
  have hh : total 0 (L.mixed x) L.c =
      total (P.two (C.error x none)) (L.mixed x) L.c - Polynomial.C (P.two (C.error x none)) := by
    simp [total]
  rw [hh, map_sub, h, coe_mapRingHom, map_C, he]
  rfl

private theorem invariant [HasUniqueDiv A] (h : L.hodge j) (x : Option ι → U) :
    τ ((total (P.two (C.error x none)) (L.mixed x) L.c ^ (j+1)).coeff j) = 0 := by
  have e := L.curved.pencil_invariant L.trace L.closed (constant_odd (P := P) (x none)) (j+1)
  rw [← P.object_eq] at e
  have e' := congrArg (fun v : A[X] => v.coeff j) e
  simp only [coeff_coeffMap] at e'
  exact e'.trans h

private theorem differentiated (x : Option ι → U) (u : U) (j : ℕ) :
    τ (((Polynomial.C (P.two (C.d u + C.bracket (x none) u)) + X * Polynomial.C (L.e (P.one u))) *
      total (P.two (C.error x none)) (L.mixed x) L.c ^ j).coeff j) = 0 := by
  have e := variation L.curved (pencil_trace L.trace L.closed)
    (constant_odd (P := P) (x none)) (constant_odd (P := P) u) j
  rw [total_twist, ← P.object_eq] at e
  have he : pencil P.D.toAddMonoidHom L.e.toAddMonoidHom (Polynomial.C (P.one u)) +
        Polynomial.C (P.one u) * Polynomial.C (P.one (x none)) +
        Polynomial.C (P.one (x none)) * Polynomial.C (P.one u) =
      Polynomial.C (P.two (C.d u + C.bracket (x none) u)) + X * Polynomial.C (L.e (P.one u)) := by
    simp only [Frame.bracket_apply, map_add, P.differential, P.multiply, pencil_apply,
      coeffMap_C, LinearMap.toAddMonoidHom_coe, map_mul]
    abel
  rw [he] at e
  have e' := congrArg (fun v : A[X] => v.coeff j) e
  simp only [coeff_coeffMap, coeff_zero] at e'
  exact e'

variable [IsLocalRing A]

private theorem replace_mixed {n : ℕ} {x : Option ι → U}
    (hx : x ∈ thick _ (maximalIdeal A)) {z : W} (hz : z ∈ thick W (maximalIdeal A ^ (n+1)))
    (h : τ (P.two z * L.mixed x ^ j) ∈ maximalIdeal A ^ (n+2)) :
    τ (P.two z * b^j) ∈ maximalIdeal A ^ (n+2) := by
  have he : L.mixed x - b ∈ thick R (maximalIdeal A) := by
    rw [mixed, add_sub_cancel_left]
    exact thick_map L.e (thick_map P.one (thick_apply hx none))
  have e := thick_coeff τ (thick_mul (thick_map P.two hz) (thick_pow_sub he j))
  rw [← pow_succ, mul_sub, map_sub] at e
  have ht := Submodule.sub_mem _ h e
  rw [sub_sub_cancel] at ht
  exact ht

/-- A mixed trace is a scalar compatibility identity for the object. -/
theorem object_test [HasUniqueDiv A] (hj : IsUnit ((j+1 : ℕ) : A)) (h : L.hodge j) :
    τ.comp ((LinearMap.mulRight A (b^j)).comp P.two) ∈ C.objectTests := by
  intro n x hx he
  apply L.replace_mixed (j := j) hx (thick_apply he none)
  have h₁ := first_chern τ (s := P.s) L.trace.cyclic (L.mixed x) L.c
    (thick_map P.two (thick_apply he none)) (L.even_part x) j (L.invariant h x)
  rw [nsmul_eq_mul] at h₁
  obtain ⟨r,hr⟩ := hj.exists_left_inv
  have h₂ := Ideal.mul_mem_left _ r h₁
  rw [← mul_assoc, hr, one_mul] at h₂
  rw [pow_succ]
  exact Ideal.mul_mono le_rfl (Ideal.pow_le_self (Nat.succ_ne_zero n)) h₂

include L in
/-- After improving the curvature, the same mixed trace constrains
each tangent defect independently. -/
theorem frame_test (j : ℕ) (i : ι) :
    (τ.comp ((LinearMap.mulRight A (b^j)).comp P.two)).comp
        (LinearMap.proj i) ∈ C.frameTests := by
  intro n x hx he hz
  apply L.replace_mixed (j := j) hx (thick_apply he (some i))
  let u := C.v i + x (some i)
  have h := strip_error τ
    (Polynomial.C (P.two (C.d u + C.bracket (x none) u)) + X * Polynomial.C (L.e (P.one u)))
    (L.mixed x) L.c (thick_map P.two hz) j
  rw [L.differentiated, zero_sub, coeffTest] at h
  have hh := Submodule.neg_mem _ h
  rw [neg_neg] at hh
  exact hh

end Connection
end TruthMines.HodgeChernLifting
