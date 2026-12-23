module

public import TruthMines.BiquadraticDicksonK3.Product

/-!
# Rational generators of the function fields

In particular, an endomorphism of the product can be checked on the
four covering coordinates and constants.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K L : Type*} [Field K] [Field L]

structure FieldClosed (P : K → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  mul : ∀ a b, P a → P b → P (a * b)
  div : ∀ a b, P a → P b → P (a / b)

namespace FieldClosed

variable {P : L → Prop} (h : FieldClosed P)
include h

theorem pow {x : L} (hx : P x) (n : ℕ) : P (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ]; exact h.mul _ _ ih hx

theorem pull (i : K →+* L) : FieldClosed (fun x => P (i x)) := by
  refine ⟨by simpa using h.one, fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · simpa only [map_add] using h.add _ _ ha hb
  · simpa only [map_mul] using h.mul _ _ ha hb
  · simpa only [map_div₀] using h.div _ _ ha hb

theorem polynomial (i : K →+* L) (hi : ∀ k, P (i k)) {x : L} (hx : P x)
    (f : K[X]) : P (f.eval₂ i x) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval₂_add]; exact h.add _ _ hf hg
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    exact h.mul _ _ (hi k) (h.pow hx _)

omit h in
theorem rational {Q : RatFunc K → Prop} (e : FieldClosed Q)
    (hc : ∀ k, Q (RatFunc.C k)) (hx : Q RatFunc.X) (u : RatFunc K) : Q u := by
  have hp (f : K[X]) : Q (algebraMap K[X] (RatFunc K) f) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact e.add _ _ hf hg
    | monomial n k =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact e.mul _ _ (hc k) (e.pow hx _)
  induction u using RatFunc.induction_on with
  | f p q _ => exact e.div _ _ (hp p) (hp q)

omit h in
theorem simple {f : K[X]} [Fact (Irreducible f)] {Q : AdjoinRoot f → Prop}
    (e : FieldClosed Q) (hi : ∀ k, Q (AdjoinRoot.of f k)) (hx : Q (AdjoinRoot.root f))
    (u : AdjoinRoot f) : Q u := by
  induction u using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    exact e.polynomial _ hi hx _

end FieldClosed

theorem closed_equal (i j : K →+* L) : FieldClosed (fun x => i x = j x) := by
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> intro a b ha hb <;> simp [ha, hb]

theorem closed_mem (S : Subfield K) : FieldClosed (fun x => x ∈ S) :=
  ⟨S.one_mem, fun _ _ => S.add_mem, fun _ _ => S.mul_mem, fun _ _ => S.div_mem⟩

variable [CharZero K]

theorem Mark.generators (a : Mark K) {P : a.Model → Prop} (h : FieldClosed P)
    (hc : ∀ k, P (a.coef k)) (hx : P a.x) (hv : P a.v) : ∀ u, P u := by
  apply FieldClosed.simple h
  · exact (h.pull a.i).rational hc hx
  · have eq : AdjoinRoot.root (coverPolynomial a.t) = a.v * a.x := by
      rw [Mark.v, div_mul_cancel₀ _ a.x_ne]
    rw [eq]
    exact h.mul _ _ hv hx

theorem Parameters.generators (p : Parameters K) {P : p.Product → Prop} (h : FieldClosed P)
    (hc : ∀ k, P (p.const k)) (hx : P p.generic.x) (hy : P p.generic.y)
    (hv : P p.generic.v₁) (hw : P p.generic.v₂) : ∀ u, P u :=
  p.right.generators h (p.left.generators (h.pull p.right.coef) hc hx hv) hy hw


end TruthMines.BiquadraticDicksonK3
