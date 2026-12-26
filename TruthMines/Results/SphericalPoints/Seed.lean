module

public import TruthMines.Results.SphericalPoints.Universal
public import Mathlib.Tactic.FieldSimp

/-!
# Integral initial data and rational forms
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R] {s : Signature}

def cross (x y : Slot → R) (i : Slot) := x i.next*y i.prev - x i.prev*y i.next

def Gradient (s : Signature) (A x : Slot → R) (i : Slot) := A i * x i^(s.p i-1)

def Tangent (s : Signature) (A x y : Slot → R) : Prop :=
  ∀ i, cross x y i = Gradient s A x i

namespace Identities

private lemma jac_scale (a b : ℕ) (u v : R) (f g : R[X]) :
    jac a b (C u * f) (C v * g) = C u * C v * jac a b f g := by
  rw [jac, jac, derivative_C_mul, derivative_C_mul]
  ring

private lemma hes_scale (a : ℕ) (u : R) (f : R[X]) :
    hes a (C u * f) = C u ^ 2 * hes a f := by
  simp only [hes, derivative_C_mul]
  ring

theorem scale [IsDomain R] {A B x : Slot → R} {F : Slot → R[X]}
    (h : Identities s B F) (hx : ∀ i, x i ≠ 0)
    (he : ∀ i, x i.next * x i.prev * B i = Gradient s A x i) :
    Identities s A (fun i => C (x i)*F i) := by
  have hm (i : Slot) : x i ^ 2 * B i.next * B i.prev =
      A i.next * A i.prev * x i.next^(s.p i.next-2) * x i.prev^(s.p i.prev-2) := by
    have hg (j : Slot) : x j.next * x j.prev * B j =
        A j * (x j^(s.p j-2) * x j) := by
      rw [he j, Gradient, ← pow_succ, show s.p j - 2 + 1 = s.p j-1 by have := s.hp j; omega]
    have hj := hg i.next
    have hk := hg i.prev
    simp only [Slot.next_next, Slot.next_prev, Slot.prev_next, Slot.prev_prev] at hj hk
    apply mul_left_cancel₀ (mul_ne_zero (hx i.next) (hx i.prev))
    linear_combination x i.next*x i*B i.prev*hj +
      A i.next * (x i.next^(s.p i.next-2) * x i.next) * hk
  refine ⟨fun i => (natDegree_C_mul_le _ _).trans (h.degree i), ?_, ?_⟩
  · intro i
    have hc := congrArg (C : R →+* R[X]) (he i)
    simp only [Gradient, map_mul, map_pow] at hc
    rw [jac_scale, h.jacobi, mul_pow]
    linear_combination (s.n i.next : R[X])*s.n i.prev*F i^(s.p i-1)*hc
  · intro i
    have hc := congrArg (C : R →+* R[X]) (hm i)
    simp only [map_mul, map_pow] at hc
    rw [hes_scale, h.hessian, mul_pow _ _ (s.p i.next-2), mul_pow _ _ (s.p i.prev-2)]
    linear_combination (s.n i : R[X])^2*(s.n i-1 : R[X])*F i.next^(s.p i.next-2)*
      F i.prev^(s.p i.prev-2)*hc

end Identities

theorem seed (A x y : Slot → ℚ) (hx : ∀ i, x i ≠ 0)
    (ht : Tangent s A x y) :
    ∃ F : Slot → ℚ[X], Identities s A F ∧ (∀ i, eval 0 (F i) = x i) ∧
      ∀ i, eval 0 (derivative (F i)) = s.n i * y i := by
  let l := fun i => y i / x i
  obtain ⟨F,h,h₀,h₁⟩ := universal s l
  refine ⟨fun i => C (x i)*F i, h.scale hx ?_, ?_, ?_⟩
  · intro i
    rw [← ht, cross, shift]
    dsimp [l]
    field_simp [hx]
  · intro i
    simp [h₀]
  · intro i
    rw [derivative_C_mul, eval_mul, h₁, eval_C]
    dsimp [l]
    field_simp [hx]

end SphericalPoints
