module

public import TruthMines.Results.SphericalPoints.System

/-!
# Jacobian and Hessian identities of the universal forms

The differential system makes the two sides of each identity solutions
of the same linear flow equation. At `t = 0` the Jacobian identity is the
difference of two logarithmic slopes. The Hessian identity there is
the differential system itself.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R]

def jac (a b : ℕ) (f g : R[X]) : R[X] :=
  (a : R[X])*f*derivative g - (b : R[X])*g*derivative f

def hes (a : ℕ) (f : R[X]) : R[X] :=
  (a : R[X])*f*derivative (derivative f) - (a-1 : R[X])*derivative f^2

structure Identities (s : Signature) (A : Slot → R) (F : Slot → R[X]) : Prop where
  degree : ∀ i, (F i).natDegree ≤ s.n i
  jacobi : ∀ i, jac (s.n i.next) (s.n i.prev) (F i.next) (F i.prev) =
    (s.n i.next : R[X])*s.n i.prev*C (A i)*F i^(s.p i-1)
  hessian : ∀ i, hes (s.n i) (F i) =
    (s.n i : R[X])^2*(s.n i-1 : R[X])*C (A i.next)*C (A i.prev)*
      F i.next^(s.p i.next-2)*F i.prev^(s.p i.prev-2)

namespace System

variable [Differential R]

private lemma jac_weight {a b : ℕ} {u v : R} {f g : R[X]}
    (hf : Weight u f) (hg : Weight v g) : Weight (u+v) (jac a b f g) := by
  have h := (hg.scale b).mul hf.diff
  rw [add_comm v] at h
  exact ((hf.scale a).mul hg.diff).sub h

private lemma hes_weight {a : ℕ} {u : R} {f : R[X]}
    (hf : Weight u f) : Weight (u+u) (hes a f) := by
  have h := hf.diff.mul hf.diff
  rw [hes, pow_two, sub_mul, one_mul]
  exact ((hf.scale a).mul hf.diff.diff).sub ((h.scale a).sub h)

variable {s : Signature} {L : Slot → R} (h : System s L)

include h

private lemma prod_deriv (i : Slot) :
    Differential.deriv (shift L i.next * shift L i.prev) =
      (((s.p i.next-2 : R)*w s L i.next + (s.p i.prev-2 : R)*w s L i.prev)
        - (w s L i + w s L i))*(shift L i.next * shift L i.prev) := by
  rw [Derivation.leibniz, h.shift_deriv, h.shift_deriv, Slot.next_next, Slot.next_prev,
    Slot.prev_next, Slot.prev_prev, smul_eq_mul, smul_eq_mul]
  ring

variable [CharZero R] [IsDomain R]

theorem identities (F : Slot → R[X]) (hW : ∀ i, Weight (w s L i) (F i))
    (h₀ : ∀ i, eval 0 (F i) = 1) (hd : ∀ i, (F i).natDegree ≤ s.n i) :
    Identities s (shift L) F := by
  have hi (i : Slot) : eval 0 (derivative (F i)) = w s L i := by
    rw [(hW i).initial, h₀, Derivation.map_one_eq_zero, zero_add, mul_one]
  refine ⟨hd, ?_, ?_⟩
  · intro i
    have hc := (hW i).pow (s.p i-1)
    rw [Nat.cast_sub (s.ppos i), Nat.cast_one] at hc
    have hw := ((hc.change (h.shift_deriv i)).scale (s.n i.prev)).scale (s.n i.next)
    simp only [← mul_assoc] at hw
    apply (jac_weight (hW i.next) (hW i.prev)).unique hw
    simp only [jac, eval_sub, eval_mul, eval_natCast, hi, h₀, eval_C, eval_pow,
      one_pow, shift, w]
    ring
  · intro i
    have hc := ((hW i.next).pow (s.p i.next-2)).mul ((hW i.prev).pow (s.p i.prev-2))
    rw [Nat.cast_sub (s.hp _), Nat.cast_sub (s.hp _), Nat.cast_ofNat] at hc
    have he := hc.change (h.prod_deriv i)
    have hw := (((he.scale (s.n i)).sub he).scale (s.n i)).scale (s.n i)
    rw [map_mul] at hw
    apply (hes_weight (hW i)).unique
    · convert hw using 1
      ring
    rw [hes, eval_sub, eval_mul, eval_mul, eval_mul, eval_pow, (hW i).diff.initial, hi,
      w, Derivation.leibniz, Derivation.map_natCast, h i]
    simp only [eval_sub, eval_mul, eval_pow, eval_natCast, eval_one, h₀, eval_C, one_pow,
      shift, Slot.next_next, Slot.next_prev, Slot.prev_next, Slot.prev_prev, smul_eq_mul]
    ring

end System

end SphericalPoints
