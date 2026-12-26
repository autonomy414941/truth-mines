module

public import TruthMines.Results.SphericalPoints.Expansion
public import TruthMines.Results.SphericalPoints.Rows

/-!
# Termination gives a polynomial solution
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R] [Differential R]

def HasForm (n : ℕ) (L : R) : Prop :=
  ∃ F : R[X], Weight (n*L) F ∧ eval 0 F = 1 ∧ F.natDegree ≤ n

namespace Table

variable [CharZero R] [IsDomain R]

private lemma normalized (n j k : ℕ) (L a b : R)
    (ha : Differential.deriv a = a*(-2*L - j*a + (n+(j : R)-2)*b))
    (hb : Differential.deriv b = b*(-2*L - k*b + (n+(k : R)-2)*a))
    (q : ℕ → R) (hq : ∀ d, d.factorial * q d = Q n j k a b d) :
    Expansion.Rec L ((n-1 : R)*a*b) n q := by
  intro d hd
  have hp : (d : R)*Q n j k a b (d-1) =
      d.factorial*(if d = 0 then 0 else q (d-1)) := by
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← hq, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  have hs := step Differential.deriv n j k L a b ha hb d
  rw [← hq (d+1), ← hq d, Derivation.leibniz, Derivation.map_natCast, smul_eq_mul,
    smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hs
  rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_one]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d) :
    (d.factorial : R) ≠ 0)
  linear_combination -hs + ((n-1 : R)*a*b*(n-d+1 : R))*hp

variable [Algebra ℚ R]

theorem hasForm {n j k : ℕ} (ht : Stops n j k) (L a b : R)
    (h : Differential.deriv L = -L^2-(n-1 : R)*a*b)
    (ha : Differential.deriv a = a*(-2*L - j*a + (n+(j : R)-2)*b))
    (hb : Differential.deriv b = b*(-2*L - k*b + (n+(k : R)-2)*a)) :
    HasForm n L := by
  let q := fun d : ℕ => algebraMap ℚ R (d.factorial : ℚ)⁻¹ * Q n j k a b d
  have hq : ∀ d : ℕ, (d.factorial : R) * q d = Q n j k a b d := by
    intro d
    unfold q
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), map_one, one_mul]
  have he : q (n+1) = 0 := by simp [q, Q_stop a b ht]
  refine ⟨Expansion.form L n q, Expansion.weight L _ n q h
    (normalized n j k L a b ha hb q hq) he, ?_, Expansion.degree L n q⟩
  rw [Expansion.initial]
  simpa [Q_zero] using hq 0

end Table

end SphericalPoints
