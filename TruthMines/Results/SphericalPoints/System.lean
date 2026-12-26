module

public import TruthMines.Results.SphericalPoints.Signature

/-!
# A polynomial solution in each coordinate of the Darboux–Halphen system
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R] [Differential R]

def System (s : Signature) (L : Slot → R) : Prop :=
  ∀ i, Differential.deriv (L i) =
    -(L i)^2 - (s.n i - 1 : R)*(L i.next-L i)*(L i.prev-L i)

def shift (L : Slot → R) (i : Slot) := L i.prev - L i.next

def w (s : Signature) (L : Slot → R) (i : Slot) : R := s.n i * L i

namespace System

variable {s : Signature} {L : Slot → R} (h : System s L)

include h

theorem shift_deriv (i : Slot) :
    Differential.deriv (shift L i) =
      (((s.p i - 1 : R) * w s L i) - (w s L i.next + w s L i.prev)) * shift L i := by
  rw [shift, map_sub, h, h]
  simp only [Slot.next_next, Slot.next_prev, Slot.prev_next, Slot.prev_prev, w]
  linear_combination (L i * (L i.prev-L i.next)) *
    (s.balance_cast (R := R) i - s.prod_cast (R := R) i)

variable [CharZero R] [IsDomain R] [Algebra ℚ R]

theorem forms (i : Slot) : HasForm (s.n i) (L i) := by
  have hj := h i.next
  have hk := h i.prev
  simp only [Slot.next_next, Slot.next_prev, Slot.prev_next, Slot.prev_prev] at hj hk
  rcases s.stop i with ht|⟨he,h₂⟩|⟨he,h₂⟩
  · apply Table.hasForm ht (L i) (L i.next - L i) (L i.prev - L i) (h i)
    · rw [map_sub, hj, h i]
      ring
    · rw [map_sub, hk, h i]
      ring
  · rw [h₂] at hk
    rw [← he] at hj
    exact Dihedral.hasForm _ _ (L i.next) (L i.prev) (h i) hj (by rw [hk]; push_cast; ring)
  · rw [h₂] at hj
    rw [← he] at hk
    exact Dihedral.hasForm _ _ (L i.prev) (L i.next)
      (by rw [h i]; ring) (by rw [hk]; ring) (by rw [hj]; push_cast; ring)

end System

end SphericalPoints
