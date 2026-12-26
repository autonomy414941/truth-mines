module

public import TruthMines.Results.BicyclicDominance.Statement
import TruthMines.Results.BicyclicDominance.Criterion
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Optimal size at each truncation for a fixed augmentation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

private theorem slope (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    ∃ H : Mat p s, IsUnit (H^p-H) := by
  have hn : s ≠ 0 := by omega
  have hp := (Fact.out : p.Prime).one_lt
  have hcard : p-1 < Nat.card (GaloisField p s)ˣ := by
    rw [Nat.card_units, GaloisField.card _ _ hn]
    have h := Nat.pow_lt_pow_right hp (show 1 < s by omega)
    rw [pow_one] at h
    omega
  obtain ⟨u,hu⟩ := exists_pow_ne_one_of_isCyclic (by omega) hcard
  have he : IsUnit ((u : GaloisField p s)^p - u) := by
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    intro h
    apply hu
    apply Units.ext
    apply mul_right_cancel₀ u.ne_zero
    rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel (by omega), h, Units.val_one,
      one_mul]
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p s) (GaloisField.finrank p hn)
  let r : GaloisField p s →+* Matrix (Fin s) (Fin s) (ZMod p) :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp (Algebra.lmul _ _).toRingHom
  let H : Mat p s := Matrix.of fun i j ↦ ((r u i j).val : Series p)
  have hH : residue H = r u := by
    ext i j
    change (PadicInt.toZMod.comp PowerSeries.constantCoeff) ((r u i j).val : Series p) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨H, unit_lift ?_⟩
  rw [map_sub, map_pow, hH, ← map_pow, ← map_sub]
  exact he.map r

/-- The lower envelope is simultaneous, and applies even if the entire
linear part of the presentation vanishes. -/
theorem dominance : Claim.dominance := by
  intro p hpr hp s C
  refine ⟨?_, ?_, ?_⟩
  · intro A H d E a b n hba
    exact ⟨bound_positive .., universal_bound hp A H C E hba n⟩
  · intro hs
    obtain ⟨H, hh⟩ := slope p s hs
    exact ⟨H, fun _ _ _ hba ↦ normalized_order hp H C _ hh hba _⟩
  · intro A H d E
    exact ⟨gap hp A H C E, criterion hp A H C E⟩

end TruthMines.Results.BicyclicDominance
