module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantGeometry
public import TruthMines.Results.FanSubfieldObstruction.NrcReciprocalLift

/-!
# The two reciprocal endpoints of the conjugate secant

The roots of the pole quadratic give actual 11-point NRC kernels. Over
GF(81) the two roots are distinct and lie outside the base field.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- The two reciprocal endpoints give actual parent kernels, as well as NRCs. -/
theorem pole_has_kernel (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s)
    [CharP K 3] (hp : t^2 = φ delta) :
    LiesOnNRC (lift φ t) ∧ ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (lift φ t) 2 y :=
  (reciprocal_has_kernel φ _ ((reciprocalClass_iff φ t ht).mpr hp)).2

theorem outside_of_pole (φ : F9 →+* K) {t : K} (hp : t^2 = φ delta) (x : F9) :
    t ≠ φ x := by
  intro e
  rw [e, ← map_pow] at hp
  exact (show ∀ y : F9, y^2 ≠ delta by decide) x (φ.injective hp)

/-- Over GF(81) the pole quadratic cuts the secant in two distinct admissible points. -/
theorem gf81_poles (φ : F9 →+* GaloisField 3 4) :
    ∃ t : GaloisField 3 4, t ≠ -t ∧ ∀ u, u^2 = φ delta ↔ u = t ∨ u = -t := by
  classical
  let K := GaloisField 3 4
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 81 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide)]
    decide
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have hd := (map_ne_zero φ).mpr (show delta ≠ 0 by decide)
  have hs : IsSquare (φ delta) := by
    apply (FiniteField.isSquare_iff hchar hd).mpr
    rw [hcard]
    change φ delta ^ 40 = 1
    have h8 : delta ^ 8 = 1 := by decide
    rw [← map_pow, show delta ^ 40 = (delta ^ 8) ^ 5 by ring, h8, one_pow, map_one]
  obtain ⟨t,ht⟩ := hs
  have hp : t^2 = φ delta := by rw [pow_two,← ht]
  refine ⟨t,?_,fun u => ?_⟩
  · intro h
    have e : (2 : K)*t = 0 := by linear_combination h
    have hn2 : (2 : F9) ≠ 0 := by decide
    have h2 : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr hn2
    have ez := (mul_eq_zero.mp e).resolve_left h2
    exact outside_of_pole φ hp 0 (by rw [map_zero]; exact ez)
  · rw [← hp, sq_eq_sq_iff_eq_or_eq_neg]

end TruthMines.FanSubfieldObstruction.NrcSecant
