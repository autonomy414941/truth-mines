module

public import TruthMines.Results.ThreeAdic.Dense

/-!
# Excluding common integral roots

We only need to certify a Bézout identity modulo two. If the two
polynomials vanished at an algebraic integer, that identity would
make 1/2 an algebraic integer.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.TotallyPadic

lemma half_nonintegral : ¬ IsIntegral ℤ ((1:A)/2) := by
  intro hi
  have hh : IsIntegral ℤ ((1:ℚ)/2) := by
    apply (isIntegral_algebraMap_iff (B := A)).mp
    simpa using hi
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hh
  change (z : ℚ) = 1/2 at hz
  have he : z * 2 = 1 := by exact_mod_cast (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hz
  omega

namespace Dense

lemma integral_atPoint {x : A} (hx : IsIntegral ℤ x) (s : List ℤ) :
    IsIntegral ℤ (atPoint x s) := by
  induction s with
  | nil => exact isIntegral_zero
  | cons a t ih => exact (isIntegral_intCast a).add (hx.mul ih)

def even (s : List ℤ) : Bool := s.all fun a ↦ a % 2 == 0

private lemma half_integral {x : A} (hx : IsIntegral ℤ x) (s : List ℤ) (he : even s) :
    IsIntegral ℤ (atPoint x s / 2) := by
  induction s with
  | nil => simp only [atPoint, zero_div]; exact isIntegral_zero
  | cons a t ih =>
    rw [even, List.all_cons, Bool.and_eq_true] at he
    obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp he.1)
    rw [atPoint, hb, Int.cast_mul, Int.cast_ofNat,
      show ((2:A) * b + x * atPoint x t) / 2 = b + x * (atPoint x t / 2) by ring]
    exact (isIntegral_intCast b).add (hx.mul (ih he.2))

lemma no_common {x : A} (hx : IsIntegral ℤ x) (f g a b : List ℤ)
    (he : even (plus [1] (plus (times a f) (times b g)))) :
    atPoint x f ≠ 0 ∨ atPoint x g ≠ 0 := by
  by_contra! h
  have hi := half_integral hx _ he
  simp only [atPoint_plus, atPoint_times, h.1, h.2, mul_zero, add_zero, atPoint,
    Int.cast_one] at hi
  exact half_nonintegral hi

end Dense

end TruthMines.Results.ThreeAdic
