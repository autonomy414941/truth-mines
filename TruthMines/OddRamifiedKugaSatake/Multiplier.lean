module

public import TruthMines.OddRamifiedKugaSatake.Affine
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Sqrt

/-!
# A genuine quadratic multiplier

The scalar of the composite on the nonzero differential cannot be a
rational number times the square of an element of the real multiplication
field. This statement is invariant under rescaling by that field. The
norm obstruction is precisely the rational square class of two.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {K : Type*} [Field K] [CharZero K] {s : K}

private theorem two_not_square (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hq : IsSquare ((2 : ℕ) : ℚ) := ⟨r, by simpa [sq] using h.symm⟩
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hq
  rcases le_or_gt n 1 with h₁ | h₁
  · have h₂ := Nat.mul_le_mul h₁ h₁
    omega
  · have h₂ : 2 * 2 ≤ n * n := Nat.mul_le_mul h₁ h₁
    omega

theorem root_irrational (hs : s ^ 2 = 2) (r : ℚ) : s ≠ (r : K) := by
  intro h
  apply two_not_square r
  apply (Rat.cast_injective (α := K))
  push_cast
  rwa [← h]

theorem root_independent (hs : s ^ 2 = 2) (u v : ℚ) (h : (u : K) + (v : K) * s = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · exact ⟨by simpa [hv] using h, hv⟩
  exfalso
  apply root_irrational hs (-u / v)
  push_cast
  rw [eq_div_iff (by exact_mod_cast hv : (v : K) ≠ 0)]
  linear_combination h

/-- The weight cannot be made rational by a change of generator over `ℚ(s)`. -/
theorem multiplier_class (hs : s ^ 2 = 2) (q u v : ℚ) :
    2 - s ≠ (q : K) * ((u : K) + (v : K) * s) ^ 2 := by
  intro h
  obtain ⟨h₁, h₂⟩ := root_independent hs (2 - q * (u ^ 2 + 2 * v ^ 2))
    (-1 - q * (2 * u * v)) (by
      push_cast
      linear_combination h + (q : K) * (v : K) ^ 2 * hs)
  apply two_not_square (q * (u ^ 2 - 2 * v ^ 2))
  linear_combination -(q * (u ^ 2 + 2 * v ^ 2) + 2) * h₁ +
    2 * (2 * q * u * v - 1) * h₂

/-- On the concrete geometric generic fibre, the action of the incidence
correspondence followed by its transpose is not a scalar of the form
`q * (u + v * s)²` for any three rationals. Both sheets are included. -/
theorem geometric_nonsimilarity {B : Type*} [Field B] [CharZero B] (s p q r : B)
    (hs : s ^ 2 = 2) (hr : r ≠ 0) :
    let f := algebraMap B (GeometricField B)
    let t := pencil B
    let x := horizontal B
    let k := binary (f p) (f q) (f r) t
    ∃ y : GeometricField B, y ^ 2 = sextic 1 t k x ∧
      ∀ m u v : ℚ, toSextic (f s) 1 t k (toOctic (f s) 1 t k (sexticForm B t)) (x, y) ≠
        ((m : GeometricField B) * (u + v * f s) ^ 2) • sexticForm B t (x, y) := by
  intro f t x k
  obtain ⟨⟨y, hy⟩, h⟩ := geometric_twist s p q r hs hr
  obtain ⟨hn, he⟩ := h y hy
  refine ⟨y, hy, fun m u v e => ?_⟩
  have hs' : (f s) ^ 2 = 2 := by rw [← map_pow, hs, map_ofNat]
  apply multiplier_class hs' m u v
  apply smul_left_injective _ hn
  exact he.symm.trans e

end TruthMines.OddRamifiedKugaSatake
