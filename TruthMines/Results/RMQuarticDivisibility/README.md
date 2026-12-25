# Quartic Divisibility for Abelian Fourfolds with Real Multiplication

Machine-checked Lean 4 proof of **Conjecture 6.10** and the all-lattices strengthenings of
**Theorems 6.7 and 6.13** of K. Saller (*The semiregularity step in Markman's approach to Weil
classes for quartic CM fields*, `DOI: 10.5281/zenodo.23682740`, §§2, 5, 6), removing the
local-splitting hypothesis across every real quadratic field `F`, every nondegenerate `F`-bilinear
alternating form `E` on `F⁴`, and every full `ℤ`-lattice `Λ ⊂ F⁴`.

## Main Theorems

Specified in [`Statement.lean`](Statement.lean) and proved in [`Solution.lean`](Solution.lean):

- **`saller_conjecture_6_10`** (`Claim.saller_conjecture_6_10`): For every exterior-integral class
  `c ∈ L_R(Λ)`, the quartic invariant satisfies `Π(c) ∈ 4 d_F ℤ`.
- **`saller_theorem_6_7_all_lattices`** (`Claim.saller_theorem_6_7_all_lattices`): Every integral
  class `c ∈ e^{-L_h} B(Θ_f, q)` (`q ∈ ℚ_{>0}`, `f ≠ 0`) off the two rational secant planes has
  `χ(c) = 2(a' + b') ≥ 12` with `a', b' ≥ 1` and `|d_F| ∣ a' b'`.
- **`saller_theorem_6_13_all_lattices`** (`Claim.saller_theorem_6_13_all_lattices`): When `q ∈ F`
  is totally positive with `N(q)` non-square in `ℚ`, every nonzero integral class
  `c ∈ e^{-L_h} B(Θ_f, q)` satisfies `χ(c) ∈ 2ℤ`, `Π(c) ∈ 4 d_F ℤ_{>0}`, `χ(c) ≥ 4 √d_F`, and
  `χ(c) ≥ 10`.
- **`isTwistedCMSecantClass_iff_untwisted_mul_sq`**
  (`Claim.isTwistedCMSecantClass_iff_untwisted_mul_sq`): Secant-space rescaling equivalence
  `e^{-L_h} B(Θ_f, q) = e^{-L_h} B(Θ, q f²)` for all `f ≠ 0`.

## Module Structure

- `Statement.lean`: Public exterior-form, Hermitian-model, and surface-model definitions together
  with closed `Claim.*` propositions.
- `Solution.lean`: Public theorems discharging every `Claim.*` proposition in `Statement.lean`.
- `Basic.lean`, `QuadraticField.lean`, `ExteriorBridge.lean`, `LocalDivisibility.lean`, `Main.lean`:
  Polynomial polar identity, real quadratic field arithmetic, Poincaré-dual exterior integrality
  bridge, local degree-4 divisibility (Theorem 5.6), and proofs of Conjecture 6.10 and Theorems
  6.7 and 6.13.
