module

public import TruthMines.Core.Geometry.Hodge.HKR.RelativeHochschild
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Ideal.IdempotentFG

/-!
# The diagonal localization for an étale algebra

The relative enveloping algebra of an étale extension projects onto its
diagonal component by a genuine idempotent localization. This is the
algebraic input for the Weibel–Geller comparison over a fixed ground ring.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

section Idempotent

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- The actual multiplication map of the relative enveloping algebra makes
the diagonal algebra a localization at an idempotent. -/
theorem exists_etaleDiagonalLocalization :
    letI : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
    ∃ e : Envelope A B, IsIdempotentElem e ∧ IsLocalization.Away e B := by
  let _ : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
  let I := KaehlerDifferential.ideal A B
  have hcot : Subsingleton I.Cotangent :=
    inferInstanceAs (Subsingleton (KaehlerDifferential A B))
  have hI : IsIdempotentElem I := (Ideal.cotangent_subsingleton_iff I).mp hcot
  obtain ⟨f, hf, hspan⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg I (KaehlerDifferential.ideal_fg A B)).mp hI
  have he : IsIdempotentElem (1 - f) := by
    change (1 - f) * (1 - f) = 1 - f
    calc
      (1 - f) * (1 - f) = 1 - f + (f * f - f) := by ring
      _ = 1 - f := by rw [hf.eq, sub_self, add_zero]
  refine ⟨1 - f, he, IsLocalization.away_of_isIdempotentElem he ?_ ?_⟩
  · change I = Ideal.span {1 - (1 - f)}
    rw [sub_sub_cancel]
    exact hspan
  · intro b
    use b ⊗ₜ[A] (1 : B)
    change Algebra.TensorProduct.lmul' A (b ⊗ₜ[A] (1 : B)) = b
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

end Idempotent

section Balance

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The natural quotient imposing the relations for tensoring over the old algebra. -/
abbrev balance : Envelope R B →ₐ[R] Envelope A B :=
  Algebra.TensorProduct.mapOfCompatibleSMul A R R B B

theorem balance_surjective : Function.Surjective (balance R A B) :=
  Algebra.TensorProduct.mapOfCompatibleSMul_surjective A R R B B

@[simp] theorem multiplication_balance (z : Envelope R B) :
    multiplication A B (balance R A B z) = multiplication R B z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy =>
    rw [map_add (balance R A B), map_add (multiplication A B), map_add (multiplication R B), hx, hy]

/-- The idempotent of the relative diagonal has a lift in the enveloping
algebra over the ground ring. The lift need not itself be idempotent. -/
theorem exists_liftedEtaleDiagonal [Algebra.Etale A B] :
    letI : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
    ∃ t : Envelope R B, IsIdempotentElem (balance R A B t) ∧
      IsLocalization.Away (balance R A B t) B := by
  let _ : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
  obtain ⟨e, he, hloc⟩ := exists_etaleDiagonalLocalization A B
  obtain ⟨t, ht⟩ := balance_surjective R A B e
  exact ⟨t, ht.symm ▸ he, ht.symm ▸ hloc⟩

end Balance

end TruthMines.Core.Geometry.Hodge.Hochschild
