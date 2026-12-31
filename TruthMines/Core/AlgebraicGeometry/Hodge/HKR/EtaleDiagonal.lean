module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RelativeHochschild
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Unramified.Finite

/-!
# The diagonal localization for an étale algebra

The relative enveloping algebra of an étale extension projects onto its
diagonal component by a genuine idempotent localization. This is the
algebraic input for the Weibel–Geller comparison over a fixed ground ring.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

section Idempotent

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]

/-- The diagonal component of a formally unramified, essentially finite-type
algebra is localization at the existing unramified diagonal element. This is
the ring version of the open diagonal, used below for étale algebras. -/
theorem exists_etaleDiagonalLocalization :
    letI : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
    ∃ e : Envelope A B, IsIdempotentElem e ∧ IsLocalization.Away e B := by
  let _ : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
  let I := KaehlerDifferential.ideal A B
  let e := Algebra.FormallyUnramified.elem A B
  have hμ : multiplication A B e = 1 := Algebra.FormallyUnramified.lmul_elem (R := A) (S := B)
  have he0 (z : Envelope A B) (hz : z ∈ I) : z * e = 0 := by
    change z ∈ KaehlerDifferential.ideal A B at hz
    rw [← KaehlerDifferential.span_range_eq_ideal] at hz
    refine Submodule.span_induction (p := fun x _ => x * e = 0) ?_ (zero_mul e) ?_ ?_ hz
    · rintro _ ⟨b, rfl⟩
      exact Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := A) b
    · intro x y _ _ hx hy
      rw [add_mul, hx, hy, zero_add]
    · intro r x _ hx
      change (r * x) * e = 0
      rw [mul_assoc, hx, mul_zero]
  have h1 : 1 - e ∈ I := by
    change multiplication A B (1 - e) = 0
    rw [map_sub, map_one, hμ, sub_self]
  have he : IsIdempotentElem e := by
    have h := he0 (1 - e) h1
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hI : I = Ideal.span {1 - e} := by
    apply le_antisymm
    · intro z hz
      have h : z * (1 - e) = z := by rw [mul_sub, mul_one, he0 z hz, sub_zero]
      rw [← h]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1)
  refine ⟨e, he, IsLocalization.away_of_isIdempotentElem he hI ?_⟩
  exact multiplication_surjective A B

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

/-- A lift of the localization element is sent to a unit under the
ground enveloping multiplication map. -/
theorem liftedEtaleDiagonalUnit (t : Envelope R B)
    (h : letI : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
         IsLocalization.Away (balance R A B t) B) :
    IsUnit (multiplication R B t) := by
  let _ : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
  let _ : IsLocalization.Away (balance R A B t) B := h
  rw [← multiplication_balance R A B]
  exact IsLocalization.Away.algebraMap_isUnit (S := B) (balance R A B t)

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

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
