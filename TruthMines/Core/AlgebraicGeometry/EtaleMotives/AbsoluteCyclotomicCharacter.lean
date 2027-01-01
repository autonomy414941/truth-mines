module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The absolute cyclotomic character

The native cyclotomic character of a separable closure, its continuity,
and its root-of-unity action are independent of geometric cohomology.
The integral and rational characters are shared by the geometric
Tate twists and the actual rational Tate representation.
-/

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
variable (l : ℕ) [Fact l.Prime]

/-- The native cyclotomic character on a separable closure with the
coefficient prime invertible. Outside this domain Mathlib's unrestricted
character has a fallback when primitive roots are missing; the present
interface always has the requisite roots. -/
def geometricCyclotomicCharacter [IsSepClosure K Ω] [NeZero (l : Ω)] : (Ω ≃ₐ[K] Ω) →* ℤ_[l]ˣ :=
  (cyclotomicCharacter Ω l).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω)

theorem geometricCyclotomicCharacter_continuous [IsSepClosure K Ω] [NeZero (l : Ω)] :
    Continuous (geometricCyclotomicCharacter K Ω l) :=
  cyclotomicCharacter.continuous l K Ω

lemma geometricCyclotomicCharacter_spec [IsSepClosure K Ω] [NeZero (l : Ω)]
    (σ : Ω ≃ₐ[K] Ω) {n : ℕ} (ζ : Ω) (hζ : ζ ^ l ^ n = 1) :
    σ ζ = ζ ^ ((geometricCyclotomicCharacter K Ω l σ).val.toZModPow n).val := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have : ∀ i : ℕ, HasEnoughRootsOfUnity Ω (l ^ i) :=
    fun i => IsSepClosed.hasEnoughRootsOfUnity_pow Ω l i
  exact cyclotomicCharacter.spec l σ.toRingEquiv ζ hζ

/-- Rational scalar form of the cyclotomic character. -/
def rationalCyclotomicCharacter [IsSepClosure K Ω] [NeZero (l : Ω)] : (Ω ≃ₐ[K] Ω) →* ℚ_[l]ˣ :=
  (Units.map (algebraMap ℤ_[l] ℚ_[l]).toMonoidHom).comp
    (geometricCyclotomicCharacter K Ω l)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
