/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.RelativeWeil

/-!
# Identification of the Artin and Tate inputs

The line is exactly the one used in the Tate integral of planeGamma.
Compare both the geometric plane and its algebraic dual with the induced
representations of this line for every base quasi-character. The explicit
index-two model uses functions on the relative Weil group with left
equivariance and right translation (Mathlib's coind).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

def asLine {D : InducingData} (a : SmoothChar D.E) : Representation ℂ D.Eˣ ℂ where
  toFun t := (a.toHom t : ℂ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    simp [Module.End.mul_apply, mul_assoc, mul_left_comm]

namespace Relative

variable {D : InducingData} {c : Conjugation D}

/-- The full pullback, before discarding wild inertia. -/
def InducedFrom {V : Type} [AddCommGroup V] [Module ℂ V]
    (q : Relative c →* Tame) (N : Relative c →* groundˣ) (χ : BaseChar)
    (ρ : Representation ℂ Tame V) (a : SmoothChar D.E) : Prop :=
  ∃ e : V ≃ₗ[ℂ] Representation.coindV (incl c) (asLine (D := D) a),
    ∀ g v, e ((χ.toHom (N g) : ℂ) • ρ (q g) v) =
      Representation.coind (incl c) (asLine (D := D) a) g (e v)

end Relative

open Relative in
/-- The same Frobenius and inertia quotient for all twists and both
orientations. The simultaneous character transfer sends F to 19. -/
def InductionModel (D : InducingData) : Prop :=
  ∃ (c : Conjugation D) (q : Relative c →* Tame) (N : Relative c →* groundˣ),
    Function.Surjective q ∧ q (F c) = frob ∧ q (incl c D.unit) = tau ∧
    (unitGroup0 D.E).map (q.comp (incl c)) = inertia ∧
    N (F c) = uniformizer19 ground ∧
    (∀ u, N (incl c u) = normUnitsHom (show ground ≤ D.E from bot_le) u) ∧
    ∀ (z : Circle) (χ : BaseChar),
      InducedFrom q N χ (plane D.root z) (inducingLine D false χ z) ∧
      InducedFrom q N χ (plane D.root z).dual (inducingLine D true χ z)

end TruthMines.Results.TripleProductFiberObstruction
