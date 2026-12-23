module

public import TruthMines.OddTrace.Relative
public import TruthMines.OddTrace.Fields

/-!
# The two independent variables over arbitrary characteristic-zero constants

Take the algebraic closure of the function field of the plane over
the given field. This allows arbitrary complex coefficients, including
points outside a specified countable union of closed subsets.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Relative

open IntermediateField

variable (F : Type*) [Field F]

abbrev Frac := FractionRing (Plane F)

abbrev Ambient := AlgebraicClosure (Frac F)

abbrev xy : Fin 2 → Ambient F := var F (Ambient F)

abbrev Base := F⟮xy F 1⟯

theorem etale [CharZero F] : Algebra.FormallyEtale (Plane F) (Ambient F) := by
  have : Algebra.FormallyEtale (Plane F) (Frac F) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Plane F))
  have : Algebra.FormallyEtale (Frac F) (Ambient F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp (Plane F) (Frac F) (Ambient F)

theorem coordinates : AlgebraicIndependent F (xy F) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have he : MvPolynomial.aeval (R := F) (xy F) =
      IsScalarTower.toAlgHom F (Plane F) (Ambient F) := by
    ext i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [he]
  change Function.Injective (algebraMap (Plane F) (Ambient F))
  rw [IsScalarTower.algebraMap_eq (Plane F) (Frac F) (Ambient F)]
  exact (algebraMap (Frac F) (Ambient F)).injective.comp
    (IsFractionRing.injective (Plane F) (Frac F))

theorem horizontal : Transcendental F (xy F 1) :=
  (coordinates F).transcendental 1

theorem vertical : Transcendental (Base F) (xy F 0) := by
  rw [Base,IntermediateField.transcendental_adjoin_iff]
  have h := (coordinates F).transcendental_adjoin
    (i := (0 : Fin 2)) (s := {(1 : Fin 2)}) (by decide)
  rwa [Set.image_singleton] at h

theorem relative_ne [CharZero F] :
    exterior F (wedge (xy F 0) (xy F 1)) ≠ 0 := by
  have h := etale F
  rw [relative]
  exact tangent_ne F (Ambient F)

end Relative

end Twist

end

end TruthMines.OddTrace
