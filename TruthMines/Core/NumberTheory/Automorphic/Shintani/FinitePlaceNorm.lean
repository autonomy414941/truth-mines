module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteWeights
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.ResidueReduction
public import TruthMines.Core.NumberTheory.Arith.Local.Action

/-!
# Shintani descent on the actual local integral group

At finite places carrying the compatible normed-algebra structure, the
native integral subgroup maps onto every base residue conjugacy class.
Its fibers are actual twisted conjugacy after reduction; the conjugating
matrix can itself be lifted to the original integral subgroup.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {A B : Type*} [Field A] [Field B] [NumberField A] [NumberField B]
variable (v : FinPlace A) (w : FinPlace B)
variable [NormedAlgebra (Place.fin v).Completion (Place.fin w).Completion]

/-- Reduce a native integral matrix, then descend its residue twisted
conjugacy class to a residue conjugacy class at the base place. -/
def finitePlaceIntegralShintaniNorm (n : ℕ) :
    finitePlaceIntegralSubgroup n w →
      ConjClasses (GeneralLinearGroup (Fin n) (res (Place.fin v).Completion)) :=
  letI : Fintype (res (Place.fin v).Completion) := Fintype.ofFinite _
  fun X ↦ residueShintaniNorm (res (Place.fin v).Completion) (res (Place.fin w).Completion) n
    (Quotient.mk _ (finitePlaceIntegralReduction n w X))

/-- Every base residue class is the descent of an actual integral matrix. -/
theorem finitePlaceIntegralShintaniNorm_surjective (n : ℕ) :
    Function.Surjective (finitePlaceIntegralShintaniNorm v w n) := by
  let : Fintype (res (Place.fin v).Completion) := Fintype.ofFinite _
  exact (residueShintaniNorm (res (Place.fin v).Completion) (res (Place.fin w).Completion) n).surjective.comp
    (Quotient.mk_surjective.comp (finitePlaceIntegralReduction_surjective n w))

/-- Integral inputs have the same norm class precisely when their
reductions are twisted-conjugate by the reduction of an integral matrix. -/
theorem finitePlaceIntegralShintaniNorm_eq_iff (n : ℕ)
    (X Y : finitePlaceIntegralSubgroup n w) :
    letI : Fintype (res (Place.fin v).Completion) := Fintype.ofFinite _
    finitePlaceIntegralShintaniNorm v w n X = finitePlaceIntegralShintaniNorm v w n Y ↔
      ∃ U : finitePlaceIntegralSubgroup n w,
        (finitePlaceIntegralReduction n w U)⁻¹ * finitePlaceIntegralReduction n w X *
          glFrobenius (res (Place.fin v).Completion) (res (Place.fin w).Completion) n
            (finitePlaceIntegralReduction n w U) = finitePlaceIntegralReduction n w Y := by
  let : Fintype (res (Place.fin v).Completion) := Fintype.ofFinite _
  let k := res (Place.fin v).Completion
  let L := res (Place.fin w).Completion
  let f := finitePlaceIntegralReduction n w
  have he := (residueShintaniNorm k L n).injective.eq_iff
    (a := Quotient.mk _ (f X)) (b := Quotient.mk _ (f Y))
  change residueShintaniNorm k L n (Quotient.mk _ (f X)) =
    residueShintaniNorm k L n (Quotient.mk _ (f Y)) ↔ _
  rw [he, Quotient.eq, residueTwistedSetoid_iff]
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨U₀, rfl⟩ := finitePlaceIntegralReduction_surjective n w U
    exact ⟨U₀, hU⟩
  · rintro ⟨U, hU⟩
    exact ⟨f U, hU⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani
