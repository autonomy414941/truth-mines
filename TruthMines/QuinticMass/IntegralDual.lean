module

public import TruthMines.QuinticMass.Divisors
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The polarization homomorphism on the integral lattice
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open Module

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Form11
variable {θ : V → V → ℝ} {L : Submodule ℤ V} (h : Form11 L θ)

def integer (x y : L) : ℤ := (h.periods x x.property y y.property).choose

theorem cast_integer (x y : L) : (h.integer x y : ℝ) = θ x y :=
  (h.periods x x.property y y.property).choose_spec.symm

def dualRow (x : L) : Dual ℤ L :=
  (AddMonoidHom.mk' (h.integer x) (by
    intro y z
    apply Int.cast_injective (α := ℝ)
    rw [h.cast_integer,Int.cast_add,h.cast_integer,h.cast_integer]
    exact h.right_add _ _ _)).toIntLinearMap

/-- Pair a lattice vector with the lattice using the alternating polarization. -/
def toDual : L →ₗ[ℤ] Dual ℤ L :=
  (AddMonoidHom.mk' h.dualRow (by
    intro x y
    ext z
    change h.integer (x+y) z = h.integer x z + h.integer y z
    apply Int.cast_injective (α := ℝ)
    rw [h.cast_integer,Int.cast_add,h.cast_integer,h.cast_integer]
    exact h.add _ _ _)).toIntLinearMap

theorem cast_pair (x y : L) : (h.toDual x y : ℝ) = θ x y := h.cast_integer x y

abbrev Coker := Dual ℤ L ⧸ LinearMap.range h.toDual

def gram {ι : Type} (v : ι → L) : Matrix ι ι ℤ :=
  Matrix.of (fun i j => h.toDual (v j) (v i))

theorem gram_card (v : Basis (Fin 8) ℤ L) (hi : Function.Injective h.toDual) :
    (h.gram v).det.natAbs = Nat.card h.Coker := by
  let _ := Module.Free.of_basis v.dualBasis
  let _ := Module.Finite.of_basis v.dualBasis
  let w := v.map (LinearEquiv.ofInjective h.toDual hi)
  have m : v.dualBasis.toMatrix (Subtype.val ∘ w) = h.gram v := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr]
    rfl
  rw [← m,← Basis.det_apply]
  exact Submodule.natAbs_det_basis_change v.dualBasis _ w

end Form11

end

end TruthMines.QuinticMass
