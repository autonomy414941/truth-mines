module

public import TruthMines.Results.AdjointSupport.Statement

/-! Images of two steps in ambient quotient spaces. -/

public section

namespace TruthMines.Results.AdjointSupport

open LinearMap Submodule

variable {k Y X : Type*} [Field k]
  [AddCommGroup Y] [Module k Y] [AddCommGroup X] [Module k X]
  (U N : Submodule k Y) (A M : Submodule k X) (b : Y →ₗ[k] X)
  (h : N ≤ M.comap b)

theorem quotient_image (hU : U.map b = A) :
    (U.map N.mkQ).map (N.mapQ M b h) = A.map M.mkQ := by
  subst A
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨b y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨N.mkQ y, ⟨y, hy, rfl⟩, rfl⟩

theorem quotient_injective :
    Function.Injective (N.mapQ M b h) ↔ M.comap b = N := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hinj
    refine le_antisymm ?_ h
    intro y hy
    apply (Submodule.Quotient.mk_eq_zero N).mp
    exact hinj (N.mkQ y) ((Submodule.Quotient.mk_eq_zero M).mpr hy)
  · intro hp z
    obtain ⟨y, rfl⟩ := N.mkQ_surjective z
    intro he
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    rw [← hp]
    exact (Submodule.Quotient.mk_eq_zero M).mp he

end TruthMines.Results.AdjointSupport
