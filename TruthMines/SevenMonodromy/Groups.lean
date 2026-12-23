module

public import TruthMines.SevenMonodromy.Trace
public import TruthMines.SevenMonodromy.Stabilizer

/-!
# Restricting the ternary coordinates to the rationals

A map over the real multiplication field gives a rational map on the
six-space. After complexification it acts on the distinguished
eigenspace by applying the chosen embedding to the coefficients.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

def groups : Six ≃ₗ[ℚ] (Fin 3 → E) where
  toFun := vector
  invFun v := ![(v 0).re,(v 0).im,(v 1).re,(v 1).im,(v 2).re,(v 2).im]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' := vector_add
  map_smul' a v := by funext i; fin_cases i <;> rfl

def underlying (g : Module.End E (Fin 3 → E)) : Module.End ℚ Six :=
  groups.symm.toLinearMap.comp ((g.restrictScalars ℚ).comp groups.toLinearMap)

theorem underlying_apply (g : Module.End E (Fin 3 → E)) (x : Six) :
    vector (underlying g x) = g (vector x) := groups.apply_symm_apply _

theorem unit_commutes (g : Module.End E (Fin 3 → E)) (x : Six) :
    underlying g (action unit x) = action unit (underlying g x) := by
  apply groups.injective
  change vector _ = vector _
  rw [underlying_apply, vector_unit, vector_unit, underlying_apply, map_smul]

def overC (x : Fin 3 → E) : Fin 3 → ℂ := fun i => place (x i)

theorem overC_embed (v : Six) :
    embed (α : ℂ) (overC (vector v)) =
      complexify v - (α : ℂ) • complexify (action unit v) := by
  have h := alpha_C
  rw [unit_action]
  funext i
  fin_cases i <;>
    simp [embed, overC, vector, complexify, place_apply] <;> grind

theorem extend_apply_map (f : Module.End ℚ Six) (v : Six) :
    extend (LinearMap.toMatrix' f) *ᵥ complexify v = complexify (f v) := by
  rw [← LinearMap.toMatrix'_mulVec f v]
  funext i
  simp [mulVec, dotProduct, extend_apply, complexify]

theorem overC_action (g : Module.End E (Fin 3 → E)) (y : Fin 3 → E) :
    extend (LinearMap.toMatrix' (underlying g)) *ᵥ embed (α : ℂ) (overC y) =
      embed (α : ℂ) (overC (g y)) := by
  obtain ⟨x,rfl⟩ := groups.surjective y
  change _ *ᵥ embed _ (overC (vector x)) = embed _ (overC (g (vector x)))
  rw [← underlying_apply, overC_embed, overC_embed, mulVec_sub, mulVec_smul,
    extend_apply_map, extend_apply_map, unit_commutes]

theorem extension_on_basis (g : Module.End E (Fin 3 → E))
    (G : Module.End ℂ (Fin 3 → ℂ)) (he : ∀ y, overC (g y) = G (overC y))
    (x : Fin 3 → ℂ) :
    extend (LinearMap.toMatrix' (underlying g)) *ᵥ embed (α : ℂ) x =
      embed (α : ℂ) (G x) := by
  let e (i : Fin 3) : Fin 3 → E := Pi.single i (1 : E)
  have hc (i : Fin 3) : overC (e i) = Pi.single i (1 : ℂ) := by
    funext j
    by_cases h : j = i <;> simp [overC, e, h]
  have ha (i : Fin 3) := overC_action g (e i)
  simp only [he,hc] at ha
  have h : x = ∑ i, x i • (Pi.single i (1 : ℂ) : Fin 3 → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum, Matrix.mulVec_sum, map_sum, map_sum]
  simp only [map_smul, Matrix.mulVec_smul, ha]

end Period

end

end TruthMines.SevenMonodromy
