module

public import TruthMines.OddRamifiedKugaSatake.Kernel
public import TruthMines.OddRamifiedKugaSatake.Target
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The odd ramification genuinely obstructs the untwisted embedding

Any totally isotropic rational subspace of the original transfer has
dimension at most one. Hence there is no isometry into three hyperbolic
planes and a line of any norm. This rules out using the target embedding
on the source without changing the form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

open Module

variable {p : ℕ} [Fact p.Prime] {u : ℚ}

/-- Projection from the first hyperbolic plane onto either isotropic axis. -/
def axis (r : Bool) : (Fin 3 → E ℚ) →ₗ[ℚ] ℚ where
  toFun v := if r then (v 0).re else (v 0).im
  map_add' v w := by cases r <;> simp
  map_smul' a v := by cases r <;> simp

theorem isotropic_bound (hp : ¬IsSquare (2 : ZMod p)) (hu : ‖(u : ℚ_[p])‖ = (p : ℝ))
    (S : Submodule ℚ (Fin 3 → E ℚ)) (hS : ∀ v ∈ S, transfer u v = 0) :
    finrank ℚ S ≤ 1 := by
  suffices ∃ r, Function.Injective ((axis r).domRestrict S) by
    obtain ⟨r, hr⟩ := this
    simpa using LinearMap.finrank_le_finrank_of_injective hr
  have vanishes (v : S) (h₀ : (v.val 0).re = 0) (h₁ : (v.val 0).im = 0) : v = 0 := by
    obtain ⟨a, b⟩ := isotropic_coordinates hp hu v.val (hS _ v.property) (by rw [h₀, zero_mul])
    have h : v.val 0 = 0 := QuadraticAlgebra.ext h₀ h₁
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h
    · exact a
    · exact b
  by_cases hx : ∀ v : S, (v.val 0).re = 0
  · refine ⟨false, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
    exact fun v h => vanishes v (hx v) h
  push Not at hx
  obtain ⟨w, hw⟩ := hx
  refine ⟨true, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro v hv
  change (v.val 0).re = 0 at hv
  apply vanishes v hv
  obtain ⟨a, b⟩ := isotropic_coordinates hp hu v.val (hS _ v.property) (by rw [hv, zero_mul])
  have hs := hS _ (S.add_mem v.property w.property)
  have ht := hS _ w.property
  rw [transfer_apply] at hs ht
  simp only [Pi.add_apply, a, b, zero_add, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    hv] at hs
  apply (mul_eq_zero.mp (show (w.val 0).re * (v.val 0).im = 0 by
    linear_combination (hs - ht) / 8)).resolve_left hw

/-- Killing these four coordinates cuts out a totally isotropic three-space. -/
def projection : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![v 0, v 2, v 4, v 6]
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' a v := by funext i; fin_cases i <;> rfl

theorem projection_zero {v : Fin 7 → ℚ} (h : projection v = 0) (m : ℚ) : seven m v = 0 := by
  have a : v 0 = 0 := congrFun h 0
  have b : v 2 = 0 := congrFun h 1
  have c : v 4 = 0 := congrFun h 2
  have d : v 6 = 0 := congrFun h 3
  simp [seven_apply, a, b, c, d]

/-- An isometry into this seven-space would pull the isotropic three-space
back to a subspace of dimension at least two. -/
theorem no_embedding (hp : ¬IsSquare (2 : ZMod p)) (hu : ‖(u : ℚ_[p])‖ = (p : ℝ))
    (m : ℚ) : IsEmpty (transfer u →qᵢ seven m) := by
  constructor
  intro f
  let g := projection.comp f.toLinearMap
  have hk : finrank ℚ (LinearMap.ker g) ≤ 1 := by
    apply isotropic_bound hp hu
    intro v hv
    rw [← f.map_app]
    exact projection_zero (LinearMap.mem_ker.mp hv) m
  have hr := (LinearMap.range g).finrank_le
  have he := g.finrank_range_add_finrank_ker
  have hd : finrank ℚ (Fin 3 → E ℚ) = 6 := by
    rw [(basisChange u).finrank_eq, finrank_prod, finrank_pi, finrank_self]
    rfl
  rw [hd] at he
  rw [finrank_pi, Fintype.card_fin] at hr
  omega

end RM

end TruthMines.OddRamifiedKugaSatake
