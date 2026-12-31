/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredDeterminant
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RealLinkReflectionGeometry
import Mathlib.Tactic.Ring

/-!
# Exact staggered sign rules for arbitrary reflection axes

On an even cyclic coordinate, both a forward step and reflection in a
link midplane reverse its parity. Updating that coordinate changes
precisely the staggered signs whose ordered exponent includes it.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
/-- The parity of a site on any specified subset of directions. -/
def siteParity (s : Finset (Fin 4)) (x : Site4D L) : ℝ :=
  (-1 : ℝ) ^ (∑ ν ∈ s, (x ν).val)

omit [∀ μ, NeZero (L μ)] in
theorem siteParity_sq (s : Finset (Fin 4)) (x : Site4D L) :
    siteParity s x * siteParity s x = 1 := by
  unfold siteParity
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

omit [∀ μ, NeZero (L μ)] in
theorem staggeredEta_sq (x : Site4D L) (μ : Fin 4) :
    staggeredEta x μ * staggeredEta x μ = 1 :=
  siteParity_sq (Finset.univ.filter (· < μ)) x

private theorem negOnePow_val_shift (hL : ∀ μ, 2 ∣ L μ) (α : Fin 4) (x : Site4D L) :
    (-1 : ℝ) ^ ((shiftSite x α) α).val = -(-1 : ℝ) ^ (x α).val := by
  have hn : 1 < L α := by
    have hp := NeZero.pos (L α)
    obtain ⟨k, hk⟩ := hL α
    omega
  let _ : Fact (1 < L α) := ⟨hn⟩
  have hv : ((shiftSite x α) α).val = ((x α).val + 1) % L α := by
    simp [shiftSite, ZMod.val_add, ZMod.val_one]
  rw [hv, neg_one_pow_eq_pow_mod_two (((x α).val + 1) % L α),
    Nat.mod_mod_of_dvd _ (hL α), ← neg_one_pow_eq_pow_mod_two, pow_succ]
  ring

private theorem negOnePow_val_reflect (hL : ∀ μ, 2 ∣ L μ) (α : Fin 4) (x : Site4D L) :
    (-1 : ℝ) ^ (axisReflectSite α x α).val = -(-1 : ℝ) ^ (x α).val := by
  have hn : 2 ≤ L α := by
    have hp := NeZero.pos (L α)
    obtain ⟨k, hk⟩ := hL α
    omega
  have hodd : ((axisReflectSite α x α).val + (x α).val) % 2 = 1 := by
    rw [axisReflectSite_val α hn]
    have hx := ZMod.val_lt (x α)
    obtain ⟨k, hk⟩ := hL α
    split_ifs <;> omega
  have hprod : (-1 : ℝ) ^ (axisReflectSite α x α).val *
      (-1 : ℝ) ^ (x α).val = -1 := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, hodd, pow_one]
  have hs : (-1 : ℝ) ^ (x α).val * (-1 : ℝ) ^ (x α).val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    _ = (-1 : ℝ) ^ (axisReflectSite α x α).val *
      (((-1 : ℝ) ^ (x α).val) * (-1 : ℝ) ^ (x α).val) := by rw [hs, mul_one]
    _ = -((-1 : ℝ) ^ (x α).val) := by rw [← mul_assoc, hprod]; ring

omit [∀ μ, NeZero (L μ)] in
private theorem siteParity_update_parity (s : Finset (Fin 4)) (α : Fin 4)
    (x : Site4D L) (z : ZMod (L α))
    (hz : (-1 : ℝ) ^ z.val = -(-1 : ℝ) ^ (x α).val) :
    siteParity s (Function.update x α z) =
      if α ∈ s then -siteParity s x else siteParity s x := by
  unfold siteParity
  by_cases h : α ∈ s
  · rw [ite_eq_left h]
    have hsum (y : Site4D L) :
        (∑ ν ∈ s, (y ν).val) = (∑ ν ∈ s.erase α, (y ν).val) + (y α).val :=
      (Finset.sum_erase_add _ _ h).symm
    have heq : (∑ ν ∈ s.erase α, ((Function.update x α z) ν).val) =
        ∑ ν ∈ s.erase α, (x ν).val := by
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      simp [(Finset.mem_erase.mp hν).1]
    rw [hsum, hsum, heq, Function.update_self, pow_add, pow_add, hz]
    ring
  · rw [ite_eq_right h]
    congr 1
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hn : ν ≠ α := fun he ↦ h (he ▸ hν)
    simp [hn]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEta_update_parity (α μ : Fin 4) (x : Site4D L) (z : ZMod (L α))
    (hz : (-1 : ℝ) ^ z.val = -(-1 : ℝ) ^ (x α).val) :
    staggeredEta (Function.update x α z) μ =
      if α < μ then -staggeredEta x μ else staggeredEta x μ := by
  simpa [siteParity,staggeredEta] using
    siteParity_update_parity (Finset.univ.filter (· < μ)) α x z hz

/-- The parity update for a genuine forward coordinate shift. -/
theorem siteParity_shift (hL : ∀ μ, 2 ∣ L μ)
    (s : Finset (Fin 4)) (α : Fin 4) (x : Site4D L) :
    siteParity s (shiftSite x α) =
      if α ∈ s then -siteParity s x else siteParity s x := by
  change siteParity s (Function.update x α (x α + 1)) = _
  apply siteParity_update_parity
  simpa [shiftSite] using negOnePow_val_shift hL α x

/-- Forward shift in any direction, including the periodic wrap. -/
theorem staggeredEta_shift_direction (hL : ∀ μ, 2 ∣ L μ) (α μ : Fin 4) (x : Site4D L) :
    staggeredEta (shiftSite x α) μ =
      if α < μ then -staggeredEta x μ else staggeredEta x μ := by
  change staggeredEta (Function.update x α (x α + 1)) μ = _
  apply staggeredEta_update_parity
  simpa [shiftSite] using negOnePow_val_shift hL α x

/-- Link-midplane site reflection across any axis. -/
theorem staggeredEta_reflect_axis (hL : ∀ μ, 2 ∣ L μ) (α μ : Fin 4) (x : Site4D L) :
    staggeredEta (axisReflectSite α x) μ =
      if α < μ then -staggeredEta x μ else staggeredEta x μ := by
  change staggeredEta (Function.update x α (1 - x α)) μ = _
  apply staggeredEta_update_parity
  simpa [axisReflectSite] using negOnePow_val_reflect hL α x

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
