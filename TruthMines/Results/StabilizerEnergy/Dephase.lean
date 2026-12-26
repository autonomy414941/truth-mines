module

public import TruthMines.Results.StabilizerEnergy.Energy
public import TruthMines.Results.StabilizerEnergy.Selection
import Mathlib.Tactic.Linarith
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy
noncomputable section

variable {n m : ℕ}

/-! ## Energy variation under a measurement of the label partition -/

variable {α β : Type} (v : Vec n) (hv : ‖v‖ = 1)

def mask (f : Bits n → α) (y : α) : Vec n :=
  WithLp.toLp 2 fun x => if f x = y then v x else 0

theorem mask_apply (f : Bits n → α) (y : α) (x : Bits n) :
    mask v f y x = if f x = y then v x else 0 := rfl

theorem mask_mass (f : Bits n → α) (y : α) :
    ‖mask v f y‖ ^ 2 = (born v hv).cell f y := by
  rw [EuclideanSpace.norm_sq_eq, Law.cell, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = y <;> simp [mask_apply, h, born]

theorem mask_ne {x : Bits n} (hx : 0 < (born v hv).w x) (f : Bits n → α) :
    mask v f (f x) ≠ 0 := by
  have hp := (born v hv).cell_pos f hx
  rw [← mask_mass] at hp
  intro h
  simp [h] at hp

theorem mask_overlap (f : Bits n → α) (k : Bits n → β)
    (hr : ∀ x y, f x = f y → k x = k y) (x : Bits n) :
    ⟪mask v f (f x), mask v k (k x)⟫_ℂ = ⟪mask v f (f x), mask v f (f x)⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = f x
  · simp [mask_apply, h, hr i x h]
  · simp [mask_apply, h]

/-- Ensemble mean after measuring f, including arbitrary zero entries. -/
def dephased (f : Bits n → α) (H : Op n) : ℝ :=
  (born v hv).mean fun x => energy H (normalized (mask v f (f x)))

theorem dephased_cost (f : Bits n → α) (k : Bits n → β)
    (hr : ∀ x y, f x = f y → k x = k y)
    {H : Op n} (hc : ∀ u, ‖H u‖ ≤ ‖u‖) {s : ℝ} (hs : 0 < s)
    (he : (born v hv).info f - (born v hv).info k ≤ s ^ 2) :
    dephased v hv f H ≤ dephased v hv k H + 2 * s := by
  let P := born v hv
  have hb : s * (dephased v hv f H - dephased v hv k H) ≤
      s ^ 2 + (P.info f - P.info k) := by
    unfold dephased Law.info
    rw [← P.sub, ← P.mul, ← P.sub, ← P.const (s ^ 2), ← P.add]
    apply P.mono
    intro x hx
    have hf := mask_ne v hv hx f
    have hk := mask_ne v hv hx k
    have h₁ := mul_le_mul_of_nonneg_left
      (energy_change hc (norm_normalized hf) (norm_normalized hk)) hs.le
    have h₂ := normalized_distance hf hk (mask_overlap v f k hr x)
    rw [mask_mass v hv, mask_mass v hv] at h₂
    have h₃ := sq_nonneg (s - ‖normalized (mask v f (f x)) - normalized (mask v k (k x))‖)
    dsimp only [P]
    linarith only [h₁, h₂, h₃]
  apply le_of_mul_le_mul_left _ hs
  dsimp only [P] at hb
  linarith only [hb, he]

/-- Expand the energy once per cell. This identity also handles empty cells. -/
theorem dephased_sum [Fintype α] (f : Bits n → α) (H : Op n) :
    dephased v hv f H = ∑ y, energy H (mask v f y) := by
  unfold dephased
  rw [← (born v hv).mean_observe f (fun y => energy H (normalized (mask v f y)))]
  apply sum_congr rfl
  intro y _
  change (born v hv).cell f y * energy H (normalized (mask v f y)) = _
  rw [← mask_mass, energy_normalized]

/-- In row x only the part of the vector carrying the same label contributes. -/
theorem dephased_rows [Fintype α] (f : Bits n → α) (H : Op n) :
    dephased v hv f H =
      ∑ x, (⟪v x, H (mask v f (f x)) x⟫_ℂ).re := by
  rw [dephased_sum]
  simp only [energy, PiLp.inner_apply, Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp [mask_apply]
  · intro y _ h
    simp [mask_apply, Ne.symm h]
  · simp

theorem vec_sum_apply {ι : Type} (I : Finset ι) (F : ι → Vec n) (x : Bits n) :
    (∑ i ∈ I, F i) x = ∑ i ∈ I, F i x :=
  map_sum (EuclideanSpace.proj (𝕜 := ℂ) x) F I

theorem pauli_apply (p : Word n) (u : Vec n) (x : Bits n) :
    pauli p u x = (if pairing p.2 x = 0 then (1 : ℂ) else -1) * u (x + p.1) := rfl

theorem Model.term_row (S : Model n m) (i : Fin m) (x : Bits n) {u w : Vec n}
    (h : ∀ p ∈ S.block i, u (x + p.1) = w (x + p.1)) :
    S.term i u x = S.term i w x := by
  simp only [term, LinearMap.sum_apply, vec_sum_apply, LinearMap.smul_apply,
    PiLp.smul_apply, pauli_apply]
  apply sum_congr rfl
  intro p hp
  rw [h p (mem_elements.mp hp)]

theorem dephased_invariant [Fintype α] (f : Bits n → α)
    (S : Model n m) (i : Fin m) (hi : ∀ p ∈ S.block i, ∀ x, f (x + p.1) = f x) :
    dephased v hv f (S.term i) = energy (S.term i) v := by
  rw [dephased_rows, energy, PiLp.inner_apply, Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [S.term_row i x (u := mask v f (f x)) (w := v)]
  intro p hp
  simp [mask_apply, hi p hp]

theorem dephased_join [Fintype α] [Fintype β] (f : Bits n → α) (k : Bits n → β)
    (S : Model n m) (i : Fin m) (hi : ∀ p ∈ S.block i, ∀ x, k (x + p.1) = k x) :
    dephased v hv (Law.join f k) (S.term i) = dephased v hv f (S.term i) := by
  rw [dephased_rows, dephased_rows]
  apply sum_congr rfl
  intro x _
  rw [S.term_row i x (u := mask v (Law.join f k) _) (w := mask v f (f x))]
  intro p hp
  simp [mask_apply, Law.join, hi p hp]

theorem joint_cost (S : Model n m) (h : S.Effects) (A B : Block n)
    {s : ℝ} (hs : 0 < s) (i : Fin m)
    (ha : (born v hv).info (fiber A) - (born v hv).info (fiber (A ⊔ S.block i)) ≤ s ^ 2)
    (hb : (born v hv).info (fiber B) - (born v hv).info (fiber (B ⊔ S.block i)) ≤ s ^ 2) :
    dephased v hv (Law.join (fiber A) (fiber B)) (S.term i) ≤ energy (S.term i) v + 4 * s := by
  have h₁ := dephased_cost v hv _ _ (fun _ _ => fiber_refines A _) (h.contract i) hs ha
  rw [dephased_invariant v hv _ S i (fun _ hp => fiber_invariant A hp)] at h₁
  have h₂ := conditioned_drop (born v hv) (fiber A) (fiber B) (fiber (B ⊔ S.block i))
    (fun _ _ => fiber_refines _ _)
  have hj : ∀ x y, Law.join (fiber A) (fiber B) x = Law.join (fiber A) (fiber B) y →
      Law.join (fiber A) (fiber (B ⊔ S.block i)) x =
        Law.join (fiber A) (fiber (B ⊔ S.block i)) y := by
    intro x y hh
    simp only [Law.join, Prod.mk.injEq] at *
    exact ⟨hh.1, fiber_refines _ _ hh.2⟩
  have h₃ := dephased_cost v hv _ _ hj (h.contract i) hs (h₂.trans hb)
  rw [dephased_join v hv _ _ S i (fun _ hp => fiber_invariant B hp)] at h₃
  linarith only [h₁, h₃]

end
end TruthMines.Results.StabilizerEnergy
