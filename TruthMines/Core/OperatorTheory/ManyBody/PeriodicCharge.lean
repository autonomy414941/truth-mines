/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Twist
public import Mathlib.Algebra.Star.BigOperators

/-! Local charge conservation and the cyclic seam of a periodic interaction. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {σ : Type*} {L r : ℕ}

theorem periodicHamiltonian_isHermitian [Fintype σ] [DecidableEq σ] [NeZero L]
    (hr : r ≤ L) {h : Matrix (Fin r → σ) (Fin r → σ) ℂ} (hh : h.IsHermitian) :
    (periodicHamiltonian hr h).IsHermitian := by
  change IsSelfAdjoint (∑ j : Fin L, liftLocal (periodicWindow hr j) h)
  exact isSelfAdjoint_sum Finset.univ (fun j _ =>
    liftLocal_isHermitian (sites := periodicWindow hr j) hh)

/-- For configurations differing only in the window, the total charge
difference coincides with the window charge difference. -/
theorem totalCharge_sub_eq_window [NeZero L] (hr : r ≤ L) (j : Fin L) (q : σ → ℤ)
    {x y : Configuration L σ} (hxy : SameSpectators (periodicWindow hr j) x y) :
    totalCharge q y - totalCharge q x =
      totalCharge q (y ∘ periodicWindow hr j) - totalCharge q (x ∘ periodicWindow hr j) := by
  simp only [totalCharge, ← Finset.sum_sub_distrib]
  refine (Fintype.sum_of_injective (periodicWindow hr j) (periodicWindow hr j).injective
    _ _ ?_ (fun _ => rfl)).symm
  intro i hi
  rw [hxy i hi, sub_self]

theorem periodicHamiltonian_apply_eq_zero [Fintype σ] [DecidableEq σ] [NeZero L]
    (hr : r ≤ L) (q : σ → ℤ) {h : Matrix (Fin r → σ) (Fin r → σ) ℂ}
    (hc : PreservesLocalCharge q h) (x y : Configuration L σ)
    (hxy : totalCharge q x ≠ totalCharge q y) :
    periodicHamiltonian hr h x y = 0 := by
  classical
  simp only [periodicHamiltonian, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hs : SameSpectators (periodicWindow hr j) x y
  · simp [liftLocal_apply, hs]
    apply hc
    intro he
    have hz := totalCharge_sub_eq_window hr j q hs
    rw [he, sub_self] at hz
    exact hxy (sub_eq_zero.mp hz).symm
  · simp [liftLocal_apply, hs]

theorem periodicHamiltonian_preservesSector [Fintype σ] [DecidableEq σ] [NeZero L]
    (hr : r ≤ L) (q : σ → ℤ) (M : ℤ) {h : Matrix (Fin r → σ) (Fin r → σ) ℂ}
    (hc : PreservesLocalCharge q h) (z : SpinSpace L σ) (hz : InChargeSector q M z) :
    InChargeSector q M ((periodicHamiltonian hr h).toEuclideanLin z) := by
  intro x hx
  change (∑ y, periodicHamiltonian hr h x y * z y) = 0
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : totalCharge q y = M
  · rw [periodicHamiltonian_apply_eq_zero hr q hc x y (hy ▸ hx), zero_mul]
  · rw [hz y hy, mul_zero]

/-- Once the local charges coincide, the cyclic seam contributes only
a multiple of the period to the twist-moment difference. -/
theorem chargeMoment_sub_eq_window_add_multiple [NeZero L] (hr : r ≤ L) (j : Fin L)
    (q : σ → ℤ) {x y : Configuration L σ} (hxy : SameSpectators (periodicWindow hr j) x y)
    (hc : totalCharge q (x ∘ periodicWindow hr j) = totalCharge q (y ∘ periodicWindow hr j)) :
    ∃ k : ℤ, chargeMoment q y - chargeMoment q x =
      (chargeMoment q (y ∘ periodicWindow hr j) - chargeMoment q (x ∘ periodicWindow hr j)) +
      (L : ℤ) * k := by
  let sites := periodicWindow hr j
  let δ : Fin r → ℤ := fun i => q (y (sites i)) - q (x (sites i))
  let w : Fin r → ℤ := fun i => wrapIndex j (i.castLE hr)
  have hδ : (∑ i, δ i) = 0 := by
    simp only [δ, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hc.symm
  have h₁ : chargeMoment q y - chargeMoment q x = ∑ i : Fin r, ((sites i).val : ℤ) * δ i := by
    simp only [chargeMoment, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (Fintype.sum_of_injective sites sites.injective _ _ ?_ (fun _ => rfl)).symm
    intro i hi
    rw [hxy i hi, sub_self, mul_zero]
  have h₂ : chargeMoment q (y ∘ sites) - chargeMoment q (x ∘ sites) =
      ∑ i, (i.val : ℤ) * δ i := by
    simp [chargeMoment, δ, mul_sub, Finset.sum_sub_distrib]
  refine ⟨-(∑ i, w i * δ i), ?_⟩
  change chargeMoment q y - chargeMoment q x =
    (chargeMoment q (y ∘ sites) - chargeMoment q (x ∘ sites)) + _
  rw [h₁, h₂]
  have he : (∑ i : Fin r, ((sites i).val : ℤ) * δ i) =
      (j.val : ℤ) * (∑ i, δ i) + (∑ i, (i.val : ℤ) * δ i) - (L : ℤ) * (∑ i, w i * δ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((j + i.castLE hr).val : ℤ) * δ i = _
    rw [site_add_val, show ((i.castLE hr).val : ℤ) = (i.val : ℤ) from rfl]
    dsimp only [w]
    ring
  rw [he, hδ, mul_zero, zero_add]
  ring

end TruthMines.Core.OperatorTheory.ManyBody
