/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.PeriodicCharge

/-! Exact translation invariance of the finite-ring Hamiltonian. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {L r : ℕ} {σ : Type*}

private theorem periodicWindow_shift [NeZero L] (hr : r ≤ L) (j : Fin L) (i : Fin r) :
    periodicWindow hr j i + 1 = periodicWindow hr (j + 1) i := by
  change (j + i.castLE hr) + 1 = (j + 1) + i.castLE hr
  ac_rfl

private theorem periodicWindow_mem_range_shift [NeZero L] (hr : r ≤ L) (j i : Fin L) :
    i ∈ Set.range (periodicWindow hr j) ↔ i + 1 ∈ Set.range (periodicWindow hr (j + 1)) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← periodicWindow_shift, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, add_right_cancel ((periodicWindow_shift hr j k).trans hk)⟩

private theorem sameSpectators_rotate [NeZero L] (hr : r ≤ L) (j : Fin L)
    (x y : Configuration L σ) :
    SameSpectators (periodicWindow hr j) (rotateConfiguration x) (rotateConfiguration y) ↔
      SameSpectators (periodicWindow hr (j + 1)) x y := by
  constructor
  · intro h i hi
    let k := (siteRotation L).symm i
    have hk : k + 1 = i := (siteRotation L).apply_symm_apply i
    have h' : k ∉ Set.range (periodicWindow hr j) := by
      intro hh
      exact hi (by simpa only [hk] using (periodicWindow_mem_range_shift hr j k).mp hh)
    have he := h k h'
    change x (k + 1) = y (k + 1) at he
    simpa only [hk] using he
  · intro h i hi
    exact h (i + 1) (mt (periodicWindow_mem_range_shift hr j i).mpr hi)

private theorem liftLocal_rotate [NeZero L] (hr : r ≤ L) (j : Fin L)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) (x y : Configuration L σ) :
    liftLocal (periodicWindow hr j) h (rotateConfiguration x) (rotateConfiguration y) =
      liftLocal (periodicWindow hr (j + 1)) h x y := by
  classical
  have hR (z : Configuration L σ) :
      rotateConfiguration z ∘ periodicWindow hr j = z ∘ periodicWindow hr (j + 1) := by
    funext i
    change z (periodicWindow hr j i + 1) = z (periodicWindow hr (j + 1) i)
    rw [periodicWindow_shift]
  simp [liftLocal_apply, sameSpectators_rotate, hR]

theorem periodicHamiltonian_rotate [Fintype σ] [DecidableEq σ] [NeZero L] (hr : r ≤ L)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) (x y : Configuration L σ) :
    periodicHamiltonian hr h (rotateConfiguration x) (rotateConfiguration y) =
      periodicHamiltonian hr h x y := by
  simp only [periodicHamiltonian, Matrix.sum_apply, liftLocal_rotate]
  exact (siteRotation L).sum_comp (fun j => liftLocal (periodicWindow hr j) h x y)

theorem translate_periodicHamiltonian [Fintype σ] [DecidableEq σ] [NeZero L] (hr : r ≤ L)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) (ψ : SpinSpace L σ) :
    translate ((periodicHamiltonian hr h).toEuclideanLin ψ) =
      (periodicHamiltonian hr h).toEuclideanLin (translate ψ) := by
  ext x : 1
  change (∑ y, periodicHamiltonian hr h (rotateConfiguration x) y * ψ y) =
    ∑ y, periodicHamiltonian hr h x y * ψ (rotateConfiguration y)
  rw [← rotateConfiguration.symm.sum_comp
    (fun y => periodicHamiltonian hr h x y * ψ (rotateConfiguration y))]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Equiv.apply_symm_apply]
  have he := periodicHamiltonian_rotate hr h x (rotateConfiguration.symm y)
  rw [Equiv.apply_symm_apply] at he
  exact congrArg (fun z : ℂ => z * ψ y) he

theorem translate_preservesSector [Fintype σ] [NeZero L] (q : σ → ℤ) (M : ℤ)
    (ψ : SpinSpace L σ) (hψ : InChargeSector q M ψ) : InChargeSector q M (translate ψ) := by
  intro x hx
  rw [translate_apply]
  apply hψ
  rwa [totalCharge_rotate]

end TruthMines.Core.OperatorTheory.ManyBody
