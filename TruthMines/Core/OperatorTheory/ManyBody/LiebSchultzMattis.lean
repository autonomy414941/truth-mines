/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.TwistEstimate
public import TruthMines.Core.OperatorTheory.ManyBody.ChargeSpectrum
public import TruthMines.Core.OperatorTheory.ManyBody.Translation

/-!
# Finite-ring Lieb–Schultz–Mattis global twist

The finite-size global-twist theorem for a charge-conserving periodic chain.
See Lieb, Schultz and Mattis (1961), Appendix B, and Tasaki (2018),
Theorem 0 and Section 4.1, <https://arxiv.org/abs/1708.05186>.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {L r : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A global twist of one of the two orientations produces an orthogonal
unit trial vector at fractional filling, with an explicit inverse-length
energy excess. The input need not be a ground state. -/
theorem lieb_schultz_mattis_variational [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) (hc : PreservesLocalCharge q h)
    (hB : 0 ≤ B) (hq : ∀ s, |(q s : ℝ)| ≤ B) (hfill : ¬ (L : ℤ) ∣ M)
    (hsec : InChargeSector q M ψ) (hψ : ‖ψ‖ = 1) (hmomentum : ∃ κ : ℂ, translate ψ = κ • ψ) :
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      globalTwistMatrix q sign ∈ Matrix.unitaryGroup (Configuration L σ) ℂ ∧
      let φ := (globalTwistMatrix q sign).toEuclideanLin ψ
      ‖φ‖ = 1 ∧ InChargeSector q M φ ∧ inner ℂ ψ φ = 0 ∧
        energy (periodicHamiltonian hr h) φ ≤
          energy (periodicHamiltonian hr h) ψ + lsmConstant r B h / (L : ℝ) := by
  let H := periodicHamiltonian hr h
  let C := lsmConstant r B h / (L : ℝ)
  have havg :
      (energy H ((globalTwistMatrix q 1).toEuclideanLin ψ) +
        energy H ((globalTwistMatrix q (-1)).toEuclideanLin ψ)) / 2 ≤ energy H ψ + C :=
    mean_twist_energy_le hr q B hB hq h hc ψ hψ
  have hex : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      energy H ((globalTwistMatrix q s).toEuclideanLin ψ) ≤ energy H ψ + C := by
    by_cases hp : energy H ((globalTwistMatrix q 1).toEuclideanLin ψ) ≤ energy H ψ + C
    · exact ⟨1, Or.inl rfl, hp⟩
    · exact ⟨-1, Or.inr rfl, by linarith only [havg, lt_of_not_ge hp]⟩
  obtain ⟨s, hs, he⟩ := hex
  obtain ⟨κ, hκ⟩ := hmomentum
  exact ⟨s, hs, globalTwistMatrix_mem_unitaryGroup q s, (globalTwist_norm q s ψ).trans hψ,
    globalTwist_inChargeSector q s M ψ hsec,
    globalTwist_orthogonal q s M hs hfill ψ hsec hψ κ hκ, he⟩

private theorem energy_of_eigenvalue (H : Matrix (Configuration L σ) (Configuration L σ) ℂ)
    (ψ : SpinSpace L σ) (E : ℝ) (hψ : ‖ψ‖ = 1) (hE : H.toEuclideanLin ψ = (E : ℂ) • ψ) :
    energy H ψ = E := by
  rw [energy, hE, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- The energy bound for the fixed positive global twist holds at every filling.
As in Tasaki, Theorem 0, ground-state minimality for the opposite twist
bounds this orientation by twice the averaged excess. No momentum
hypothesis is needed for this energy estimate. -/
theorem lieb_schultz_mattis_positive_twist_energy [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) (E₀ : ℝ) (hc : PreservesLocalCharge q h)
    (hB : 0 ≤ B) (hq : ∀ s, |(q s : ℝ)| ≤ B)
    (hsec : InChargeSector q M ψ) (hψ : ‖ψ‖ = 1)
    (hEigen : (periodicHamiltonian hr h).toEuclideanLin ψ = (E₀ : ℂ) • ψ)
    (hGround : ∀ η : SpinSpace L σ, InChargeSector q M η → ‖η‖ = 1 →
      E₀ ≤ energy (periodicHamiltonian hr h) η) :
    energy (periodicHamiltonian hr h) ((globalTwistMatrix q 1).toEuclideanLin ψ) ≤
      E₀ + 2 * (lsmConstant r B h / (L : ℝ)) := by
  let H := periodicHamiltonian hr h
  let zPlus := (globalTwistMatrix q 1).toEuclideanLin ψ
  let zMinus := (globalTwistMatrix q (-1)).toEuclideanLin ψ
  have havg : (energy H zPlus + energy H zMinus) / 2 ≤
      energy H ψ + lsmConstant r B h / (L : ℝ) :=
    mean_twist_energy_le hr q B hB hq h hc ψ hψ
  rw [energy_of_eigenvalue H ψ E₀ hψ hEigen] at havg
  have hMinus : E₀ ≤ energy H zMinus :=
    hGround zMinus (globalTwist_inChargeSector q (-1) M ψ hsec)
      ((globalTwist_norm q (-1) ψ).trans hψ)
  change energy H zPlus ≤ _
  linarith only [havg, hMinus]

/-- At a sector ground state of definite momentum and nonintegral filling
(`¬ (L : ℤ) ∣ M`), the fixed positive global twist gives an orthogonal unit
trial state. The energy bound is twice the averaged excess constant, in the
finite global-twist formulation of Tasaki, Theorem 0. -/
theorem lieb_schultz_mattis_positive_twist [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) (E₀ : ℝ) (hc : PreservesLocalCharge q h)
    (hB : 0 ≤ B) (hq : ∀ s, |(q s : ℝ)| ≤ B) (hfill : ¬ (L : ℤ) ∣ M)
    (hsec : InChargeSector q M ψ) (hψ : ‖ψ‖ = 1)
    (hmomentum : ∃ κ : ℂ, translate ψ = κ • ψ)
    (hEigen : (periodicHamiltonian hr h).toEuclideanLin ψ = (E₀ : ℂ) • ψ)
    (hGround : ∀ η : SpinSpace L σ, InChargeSector q M η → ‖η‖ = 1 →
      E₀ ≤ energy (periodicHamiltonian hr h) η) :
    let φ := (globalTwistMatrix q 1).toEuclideanLin ψ
    globalTwistMatrix q 1 ∈ Matrix.unitaryGroup (Configuration L σ) ℂ ∧
      ‖φ‖ = 1 ∧ InChargeSector q M φ ∧ inner ℂ ψ φ = 0 ∧
        energy (periodicHamiltonian hr h) φ ≤ E₀ + 2 * (lsmConstant r B h / (L : ℝ)) := by
  obtain ⟨κ, hκ⟩ := hmomentum
  exact ⟨globalTwistMatrix_mem_unitaryGroup q 1, (globalTwist_norm q 1 ψ).trans hψ,
    globalTwist_inChargeSector q 1 M ψ hsec,
    globalTwist_orthogonal q 1 M (Or.inl rfl) hfill ψ hsec hψ κ hκ,
    lieb_schultz_mattis_positive_twist_energy hr q B M h ψ E₀ hc hB hq hsec hψ hEigen hGround⟩

/-- Finite-size Lieb–Schultz–Mattis: a ground state with definite momentum
at fractional filling has an orthogonal energy eigenstate in its own charge
sector, with energy at most the ground energy plus the stated inverse-length
bound. The orthogonal state may have the same ground energy. -/
theorem lieb_schultz_mattis_of_momentum [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) (E₀ : ℝ) (hHerm : h.IsHermitian) (hc : PreservesLocalCharge q h)
    (hB : 0 ≤ B) (hq : ∀ s, |(q s : ℝ)| ≤ B) (hfill : ¬ (L : ℤ) ∣ M)
    (hsec : InChargeSector q M ψ) (hψ : ‖ψ‖ = 1) (hmomentum : ∃ κ : ℂ, translate ψ = κ • ψ)
    (hEigen : (periodicHamiltonian hr h).toEuclideanLin ψ = (E₀ : ℂ) • ψ)
    (hGround : ∀ η : SpinSpace L σ, InChargeSector q M η → ‖η‖ = 1 →
      E₀ ≤ energy (periodicHamiltonian hr h) η) :
    ∃ (E : ℝ) (φ : SpinSpace L σ),
      ‖φ‖ = 1 ∧ InChargeSector q M φ ∧ inner ℂ ψ φ = 0 ∧
      (periodicHamiltonian hr h).toEuclideanLin φ = (E : ℂ) • φ ∧ E₀ ≤ E ∧
        E ≤ E₀ + lsmConstant r B h / (L : ℝ) := by
  let H := periodicHamiltonian hr h
  obtain ⟨s, _, _, hzNorm, hzSec, hzOrtho, hzEnergy⟩ :=
    lieb_schultz_mattis_variational hr q B M h ψ hc hB hq hfill hsec hψ hmomentum
  let z := (globalTwistMatrix q s).toEuclideanLin ψ
  obtain ⟨E, φ, hφNorm, hφSec, hφOrtho, hφEigen, hφEnergy⟩ :=
    exists_sector_eigenvector_le_energy q M H (periodicHamiltonian_isHermitian hr hHerm)
      (fun η hη => periodicHamiltonian_preservesSector hr q M hc η hη)
      ψ E₀ hEigen z hzNorm hzSec hzOrtho
  refine ⟨E, φ, hφNorm, hφSec, hφOrtho, hφEigen, ?_, ?_⟩
  · rw [← energy_of_eigenvalue H φ E hφNorm hφEigen]
    exact hGround φ hφSec hφNorm
  · exact hφEnergy.trans (hzEnergy.trans_eq
      (congrArg (fun x : ℝ => x + lsmConstant r B h / (L : ℝ))
        (energy_of_eigenvalue H ψ E₀ hψ hEigen)))

/-- Finite-ring Lieb–Schultz–Mattis without a momentum hypothesis on the
ground state. Translation either acts by a scalar on the given ground
state, in which case the opposite twists yield the stated bound, or its
translate already gives a second ground direction in the same sector. -/
theorem lieb_schultz_mattis [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) (E₀ : ℝ) (hHerm : h.IsHermitian) (hc : PreservesLocalCharge q h)
    (hB : 0 ≤ B) (hq : ∀ s, |(q s : ℝ)| ≤ B) (hfill : ¬ (L : ℤ) ∣ M)
    (hsec : InChargeSector q M ψ) (hψ : ‖ψ‖ = 1)
    (hEigen : (periodicHamiltonian hr h).toEuclideanLin ψ = (E₀ : ℂ) • ψ)
    (hGround : ∀ η : SpinSpace L σ, InChargeSector q M η → ‖η‖ = 1 →
      E₀ ≤ energy (periodicHamiltonian hr h) η) :
    ∃ (E : ℝ) (φ : SpinSpace L σ),
      ‖φ‖ = 1 ∧ InChargeSector q M φ ∧ inner ℂ ψ φ = 0 ∧
      (periodicHamiltonian hr h).toEuclideanLin φ = (E : ℂ) • φ ∧ E₀ ≤ E ∧
        E ≤ E₀ + lsmConstant r B h / (L : ℝ) := by
  by_cases hm : ∃ κ : ℂ, translate ψ = κ • ψ
  · exact lieb_schultz_mattis_of_momentum hr q B M h ψ E₀ hHerm hc hB hq hfill hsec hψ hm
      hEigen hGround
  · let A := (periodicHamiltonian hr h).toEuclideanLin
    let η := translate ψ
    let a := inner ℂ ψ η
    let z := η - a • ψ
    have hz : z ≠ 0 := by
      intro hzero
      exact hm ⟨a, sub_eq_zero.mp hzero⟩
    have hηSec : InChargeSector q M η := translate_preservesSector q M ψ hsec
    have hzSec : InChargeSector q M z := by
      intro x hx
      change η x - a * ψ x = 0
      rw [hηSec x hx, hsec x hx, mul_zero, sub_zero]
    have hzOrtho : inner ℂ ψ z = 0 := by
      simp [z, a, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    have hηA : A η = (E₀ : ℂ) • η := by
      change (periodicHamiltonian hr h).toEuclideanLin (translate ψ) = (E₀ : ℂ) • translate ψ
      rw [← translate_periodicHamiltonian, hEigen]
      rfl
    have hψA : A ψ = (E₀ : ℂ) • ψ := hEigen
    have hzA : A z = (E₀ : ℂ) • z := by
      dsimp only [z]
      rw [map_sub, map_smul, hηA, hψA, smul_sub, smul_comm a (E₀ : ℂ)]
    let c : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ)
    let φ := c • z
    have hφNorm : ‖φ‖ = 1 := by
      rw [show ‖φ‖ = ‖c‖ * ‖z‖ from norm_smul c z]
      rw [show ‖c‖ = ‖z‖⁻¹ by
        simp [c, Complex.norm_real]]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
    have hφSec : InChargeSector q M φ := by
      intro x hx
      change c * z x = 0
      rw [hzSec x hx, mul_zero]
    have hφOrtho : inner ℂ ψ φ = 0 := by
      rw [show φ = c • z from rfl, inner_smul_right, hzOrtho, mul_zero]
    have hφA : A φ = (E₀ : ℂ) • φ := by
      dsimp only [φ]
      rw [map_smul, hzA, smul_comm c (E₀ : ℂ)]
    refine ⟨E₀, φ, hφNorm, hφSec, hφOrtho, hφA, le_rfl, le_add_of_nonneg_right ?_⟩
    unfold lsmConstant
    positivity

end TruthMines.Core.OperatorTheory.ManyBody
