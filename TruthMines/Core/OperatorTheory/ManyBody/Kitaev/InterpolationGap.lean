/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationInitial
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationLocality

/-!
# Uniform inverse-square gap of the physical unary-clock interpolation

Both endpoint operators have a Rayleigh lower bound on the *same*
hyperplane, orthogonal to the all-zero computational word. At the final
endpoint this follows from the path estimate pinned at time zero rather
than from orthogonality to the final history.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- A second Rayleigh estimate for the final endpoint, using the hyperplane
orthogonal to the starting computational word. -/
theorem endpoint_initial_hyperplane (hT : 0 < T) (G : Circuit T n)
    (ψ : Basis T n → ℂ) (hψ : ψ (initialWord T n) = 0) :
    vectorNormSq ψ / (2 * ((T : ℝ) + 1) ^ 2) ≤ energy (endpointHamiltonian hT G) ψ := by
  classical
  let N := (T : ℝ) + 1
  let C := 2 * N ^ 2
  let I := illegalMass ψ
  let A := inputError G ψ
  let D := stepError G ψ
  have hzero : gauge G ψ 0 (zeroWord n) = 0 := by rw [gauge_zero]; exact hψ
  have hA : vectorNormSq (gauge G ψ 0) = A := by
    change vectorNormSq (gauge G ψ 0) = inputError G ψ
    unfold vectorNormSq inputError
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q = zeroWord n
    · subst q
      simp [hzero]
    · simp [hq]
  have hm := anchoredPath_mass (gauge G ψ)
  change (∑ t, vectorNormSq (gauge G ψ t)) ≤ N ^ 2 * (vectorNormSq (gauge G ψ 0) + D) at hm
  rw [hA] at hm
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg T)
  have hC0 : 0 < C := by dsimp [C, N]; positivity
  have hI : I ≤ C * I := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; nlinarith)
      (illegalMass_nonneg ψ)
  have hA0 : 0 ≤ N ^ 2 * A := mul_nonneg (sq_nonneg _) (inputError_nonneg G ψ)
  change vectorNormSq ψ / C ≤ _
  apply (div_le_iff₀ hC0).mpr
  rw [mul_comm _ C, mass_decomposition G ψ]
  calc
    _ ≤ I + N ^ 2 * (A + D) := add_le_add le_rfl hm
    _ ≤ C * (I + A + (1 / 2) * D) := by
      dsimp [C] at hI ⊢
      nlinarith only [hI, hA0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_energy_bound hT G ψ) hC0.le

private theorem overlap_initial_word (ψ : Basis T n → ℂ) :
    overlap (Pi.single (initialWord T n) 1) ψ = ψ (initialWord T n) := by
  classical
  simp only [overlap, dotProduct, Pi.star_apply]
  rw [sum_eq_single (initialWord T n)]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- The standard five-local interpolation has a simple lowest eigenvalue
separated from every other eigenvalue by at least 1 / (2 (T + 1)^2), uniformly
over the full interpolation interval and the full physical Hilbert space. -/
theorem uniformInterpolation (hT : 0 < T) (G : Circuit T n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let e := (interpolation_posSemidef hT G hs0 hs1).isHermitian.eigenvalues
    (interpolation hT G s = ∑ q : InterpolationTermIndex T n, interpolationTerm hT G s q) ∧
    (∀ q : InterpolationTermIndex T n,
      (interpolationTerm hT G s q).PosSemidef ∧ IsLocal 5 (interpolationTerm hT G s q)) ∧
    ∃ i : Basis T n, ∀ j : Basis T n, j ≠ i →
      e i + 1 / (2 * ((T : ℝ) + 1) ^ 2) ≤ e j := by
  refine ⟨interpolation_eq_term_sum hT G s, interpolationTerm_pos_local hT G hs0 hs1, ?_⟩
  classical
  let A := initialHamiltonian hT n
  let B := endpointHamiltonian hT G
  let H := interpolation hT G s
  let hH : H.IsHermitian := (interpolation_posSemidef hT G hs0 hs1).isHermitian
  let e := hH.eigenvalues
  let N := (T : ℝ) + 1
  let g := 1 / (2 * N ^ 2)
  let δ := 1 - s
  let m := δ + s * g
  change ∃ i : Basis T n, ∀ j : Basis T n, j ≠ i → e i + g ≤ e j
  have hδ : 0 ≤ δ := sub_nonneg.mpr hs1
  have henergy (v : Basis T n → ℂ) : energy H v = δ * energy A v + s * energy B v := by
    change energy ((δ : ℂ) • A + (s : ℂ) • B) v = _
    rw [energy_add, energy_real_scale, energy_real_scale]
  obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset (Basis T n)) e univ_nonempty
  have hTrialA : energy A (history G) = 1 - N⁻¹ := initial_energy_history hT G
  have hTrialB : energy B (history G) = 0 := by
    simp [energy, overlap, B, endpoint_annihilates_history]
  have htrial : e i ≤ δ * (1 - N⁻¹) := by
    have h := eigenvalue_lower_energy hH (fun j => hi j (mem_univ j)) (history G)
    rw [history_norm, mul_one, henergy, hTrialA, hTrialB, mul_zero, add_zero] at h
    exact h
  have hplane (v : Basis T n → ℂ) (hv : overlap (Pi.single (initialWord T n) 1) v = 0) :
      m * vectorNormSq v ≤ energy H v := by
    rw [overlap_initial_word] at hv
    have hA := mul_le_mul_of_nonneg_left (initial_energy_gap hT v hv) hδ
    have hB : g * vectorNormSq v ≤ energy B v := by
      simpa only [g, B, N, div_eq_inv_mul, one_div, mul_one] using endpoint_initial_hyperplane hT G v hv
    have hBs := mul_le_mul_of_nonneg_left hB hs0
    rw [henergy]
    change (δ + s * g) * vectorNormSq v ≤ _
    nlinarith only [hA, hBs]
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg T)
  have hN0 : 0 < N := by linarith
  have hg0 : 0 < g := by dsimp [g]; positivity
  have hgInv : g ≤ N⁻¹ := by
    rw [← one_div]
    have hsq : N ≤ N * N := by simpa using mul_le_mul_of_nonneg_left hN hN0.le
    exact one_div_le_one_div_of_le hN0 (by nlinarith)
  have hdiff : g ≤ m - δ * (1 - N⁻¹) := by
    have hh := mul_le_mul_of_nonneg_left hgInv hδ
    change (1 - s) * g ≤ (1 - s) * N⁻¹ at hh
    change g ≤ (1 - s) + s * g - (1 - s) * (1 - N⁻¹)
    nlinarith only [hh]
  have hlow : e i < m := by linarith
  refine ⟨i, fun j hj => ?_⟩
  have hh : m ≤ max (e i) (e j) :=
    hyperplane_eigenvalue_pair hH (Pi.single (initialWord T n) 1) hplane hj.symm
  have hj' : m ≤ e j := by
    rcases le_total (e i) (e j) with h | h
    · rwa [max_eq_right h] at hh
    · rw [max_eq_left h] at hh
      exact (not_le_of_gt hlow hh).elim
  linarith

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
