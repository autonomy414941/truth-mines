module

public import TruthMines.Results.SquarefreeBoxes.Boxes

/-!
# Discarding short horizons and singular fibres

The exceptional locus is charged a whole interval. On good fibres one
extra point pays for the origin, which was omitted in the differential
argument.
-/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {τ : Type} [Fintype τ]

lemma pow_side {N : ℕ} (hn : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    (N : ℝ) ≤ (N : ℝ)^(1+ε) := by
  simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ N by exact_mod_cast hn) (show (1 : ℝ) ≤ 1 + ε by linarith)

lemma interval_tail {f : Polynomial ℤ} {K H₀ ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    {N : ℕ} (hn : 0 < N)
    (h : H₀ ≤ N → ∀ Z : ℝ, 0 < Z → Z ≤ N → ∀ s : Finset ℕ,
      (∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ N ∧ Large f Z i) →
      Z * #s ≤ K * (N : ℝ)^(1+ε))
    (Z : ℝ) (hZ : 0 < Z) (hZN : Z ≤ N)
    (u : Finset ℕ) (hu : ∀ i ∈ u, i < N ∧ Large f Z i) :
    Z * #u ≤ (K + 1 + |H₀|) * (N : ℝ)^(1+ε) := by
  have hc : #u ≤ N :=
    (card_le_card (show u ⊆ range N from fun i hi => mem_range.mpr (hu i hi).1)).trans
      (card_range _).le
  have hu' : (#u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
  by_cases hh : H₀ ≤ N
  swap
  · have hh' : Z ≤ K + 1 + |H₀| := by linarith [le_abs_self H₀]
    exact mul_le_mul hh' (hu'.trans (pow_side hn hε)) (by positivity) (by positivity)
  have he := h hh
    Z hZ hZN (u.erase 0) (fun i hi => by
      obtain ⟨hi,hui⟩ := mem_erase.mp hi
      exact ⟨Nat.pos_of_ne_zero hi,Nat.cast_le.mpr (hu i hui).1.le,(hu i hui).2⟩)
  have hc' : (#u : ℝ) ≤ #(u.erase 0) + (1 : ℝ) := by
    by_cases hz : 0 ∈ u
    · exact_mod_cast (card_erase_add_one hz).symm.le
    · simp [erase_eq_of_notMem hz]
  have hp := pow_side hn hε
  calc
    _ ≤ Z * (#(u.erase 0) + (1 : ℝ)) := mul_le_mul_of_nonneg_left hc' hZ.le
    _ ≤ (K + 1) * (N : ℝ)^(1+ε) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

theorem Prepared.almost_all {p : Poly τ} (h : Prepared p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : MvPolynomial τ ℚ) (A : ℝ), q ≠ 0 ∧ 0 < A ∧
    ∀ N : ℕ, 0 < N → ∀ t ∈ cube τ N, ∀ Z : ℝ, 0 < Z → Z ≤ N →
    ∀ u : Finset ℕ, (∀ n ∈ u, n < N ∧ Large (fibre p t) Z n) →
    Z * #u ≤ A * (N : ℝ)^(1+ε) + if aeval (point t) q = 0 then (N : ℝ)^2 else 0 := by
  obtain ⟨q,K,H₀,hq,hK,h⟩ := h.fibre_bound hε
  refine ⟨q, K + 1 + |H₀|, hq, by positivity, ?_⟩
  intro N hn t ht Z hZ hZN u hu
  have hc : #u ≤ N :=
    (card_le_card (show u ⊆ range N from fun i hi => mem_range.mpr (hu i hi).1)).trans
      (card_range _).le
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hu' : (#u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
  by_cases hqt : aeval (point t) q = 0
  · rw [ite_eq_left hqt, sq]
    exact (mul_le_mul hZN hu' (by positivity) (by positivity)).trans (le_add_of_nonneg_left
      (by positivity))
  rw [ite_eq_right hqt, add_zero]
  exact interval_tail hK hε hn
    (fun hh => h N hN hh t (fun i => Nat.cast_le.mpr (mem_cube.mp ht i).le) hqt)
    Z hZ hZN u hu

end SquarefreeBoxes
