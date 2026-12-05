import TruthMines.Frontier
import TruthMines.CyclicShiftRearrangement.LowDimensions
import TruthMines.CyclicShiftRearrangement.Counterexample

/-!
# Named Questions and Frontier for Weighted Cyclic Shift Least Numerical Range Rearrangements

This module bundles and registers the complete dimensional classification of the least numerical
range rearrangement problem for weighted cyclic shifts `S(w)` (posed by Chien, Kirkland, Li, and
Nakazato, LAA 2023, §7) from `experiments/cyclic-shift-rearrangement/README.md`:

* `CyclicShiftLeastNumericalRangeRearrangement`:
  1. **Complete dimensional classification (`iff`)**: for every `n : ℕ`, every nonnegative weight
     vector `w : Fin n → ℝ` admits a least numerical range rearrangement (`HasLeastRearrangement w`,
     defined directly via set inclusion of true numerical ranges `W(S(w ∘ σ)) ⊆ W(S(w ∘ τ))` on
     `EuclideanSpace ℂ (Fin n)`) if and only if `n ≤ 5`. (In fact, for `n ≤ 5` the existence proof
     holds uniformly for all real weight vectors `w : Fin n → ℝ`.)
  2. **Open sets of positive counterexamples arbitrarily close to `1` for all `n ≥ 6`**: for every
     `n ≥ 6` and every `r > 0`, there is a nonempty open set `B ⊆ (Fin n → ℝ)` of strictly positive
     weight vectors inside `{v | ∀ i, |v i - 1| < r}` such that no `v ∈ B` admits a least
     rearrangement.
  3. **Pairwise distinct positive rational counterexamples arbitrarily close to `1` for all
     `n ≥ 6`**: for every `n ≥ 6` and every `r > 0`, there is an injective positive rational weight
     vector `q : Fin n → ℚ` with `∀ i, |(q i : ℝ) - 1| < r` whose weighted cyclic shift admits no
     least rearrangement.

Literature and scope note (matching `experiments/cyclic-shift-rearrangement/sources.md`):
- Existence of least rearrangements in orders `n = 4` and `n = 5` was already proved by Chien,
  Kirkland, Li, and Nakazato (LAA 2023, Theorems 4.4 and 5.3); the short matching-polynomial proof
  in `LowDimensions.lean` recovers existence uniformly for all real (in particular, nonnegative)
  weight vectors in all dimensions `n ≤ 5`.
- Marionnet (LAA 737, 2026, Remark 4.1) already identified the failure of least-range existence in
  dimension `n = 6` via a numerical example; our contribution formalized here is the uniform proof
  for every `n ≥ 6`, establishing nonempty open sets of counterexamples and pairwise distinct
  positive rational counterexamples arbitrarily close to constant weights.
- Gau's greatest numerical range theorem (Theorem 2.1, doi:10.1016/j.laa.2023.11.017), the
  classification of numerical-radius minimizing dihedral classes in higher dimensions, and the
  explicit integer-multiset numerical controls in `experiments/cyclic-shift-rearrangement/` are
  separate and not formalized here.
-/

namespace TruthMines.CyclicShiftRearrangement

/-- Complete dimensional classification: every nonnegative weight vector `w : Fin n → ℝ` admits a
least numerical range rearrangement if and only if `n ≤ 5`. -/
theorem forall_nonneg_hasLeastRearrangement_iff (n : ℕ) :
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → HasLeastRearrangement w) ↔ n ≤ 5 := by
  constructor
  · intro hall
    by_contra hgt
    have hn : 6 ≤ n := by omega
    obtain ⟨w, hw_nn, hw_no⟩ := exists_nonneg_counterexample_of_six_le hn
    exact hw_no (hall w hw_nn)
  · intro hn w _
    exact hasLeastRearrangement_of_le_five hn w

/-- Bundled classification statement combining the universal `iff` characterization (`n ≤ 5`),
the `n ≥ 6` nonempty open sets of positive counterexamples in every `ℓ∞`-neighborhood of `1`, and
the `n ≥ 6` pairwise distinct positive rational counterexamples in every `ℓ∞`-neighborhood of `1`. -/
def CyclicShiftLeastNumericalRangeRearrangementStatement : Prop :=
  (∀ n : ℕ, (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → HasLeastRearrangement w) ↔ n ≤ 5) ∧
  (∀ n : ℕ, 6 ≤ n → ∀ r : ℝ, 0 < r →
    ∃ B : Set (Fin n → ℝ),
      IsOpen B ∧ B.Nonempty ∧
      (∀ v ∈ B, (∀ i, 0 < v i) ∧ (∀ i, |v i - 1| < r)) ∧
      (∀ v ∈ B, ¬ HasLeastRearrangement v) ∧
      (∃ q : Fin n → ℚ, Function.Injective q ∧ (fun i ↦ (q i : ℝ)) ∈ B)) ∧
  (∀ n : ℕ, 6 ≤ n → ∀ r : ℝ, 0 < r →
    ∃ q : Fin n → ℚ,
      Function.Injective q ∧
      (∀ i, 0 < q i) ∧
      (∀ i, |(q i : ℝ) - 1| < r) ∧
      ¬ HasLeastRearrangement (fun i ↦ (q i : ℝ)))

/-- Bundled proof of `CyclicShiftLeastNumericalRangeRearrangementStatement`. -/
theorem cyclic_shift_least_numerical_range_rearrangement :
    CyclicShiftLeastNumericalRangeRearrangementStatement := by
  refine ⟨forall_nonneg_hasLeastRearrangement_iff, ?_, fun _ hn _ hr ↦
    exists_distinct_positive_rational_counterexample hn hr⟩
  intro n hn r hr
  obtain ⟨B, hB_open, hB_ne, hB_bounds, hB_no⟩ := exists_open_counterexample_set hn hr
  exact ⟨B, hB_open, hB_ne, hB_bounds, hB_no,
    exists_distinct_rat_mem_of_isOpen_nonempty hB_open hB_ne⟩

/-! ## Settled questions -/

/-- **Complete Dimensional Classification of Least Numerical Range Rearrangements for Weighted
Cyclic Shifts** (question posed in Chien–Kirkland–Li–Nakazato, LAA 2023, §7): every nonnegative
weight vector `w : Fin n → ℝ` admits a rearrangement minimizing the true numerical range
`W(S(w ∘ σ))` under set inclusion if and only if `n ≤ 5`; for every `n ≥ 6` and every `r > 0`,
there is a nonempty open set `B` of positive weight vectors inside `{v | ∀ i, |v i - 1| < r}`
admitting no least rearrangement, and `B` contains a pairwise distinct positive rational
counterexample. Attributes `n = 4, 5` existence to Chien–Kirkland–Li–Nakazato (2023, Theorems 4.4
and 5.3) and the numerical `n = 6` failure observation to Marionnet (2026, Remark 4.1); Gau's
greatest-range theorem and higher-order numerical-radius minimizer classifications are separate.
Settled by `cyclic_shift_least_numerical_range_rearrangement`. -/
@[open_question, search_keys "numerical range" "weighted cyclic shift" "rearrangement" "Chien Kirkland Li Nakazato" "Toeplitz Hausdorff" "dihedral stabilizer" "Fourier perturbation"]
def CyclicShiftLeastNumericalRangeRearrangement : Prop :=
  CyclicShiftLeastNumericalRangeRearrangementStatement

/-- Proof of `CyclicShiftLeastNumericalRangeRearrangement` from
`cyclic_shift_least_numerical_range_rearrangement`. -/
theorem cyclicShiftLeastNumericalRangeRearrangement_proved :
    CyclicShiftLeastNumericalRangeRearrangement :=
  cyclic_shift_least_numerical_range_rearrangement

end TruthMines.CyclicShiftRearrangement
