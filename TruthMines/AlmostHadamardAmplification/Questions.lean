import TruthMines.Frontier
import TruthMines.AlmostHadamardAmplification.Main

/-!
# Named Questions and Frontier for Almost-Hadamard Amplification

This module registers for `#frontier` our Lean 4 formalization of the main theorems from
`experiments/almost-hadamard-amplification/README.md`:

* `UniversalOrderFourAmplification` (**proved**): a complex unitary `U ∈ U(n)` is flat if and only
  if `U ⊗ hadamard4 z` is a local maximizer of `E_p` on `U(4n)` for every `‖z‖ = 1` when
  `0 < p < 2` (in particular for `p = 1`), and if and only if `U ⊗ hadamard4 z` is a local
  minimizer for every `‖z‖ = 1` when `p > 2`; every unitary with a zero entry fails to be a local
  maximizer for `0 < p < 2` and admits a strict one-sided first-order `E_1` increase; and the exact
  rational control witness gives `E_1` curvatures `14 / 15` (at `z = -1`, `θ = π/2`) and `-56 / 5`
  (at `z = 1`, `θ = 0`).
* `OrderFourPhaseSelectionMinimality` (**proved**): the union of double-angles realized by all flat
  unitary matrices of orders `1, 2, 3` is finite, whereas the order-four family `{hadamard4 z | ‖z‖ = 1}`
  realizes every phase `θ ∈ ℝ` (covering the entire unit circle of double-angles).
* `CyclicFourierAmplificationAndCutoff` (**proved**): a complex unitary `U ∈ U(n)` is flat if and
  only if `U ⊗ fourierMatrix m` is eventually a local maximizer of `E_p` (`0 < p < 2`) or local
  minimizer (`p > 2`); for `p = 1` and `m ≥ 3`, `(E_1(U))^2 < (1 - (π / (2m))^2) n^3` implies
  `U ⊗ fourierMatrix m` is not a local maximizer; and in particular every `U ∈ U(16)` with
  `E_1(U) < 63.999414` loses local maximality against `fourierMatrix m` for all `m ≥ 368`.
* `RealFlatOrthogonalHessianSplitting` (**proved**): for every zero-free `U ∈ U(n)` and real flat
  orthogonal factor `H ∈ O(m)` (`m ≥ 1`), the `E_1` first derivative on `U ⊗ H` splits over the
  diagonal Hermitian components, the full `E_1` Hessian splits orthogonally as
  `√m * (∑_{k ≤ l} Q_{1, 0}(C_{k,l}) + ∑_{l < k} Q_{1, π/2}(C_{k,l}))`, and whenever `Q_{1, 0}` is
  negative semidefinite with complementary kernel `K₀` and negative subspace `N₀` and `Q_{1, π/2}`
  is negative definite, the full Hessian on `U ⊗ H` is negative semidefinite with exact inertia
  counts (specializing for `n = 16`, `dim K₀ = 31` to `31 m(m+1)/2` zero and
  `225 m(m+1)/2 + 256 m(m-1)/2` negative directions).
-/

set_option autoImplicit false

open scoped Kronecker Topology

namespace TruthMines.AlmostHadamardAmplification

/-! ## Settled questions -/

/-- **Universal Order-Four Hadamard Amplification**: for every `n : ℕ` and `U ∈ U(n)`, flatness of
`U` is equivalent to local maximality of `U ⊗ hadamard4 z` on `U(4n)` for all unit-modulus `z`
when `0 < p < 2` (in particular `p = 1`), and to local minimality for all unit-modulus `z` when
`p > 2`. Any zero entry already destroys local maximality for `0 < p < 2` and yields a one-sided
first-order increase in `E_1`, and the rational control witness achieves exact `E_1` curvatures
`14 / 15` and `-56 / 5`. -/
@[open_question, search_keys "almost-Hadamard" "flat unitary" "complex Hadamard" "local maximizer" "entrywise norm" "order four" "Takagi factorization" "tensor amplification"]
def UniversalOrderFourAmplification : Prop :=
  (∀ (n : ℕ) (p : ℝ), 0 < p → p < 2 →
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (IsFlat U ↔ ∀ z : ℂ, ‖z‖ = 1 → IsLocalMaxOnUnitary p (U ⊗ₖ hadamard4 z))) ∧
  (∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ), U ∈ Matrix.unitaryGroup (Fin n) ℂ →
    (IsFlat U ↔ ∀ z : ℂ, ‖z‖ = 1 → IsLocalMaxOnUnitary 1 (U ⊗ₖ hadamard4 z))) ∧
  (∀ (n : ℕ) (p : ℝ), 2 < p →
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (IsFlat U ↔ ∀ z : ℂ, ‖z‖ = 1 → IsLocalMinOnUnitary p (U ⊗ₖ hadamard4 z))) ∧
  (∀ (n : ℕ) (p : ℝ), 0 < p → p < 2 →
    ∀ W : Matrix (Fin n) (Fin n) ℂ, W ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (∃ i j, W i j = 0) → ¬ IsLocalMaxOnUnitary p W) ∧
  (∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ), W ∈ Matrix.unitaryGroup (Fin n) ℂ →
    (∃ i j, W i j = 0) →
    ∃ γ : ℝ → Matrix (Fin n) (Fin n) ℂ,
      Continuous γ ∧ (∀ t, γ t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ γ 0 = W ∧
      ∃ L > 0, Filter.Tendsto (fun t => (entryEnergy 1 (γ t) - entryEnergy 1 W) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
  (controlWitnessU ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ¬ IsFlat controlWitnessU ∧
    controlWitnessC.IsHermitian ∧
    entryEnergyCurvature 1 (controlWitnessU ⊗ₖ hadamard4 (-1))
      (controlWitnessC ⊗ₖ hadamard4Generator (Real.pi / 2)) = 14 / 15 ∧
    entryEnergyCurvature 1 (controlWitnessU ⊗ₖ hadamard4 1)
      (controlWitnessC ⊗ₖ hadamard4Generator 0) = -56 / 5 ∧
    ¬ IsLocalMaxOnUnitary 1 (controlWitnessU ⊗ₖ hadamard4 (-1)))

/-- Proof of `UniversalOrderFourAmplification`. -/
theorem universalOrderFourAmplification_proved : UniversalOrderFourAmplification :=
  ⟨fun _ _ hp0 hp2 _ hU => isFlat_iff_forall_hadamard4_isLocalMax hp0 hp2 hU,
   fun _ _ hU => isFlat_iff_forall_hadamard4_isLocalMax_one hU,
   fun _ _ hp2 _ hU => isFlat_iff_forall_hadamard4_isLocalMin hp2 hU,
   fun _ _ hp0 hp2 _ hW hzero => not_isLocalMaxOnUnitary_of_exists_zero hp0 hp2 hW hzero,
   fun _ _ hW hzero => exists_oneSided_firstOrder_increase_of_zero hW hzero,
   ⟨controlWitnessU_mem_unitaryGroup, controlWitnessU_not_isFlat, controlWitnessC_isHermitian,
    controlWitness_curvature_pi_div_two, controlWitness_curvature_zero,
    controlWitness_not_isLocalMax_neg_one⟩⟩

/-- **Minimality of Order Four for Arbitrary Phase Selection**: the union of realized
double-angles across all flat unitary matrices of orders `1, 2, 3` is finite, whereas the
order-four Hadamard family `{hadamard4 z | ‖z‖ = 1}` realizes every angle `θ ∈ ℝ` and covers the
entire unit circle of double-angles. -/
@[open_question, search_keys "complex Hadamard" "phase selection" "order four minimality" "monomial equivalence" "flat unitary"]
def OrderFourPhaseSelectionMinimality : Prop :=
  (⋃ (m : Fin 3),
    ⋃ (H : {H : Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) ℂ //
        H ∈ Matrix.unitaryGroup (Fin (m.1 + 1)) ℂ ∧ IsFlat H}),
      realizedDoubleAngles H.1).Finite ∧
  (∀ θ : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧ RealizesPhase (hadamard4 z) θ) ∧
  (⋃ (z : {z : ℂ // ‖z‖ = 1}), realizedDoubleAngles (hadamard4 z.1)) = {w : ℂ | ‖w‖ = 1}

/-- Proof of `OrderFourPhaseSelectionMinimality`. -/
theorem orderFourPhaseSelectionMinimality_proved : OrderFourPhaseSelectionMinimality :=
  ⟨order_four_minimal_for_arbitrary_phase_selection.1,
   order_four_minimal_for_arbitrary_phase_selection.2,
   hadamard4_realizedDoubleAngles_eq_unitCircle⟩

/-- **Cyclic Fourier Amplification and Explicit Order-16 Cutoff**: a unitary `U ∈ U(n)` is flat if
and only if `U ⊗ fourierMatrix m` is eventually a local maximizer of `E_p` (`0 < p < 2`) or local
minimizer (`p > 2`); moreover, for `p = 1`, `m ≥ 3`, and `(E_1(U))^2 < (1 - (π / (2m))^2) n^3`,
`U ⊗ fourierMatrix m` is not a local maximizer, giving the explicit order-16 threshold `m ≥ 368`
whenever `E_1(U) < 63.999414`. -/
@[open_question, search_keys "Fourier matrix" "almost-Hadamard" "flat unitary" "tensor amplification" "order 16" "Cauchy-Schwarz cutoff"]
def CyclicFourierAmplificationAndCutoff : Prop :=
  (∀ (n : ℕ) (p : ℝ), 0 < p → p < 2 →
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (IsFlat U ↔ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsLocalMaxOnUnitary p (U ⊗ₖ fourierMatrix m))) ∧
  (∀ (n : ℕ) (p : ℝ), 2 < p →
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (IsFlat U ↔ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsLocalMinOnUnitary p (U ⊗ₖ fourierMatrix m))) ∧
  (∀ (n m : ℕ), 0 < n → 3 ≤ m →
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (entryEnergy 1 U) ^ 2 < (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * (n : ℝ) ^ 3 →
      ¬ IsLocalMaxOnUnitary 1 (U ⊗ₖ fourierMatrix m)) ∧
  (∀ m : ℕ, 368 ≤ m →
    ∀ U : Matrix (Fin 16) (Fin 16) ℂ, U ∈ Matrix.unitaryGroup (Fin 16) ℂ →
      entryEnergy 1 U < (63999414 : ℝ) / 1000000 →
      ¬ IsLocalMaxOnUnitary 1 (U ⊗ₖ fourierMatrix m))

/-- Proof of `CyclicFourierAmplificationAndCutoff`. -/
theorem cyclicFourierAmplificationAndCutoff_proved : CyclicFourierAmplificationAndCutoff :=
  ⟨fun _ _ hp0 hp2 _ hU => isFlat_iff_eventually_fourier_isLocalMax hp0 hp2 hU,
   fun _ _ hp2 _ hU => isFlat_iff_eventually_fourier_isLocalMin hp2 hU,
   fun _ _ hn hm _ hU hcut => fourier_not_isLocalMax_one_of_cutoff hn hm hU hcut,
   fun _ hm _ hU hE => order16_fourier_cutoff_368 hm hU hE⟩

/-- **Real Flat Orthogonal Factor Hessian Splitting and Inertia**: for every zero-free `U ∈ U(n)`
and real flat orthogonal factor `H ∈ O(m)` (`m ≥ 1`), the `E_1` first derivative and full Hessian
on `U ⊗ H` split orthogonally across the symmetric (`Q_{1, 0}`) and skew-symmetric (`Q_{1, π/2}`)
Kronecker blocks, yielding exact negative-semidefiniteness and inertia counts in general and the
order-16 count `31 m(m+1)/2` zero and `225 m(m+1)/2 + 256 m(m-1)/2` negative directions. -/
@[open_question, search_keys "real Hadamard" "Walsh matrix" "Hessian splitting" "inertia" "almost-Hadamard" "negative semidefinite"]
def RealFlatOrthogonalHessianSplitting : Prop :=
  (∀ (n m : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
    (∀ a b, U a b ≠ 0) → H ∈ Matrix.unitaryGroup (Fin m) ℂ → IsFlat H →
    ∀ B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ,
      entryEnergyFirstDeriv 1 (U ⊗ₖ H) B =
        Real.sqrt m * ∑ k : Fin m, entryEnergyFirstDeriv 1 U (kroneckerCoeff m B (k, k))) ∧
  (∀ (n m : ℕ), 0 < m →
    ∀ (U : Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
      (∀ a b, U a b ≠ 0) → H ∈ Matrix.unitaryGroup (Fin m) ℂ → IsFlat H →
      (∀ k l, (H k l).im = 0) →
      ∀ B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ,
        entryEnergyCurvature 1 (U ⊗ₖ H) B =
          Real.sqrt m *
            ((∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
                normalizedCurvature 1 0 U (kroneckerCoeff m B α)) +
             (∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
                normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B α)))) ∧
  (∀ (n m : ℕ), 0 < m →
    ∀ (U : Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
      (∀ a b, U a b ≠ 0) → H ∈ Matrix.unitaryGroup (Fin m) ℂ → IsFlat H →
      (∀ k l, (H k l).im = 0) →
      ∀ (K₀ N₀ : Submodule ℝ (hermitianSubmodule (Fin n))), IsCompl K₀ N₀ →
        (∀ C : hermitianSubmodule (Fin n), normalizedCurvature 1 0 U C.1 ≤ 0) →
        (∀ C : hermitianSubmodule (Fin n), C ∈ K₀ → normalizedCurvature 1 0 U C.1 = 0) →
        (∀ C : hermitianSubmodule (Fin n), C ∈ N₀ → C ≠ 0 → normalizedCurvature 1 0 U C.1 < 0) →
        (∀ C : hermitianSubmodule (Fin n), C ≠ 0 → normalizedCurvature 1 (Real.pi / 2) U C.1 < 0) →
        ∃ (K N : Submodule ℝ (hermitianSubmodule (Fin n × Fin m))),
          IsCompl K N ∧
          (∀ B : hermitianSubmodule (Fin n × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 ≤ 0) ∧
          (∀ B : hermitianSubmodule (Fin n × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 = 0 ↔ B ∈ K) ∧
          (∀ B : hermitianSubmodule (Fin n × Fin m), B ∈ N → B ≠ 0 → entryEnergyCurvature 1 (U ⊗ₖ H) B.1 < 0) ∧
          Module.finrank ℝ K = (m * (m + 1) / 2) * Module.finrank ℝ K₀ ∧
          Module.finrank ℝ N = (m * (m + 1) / 2) * Module.finrank ℝ N₀ + (m * (m - 1) / 2) * n ^ 2) ∧
  (∀ (m : ℕ), 0 < m →
    ∀ (U : Matrix (Fin 16) (Fin 16) ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
      (∀ a b, U a b ≠ 0) → H ∈ Matrix.unitaryGroup (Fin m) ℂ → IsFlat H →
      (∀ k l, (H k l).im = 0) →
      ∀ (K₀ N₀ : Submodule ℝ (hermitianSubmodule (Fin 16))), IsCompl K₀ N₀ →
        Module.finrank ℝ K₀ = 31 →
        (∀ C : hermitianSubmodule (Fin 16), normalizedCurvature 1 0 U C.1 ≤ 0) →
        (∀ C : hermitianSubmodule (Fin 16), C ∈ K₀ → normalizedCurvature 1 0 U C.1 = 0) →
        (∀ C : hermitianSubmodule (Fin 16), C ∈ N₀ → C ≠ 0 → normalizedCurvature 1 0 U C.1 < 0) →
        (∀ C : hermitianSubmodule (Fin 16), C ≠ 0 → normalizedCurvature 1 (Real.pi / 2) U C.1 < 0) →
        ∃ (K N : Submodule ℝ (hermitianSubmodule (Fin 16 × Fin m))),
          IsCompl K N ∧
          (∀ B : hermitianSubmodule (Fin 16 × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 ≤ 0) ∧
          (∀ B : hermitianSubmodule (Fin 16 × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 = 0 ↔ B ∈ K) ∧
          (∀ B : hermitianSubmodule (Fin 16 × Fin m), B ∈ N → B ≠ 0 → entryEnergyCurvature 1 (U ⊗ₖ H) B.1 < 0) ∧
          Module.finrank ℝ K = 31 * (m * (m + 1) / 2) ∧
          Module.finrank ℝ N = 225 * (m * (m + 1) / 2) + 256 * (m * (m - 1) / 2))

/-- Proof of `RealFlatOrthogonalHessianSplitting`. -/
theorem realFlatOrthogonalHessianSplitting_proved : RealFlatOrthogonalHessianSplitting :=
  ⟨fun _ _ _ _ hUnz hH hHflat B => flat_entryEnergyFirstDeriv_one_eq hUnz hH hHflat B,
   fun _ _ hm _ _ hUnz hH hHflat hHreal B =>
     realFlat_entryEnergyCurvature_one_eq hm hUnz hH hHflat hHreal B,
   fun _ _ hm _ _ hUnz hH hHflat hHreal K₀ N₀ hcompl hQ0np hQ0k hQ0n hQpi =>
     realFlat_hessian_inertia hm hUnz hH hHflat hHreal K₀ N₀ hcompl hQ0np hQ0k hQ0n hQpi,
   fun _ hm _ _ hUnz hH hHflat hHreal K₀ N₀ hcompl hdimK hQ0np hQ0k hQ0n hQpi =>
     realFlat_hessian_inertia_order16 hm hUnz hH hHflat hHreal K₀ N₀ hcompl hdimK hQ0np hQ0k hQ0n hQpi⟩

end TruthMines.AlmostHadamardAmplification
