module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Order.LocalExtr
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Statements for Almost-Hadamard Amplification

Defines entrywise `ℓ^p` energy `entryEnergy`, flatness `IsFlat`, local extrema on `U(ι)`,
phase realization, curvature forms, the order-four Hadamard family `hadamard4`, cyclic Fourier
matrices `fourierMatrix`, the rational control witness, and the Hermitian Kronecker coefficient
extraction, together with the four settled amplification and Hessian-splitting claims.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix Kronecker Topology
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

namespace TruthMines.Results.AlmostHadamardAmplification

section Vocabulary

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Entrywise `ℓ^p` energy `E_p(W) = ∑_{i,j} ‖W i j‖ ^ p`. -/
noncomputable def entryEnergy (p : ℝ) (W : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖W i j‖ ^ p

/-- A matrix of order `n = Fintype.card ι` is flat if every entry has modulus `1 / √n`. -/
def IsFlat (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, ‖U i j‖ = (Real.sqrt (Fintype.card ι))⁻¹

/-- Unit-modulus entry phase `w / |w|` for `w ≠ 0`, and `0` at zero entries. -/
noncomputable def entryPhase (U : Matrix ι ι ℂ) (i j : ι) : ℂ :=
  if U i j = 0 then 0 else U i j / (‖U i j‖ : ℂ)

/-- `W` is a local maximizer of `E_p` on the complex unitary group `U(ι)`. -/
def IsLocalMaxOnUnitary (p : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup ι ℂ ∧
    IsLocalMaxOn (entryEnergy p) (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) W

/-- `W` is a local minimizer of `E_p` on the complex unitary group `U(ι)`. -/
def IsLocalMinOnUnitary (p : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup ι ℂ ∧
    IsLocalMinOn (entryEnergy p) (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) W

/-- Normalized second-derivative quadratic form `Q_{p, θ}(U, C)` along a product direction
`C ⊗ D` whose auxiliary factor realizes phase `θ` modulo `π`. -/
noncomputable def normalizedCurvature (p θ : ℝ) (U C : Matrix ι ι ℂ) : ℝ :=
  (∑ a, ∑ b, ‖U a b‖ ^ (p - 2) *
      (‖(U * C) a b‖ ^ 2 +
        (p - 2) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)).im ^ 2)) -
    ∑ a, ∑ b, ‖U a b‖ ^ (p - 2) * (star (U a b) * (U * (C * C)) a b).re

/-- A matrix `H` realizes phase `θ` modulo `π` if there is a nonzero Hermitian matrix `D`
such that every entry of `(H * D) ∘ conj (entryPhase H)` lies in `e^{i θ} ℝ`. -/
def RealizesPhase (H : Matrix κ κ ℂ) (θ : ℝ) : Prop :=
  ∃ D : Matrix κ κ ℂ, D.IsHermitian ∧ D ≠ 0 ∧
    ∀ k l, ((H * D) k l * star (entryPhase H k l) * Complex.exp (-(Complex.I * (θ : ℂ)))).im = 0

/-- The one-parameter order-four complex Hadamard family `H(z)` indexed by bit pairs
`(a, b), (c, d) : Fin 2 × Fin 2`. -/
noncomputable def hadamard4 (z : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ab cd =>
    (2 : ℂ)⁻¹ * ((-1 : ℂ) ^ (ab.1.1 * cd.1.1 + ab.2.1 * cd.2.1)) * z ^ (ab.2.1 * cd.1.1)

/-- The cyclic Fourier unitary matrix `F_m` of order `m`. -/
noncomputable def fourierMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b =>
    ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / (m : ℂ))

/-- Explicit Hermitian generator `D(θ) = e^{i θ} M(e^{-2 i θ})` for `hadamard4 (e^{-2 i θ})`. -/
noncomputable def hadamard4Generator (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun cd₁ cd₂ =>
    if cd₁.1 = 0 ∧ cd₂.1 = 1 then
      (2 : ℂ)⁻¹ * (-1 : ℂ) ^ cd₁.2.1 * Complex.exp (-(Complex.I * (θ : ℂ)))
    else if cd₁.1 = 1 ∧ cd₂.1 = 0 then
      (2 : ℂ)⁻¹ * (-1 : ℂ) ^ cd₂.2.1 * Complex.exp (Complex.I * (θ : ℂ))
    else 0

/-- Set of unit complex numbers `e^{2 i θ}` whose half-angle `θ` is realized by `H`. -/
def realizedDoubleAngles (H : Matrix κ κ ℂ) : Set ℂ :=
  {w : ℂ | ∃ θ : ℝ, w = Complex.exp (2 * Complex.I * (θ : ℂ)) ∧ RealizesPhase H θ}

/-- Second-variation curvature of `E_p / p` at `W` in Hermitian direction `B`. -/
noncomputable def entryEnergyCurvature (p : ℝ) (W B : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, ‖W i j‖ ^ (p - 2) *
      (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2)) -
    ∑ i, ∑ j, ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re

/-- First-variation directional derivative of `E_p / p` at `W` in Hermitian direction `B`. -/
noncomputable def entryEnergyFirstDeriv (p : ℝ) (W B : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖W i j‖ ^ (p - 2) * (star (W i j) * (Complex.I • (W * B)) i j).re

/-- Real subspace of Hermitian matrices over `ℂ` indexed by `ι`. -/
def hermitianSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {B | B.IsHermitian}
  add_mem' {A B} hA hB := Matrix.IsHermitian.add hA hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r {A} hA := by
    change ((r • A) : Matrix ι ι ℂ).IsHermitian
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def]
    have hAij : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
    rw [hAij]

/-- Coefficient matrix `C_α` in the Kronecker expansion `B = ∑ α, C_α ⊗ hermitianBasis m α`. -/
noncomputable def kroneckerCoeff {n : ℕ} (m : ℕ)
    (B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) (α : Fin m × Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b =>
    ∑ k : Fin m, ∑ l : Fin m, star (hermitianBasis m α k l) * B (a, k) (b, l)

/-- Exact nonflat `2 × 2` orthogonal control seed `[[3/5, 4/5], [-4/5, 3/5]]`. -/
noncomputable def controlWitnessU : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(3 / 5 : ℂ), (4 / 5 : ℂ)], ![(-4 / 5 : ℂ), (3 / 5 : ℂ)]]

/-- Exact Hermitian Pauli-`Y` seed tangent `[[0, i], [-i, 0]]`. -/
def controlWitnessC : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, Complex.I], ![-Complex.I, 0]]

end Vocabulary

/-! ## Claims -/

/-- **Universal Order-Four Hadamard Amplification**. -/
def Claim.universalOrderFourAmplification : Prop :=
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

/-- **Minimality of Order Four for Arbitrary Phase Selection**. -/
def Claim.orderFourPhaseSelectionMinimality : Prop :=
  (⋃ (m : Fin 3),
    ⋃ (H : {H : Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) ℂ //
        H ∈ Matrix.unitaryGroup (Fin (m.1 + 1)) ℂ ∧ IsFlat H}),
      realizedDoubleAngles H.1).Finite ∧
  (∀ θ : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧ RealizesPhase (hadamard4 z) θ) ∧
  (⋃ (z : {z : ℂ // ‖z‖ = 1}), realizedDoubleAngles (hadamard4 z.1)) = {w : ℂ | ‖w‖ = 1}

/-- **Cyclic Fourier Amplification and Explicit Order-16 Cutoff**. -/
def Claim.cyclicFourierAmplificationAndCutoff : Prop :=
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

/-- **Real Flat Orthogonal Factor Hessian Splitting and Inertia**. -/
def Claim.realFlatOrthogonalHessianSplitting : Prop :=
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

end TruthMines.Results.AlmostHadamardAmplification
