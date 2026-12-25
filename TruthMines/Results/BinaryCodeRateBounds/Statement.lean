module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Statements for Binary Code Rate Bounds and the Horn–Channel Hierarchy

Public definitions and closed `Claim.*` propositions for:
- Barg's moving-subspace harmonic leakage dichotomy,
- Block-isometric output-symmetric cq-channel embedding and commuting barriers (first MRRW / Elias–Bassalygo),
- Unconditional infinite strict decrease of the real orthogonal Horn–channel hierarchy,
- Certified rational rank-three Horn–channel record at `δ = 1 / 5`,
- Complex Hermitian Horn–channel hierarchy results (exact real transfer through size 3, strict
  steps through size 4, doubling improvement `C_s < C_r` for `s > 2r + 1`, and reduction of the
  remaining strict hierarchy conjecture to `r ≥ 3`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BinaryCodeRateBounds

open scoped BigOperators Matrix ComplexOrder

/-- A binary word of blocklength `n`. -/
abbrev BinaryWord (n : ℕ) : Type := Fin n → Bool

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (u v : BinaryWord n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

/-- A finite binary code `C ⊆ {0, 1}ⁿ` has minimum Hamming distance at least `d`. -/
def IsMinDistCode {n : ℕ} (C : Finset (BinaryWord n)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

/-- Harmonic operator quadratic factor `Q_i(n, k) = (i - k + 1) (n - i - k)`. -/
def harmonicQuadraticFactor (n k i : ℕ) : ℝ :=
  ((i : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (i : ℝ) - (k : ℝ))

/-- Upward moving-subspace transition mass `p_{i, i+1} = Q_i(n, k) / (n (i + 1))`. -/
noncomputable def movingTransitionUp (n k i : ℕ) : ℝ :=
  harmonicQuadraticFactor n k i / ((n : ℝ) * ((i : ℝ) + 1))

/-- Downward moving-subspace transition mass `p_{i, i-1} = (i - k) (n - i - k + 1) / (n (n - i + 1))`. -/
noncomputable def movingTransitionDown (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ)) * ((n : ℝ) - (i : ℝ) - (k : ℝ) + 1)) /
    ((n : ℝ) * ((n : ℝ) - (i : ℝ) + 1))

/-- Binary Shannon entropy `H(p) = (-p ln p - (1 - p) ln(1 - p)) / ln 2`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (-(p * Real.log p) - (1 - p) * Real.log (1 - p)) / Real.log (2 : ℝ)

/-- Binary Johnson radius `J(δ) = (1 - √(1 - 2 δ)) / 2`. -/
noncomputable def johnsonRadius (δ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - (2 : ℝ) * δ)) / (2 : ℝ)

/-- Elias–Bassalygo asymptotic rate upper bound `1 - H(J(δ))`. -/
noncomputable def eliasBassalygoRate (δ : ℝ) : ℝ :=
  1 - binaryEntropy (johnsonRadius δ)

/-- Argument `1 / 2 - √(δ (1 - δ))` of the first MRRW bound. -/
noncomputable def firstMrrwArg (δ : ℝ) : ℝ :=
  (1 : ℝ) / (2 : ℝ) - Real.sqrt (δ * (1 - δ))

/-- First McEliece–Rodemich–Rumsey–Welch (MRRW) asymptotic rate bound `H(1/2 - √(δ(1 - δ)))`. -/
noncomputable def firstMrrwRate (δ : ℝ) : ℝ :=
  binaryEntropy (firstMrrwArg δ)

/-- The `2m × 2m` Hermitian unitary involution `J = diag(I_m, -I_m)` on `Idx ⊕ Idx`. -/
def blockSymmetryInvolution (Idx : Type) [DecidableEq Idx] :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Output state `σ_zero(A, B) = [A², A B; B A, B²]` on `Idx ⊕ Idx`. -/
def blockChannelZero {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  Matrix.fromBlocks (A * A) (A * B) (B * A) (B * B)

/-- Output state `σ_one(A, B) = [A², -A B; -B A, B²]` on `Idx ⊕ Idx`. -/
def blockChannelOne {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  Matrix.fromBlocks (A * A) (-(A * B)) (-(B * A)) (B * B)

/-- Moore–Penrose inverse square root `(σ_zero + σ_one)^{-1/2} = (1 / √2) diag(A⁺, B⁺)`. -/
noncomputable def blockSumInvSqrt {Idx : Type} (Ainv Binv : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  ((1 : ℝ) / Real.sqrt (2 : ℝ)) • Matrix.fromBlocks Ainv 0 0 Binv

/-- Base-two Shannon entropy term `-x log₂ x`. -/
noncomputable def shannonTerm (x : ℝ) : ℝ :=
  -(x * Real.log x) / Real.log (2 : ℝ)

/-- Base-two von Neumann entropy `S(M)` of a real symmetric matrix `M`. -/
noncomputable def vonNeumannEntropy {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx ℝ) : ℝ :=
  if hM : M.IsHermitian then ∑ i : Idx, shannonTerm (hM.eigenvalues i) else 0

/-- A real positive-semidefinite square-root pair `(A, B)` with `tr(A² + B²) = 1`. -/
def IsHornChannelSqrtPair {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ Matrix.trace (A * A + B * B) = 1

/-- Horn–channel entropy potential `Φ_ch(A², B²) = S(A²) + S(B²) - S(A² + B²)`. -/
noncomputable def hornChannelPhi {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (A B : Matrix Idx Idx ℝ) : ℝ :=
  vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B) - vonNeumannEntropy (A * A + B * B)

/-- Horn–channel overlap statistic `Γ_ch(A², B²) = 2 tr(A B)`. -/
def hornChannelGamma {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) : ℝ :=
  (2 : ℝ) * Matrix.trace (A * B)

/-- Level-`r` real symmetric / orthogonal (`O(r + 1)`) Horn–channel rate exponent `κ_{ch, ℝ}^{[r]}(δ)`. -/
noncomputable def hornChannelExponent (r : ℕ) (δ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
    IsHornChannelSqrtPair A B ∧ 1 - (2 : ℝ) * δ < hornChannelGamma A B ∧
      v = hornChannelPhi A B}

/-- Closed feasible set of `(r + 1) × (r + 1)` real square-root pairs with `Γ_ch ≥ 1 - 2 δ`. -/
def closedHornFeasible (r : ℕ) (δ : ℝ) :
    Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ × Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  {p | IsHornChannelSqrtPair p.1 p.2 ∧ 1 - (2 : ℝ) * δ ≤ hornChannelGamma p.1 p.2}

/-- A complex positive-semidefinite square-root pair `(A, B)` with `tr(A² + B²) = 1`. -/
def IsComplexHornChannelSqrtPair {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℂ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ Matrix.trace (A * A + B * B) = 1

/-- Base-two von Neumann entropy `S(M)` of a complex Hermitian matrix `M`. -/
noncomputable def complexVonNeumannEntropy {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx ℂ) : ℝ :=
  if hM : M.IsHermitian then ∑ i : Idx, shannonTerm (hM.eigenvalues i) else 0

/-- Complex Horn–channel entropy potential `Φ_ch(A², B²) = S(A²) + S(B²) - S(A² + B²)`. -/
noncomputable def complexHornChannelPhi {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (A B : Matrix Idx Idx ℂ) : ℝ :=
  complexVonNeumannEntropy (A * A) + complexVonNeumannEntropy (B * B) -
    complexVonNeumannEntropy (A * A + B * B)

/-- Complex Horn–channel overlap statistic `Γ_ch(A², B²) = 2 Re tr(A B)`. -/
def complexHornChannelGamma {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℂ) : ℝ :=
  (2 : ℝ) * (Matrix.trace (A * B)).re

/-- Full complex Hermitian level-`r` Horn–channel rate exponent `κ_{ch, ℂ}^{[r]}(δ)`. -/
noncomputable def complexHornChannelExponent (r : ℕ) (δ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ,
    IsComplexHornChannelSqrtPair A B ∧ 1 - (2 : ℝ) * δ < complexHornChannelGamma A B ∧
      v = complexHornChannelPhi A B}

/-- Gay–Jeronimo–Liu Complex Hermitian Horn–Channel Strict Hierarchy Question (`arXiv:2608.20287`, §8). -/
def ComplexHornChannelStrictHierarchyConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    StrictAnti (fun r : ℕ => complexHornChannelExponent r δ)

/-! ## Claims -/

/-- Exact harmonic leakage dichotomy for Barg's moving-subspace projection framework. -/
def Claim.movingSubspaceHarmonicSubstochasticDichotomy : Prop :=
  ∀ n k i : ℕ, 0 < n → k ≤ n → i ≤ n →
    ((movingTransitionUp n k i + movingTransitionDown n k i = 1 ↔ k = 0) ∧
      (1 ≤ k → movingTransitionUp n k i + movingTransitionDown n k i < 1))

/-- Exact block-isometric embedding of real Horn–channel pairs into output-symmetric cq channels. -/
def Claim.blockIsometricHornToCqChannelEmbedding : Prop :=
  ∀ (m : ℕ) (A B Ainv Binv : Matrix (Fin m) (Fin m) ℝ),
    Matrix.trace (A * A) + Matrix.trace (B * B) = 1 →
    A * Ainv = Ainv * A → A * Ainv * A = A →
    B * Binv = Binv * B → B * Binv * B = B →
    blockSymmetryInvolution (Fin m) * blockChannelZero A B * blockSymmetryInvolution (Fin m) =
      blockChannelOne A B ∧
    Matrix.trace (blockChannelZero A B * blockSumInvSqrt Ainv Binv *
      blockChannelOne A B * blockSumInvSqrt Ainv Binv) =
      (1 - (2 : ℝ) * Matrix.trace (A * B)) / (2 : ℝ)

/-- Infinite-dimensional commuting Horn–channel first-MRRW barrier. -/
def Claim.commutingHornChannelFirstMrrwBarrier : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ) (δ : ℝ),
    (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
    (∑ i : Fin m, (a i + b i)) = 1 →
    0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    1 - (2 : ℝ) * δ ≤ (2 : ℝ) * (∑ i : Fin m, Real.sqrt (a i * b i)) →
    firstMrrwRate δ ≤
      ∑ i : Fin m,
        (if a i + b i = 0 then 0 else (a i + b i) * binaryEntropy (b i / (a i + b i)))

/-- Classical commuting cq-channel Elias–Bassalygo barrier. -/
def Claim.classicalCommutingCqEliasBassalygoBarrier : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ) (δ : ℝ),
    (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
    (∑ i : Fin m, a i) = 1 → (∑ i : Fin m, b i) = 1 →
    0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    (∑ i : Fin m, if a i + b i = 0 then 0 else (a i * b i) / (a i + b i)) ≤ δ →
    eliasBassalygoRate δ ≤
      1 - ∑ i : Fin m,
        (if a i + b i = 0 then 0 else ((a i + b i) / (2 : ℝ)) * binaryEntropy (b i / (a i + b i)))

/-- Unconditional infinite strict decrease of the real orthogonal Horn–channel hierarchy. -/
def Claim.unconditionalInfiniteStrictRealHornChannelHierarchy : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    (∀ (r : ℕ) (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ),
      (A, B) ∈ closedHornFeasible r δ →
      hornChannelPhi A B = hornChannelExponent r δ →
      A.PosDef ∧ B.PosDef) ∧
    StrictAnti (fun r : ℕ => hornChannelExponent r δ)

/-- Certified rational rank-three Horn–channel rate bound at `δ = 1 / 5`. -/
def Claim.certifiedRankThreeHornChannelRecordOneFifth : Prop :=
  complexHornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) ≤
      hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) ∧
    hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < (11469 : ℝ) / (25000 : ℝ) ∧
    (117248 : ℝ) / (250000 : ℝ) < firstMrrwRate ((1 : ℝ) / (5 : ℝ))

/-- Unrestricted real and complex attainable regions coincide point by point. -/
def Claim.finiteHornChannel_attainable_iff : Prop :=
  ∀ γ φ : ℝ,
    (∃ (r : ℕ) (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
      IsComplexHornChannelSqrtPair A B ∧ complexHornChannelGamma A B = γ ∧
        complexHornChannelPhi A B = φ) ↔
    (∃ (r : ℕ) (R S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ),
      IsHornChannelSqrtPair R S ∧ hornChannelGamma R S = γ ∧ hornChannelPhi R S = φ)

/-- Every size strictly larger than twice the source size strictly improves the complex exponent. -/
def Claim.complexHornChannelExponent_lt_of_double_lt : Prop :=
  ∀ {r s : ℕ}, 2 * r + 1 < s → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
    complexHornChannelExponent s δ < complexHornChannelExponent r δ

/-- Infinitely many strict adjacent steps in the complex hierarchy (at least one in `[r, 2r + 1]`). -/
def Claim.exists_complexHornChannel_strict_step : Prop :=
  ∀ (r : ℕ) {δ : ℝ}, 0 < δ → δ < 1 / 2 →
    ∃ k : ℕ, r ≤ k ∧ k ≤ 2 * r + 1 ∧
      complexHornChannelExponent (k + 1) δ < complexHornChannelExponent k δ

/-- Equality of complex and real Horn–channel exponents through size three (`r ≤ 2`). -/
def Claim.complexHornChannelExponent_eq_real : Prop :=
  ∀ {r : ℕ}, r ≤ 2 → ∀ δ : ℝ,
    complexHornChannelExponent r δ = hornChannelExponent r δ

/-- Closed attainment of the complex Horn–channel infimum through size three (`r ≤ 2`). -/
def Claim.exists_complexHornChannel_minimizer : Prop :=
  ∀ {r : ℕ}, r ≤ 2 → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
    ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, IsComplexHornChannelSqrtPair A B ∧
      1 - 2 * δ ≤ complexHornChannelGamma A B ∧
      complexHornChannelPhi A B = complexHornChannelExponent r δ ∧
      ∀ X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, IsComplexHornChannelSqrtPair X Y →
        1 - 2 * δ ≤ complexHornChannelGamma X Y →
          complexHornChannelExponent r δ ≤ complexHornChannelPhi X Y

/-- All closed complex minimizers through size three (`r ≤ 2`) are positive definite. -/
def Claim.complexHornChannel_minimizer_posDef : Prop :=
  ∀ {r : ℕ}, r ≤ 2 → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
    ∀ {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}, IsComplexHornChannelSqrtPair A B →
      1 - 2 * δ ≤ complexHornChannelGamma A B →
      complexHornChannelPhi A B = complexHornChannelExponent r δ →
      A.PosDef ∧ B.PosDef

/-- Strict decrease of the full complex Horn–channel hierarchy at the first three steps (`r ≤ 2`). -/
def Claim.complexHornChannelExponent_succ_lt : Prop :=
  ∀ {r : ℕ}, r ≤ 2 → ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
    complexHornChannelExponent (r + 1) δ < complexHornChannelExponent r δ

/-- Certified rational rank-three upper bound on the full complex Hermitian Horn–channel rate. -/
def Claim.complexHornChannel_rank_three_one_fifth_lt_record : Prop :=
  complexHornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < (11469 : ℝ) / (25000 : ℝ)

/-- Reduction of the remaining complex strict hierarchy conjecture to `r ≥ 3`. -/
def Claim.complexHornChannelStrictHierarchyConjecture_iff : Prop :=
  ComplexHornChannelStrictHierarchyConjecture ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ r : ℕ, 3 ≤ r →
      complexHornChannelExponent r δ ≤ hornChannelExponent (r + 1) δ →
      complexHornChannelExponent (r + 1) δ < complexHornChannelExponent r δ

end TruthMines.Results.BinaryCodeRateBounds
