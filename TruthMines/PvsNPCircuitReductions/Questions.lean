import TruthMines.Frontier
import TruthMines.PvsNPCircuitReductions.ParameterSpaceGateElimination
import TruthMines.PvsNPCircuitReductions.PivotSharedXorMagnification

/-!
# Named Questions and Frontier for General Boolean Circuit Lower Bounds and Non-Weakening `P` vs `NP` Reductions

This module registers the formally settled barrier-evading Boolean circuit lower bounds over the
complete sixteen-operation binary basis `B₂` and non-weakening shared-DAG reductions toward
`NP ⊈ P/poly`, alongside the open superpolynomial circuit separation frontier:

* **Open frontier question**:
  - `PvsNPSuperpolynomialCircuitSeparationQuestion`: existence of an explicit polynomial-size
    verifier circuit family over `B₂` whose `NP` decision language requires superpolynomial
    unrestricted fan-in-two Boolean circuit size (`NP ⊈ P/poly`, implying `P ≠ NP`).
* **Settled questions**:
  - `SharpenedFourInputsGeneralCircuitLowerBoundsForAffineAndQuadraticDispersers`:
    `4 * n + 6 * u₀ + 7 ≤ C.numGates + 10 * d` for dimension-`d` affine dispersers (`d + 1 ≤ n`,
    sharpening Mishra–Santhanam `ECCC TR26-260` Rev 1's `4n - 10d` by `+ 6 u₀ + 7`),
    `4 * n + 7 ≤ C.numGates + 10 * d` for `(n, n - d, 2^d)`-quadratic dispersers (upgrading
    Find–Golovnev–Hirsch–Kulikov 2023 `3.1163n - o(n)`), and the `2 * (n - d)`-gate
    Maiorana–McFarland high-dimension affine disperser envelope for `d < n < 2 * d`.
  - `PenaltyFreeSixthConstantTrivalentRankWitnessCountingAndAntiLargeness`:
    penalty-free `1/6` leading-constant trivalent tensor-network lower-bound transfer
    (`n * B < 6 * C.numGates + 3`, doubling Robin's November 2026 `1/12` constant and canceling
    its `- 9 n` penalty), linear-overhead block-sorting transfer
    (`(t * r) * B < 6 * M.numGates + 24 * (t * r) + 3`), `#P` / `Mod_p P` / `UP` witness-counting
    compilation in `≤ 2 * C.numGates + 2 + m - |activeInputs|` trivalent nodes, and
    doubly-exponential anti-largeness `|P| * 2^(2^((t - 1) * r)) = 2^(2^(t * r))` evading
    Razborov–Rudich Natural Proofs.
  - `DeterministicLearningWitnessDensityAndFunctionalPartialMcspReductions`:
    shared-DAG self-reducible decision-to-witness equivalence, zero-extra-gate `B₂` currying for
    `CAPP` / `PromiseBPP`, unconditional deterministic many-one `coNP`-hardness of zero-error
    full-support learning with exact `2^k * |SAT(φ)|` witness-density sharpness barrier
    (explaining Goldberg–Juvekar–Kabanets `ECCC TR26-091` Lemma 60), and deterministic functional
    implicit Partial-MCSP / CGL dichotomy at `s` vs `s + 1` gates.
  - `FourRussiansSharedXorSynthesisAndSystematicPivotMagnification`:
    pigeonhole sparse systematic RREF pivot-fiber compression (`2^r * |L_c⁻¹(1)| ≤ |F⁻¹(1)|`),
    exact Four-Russians block-shared fan-in-two XOR synthesis in
    `1 + B * (2^b - (b + 1)) + t * (B - 1)` gates, and bidirectional non-weakening sparse-fiber
    hardness magnification improving Chen–Jin–Williams (`ECCC TR19-118` Theorem 3.4) parity-hashing
    overhead from `O(n t)` to `O(n t / log t)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PvsNPCircuitReductions

/-! ## Open frontier question -/

/-- **Superpolynomial Unrestricted Boolean Circuit Separation for `NP` (`NP ⊈ P/poly`)**:
Does there exist a polynomial-time/polynomial-size `NP` verifier family
`V : (n : ℕ) → FullBinaryCircuit (n + witLen n)` over the full sixteen-operation binary basis `B₂`
(with witness length and verifier gate count bounded by polynomials in `n`) whose `NP` decision
language `x ↦ (∃ y, (V n).eval (appendZModVec x y) = 1)` cannot be computed by any polynomial-size
family of unrestricted `FullBinaryCircuit n` circuits? -/
@[open_question, search_keys "P vs NP circuit lower bounds" "NP not in P/poly" "superpolynomial Boolean circuit lower bound" "Cook Karp-Lipton"]
def PvsNPSuperpolynomialCircuitSeparationQuestion : Prop :=
  ∃ (witLen : ℕ → ℕ) (V : (n : ℕ) → FullBinaryCircuit (n + witLen n))
    (cWit dWit cVer dVer : ℕ),
    (∀ n : ℕ, witLen n ≤ cWit * n ^ dWit + cWit) ∧
    (∀ n : ℕ, (V n).numGates ≤ cVer * n ^ dVer + cVer) ∧
    ∀ (cPoly dPoly : ℕ), ∃ n : ℕ,
      ∀ D : FullBinaryCircuit n,
        (∀ x : Fin n → ZMod 2,
          D.eval x = 1 ↔ ∃ y : Fin (witLen n) → ZMod 2, (V n).eval (appendZModVec x y) = 1) →
        cPoly * n ^ dPoly + cPoly < D.numGates

/-! ## Settled questions -/

/-- **Sharpened `(4n - 10d + 6 u₀ + 7)` General `B₂` Circuit Lower Bounds for Affine and Quadratic
Dispersers and `2(n - d)` High-Dimension Maiorana–McFarland Envelope**:
1. Every unrestricted `C : FullBinaryCircuit n` over `B₂` computing a dimension-`d` affine
   disperser (`d + 1 ≤ n`) satisfies
   `4 * n + 6 * C.syntacticUnusedInputs.card + 7 ≤ C.numGates + 10 * d`
   (sharpening Mishra–Santhanam `ECCC TR26-260` Rev 1's `4n - 10d` by `+ 6 u₀ + 7`);
2. Every unrestricted `C : FullBinaryCircuit n` over `B₂` computing an `(n, n - d, 2^d)`-quadratic
   disperser (`d + 1 ≤ n`) satisfies `4 * n + 7 ≤ C.numGates + 10 * d`
   (upgrading Find–Golovnev–Hirsch–Kulikov 2023 `3.1163n - o(n)`);
3. For every `d < n` with `n < 2 * d`, there exists an explicit dimension-`d` affine disperser
   computed by a `FullBinaryCircuit n` of size `2 * (n - d)`. -/
@[open_question, search_keys "An Explicit 4n - O(log(n)) Size Lower Bound against General Boolean Circuits" "ECCC TR26-260" "Mishra Santhanam affine disperser" "Find Golovnev Hirsch Kulikov quadratic disperser"]
def SharpenedFourInputsGeneralCircuitLowerBoundsForAffineAndQuadraticDispersers : Prop :=
  (∀ (n d : ℕ), d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) (f : (Fin n → ZMod 2) → ZMod 2),
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 6 * C.syntacticUnusedInputs.card + 7 ≤ C.numGates + 10 * d) ∧
  (∀ (n d : ℕ), d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) (f : (Fin n → ZMod 2) → ZMod 2),
      IsQuadraticDisperser (n - d) (2 ^ d) f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 7 ≤ C.numGates + 10 * d) ∧
  (∀ (n d : ℕ), d < n → n < 2 * d →
    ∃ (f : (Fin n → ZMod 2) → ZMod 2) (C : FullBinaryCircuit n),
      IsAffineDisperser d f ∧
      C.numGates = 2 * (n - d) ∧
      ∀ x : Fin n → ZMod 2, C.eval x = f x)

/-- Unconditional pure-kernel proof of
`SharpenedFourInputsGeneralCircuitLowerBoundsForAffineAndQuadraticDispersers`. -/
theorem sharpenedFourInputsGeneralCircuitLowerBoundsForAffineAndQuadraticDispersers_proved :
    SharpenedFourInputsGeneralCircuitLowerBoundsForAffineAndQuadraticDispersers :=
  ⟨fun _ _ hd C _ hdisp hcomp =>
    four_mul_inputs_add_six_unused_add_seven_le_of_affineDisperser hd C hdisp hcomp,
   fun _ _ hd C _ hq hcomp =>
    four_mul_inputs_add_seven_le_of_quadraticDisperser hd C hq hcomp,
   fun _ _ hd_lt hd_high =>
    exists_two_mul_codim_gate_affineDisperser hd_lt hd_high⟩

/-- **Penalty-Free `1/6` Leading-Constant Trivalent Tensor-Network Circuit Lower Bounds,
Witness-Counting Compilation, Block-Sorting Transfer, and Doubly-Exponential Anti-Largeness**:
1. Over any commutative ring `R : Type`, any trivalent vertex lower bound
   `n * B < 3 * TN.nodes.card + 3 * n` (`2 ≤ n`) transfers to `n * B < 6 * C.numGates + 3` for
   every `C : FullBinaryCircuit n` with `C.activeInputs.card = n` (improving Robin's November 2026
   `12 s + 9 n + 3` corollary to leading constant `1/6` with zero linear penalty);
2. Under the same trivalent vertex hypothesis on `elementDistinctness t r` (`2 ≤ t`, `1 ≤ r`,
   `t ≤ 2 ^ r`), every block-sorting circuit `M : MultiOutputBinaryCircuit (t * r) (t * r)`
   satisfies `(t * r) * B < 6 * M.numGates + 24 * (t * r) + 3`;
3. Every verifier circuit `C : FullBinaryCircuit (n + m)` compiles into a trivalent tensor network
   `TN_wit` over `R` of node count `TN_wit.nodes.card + C.activeInputs.card ≤ 2 * C.numGates + 2 + m`
   contracting directly to the exact witness count in `R`;
4. `CollisionVanishingProperty t r ht` (`2 ≤ t`) contains `elementDistinctness t r` and satisfies
   `|CollisionVanishingProperty t r ht| * 2 ^ (2 ^ ((t - 1) * r)) = 2 ^ (2 ^ (t * r))`, violating
   Razborov–Rudich Natural Proofs Largeness doubly exponentially. -/
@[open_question, search_keys "list-distinctness theorem superlinear Boolean circuit lower bounds" "trivalent tensor network Boolean circuit" "Razborov Rudich natural proofs anti-largeness" "element distinctness sorting circuit lower bound"]
def PenaltyFreeSixthConstantTrivalentRankWitnessCountingAndAntiLargeness : Prop :=
  (∀ (R : Type) [CommRing R] (n B : ℕ), 2 ≤ n →
    ∀ C : FullBinaryCircuit n,
      C.activeInputs.card = n →
      (∀ TN : TrivalentTensorNetwork R n,
        (∀ x : Fin n → Bool,
          TN.contract x = if C.eval (boolVecToZMod x) = 1 then (1 : R) else 0) →
        n * B < 3 * TN.nodes.card + 3 * n) →
      n * B < 6 * C.numGates + 3) ∧
  (∀ (R : Type) [CommRing R] (t r B : ℕ), 2 ≤ t → 1 ≤ r → t ≤ 2 ^ r →
    ∀ M : MultiOutputBinaryCircuit (t * r) (t * r),
      IsBlockSortingCircuit M →
      (∀ TN : TrivalentTensorNetwork R (t * r),
        (∀ x : Fin (t * r) → Bool,
          TN.contract x = if elementDistinctness t r (boolVecToZMod x) = 1 then (1 : R) else 0) →
        (t * r) * B < 3 * TN.nodes.card + 3 * (t * r)) →
      (t * r) * B < 6 * M.numGates + 24 * (t * r) + 3) ∧
  (∀ (R : Type) [CommRing R] (n m : ℕ) (C : FullBinaryCircuit (n + m)),
    ∃ TN_wit : TrivalentTensorNetwork R n,
      TN_wit.nodes.card + C.activeInputs.card ≤ 2 * C.numGates + 2 + m ∧
      ∀ x : Fin n → Bool,
        TN_wit.contract x =
          (((Finset.univ.filter fun y : Fin m → ZMod 2 =>
              C.eval (appendZModVec (boolVecToZMod x) y) = 1).card : ℕ) : R)) ∧
  (∀ (t r : ℕ) (ht : 2 ≤ t),
    elementDistinctness t r ∈ CollisionVanishingProperty t r ht ∧
    (CollisionVanishingProperty t r ht).card * 2 ^ (2 ^ ((t - 1) * r)) = 2 ^ (2 ^ (t * r)))

/-- Unconditional pure-kernel proof of
`PenaltyFreeSixthConstantTrivalentRankWitnessCountingAndAntiLargeness`. -/
theorem penaltyFreeSixthConstantTrivalentRankWitnessCountingAndAntiLargeness_proved :
    PenaltyFreeSixthConstantTrivalentRankWitnessCountingAndAntiLargeness :=
  ⟨fun R _ _ _ hn C hact htriv =>
    six_mul_gates_add_three_gt_of_trivalent_rank_bound R hn C hact htriv,
   fun R _ _ _ _ ht hr hcap M hsort htriv =>
    six_mul_sorting_gates_gt_of_elementDistinctness_trivalent_bound R ht hr hcap M hsort htriv,
   fun R _ _ _ C => compileWitnessCounting_exists R C,
   fun t r ht =>
    ⟨elementDistinctness_mem_collisionVanishing t r ht,
     card_collisionVanishingProperty_mul_two_pow t r ht⟩⟩

/-- **Non-Weakening Shared-DAG Self-Reducibility, Zero-Overhead `B₂` Currying, Deterministic
Full-Support Learning `coNP`-Hardness with Exact Witness-Density Barrier, and Functional Implicit
Partial-MCSP Dichotomy**:
1. Shared-DAG prefix-extension deciders of size `≤ s` synthesize witnesses in `≤ 1 + m * (s + 1)`
   gates and witness circuits of size `≤ sW` yield decision circuits of size
   `≤ sW + m + V.numGates + 1`;
2. Fixing `u : Fin n → ZMod 2` in `C : FullBinaryCircuit (n + r)` (`1 ≤ r`) produces an `r`-input
   `B₂` circuit of identical gate count `C.numGates`;
3. Zero-error full-support learning of the deterministic `(G.numGates + φ.numGates + 4)`-gate
   labeler `gjkTotalLabelerCircuit G φ` at threshold `s ≥ G.numGates` holds iff `φ` is UNSAT, while
   its minimum disagreement count across all functions is `2 ^ k * |SAT(φ)|`;
4. The deterministic sample family `(partialMcspPoint s φ, partialMcspLabel s φ)` is always
   functionally consistent and `(s + 1)`-gate realizable, yet admits a consistent circuit of size
   `≤ s` iff `φ` is UNSAT. -/
@[open_question, search_keys "Non-Levin NP-Hardness of Implicit MCSP and PAC Learning" "ECCC TR26-091" "Goldberg Juvekar Kabanets" "deterministic Partial-MCSP NP-hardness"]
def DeterministicLearningWitnessDensityAndFunctionalPartialMcspReductions : Prop :=
  (∀ (n m : ℕ), 1 ≤ n →
    ∀ (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop)
      (V : FullBinaryCircuit (n + m)),
      (∀ (x : Fin n → ZMod 2) (y : Fin m → ZMod 2),
        V.eval (appendZModVec x y) = 1 ↔ R x y) →
      (∀ s : ℕ,
        (∃ D : (k : Fin m) → FullBinaryCircuit (n + (k.val + 1)),
          (∀ k : Fin m, (D k).numGates ≤ s) ∧
          ∀ (k : Fin m) (x : Fin n → ZMod 2) (pref : Fin k.val → ZMod 2) (b : ZMod 2),
            (D k).eval (appendZModVec x (snocZModVec pref b)) = 1 ↔
              ExtendsToWitness R x (k.val + 1) k.isLt (snocZModVec pref b)) →
        ∃ W : MultiOutputBinaryCircuit n m,
          W.numGates ≤ 1 + m * (s + 1) ∧
          ∀ x : Fin n → ZMod 2, (∃ y : Fin m → ZMod 2, R x y) → R x (W.evalOut x)) ∧
      (∀ sW : ℕ,
        (∃ W : MultiOutputBinaryCircuit n m,
          W.numGates ≤ sW ∧
          ∀ x : Fin n → ZMod 2, (∃ y : Fin m → ZMod 2, R x y) → R x (W.evalOut x)) →
        ∃ C_dec : FullBinaryCircuit n,
          C_dec.numGates ≤ sW + m + V.numGates + 1 ∧
          ∀ x : Fin n → ZMod 2, C_dec.eval x = 1 ↔ ∃ y : Fin m → ZMod 2, R x y)) ∧
  (∀ (n r : ℕ) (hr : 1 ≤ r) (C : FullBinaryCircuit (n + r))
      (u : Fin n → ZMod 2) (z : Fin r → ZMod 2),
    (curryRightInput hr C u).numGates = C.numGates ∧
    (curryRightInput hr C u).eval z = C.eval (appendZModVec u z)) ∧
  (∀ (k m s : ℕ) (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m),
    G.numGates ≤ s →
    ((∃ H : FullBinaryCircuit k,
        H.numGates ≤ s ∧
        ∀ z : Fin (k + m + 1) → ZMod 2,
          H.eval (projFeatureVec z) = (gjkTotalLabelerCircuit G φ).eval z) ↔
      (∀ u : Fin m → ZMod 2, φ.eval u = 0))) ∧
  (∀ (k m : ℕ) (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m),
    (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
        G.eval (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card =
      (2 ^ k) * (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 1).card ∧
    ∀ h : (Fin k → ZMod 2) → ZMod 2,
      (2 ^ k) * (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 1).card ≤
        (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
          h (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card) ∧
  (∀ (s m : ℕ) (φ : FullBinaryCircuit m),
    (∀ (tA tB : Fin (s + 3)) (uA uB : Fin m → ZMod 2),
      partialMcspPoint s φ tA uA = partialMcspPoint s φ tB uB →
        partialMcspLabel s φ tA uA = partialMcspLabel s φ tB uB) ∧
    ((∃ H : FullBinaryCircuit (s + 2),
        H.numGates ≤ s ∧
        ∀ (tag : Fin (s + 3)) (u : Fin m → ZMod 2),
          H.eval (partialMcspPoint s φ tag u) = partialMcspLabel s φ tag u) ↔
      (∀ u : Fin m → ZMod 2, φ.eval u = 0)))

/-- Unconditional pure-kernel proof of
`DeterministicLearningWitnessDensityAndFunctionalPartialMcspReductions`. -/
theorem deterministicLearningWitnessDensityAndFunctionalPartialMcspReductions_proved :
    DeterministicLearningWitnessDensityAndFunctionalPartialMcspReductions :=
  ⟨fun _ _ hn R V hver => selfReducible_decision_iff_witness_circuit hn R V hver,
   fun _ _ hr C u z => ⟨rfl, curryRightInput_eval hr C u z⟩,
   fun _ _ _ G φ hs => gjkTotalLabeler_deterministic_coNP_reduction G φ hs,
   fun _ _ G φ => gjkTotalLabeler_witnessDensity_barrier G φ,
   fun s _ φ =>
    ⟨(functionalPartialMcsp_always_consistent s φ).2.2,
     functionalPartialMcsp_deterministic_iff_unsat s φ⟩⟩

/-- **Systematic RREF Pivot Compression, Exact Four-Russians Block-Shared Fan-In-Two XOR Synthesis,
and Bidirectional Sparse-Fiber Hardness Magnification**:
1. Every rank-`r` systematic parity partition `P : SystematicPivotPartition r k` admits a syndrome
   fiber `c ∈ 𝔽₂^r` with `2 ^ r * |(P.fiberSlice F c)⁻¹(1)| ≤ |F⁻¹(1)|`;
2. Every `t × n` linear map `A` over `𝔽₂` (`1 ≤ n`, `1 ≤ B`, `n ≤ B * b`) is computed on a single
   shared DAG over `B₂` with exact gate relation
   `M.numGates + B * (b + 1) = 1 + B * (2 ^ b) + t * (B - 1)`;
3. Bidirectional sparse-fiber magnification transfer holds between global circuits on `r + k` bits
   and compressed `k`-bit / `r`-bit slices with Four-Russians `O(n t / log t)` parity-hashing
   overhead (improving Chen–Jin–Williams `ECCC TR19-118` Theorem 3.4). -/
@[open_question, search_keys "Hardness Magnification for all Sparse NP Languages" "ECCC TR19-118" "Chen Jin Williams sparse magnification" "Four-Russians Boolean matrix-vector XOR circuit"]
def FourRussiansSharedXorSynthesisAndSystematicPivotMagnification : Prop :=
  (∀ (r k : ℕ) (P : SystematicPivotPartition r k) (F : (Fin (r + k) → ZMod 2) → ZMod 2),
    ∃ c : Fin r → ZMod 2,
      (2 ^ r) * (Finset.univ.filter fun y : Fin k → ZMod 2 => P.fiberSlice F c y = 1).card ≤
        (Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card) ∧
  (∀ (n t B b : ℕ), 1 ≤ n → 1 ≤ B → n ≤ B * b →
    ∀ A : Fin t → Fin n → ZMod 2,
      ∃ M : MultiOutputBinaryCircuit n t,
        M.numGates + B * (b + 1) = 1 + B * (2 ^ b) + t * (B - 1) ∧
        M.numGates ≤ 1 + B * (2 ^ b - (b + 1)) + t * (B - 1) ∧
        ∀ (x : Fin n → ZMod 2) (a : Fin t),
          M.evalOut x a = ∑ i : Fin n, A a i * x i) ∧
  (∀ (r k B b s : ℕ), 1 ≤ k → 1 ≤ B → k ≤ B * b →
    ∀ (P : SystematicPivotPartition r k) (F : (Fin (r + k) → ZMod 2) → ZMod 2),
      (∃ c : Fin r → ZMod 2,
        ∀ Cc : FullBinaryCircuit k,
          (∀ y : Fin k → ZMod 2, Cc.eval y = P.fiberSlice F c y) →
          1 + B * (2 ^ b - (b + 1)) + r * (B - 1) + r + s + 1 < Cc.numGates) →
      ∀ CF : FullBinaryCircuit (r + k),
        (∀ x : Fin (r + k) → ZMod 2, CF.eval x = F x) → s < CF.numGates)

/-- Unconditional pure-kernel proof of
`FourRussiansSharedXorSynthesisAndSystematicPivotMagnification`. -/
theorem fourRussiansSharedXorSynthesisAndSystematicPivotMagnification_proved :
    FourRussiansSharedXorSynthesisAndSystematicPivotMagnification :=
  ⟨fun _ _ P F => P.exists_sparse_systematicFiber F,
   fun _ _ _ _ hn hB hcap A => fourRussiansXorCircuit_exists hn hB hcap A,
   fun _ _ _ _ _ hk hB hcap P F hfib CF hCF =>
    systematicFiber_slice_circuit_from_global hk hB hcap P F CF hCF (Classical.choose hfib)
      |> fun ⟨Cc, hCc_le, hCc_sem⟩ => by
        have hgt := (Classical.choose_spec hfib) Cc hCc_sem
        omega⟩

end TruthMines.PvsNPCircuitReductions
