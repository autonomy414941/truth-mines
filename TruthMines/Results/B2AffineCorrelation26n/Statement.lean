module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Results.PvsNPCircuitReductions.Statement

/-!
# Statements for `2.6n - o(n)` Pure-Affine Average-Case Correlation Bounds on General `B₂`-Circuits

Formal specifications for unrestricted-fan-out, unbounded-depth general Boolean circuits over the
complete sixteen-operation binary basis `B₂` (`FullBinaryCircuit n` from
`TruthMines.Results.PvsNPCircuitReductions.Statement`), uniform Boolean correlation
(`uniformCorrelation`), `(d, ε)`-affine extractors over `𝔽₂ⁿ` (`IsAffineExtractor`), and disjoint
affine-subspace partitions of `𝔽₂ⁿ` (`AffineSubspaceTile`, `IsDisjointAffinePartition`).

## External Prior Art and Mathematical Delta

* **Chen and Kabanets** (`ECCC TR14-184`; *COCOON 2015*, LNCS 9198, pp. 508–520, Theorem 5;
  *Theoret. Comput. Sci.* 2016) and **Golovnev, Kulikov, Smal, and Tamaki** (*MFCS 2016*,
  LIPIcs 58, 46:1–46:14 / `ECCC TR16-022` rev. 1 (`2.59n`) and rev. 2, Lemma 9 and Corollary 10;
  *Theoret. Comput. Sci.* **719** (2018), pp. 46–63, Lemma 11 and Corollary 12) established that
  pure-affine gate elimination (`{xᵢ ← ⊕_{j ∈ J} xⱼ ⊕ c}`) under `μ(C) = s(C) + α · i(C)` yields
  average-case correlation bounds against general `B₂`-circuits of size up to **`2.5n - o(n)`** for
  every `(d, ε)`-affine extractor.
* To reach **`2.6n - o(n)`**, Golovnev, Kulikov, Smal, and Tamaki (`ECCC TR16-022` rev. 2,
  Lemma 11 and Corollary 12(3), §5.2 Case 4.2.2.2; *Theoret. Comput. Sci.* **719** (2018),
  Lemma 13 and Corollary 14(3)) introduced the `1`-variable potential
  `μ(C) = s(C) + α · i(C) - (1/5) i₁(C)` together with **degree-`2` quadratic substitutions**
  `{xᵢ ← p(x₋ᵢ) : deg(p) ≤ 2}`, obtaining a `2.6n - o(n)` correlation bound only conditionally on
  extractors for sequential quadratic varieties (note that flat-quadratic-source extractors such as
  Chandrasekaran, Goodman, and Zuckerman, `arXiv:2611.07266`, do not directly cover sequential
  degree-`2` substitution trees).
* The two claims below show that **purely affine substitutions** suffice to reach **`(13/5)n =
  2.6n`**: mixed-depth (`t ∈ {1, 2, 3}`) pure-affine lookahead splittings partition `𝔽₂ⁿ` into
  pairwise-disjoint affine subspaces on which any general `B₂`-circuit `C` of size
  `s(C) ≤ (13/5)n + 6 u₀ - Δ` (where `u₀ = |C.syntacticUnusedInputs|`, so the standard hypothesis
  `s(C) ≤ (13/5)n - Δ` is an immediate specialization via `0 ≤ 6 u₀`) is constant on all good tiles
  of dimension `≥ k - 3` outside total mass `exp(-(Δ - (43/5)k)² / ((1089/50)(n - k)))`. This
  establishes a universal `2.6n - o(n)` average-case correlation bound directly for **every**
  `(d, ε)`-affine extractor (instantiable with Bourgain, *GAFA* **17** (2007), 695–706; Xin Li,
  *FOCS 2016* / `ECCC TR15-121` and *FOCS 2023*, Theorem 1.7; Li and Zhong, `arXiv:2610.02407v1`),
  complementing stronger-hypothesis sumset-extractor lower bounds via sumset coverings (`5.23n`
  gates for sumset extractors) and worst-case affine-disperser / gate-elimination bounds
  (`TruthMines.Results.PvsNPCircuitReductions`; Mishra and Santhanam, `ECCC TR26-260`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.B2AffineCorrelation26n

open scoped BigOperators
open TruthMines.Results.PvsNPCircuitReductions

/-- Uniform correlation `|𝔼_{x ∼ Uₙ}[(-1)^{1_{f(x) ≠ g(x)}}]| ∈ [0, 1]` between two Boolean
functions `f, g : 𝔽₂ⁿ → 𝔽₂`. -/
noncomputable def uniformCorrelation {n : ℕ}
    (f g : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  |(∑ x : Fin n → ZMod 2, if f x = g x then (1 : ℝ) else (-1 : ℝ)) / (2 : ℝ) ^ n|

/-- `IsAffineExtractor d ε f` holds when `0 ≤ ε` and on every `d`-dimensional affine subspace
`{b + L u | u ∈ 𝔽₂ᵈ}` (`L` injective `𝔽₂`-linear), the output bias
`|Pr_{u ∼ U_d}[f(b + L u) = 1] - 1/2|` (equivalently total variation distance from uniform on
`𝔽₂`) is at most `ε`. -/
def IsAffineExtractor {n : ℕ} (d : ℕ) (ε : ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  0 ≤ ε ∧
  ∀ (b : Fin n → ZMod 2)
    (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
    Function.Injective L →
    |((Finset.univ.filter fun u : Fin d → ZMod 2 => f (b + L u) = 1).card : ℝ) /
        (2 : ℝ) ^ d - (1 : ℝ) / 2| ≤ ε

/-- A parameterized `dim`-dimensional affine subspace `{shift + dir u | u ∈ 𝔽₂^dim} ⊆ 𝔽₂ⁿ` with
injective `𝔽₂`-linear direction map `dir`. -/
structure AffineSubspaceTile (n : ℕ) where
  dim : ℕ
  shift : Fin n → ZMod 2
  dir : (Fin dim → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)
  dir_injective : Function.Injective dir

namespace AffineSubspaceTile

/-- Point of `𝔽₂ⁿ` corresponding to parameter `u : Fin T.dim → ZMod 2`. -/
def point {n : ℕ} (T : AffineSubspaceTile n) (u : Fin T.dim → ZMod 2) : Fin n → ZMod 2 :=
  T.shift + T.dir u

/-- Underlying point set of an `AffineSubspaceTile n` as a `Finset (Fin n → ZMod 2)`. -/
def points {n : ℕ} (T : AffineSubspaceTile n) : Finset (Fin n → ZMod 2) :=
  Finset.univ.image T.point

/-- Uniform probability mass `|T| / 2ⁿ = 2^{T.dim} / 2ⁿ` of an `AffineSubspaceTile n`. -/
noncomputable def mass {n : ℕ} (T : AffineSubspaceTile n) : ℝ :=
  (2 : ℝ) ^ T.dim / (2 : ℝ) ^ n

end AffineSubspaceTile

/-- `IsDisjointAffinePartition good bad` states that the list of good and bad affine tiles covers
every point `x ∈ 𝔽₂ⁿ` in `points` of exactly one tile among `good ++ bad`. -/
def IsDisjointAffinePartition {n : ℕ}
    (good bad : List (AffineSubspaceTile n)) : Prop :=
  ∀ x : Fin n → ZMod 2, ((good ++ bad).filter fun T => x ∈ T.points).length = 1

/-! ## Claims -/

/-- **Pure-Affine `(13/5)n` Subspace Partition Theorem for Unrestricted-Fan-Out `B₂`-Circuits**:
for every `3 ≤ k < n`, `(43/5) k < Δ`, and `C : FullBinaryCircuit n` of size at most
`(13/5) n + 6 |C.syntacticUnusedInputs| - Δ`, `𝔽₂ⁿ` partitions into pairwise-disjoint affine
subspaces `good` and `bad` such that every good tile has dimension `≥ k - 3` and makes `C.eval`
constant, while the total mass of `bad` is at most
`exp(-(Δ - (43/5) k)² / ((1089/50)(n - k)))`. -/
def Claim.b2_pureAffine_subspace_partition_26n : Prop :=
  ∀ {n k : ℕ}, 3 ≤ k → k < n →
    ∀ {Δ : ℝ}, (43 : ℝ) / 5 * (k : ℝ) < Δ →
      ∀ (C : FullBinaryCircuit n),
        (C.numGates : ℝ) ≤
          (13 : ℝ) / 5 * (n : ℝ) + 6 * (C.syntacticUnusedInputs.card : ℝ) - Δ →
        ∃ (good bad : List (AffineSubspaceTile n)),
          IsDisjointAffinePartition good bad ∧
          (∀ T ∈ good,
            k - 3 ≤ T.dim ∧
            ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, C.eval (T.point u) = c) ∧
          (bad.map AffineSubspaceTile.mass).sum ≤
            Real.exp (- (Δ - (43 : ℝ) / 5 * (k : ℝ)) ^ 2 /
              ((1089 : ℝ) / 50 * ((n - k : ℕ) : ℝ)))

/-- **`2.6n - o(n)` Average-Case Correlation Bound for `(d, ε)`-Affine Extractors Against
Unrestricted-Fan-Out General `B₂`-Circuits**: for every `d + 4 ≤ n`, `(43/5)(d + 3) < Δ`,
`(d, ε)`-affine extractor `f : 𝔽₂ⁿ → 𝔽₂`, and general `B₂`-circuit `C : FullBinaryCircuit n` of
size at most `(13/5) n + 6 |C.syntacticUnusedInputs| - Δ`,
`uniformCorrelation f C.eval ≤ 2 ε + exp(-(Δ - (43/5)(d + 3))² / ((1089/50)(n - (d + 3))))`. -/
def Claim.b2_affineExtractor_correlation_bound_26n : Prop :=
  ∀ {n d : ℕ}, d + 4 ≤ n →
    ∀ {ε Δ : ℝ}, (43 : ℝ) / 5 * ((d + 3 : ℕ) : ℝ) < Δ →
      ∀ {f : (Fin n → ZMod 2) → ZMod 2} (C : FullBinaryCircuit n),
        IsAffineExtractor d ε f →
        (C.numGates : ℝ) ≤
          (13 : ℝ) / 5 * (n : ℝ) + 6 * (C.syntacticUnusedInputs.card : ℝ) - Δ →
        uniformCorrelation f C.eval ≤
          2 * ε +
            Real.exp (- (Δ - (43 : ℝ) / 5 * ((d + 3 : ℕ) : ℝ)) ^ 2 /
              ((1089 : ℝ) / 50 * ((n - (d + 3) : ℕ) : ℝ)))

end TruthMines.Results.B2AffineCorrelation26n
