import TruthMines.Frontier
import TruthMines.PvsNPBarriers.MagnificationLocalityBarrier
import TruthMines.PvsNPBarriers.PseudoSolutionRankDefect
import TruthMines.PvsNPBarriers.QuadraticBilinearDispersion

/-!
# Named Questions and Frontier for `AC⁰[p]`-Frege Pseudo-Solutions and Hardness-Magnification Locality

Registers three settled all-prime and circuit-locality theorems:
1. `AllPrimePseudoSolutionRankDefectTransfer`: Krajíček's §5 consistent-path rank-defect transfer
   formula (`arXiv:2609.35927`, §§5–6) — giving both Lemma 5.2's lower bound and the rank-defect-capped
   upper bound — together with the all-prime `repeatedQueryTree` obstruction against naive (`δ = 0`)
   uniform-path upper bounds on Theorem 6.1's hypothesis Eq. (3).
2. `AllPrimeQuadraticQueryPolarEquidistribution`: all-prime (`p = 2` and all odd primes `p ≥ 3`)
   complex-free polar-rank `L²` and pointwise fiber equidistribution bound for degree-`≤ 2`
   polynomial queries.
3. `SparseLanguageSmallOracleLocalityBarrier`: deterministic `(n + 1)`-oracle small-fan-in
   (`2 * |L| ≤ 2^k`) linear-parity circuit realization of every sparse Boolean language
   `L ⊆ (Fin n → ZMod 2)` (Chen–Jin–Williams, FOCS 2019 / ECCC TR19-118, Theorem 3.4), formalizing
   the quadratic-parity-wire locality barrier context in hardness magnification (`arXiv:2503.24061`,
   `arXiv:2611.37552`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

/-- **All-Prime Pseudo-Solution Rank-Defect Transfer and Naive Uniform-Upper-Bound Obstruction
(`arXiv:2609.35927`, §§5–6)**:
over every finite field `Fq`, adaptive depth-`d` polynomial query trees satisfy the rank-defect-capped
upper bound `card Accept(χ) * |Fq|^d ≤ card AcceptPaths(T) * |DualSpace| * |Fq|^δ` (complementing
Krajíček's Lemma 5.2 lower bound), whereas any naive (`δ = 0`) uniform-path upper bound fails at
every depth `d + 1 ≥ 2` on `repeatedQueryTree`. -/
@[open_question, search_keys "AC0[p]-Frege" "Krajicek" "pseudo-solutions" "polynomial systems" "rank defect" "arXiv:2609.35927"]
def AllPrimePseudoSolutionRankDefectTransfer : Prop :=
  (∀ (Fq DualSpace P : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [AddCommGroup DualSpace] [Module Fq DualSpace] [Fintype DualSpace]
    (pair : DualSpace →ₗ[Fq] (P → Fq)) (d δ : ℕ) (T : CompleteQueryTree Fq P d),
    (∀ c : Fin d → Fq, treeLeafAt T c = true →
      c ∈ LinearMap.range (treePathEvalMap pair T c) →
      pathRankDefect (treePathEvalMap pair T c) ≤ δ) →
    Fintype.card {χ : DualSpace // evalCompleteTree (fun χ q => pair χ q) T χ = true} *
        (Fintype.card Fq) ^ d ≤
      ((Finset.univ : Finset (Fin d → Fq)).filter (fun c => treeLeafAt T c = true)).card *
        Fintype.card DualSpace * (Fintype.card Fq) ^ δ) ∧
  (∀ (Fq DualSpace P : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Fintype DualSpace]
    (pair : DualSpace → P → Fq) (q₀ : P) (d : ℕ),
    1 ≤ d → 0 < Fintype.card DualSpace →
    ((Finset.univ : Finset (Fin (d + 1) → Fq)).filter
      (fun c => treeLeafAt (repeatedQueryTree q₀ d) c = true)).card *
        Fintype.card DualSpace <
      Fintype.card {χ : DualSpace // evalCompleteTree pair (repeatedQueryTree q₀ d) χ = true} *
        (Fintype.card Fq) ^ (d + 1))

/-- Unconditional formal proof of `AllPrimePseudoSolutionRankDefectTransfer`. -/
theorem allPrimePseudoSolutionRankDefectTransfer_proved :
    AllPrimePseudoSolutionRankDefectTransfer :=
  ⟨fun _ _ _ _ _ _ _ _ _ pair _ _ T hDef =>
    card_acceptingFunctionals_mul_pow_le_of_rankDefect_le pair T hDef,
   fun _ _ _ _ _ _ _ pair q₀ _ hd hPos =>
    repeatedQueryTree_violates_uncorrected_bound pair q₀ hd hPos⟩

/-- **All-Prime Polar-Rank `L²` and Pointwise Fiber Equidistribution for Degree-`≤ 2` Queries**:
over every finite field `Fq` (both `p = 2` and every odd prime `p ≥ 3`), every polar-quadratic
query `Q : (Fin n → Fq) → Fq` with polar operator `B` of rank `r = polarOperatorRank B` satisfies
`((|Fq| : ℤ) * fiberCount Q c - |V|)^2 * |Fq|^r ≤ |Fq| * (|Fq| - 1) * |V|^2` at every branch `c`. -/
@[open_question, search_keys "AC0[p]-Frege" "Krajicek" "odd prime" "quadratic polynomial" "polar rank" "equidistribution"]
def AllPrimeQuadraticQueryPolarEquidistribution : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] (n : ℕ)
    (Q : (Fin n → Fq) → Fq) (B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq)),
    (∀ u v : Fin n → Fq, Q (u + v) - Q u = dotFunctional (B v) u + (Q v - Q 0)) →
    ∀ c : Fq,
      ((Fintype.card Fq : ℤ) * (fiberCount Q c : ℤ) -
          (Fintype.card (Fin n → Fq) : ℤ)) ^ 2 *
        (Fintype.card Fq : ℤ) ^ (polarOperatorRank B) ≤
        (Fintype.card Fq : ℤ) * ((Fintype.card Fq : ℤ) - 1) *
          (Fintype.card (Fin n → Fq) : ℤ) ^ 2

/-- Unconditional formal proof of `AllPrimeQuadraticQueryPolarEquidistribution`. -/
theorem allPrimeQuadraticQueryPolarEquidistribution_proved :
    AllPrimeQuadraticQueryPolarEquidistribution :=
  fun _ _ _ _ _ Q B hPolar c => sq_centered_fiberCount_mul_pow_le Q B hPolar c

/-- **Deterministic Small-Fan-In Oracle Locality Barrier for Sparse Boolean Languages**:
every Boolean language `L ⊆ (Fin n → ZMod 2)` with `2 * |L| ≤ 2^k` is computed deterministically
and exactly on all `2^n` inputs by the conjunction of `n + 1` fan-in-`k` Boolean oracle gates
applied to `𝔽₂`-linear parity projections `(Fin n → ZMod 2) → (Fin k → ZMod 2)`. -/
@[open_question, search_keys "hardness magnification" "locality barrier" "MCSP" "small-fan-in oracle" "sparse language" "P vs NP"]
def SparseLanguageSmallOracleLocalityBarrier : Prop :=
  ∀ (n k : ℕ) (L : Finset (Fin n → ZMod 2)),
    2 * L.card ≤ 2 ^ k →
    ∃ (A : Fin (n + 1) → Fin k → (Fin n → ZMod 2))
      (oracle : Fin (n + 1) → (Fin k → ZMod 2) → Bool),
      ∀ y : Fin n → ZMod 2,
        (∀ r : Fin (n + 1), oracle r (evalLinearProj (A r) y) = true) ↔ y ∈ L

/-- Unconditional formal proof of `SparseLanguageSmallOracleLocalityBarrier`. -/
theorem sparseLanguageSmallOracleLocalityBarrier_proved :
    SparseLanguageSmallOracleLocalityBarrier :=
  fun _ _ L hSparse => exists_deterministic_smallOracle_circuit_for_sparse L hSparse

end TruthMines.PvsNPBarriers
