import TruthMines.Frontier
import TruthMines.PvsNPBarriers.NaturalProofsBarrier
import TruthMines.PvsNPBarriers.MonotoneSliceBarrier
import TruthMines.PvsNPBarriers.FunctionalIpsBarrier

/-!
# Named Questions and Frontier for Natural Proofs, Monotone Slice Circuits, and Functional-IPS

Registers three settled complexity-theoretic reduction and barrier theorems for $\mathrm{P}$ versus
$\mathrm{NP}$:

1. `RazborovRudichConstructiveGgmHybridAndAlgebraicHittingBarrier`:
   - Proves exact $(2 ^ s) ^ (2 ^ n)$ truth-table fiber uniformity and the constructive
     $(2 ^ n - 1)$-internal-node Goldreich–Goldwasser–Micali (GGM) tree hybrid reduction
     (`ggmHybridPrgCalls ctx ≤ 2 ^ n - 2`) for any combinatorial property `C` useful against
     `ggmPrf G n`, paired with the Forbes–Shpilka–Volk algebraic natural proofs vs. hitting-set
     equivalence and Kronecker moment-curve hitting obstruction.

2. `BerkowitzValiantMonotoneSliceDagEquivalenceAndRazborovApproximationObstruction`:
   - Compiles every general unrestricted Boolean straight-line DAG of `s` internal gates into a
     purely monotone straight-line DAG of at most `2 * s + 2 * n * (k + 1) + 2 * n * n * k + 4`
     gates computing `sliceFun k f` across all `2 ^ n` inputs, paired with Razborov's bounded-width
     monotone DNF boundary double-counting obstruction
     `1 - w / k ≤ FN_P / |P| + (|Slice_k| / |P|) * (FP_{N_{k-1}} / |N_{k-1}|)` for `w < k ≤ n`.

3. `FunctionalIpsExponentialSparsityVsUnivariateIpsAndUniversalCnfCollapse`:
   - Proves uniqueness and exact `2 ^ n` formal support sparsity of multilinear Functional-IPS
     multipliers on Symmetric Subset-Sum `∑ X_i - β`, paired with an explicit degree-`≤ n`
     univariate syntactic `IPS_LIN` refutation and Hakoniemi–Limaye–Tzameret's universal all-ring
     prefix-product Functional-`IPS_LIN'` collapse across all unsatisfiable propositional CNFs.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

open TruthMines.PvsNPBarriers.NaturalProofs
open TruthMines.PvsNPBarriers.MonotoneSlice
open TruthMines.PvsNPBarriers.FunctionalIps

/-- **Constructive Razborov–Rudich–GGM `(2 ^ n - 1)`-Hybrid Reduction and Algebraic Natural Proofs
Hitting-Set Barrier** (Goldreich–Goldwasser–Micali 1986; Razborov–Rudich 1997;
Forbes–Shpilka–Volk 2018; Grochow–Kumar–Saks–Saraf 2017):
(1) for every `(s + 1)`-bit length-doubling generator `G`, every input length `m + 1`, and every
property `C : Finset (BoolFun (m + 1))` useful against `ggmPrf G (m + 1)`, every truth table has
exact `projectBitZero`-fiber size `(2 ^ s) ^ (2 ^ (m + 1))` and there exists an explicit syntactic
single-call hybrid context `ctx : GgmHybridContext G (m + 1)` using `≤ 2 ^ (m + 1) - 2` evaluations
of `G` with `(C.card : ℚ) / 2 ^ (2 ^ (m + 1)) ≤ (2 ^ (m + 1) - 1) * prgSingleStepAdv G D_ctx`;
(2) an algebraic natural proof exists in `eqnClass` against `easyCoeffs` iff `easyCoeffs` is not a
hitting set for `eqnClass`, and `D + 1` Kronecker moment-curve points over any integral domain `K`
rule out every meta-polynomial with nonzero Kronecker pullback of degree `≤ D`. -/
@[open_question, search_keys "Razborov Rudich natural proofs" "Goldreich Goldwasser Micali PRF" "algebraic natural proofs" "Forbes Shpilka Volk" "P vs NP"]
def RazborovRudichConstructiveGgmHybridAndAlgebraicHittingBarrier : Prop :=
  (∀ (s m : ℕ) (G : BitSeed s → BitSeed s × BitSeed s)
    (C : Finset (BoolFun (m + 1))),
    (∀ root : BitSeed s, ggmPrf G (m + 1) root ∉ C) →
    (∀ f : BoolFun (m + 1),
      (Finset.univ.filter (fun tbl : NaturalProofs.BoolVec (m + 1) → BitSeed s =>
        projectBitZero tbl = f)).card = (2 ^ s) ^ (2 ^ (m + 1))) ∧
    ∃ ctx : GgmHybridContext G (m + 1),
      ggmHybridPrgCalls ctx ≤ 2 ^ (m + 1) - 2 ∧
      (C.card : ℚ) / (2 ^ (2 ^ (m + 1)) : ℚ) ≤
        ((2 ^ (m + 1) - 1 : ℕ) : ℚ) *
          prgSingleStepAdv G
            (fun p => decide (projectBitZero (evalGgmHybridContext ctx p.1 p.2) ∈ C))) ∧
  (∀ (N D : ℕ) (K : Type) [CommRing K] [IsDomain K]
    (weights : Fin N → ℕ)
    (eqnClass : Set (MvPolynomial (Fin N) K))
    (easyCoeffs : Set (CoeffSpace N K)),
    ((∃ P, IsAlgebraicNaturalProof eqnClass easyCoeffs P) ↔
      ¬ IsHittingSetFor easyCoeffs eqnClass) ∧
    ∀ (S : Finset K), D + 1 ≤ S.card →
      (∀ t ∈ S, momentPoint weights t ∈ easyCoeffs) →
      ∀ (P : MvPolynomial (Fin N) K),
        kroneckerPullback weights P ≠ 0 →
        (kroneckerPullback weights P).natDegree ≤ D →
        ¬ IsAlgebraicNaturalProof eqnClass easyCoeffs P)

/-- Unconditional formal proof of
`RazborovRudichConstructiveGgmHybridAndAlgebraicHittingBarrier`. -/
theorem razborovRudichConstructiveGgmHybridAndAlgebraicHittingBarrier_proved :
    RazborovRudichConstructiveGgmHybridAndAlgebraicHittingBarrier :=
  ⟨fun s m G C hUseful =>
    ⟨card_projectBitZero_fiber s (m + 1),
     razborov_rudich_ggm_hybrid_reduction G C hUseful⟩,
   fun _ _ _ _ _ weights eqnClass easyCoeffs =>
    ⟨exists_algebraicNaturalProof_iff_not_hittingSet eqnClass easyCoeffs,
     fun S hCard hSub _ hNe hDeg =>
       no_algebraicNaturalProof_of_momentCurve_points weights eqnClass easyCoeffs S hCard hSub
         hNe hDeg⟩⟩

/-- **Berkowitz–Valiant Monotone-Slice DAG Equivalence and Razborov Bounded-Width Approximation
Obstruction** (Berkowitz 1982; Valiant 1986; Razborov 1989):
(1) every `k`-slice `sliceFun k f` is monotone, recovers `f` at `k = hammingWeight x`, and every
unrestricted Boolean straight-line DAG `C : GeneralChain n wGen` compiles into an explicit purely
monotone straight-line DAG `M : MonotoneChain n wMono` of at most
`2 * generalChainLen C + 2 * n * (k + 1) + 2 * n * n * k + 4` gates computing `sliceFun k f`;
(2) every width-`≤ w` monotone DNF (`w < k ≤ n`) incurs normalized false-negative/boundary
false-positive error at least `1 - w / k` on every nonempty weight-`k` positive set `P`. -/
@[open_question, search_keys "slice monotone circuit Berkowitz Valiant" "Razborov method of approximations" "monotone circuit complexity" "P vs NP"]
def BerkowitzValiantMonotoneSliceDagEquivalenceAndRazborovApproximationObstruction : Prop :=
  (∀ (n wGen : ℕ) (C : GeneralChain n wGen) (outWire : Fin wGen) (k : ℕ),
    (∀ x y : MonotoneSlice.BoolVec n, BoolLe x y →
      sliceFun k (fun z => evalGeneralChain C z outWire) x = true →
      sliceFun k (fun z => evalGeneralChain C z outWire) y = true) ∧
    (∀ x : MonotoneSlice.BoolVec n,
      sliceFun (hammingWeight x) (fun z => evalGeneralChain C z outWire) x =
        evalGeneralChain C x outWire) ∧
    ∃ (wMono : ℕ) (M : MonotoneChain n wMono) (monoOut : Fin wMono),
      monotoneChainLen M ≤
        2 * generalChainLen C + 2 * n * (k + 1) + 2 * n * n * k + 4 ∧
      ∀ x : MonotoneSlice.BoolVec n,
        evalMonotoneChain M x monoOut =
          sliceFun k (fun z => evalGeneralChain C z outWire) x) ∧
  (∀ (n k w : ℕ), w < k → k ≤ n →
    ∀ (terms : Finset (Finset (Fin n))),
      (∀ T ∈ terms, T.card ≤ w) →
      ∀ (P : Finset (MonotoneSlice.BoolVec n)), P.Nonempty →
        (∀ x ∈ P, hammingWeight x = k) →
        (k - w) * (P.card - falseNegCount terms P) ≤
          (n - k + 1) * falsePosBoundaryCount terms k ∧
        (1 : ℚ) - (w : ℚ) / (k : ℚ) ≤
          (falseNegCount terms P : ℚ) / (P.card : ℚ) +
            ((exactHammingSlice n k).card : ℚ) / (P.card : ℚ) *
              ((falsePosBoundaryCount terms k : ℚ) / ((negSliceBoundary n k).card : ℚ)))

/-- Unconditional formal proof of
`BerkowitzValiantMonotoneSliceDagEquivalenceAndRazborovApproximationObstruction`. -/
theorem berkowitzValiantMonotoneSliceDagEquivalenceAndRazborovApproximationObstruction_proved :
    BerkowitzValiantMonotoneSliceDagEquivalenceAndRazborovApproximationObstruction :=
  ⟨fun _ _ C outWire k =>
    ⟨fun _ _ hLe => sliceFun_monotone k _ hLe,
     fun x => sliceFun_self_weight _ x,
     generalChain_to_monotoneChain_slice C outWire k⟩,
   fun _ _ _ hwk hkn terms hWidth P hNe hWt =>
    ⟨razborov_slice_approximator_double_counting hwk hkn terms hWidth P hWt,
     razborov_slice_approximator_error_lower_bound hwk hkn terms hWidth P hNe hWt⟩⟩

/-- **Functional-IPS `2 ^ n` Multilinear Sparsity vs. Degree-`≤ n` Univariate `IPS_LIN` and
Universal Propositional CNF Collapse** (Grochow–Pitassi 2018;
Forbes–Shpilka–Tzameret–Wigderson 2021; Hakoniemi–Limaye–Tzameret `arXiv:2412.20114`, §7 &
`arXiv:2605.04544`):
(1) for Symmetric Subset-Sum `subsetSumAxiom n β` (`β ∉ {0, ..., n}`, `1, ..., n ≠ 0` in `F`),
every multilinear Functional-IPS multiplier equals `functionalSubsetSumMultiplier n β` with exact
monomial support size `2 ^ n`, while syntactic `IPS_LIN` refutes `subsetSumAxiom n β` via a
univariate polynomial `P(∑ X_i)` of degree `≤ n`;
(2) over every commutative ring `R`, every unsatisfiable `m`-clause propositional CNF admits
explicit prefix-product Functional-`IPS_LIN'` multipliers evaluating to `1` across `{0, 1} ^ n`. -/
@[open_question, search_keys "Functional Lower Bounds in Algebraic Proofs" "Hard CNF Instances for Ideal Proof Systems" "Ideal Proof System Grochow Pitassi" "arXiv:2412.20114" "arXiv:2605.04544"]
def FunctionalIpsExponentialSparsityVsUnivariateIpsAndUniversalCnfCollapse : Prop :=
  (∀ (F : Type) [Field F] (n : ℕ) (β : F),
    (∀ m ≤ n, ((m : ℕ) : F) ≠ β) →
    (∀ m, 1 ≤ m → m ≤ n → ((m : ℕ) : F) ≠ 0) →
    (∀ a : BoolPoint n,
      MvPolynomial.eval (boolToRing a) (functionalSubsetSumMultiplier n β) *
        MvPolynomial.eval (boolToRing a) (subsetSumAxiom n β) = 1) ∧
    (∀ g : MvPolynomial (Fin n) F,
      IsMultilinearPoly g →
      (∀ a : BoolPoint n,
        MvPolynomial.eval (boolToRing a) g *
          MvPolynomial.eval (boolToRing a) (subsetSumAxiom n β) = 1) →
      g = functionalSubsetSumMultiplier n β ∧ g.support.card = 2 ^ n) ∧
    ∃ (P : Polynomial F) (h : Fin n → MvPolynomial (Fin n) F),
      P.natDegree ≤ n ∧
      Polynomial.aeval (sumVars F n) P * subsetSumAxiom n β +
        (∑ i : Fin n, h i * boolAxiomPoly F i) = 1) ∧
  (∀ (R : Type) [CommRing R] (n m : ℕ) (clauses : Fin m → CnfClause n),
    (∀ a : BoolPoint n, ∃ j : Fin m, clauseSatisfied (clauses j) a = false) →
    ∀ a : BoolPoint n,
      MvPolynomial.eval (boolToRing a)
        (∑ j : Fin m,
          cnfPrefixMultiplier (fun r => clauseViolationPoly R (clauses r)) j *
            clauseViolationPoly R (clauses j)) = 1)

/-- Unconditional formal proof of
`FunctionalIpsExponentialSparsityVsUnivariateIpsAndUniversalCnfCollapse`. -/
theorem functionalIpsExponentialSparsityVsUnivariateIpsAndUniversalCnfCollapse_proved :
    FunctionalIpsExponentialSparsityVsUnivariateIpsAndUniversalCnfCollapse :=
  ⟨fun _ _ _ _ hAvoid hChar =>
    ⟨eval_functionalSubsetSumMultiplier_mul_subsetSumAxiom hAvoid,
     fun _ hMl hFunc => unique_multilinear_functionalIps_subsetSum_sparsity hAvoid hChar hMl hFunc,
     exists_univariate_linearIpsCertificate_subsetSum hAvoid⟩,
   fun R _ _ _ clauses hUnsat => unsatPropositionalCnf_functionalIps_collapse R clauses hUnsat⟩

end TruthMines.PvsNPBarriers
