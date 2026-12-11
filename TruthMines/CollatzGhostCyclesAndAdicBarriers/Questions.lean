import TruthMines.Frontier
import TruthMines.CollatzGhostCyclesAndAdicBarriers.GeneralizedCollatzAndGhostCycles
import TruthMines.CollatzGhostCyclesAndAdicBarriers.GhostCycleTopologicalClosure
import TruthMines.CollatzGhostCyclesAndAdicBarriers.PrefixCertificatesAndTailBlindness
import TruthMines.CollatzGhostCyclesAndAdicBarriers.KramerTwoThreeInfinityPhaseTransition

/-!
# Resolved `2`-Adic Ghost-Cycle Questions, `(2, 3, ∞)` Exponent-Code Laws, and Open Collatz Frontier

Registers our pure-kernel resolutions of open questions on `2`-adic ghost cycles and `(2, 3, ∞)`
exponent-code diagnostics from 2026 Collatz dynamics preprints alongside the open global Collatz
conjectures:
- **`GhostCycleTwoAdicClosureDichotomy`**: resolves **Open Question A.1** and **Appendix B** of
  Dhiman–Pandey (`arXiv:2601.12772v1`, Jan 19, 2026) in Mathlib's `ℤ_[2]`.
- **`GhostCyclePrefixCertificateAndTailBlindness`**: resolves **Open Question A.2** of
  Dhiman–Pandey (`arXiv:2601.12772v1`, Jan 19, 2026) from both directions.
- **`KramerTwoThreeInfinitySubsumptionAndPhaseTransition`**: establishes the universal no-wraparound
  `(2, 3)`-adic subsumption law and exact zero-one periodic residue-rate quantization for Kramer's
  `2-3-∞` exponent-code framework (`arXiv:2607.10041v1`, July 10, 2026).
-/

namespace TruthMines.CollatzGhostCyclesAndAdicBarriers

/-! ## Settled 2-adic ghost-cycle and exponent-code advances -/

/-- **Resolution of Dhiman–Pandey Open Question A.1 & Appendix B (`arXiv:2601.12772v1`, Jan 2026)**:
for every odd multiplier `q` and odd offset `d` (including both `3 n + 1` and `5 n + 1`), the set
of odd-anchored (`σ 0 = 0`, `q ^ y < 2 ^ x`) ghost cycles in `ℤ_[2]` is *not* dense in `ℤ_[2]`
and has exact topological closure equal to the clopen unit sphere `{z : ℤ_[2] | IsUnit z}`, while
the set of unanchored / orbit-shifted (`0 ≤ σ 0 < ... < x`, `q ^ y < 2 ^ x`) positive rational
ghost-cycle points is topologically dense in all of `ℤ_[2]`. -/
@[open_question, search_keys "Collatz conjecture" "2-adic ghost cycles topological density" "Dhiman Pandey 2601.12772" "5n+1 vs 3n+1 PadicInt"]
def GhostCycleTwoAdicClosureDichotomy : Prop :=
  ∀ {q d : ℕ} (hq : Odd q) (_hd : Odd d),
    closure (oddAnchoredGhostCycleSet hq d) = padicTwoUnitSet ∧
      ¬ Dense (oddAnchoredGhostCycleSet hq d) ∧
      Dense (unanchoredGhostCycleSet hq d)

theorem ghostCycleTwoAdicClosureDichotomy_proved :
    GhostCycleTwoAdicClosureDichotomy := by
  intro q d hq hd
  exact ⟨closure_oddAnchoredGhostCycleSet_eq_units hq hd,
    not_dense_oddAnchoredGhostCycleSet hq hd,
    dense_unanchoredGhostCycleSet hq hd⟩

/-- **Two-Sided Resolution of Dhiman–Pandey Open Question A.2 (`arXiv:2601.12772v1`, Jan 2026)**:
1. (*Contracting-Prefix Minimum-Cycle Certificate*) Every positive-integer `3 n + 1` odd-Syracuse
   orbit anchored at a minimum `m 0 ≤ m r` (`1 ≤ r`, `2 * r ≤ σ r`) is uniquely pinned to its
   suffix-independent canonical prefix residue `m 0 = R_r < 2^(σ r)` with
   `(2^(σ r) - 3^r) * R_r ≤ prefixKernelNat 3 r σ`.
2. (*All-Length Tail-Blindness Impossibility*) Without a minimum-element or suffix-length bound,
   for every prefix length `r : ℕ` there exist two odd-anchored cycle-admissible patterns `P_int`
   and `P_non` sharing all `r + 1` initial entries `0 ≤ k ≤ r` such that `P_int` has integral ghost
   cycle `1` while `P_non` has strictly non-integral ghost cycle `0 < ghostCycleRat 3 1 P_non < 1`
   (`∀ z : ℤ, ghostCyclePadic h3 1 P_non ≠ (z : ℤ_[2])`). -/
@[open_question, search_keys "Collatz conjecture" "prefix certificate of non-integrality" "Dhiman Pandey 2601.12772" "ghost cycle tail blindness"]
def GhostCyclePrefixCertificateAndTailBlindness : Prop :=
  (∀ {r : ℕ}, 1 ≤ r → ∀ (m σ : ℕ → ℕ), σ 0 = 0 →
    (∀ k < r, σ k < σ (k + 1)) →
    (∀ k < r, Odd (m k)) →
    (∀ k < r, 3 * m k + 1 = 2 ^ (σ (k + 1) - σ k) * m (k + 1)) →
    m 0 ≤ m r → 2 * r ≤ σ r →
    ∀ {R_r : ℕ}, R_r < 2 ^ (σ r) →
      2 ^ (σ r) ∣ (3 ^ r * R_r + prefixKernelNat 3 r σ) →
      m 0 = R_r ∧ (2 ^ (σ r) - 3 ^ r) * R_r ≤ prefixKernelNat 3 r σ) ∧
  (∀ (r : ℕ) (h3 : Odd 3),
    ∃ (P_int P_non : CyclePattern 3),
      P_int.IsOddAnchored ∧ P_non.IsOddAnchored ∧
      r < P_int.y ∧ r < P_non.y ∧
      (∀ (k : ℕ) (hk_int : k < P_int.y) (hk_non : k < P_non.y),
        k ≤ r → P_int.σ ⟨k, hk_int⟩ = P_non.σ ⟨k, hk_non⟩) ∧
      ghostCycleRat 3 1 P_int = 1 ∧
      0 < ghostCycleRat 3 1 P_non ∧ ghostCycleRat 3 1 P_non < 1 ∧
      (∀ z : ℤ, ghostCyclePadic h3 1 P_non ≠ (z : ℤ_[2])))

theorem ghostCyclePrefixCertificateAndTailBlindness_proved :
    GhostCyclePrefixCertificateAndTailBlindness := by
  refine ⟨fun hr m σ hσ0 hlt hodd htr hmin h2r _ hR_lt hR_cong =>
    contractingPrefix_pins_minimum_oddCycle hr m σ hσ0 hlt hodd htr hmin h2r hR_lt hR_cong, ?_⟩
  intro r h3
  have h := prefix_tail_blindness_impossibility r
  have h3_eq : h3 = (⟨1, rfl⟩ : Odd 3) := Subsingleton.elim _ _
  subst h3_eq
  rcases h with ⟨ha1, ha2, hagree, hrat1, _, hpos2, hlt2, hnotZ⟩
  refine ⟨trivialPrefixIntegralCompletion r, trivialPrefixNonIntegralCompletion r,
    ha1, ha2, ?_, ?_, ?_, hrat1, hpos2, hlt2, hnotZ⟩
  · dsimp [trivialPrefixIntegralCompletion]; omega
  · dsimp [trivialPrefixNonIntegralCompletion]; omega
  · intro k _ _ hkr
    exact hagree k hkr

/-- **Universal `(2, 3, ∞)` No-Wraparound Subsumption and Periodic Zero-One Rate Quantization
(`arXiv:2607.10041v1`, July 2026)**:
1. For every finite accelerated exponent code `C` and canonical representatives `r` and `M` with
   `2^k * r ≤ 2^{A_k} * (2^k - 1)`, `2^{A_k} * M = 3^k * r + codeOffsetNat C` holds without
   modulo-`3^k` wraparound, forcing
   `2^k * r / 2^{A_k} < M / (3 / 2)^k < 2^k * r / 2^{A_k} + 1`.
2. For every non-integral odd-anchored periodic ghost-cycle code `w^m` (`m ≥ 2`,
   `cycleKernelNat 3 P < 3^(m y)`), Kramer's `2`-adic and `3`-adic residue rates obey explicit
   strictly positive lower bounds converging to `(x / y) log 2 > log 3` and `log 2`. -/
@[open_question, search_keys "Collatz conjecture" "Oliver Kramer 2607.10041" "2-adic 3-adic exponent code residue rate" "spectral gap phase transition"]
def KramerTwoThreeInfinitySubsumptionAndPhaseTransition : Prop :=
  (∀ (C : FiniteExponentCode) {r M : ℕ},
    IsTwoAdicStartRep C r → IsThreeAdicEndRep C M →
    2 ^ C.k * r ≤ 2 ^ (C.A C.k) * (2 ^ C.k - 1) →
      2 ^ (C.A C.k) * M = 3 ^ C.k * r + codeOffsetNat C ∧
      (2 : ℝ) ^ C.k * (r : ℝ) / (2 : ℝ) ^ (C.A C.k) <
        (M : ℝ) / ((3 : ℝ) / 2) ^ C.k ∧
      (M : ℝ) / ((3 : ℝ) / 2) ^ C.k <
        (2 : ℝ) ^ C.k * (r : ℝ) / (2 : ℝ) ^ (C.A C.k) + 1) ∧
  (∀ (P : CyclePattern 3) (hanc : P.IsOddAnchored),
    ¬ (cycleDenomInt 3 P ∣ (cycleKernelNat 3 P : ℤ)) →
    ∀ {m : ℕ} (hm2 : 2 ≤ m) {r M : ℕ},
      IsTwoAdicStartRep (periodicExponentCode P hanc (by omega : 1 ≤ m)) r →
      IsThreeAdicEndRep (periodicExponentCode P hanc (by omega : 1 ≤ m)) M →
      cycleKernelNat 3 P < 3 ^ (m * P.y) →
        ((P.x : ℝ) / (P.y : ℝ)) * Real.log 2 -
            Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
          Real.log (1 + (r : ℝ)) / ((m * P.y : ℕ) : ℝ) ∧
        Real.log 2 - Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
          Real.log (1 + (M : ℝ) / ((3 : ℝ) / 2) ^ (m * P.y)) / ((m * P.y : ℕ) : ℝ))

theorem kramerTwoThreeInfinitySubsumptionAndPhaseTransition_proved :
    KramerTwoThreeInfinitySubsumptionAndPhaseTransition := by
  refine ⟨fun C _ _ hr hM hslice => ?_,
    fun P hanc hnd _ hm2 _ _ hr hM hlt3 =>
      periodicCode_nonIntegral_rate_lower_bounds P hanc hnd hm2 hr hM hlt3⟩
  obtain ⟨_, _, hsub⟩ := kramer_two_three_subsumption_law C hr hM
  obtain ⟨_, hmul, hlo, hhi⟩ := hsub hslice
  exact ⟨hmul, hlo, hhi⟩

/-! ## Open frontier conjectures -/

/-- **Collatz Global Convergence Conjecture (`collatz-conjecture`, Lothar Collatz 1937)**:
every positive integer `n ≥ 1` eventually reaches `1` under iteration of `collatzStep`. -/
@[open_question, search_keys "Collatz conjecture" "3n + 1 problem" "Syracuse conjecture" "Lothar Collatz"]
def CollatzGlobalConvergenceConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatzStep^[k] n = 1

/-- **Absence of Nontrivial Positive-Integer Collatz Cycles (`CollatzConjecture.no_nontrivial_collatz_cycles`)**:
no integer `n > 2` is a periodic point of `collatzShortcut` (equivalently, no nontrivial
cycle-admissible pattern `P : CyclePattern 3` satisfies `cycleDenomInt 3 P ∣ cycleKernelNat 3 P`
with quotient `> 1`). -/
@[open_question, search_keys "Collatz nontrivial cycle conjecture" "shortcut Collatz periodic orbit" "Simons de Weger Hercher" "Collatz cycle equation"]
def CollatzNoNontrivialCyclesConjecture : Prop :=
  ∀ (n p : ℕ), 2 < n → 0 < p → collatzShortcut^[p] n ≠ n

/-- **Existence of an Unbounded `5 n + 1` Trajectory (`Crandall 1978` / `mse-4946715`)**:
whether there exists a positive starting integer `n ≥ 1` whose trajectory under
`genCollatzStep 5 1` diverges to infinity (`∀ B : ℕ, ∃ k : ℕ, B < (genCollatzStep 5 1)^[k] n`). -/
@[open_question, search_keys "5n + 1 divergent trajectory" "Crandall generalized Collatz conjecture" "unbounded Collatz sequence" "genCollatzStep 5 1"]
def FiveNPlusOneDivergentTrajectoryConjecture : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ B : ℕ, ∃ k : ℕ, B < (genCollatzStep 5 1)^[k] n

end TruthMines.CollatzGhostCyclesAndAdicBarriers
