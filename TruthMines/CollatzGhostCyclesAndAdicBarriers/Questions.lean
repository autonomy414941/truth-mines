import TruthMines.Frontier
import TruthMines.CollatzGhostCyclesAndAdicBarriers.GeneralizedCollatzAndGhostCycles
import TruthMines.CollatzGhostCyclesAndAdicBarriers.GhostCycleTopologicalClosure
import TruthMines.CollatzGhostCyclesAndAdicBarriers.PrefixCertificatesAndTailBlindness
import TruthMines.CollatzGhostCyclesAndAdicBarriers.KramerTwoThreeInfinityPhaseTransition

/-!
# Prefix Non-Integrality Certificates, `(2, 3, ∞)` Exponent-Code Laws, and Open Collatz Frontier

Separates our formalized prior-work foundation from our two independent new advances and registers
the open global Collatz conjectures:
- **Formalized Bernstein–Lagarias (1996, §4) Parity-Conjugacy Consequence
  (`GhostCycleTwoAdicClosureDichotomy`)**: formalizes directly in Mathlib's `ℤ_[2]` that for all odd
  `q, d`, odd-anchored ghost cycles (`σ 0 = 0`, `q ^ y < 2 ^ x`) have closure equal to `(ℤ_[2])ˣ`
  (not dense in `ℤ_[2]`), whereas halving-shifted positive rational ghost cycles are dense in
  `ℤ_[2]` (answering the closure questions re-posed in `arXiv:2601.12772v1` Appendix A.1 & B; not
  tagged `@[open_question]` since it follows from Bernstein–Lagarias 1996 §4).
- **`GhostCyclePrefixEnvelopeCertificatesAndAmbiguity`** (*new advance*, advancing
  `arXiv:2601.12772v1` Appendix A.2): unconditional sound one-sided `O(r + log y)` prefix envelope
  certificate of non-integrality for specified totals `(x, y)` (certified across all
  `C(2 m - 1, m - 1)` completions of the half-length family `(x, y) = (5 m, 2 m), r = m`), paired
  with `(x, y)`-free pruning under `m 0 ≤ m r` and fixed-prefix two-sided ambiguity at identical
  totals `(x, y) = (2 r + 6, r + 3)`.
- **`KramerTwoThreeInfinitySubsumptionAndContractingPeriodicRates`** (*new advance*, advancing
  `arXiv:2607.10041v1`): universal no-wraparound `(2, 3)`-adic subsumption law across all finite
  exponent codes, contracting-block (`3^y < 2^x`) periodic non-integral residue-rate lower bounds
  (retaining `C_3(P) < 3^(m y)` and characterizing eventual positivity `2^x - 3^y < 2^(m y)` of the
  endpoint-rate bound), and expanding `(1)^k` exact start-rate `log 2` contrast.
-/

namespace TruthMines.CollatzGhostCyclesAndAdicBarriers

/-! ## Formalized Bernstein–Lagarias (1996, §4) closure consequence -/

/-- **Formalization of the Bernstein–Lagarias (1996, §4) `2`-Adic Ghost-Cycle Closure Dichotomy
(cf. `arXiv:2601.12772v1` Appendix A.1 & B)**:
for every odd multiplier `q` and odd offset `d` (including both `3 n + 1` and `5 n + 1`), the set
of odd-anchored (`σ 0 = 0`, `q ^ y < 2 ^ x`) ghost cycles in `ℤ_[2]` is not dense in `ℤ_[2]` and
has exact topological closure equal to the clopen unit sphere `{z : ℤ_[2] | IsUnit z}`, while the
set of unanchored / orbit-shifted (`0 ≤ σ 0 < ... < x`, `q ^ y < 2 ^ x`) positive rational
ghost-cycle points is topologically dense in all of `ℤ_[2]`. -/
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

/-! ## Settled new advances on prefix non-integrality certificates and `(2, 3, ∞)` exponent codes -/

/-- **Sound One-Sided Prefix Envelope Certificates, `m 0 ≤ m r` Pruning, and Fixed-Totals Prefix
Ambiguity (advancing `arXiv:2601.12772v1` Appendix A.2)**:
1. (*Unconditional One-Sided Prefix Envelope Non-Integrality Certificate*) For every pattern
   `P : CyclePattern 3` (with known totals `P.x, P.y` and **no** orbit-ordering assumption) agreeing
   with `σ` on `0 ≤ k ≤ r` (`r < P.y`), if the canonical residue `R < 2^(σ r + 1)` satisfies
   `prefixCycleKernelMax P.x P.y r σ < (2^P.x - 3^P.y) * R`, then `P` is unconditionally
   non-integral (`∀ z : ℤ, ghostCyclePadic h3 1 P ≠ (z : ℤ_[2])`); in particular, for every `m ≥ 2`
   at `(x, y) = (5 m, 2 m)`, inspecting only the first half `σ_k = 3 k` (`0 ≤ k ≤ m`) certifies
   non-integrality across all `C(2 m - 1, m - 1)` admissible completions.
2. (*`(x, y)`-Free Contracting-Prefix Pruning Under `m 0 ≤ m r`*) Every positive-integer `3 n + 1`
   odd-Syracuse trajectory satisfying `m 0 ≤ m r` (`1 ≤ r`, `2 * r ≤ σ r`) satisfies `m 0 = R_r`
   and `(2^(σ r) - 3^r) * R_r ≤ prefixKernelNat 3 r σ`.
3. (*Fixed-Prefix Two-Sided Ambiguity at Identical Totals `(x, y)`*) For every `r : ℕ`, there exist
   two odd-anchored patterns `P_int` and `P_non` with the *same* totals `(x, y) = (2 r + 6, r + 3)`
   sharing all `r + 1` initial entries `0 ≤ k ≤ r` (`σ_k = 2 k`) such that `P_int` has integral
   ghost cycle `1` while `P_non` has strictly non-integral ghost cycle in `(0, 1)`. -/
@[open_question, search_keys "Collatz conjecture" "prefix certificate of non-integrality" "Dhiman Pandey 2601.12772" "ghost cycle prefix envelope"]
def GhostCyclePrefixEnvelopeCertificatesAndAmbiguity : Prop :=
  (∀ (P : CyclePattern 3) {r : ℕ} (_hr : r < P.y) (σ : ℕ → ℕ),
    (∀ (k : ℕ) (hk : k < P.y), k ≤ r → P.σ ⟨k, hk⟩ = σ k) →
    ∀ {R : ℕ}, R < 2 ^ (σ r + 1) →
      ((2 : ℤ) ^ (σ r + 1)) ∣
        (cycleDenomInt 3 P * (R : ℤ) -
          ((3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ : ℕ) : ℤ)) →
      prefixCycleKernelMax P.x P.y r σ < (2 ^ P.x - 3 ^ P.y) * R →
      ∀ (hthree : Odd 3) (z : ℤ), ghostCyclePadic hthree 1 P ≠ (z : ℤ_[2])) ∧
  (∀ {m : ℕ}, 2 ≤ m → ∀ (P : CyclePattern 3),
    P.x = 5 * m → P.y = 2 * m →
    (∀ (k : ℕ) (hk : k < P.y), k ≤ m → P.σ ⟨k, hk⟩ = 3 * k) →
    ∀ (hthree : Odd 3) (z : ℤ), ghostCyclePadic hthree 1 P ≠ (z : ℤ_[2])) ∧
  (∀ {r : ℕ}, 1 ≤ r → ∀ (m σ : ℕ → ℕ), σ 0 = 0 →
    (∀ k < r, σ k < σ (k + 1)) →
    (∀ k < r, Odd (m k)) →
    (∀ k < r, 3 * m k + 1 = 2 ^ (σ (k + 1) - σ k) * m (k + 1)) →
    m 0 ≤ m r → 2 * r ≤ σ r →
    ∀ {R_r : ℕ}, R_r < 2 ^ (σ r) →
      2 ^ (σ r) ∣ (3 ^ r * R_r + prefixKernelNat 3 r σ) →
      m 0 = R_r ∧ (2 ^ (σ r) - 3 ^ r) * R_r ≤ prefixKernelNat 3 r σ) ∧
  (∀ (r : ℕ) (hthree : Odd 3),
    ∃ (Pint Pnon : CyclePattern 3),
      Pint.y = Pnon.y ∧ Pint.x = Pnon.x ∧
      Pint.IsOddAnchored ∧ Pnon.IsOddAnchored ∧
      r < Pint.y ∧
      (∀ (k : ℕ) (hk1 : k < Pint.y) (hk2 : k < Pnon.y),
        k ≤ r → Pint.σ ⟨k, hk1⟩ = Pnon.σ ⟨k, hk2⟩) ∧
      ghostCycleRat 3 1 Pint = 1 ∧
      0 < ghostCycleRat 3 1 Pnon ∧ ghostCycleRat 3 1 Pnon < 1 ∧
      (∀ z : ℤ, ghostCyclePadic hthree 1 Pnon ≠ (z : ℤ_[2])))

theorem ghostCyclePrefixEnvelopeCertificatesAndAmbiguity_proved :
    GhostCyclePrefixEnvelopeCertificatesAndAmbiguity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P r hr σ hagree R hR_lt hR_cong hgt hthree z
    have h3_eq : hthree = (⟨1, rfl⟩ : Odd 3) := Subsingleton.elim _ _
    subst h3_eq
    exact (prefixEnvelope_upper_certifies_nonIntegrality P hr σ hagree hR_lt hR_cong hgt).2 z
  · intro m hm P hx hy hpref hthree z
    have h3_eq : hthree = (⟨1, rfl⟩ : Odd 3) := Subsingleton.elim _ _
    subst h3_eq
    exact (halfLength_prefix_certifies_exponential_family_nonIntegral hm P hx hy hpref).2 z
  · intro r hr m σ hσ0 hlt hodd htr hmin h2r R_r hR_lt hR_cong
    exact contractingPrefix_pins_minimum_oddCycle hr m σ hσ0 hlt hodd htr hmin h2r hR_lt hR_cong
  · intro r hthree
    have h3_eq : hthree = (⟨1, rfl⟩ : Odd 3) := Subsingleton.elim _ _
    subst h3_eq
    obtain ⟨hy, hx, ha1, ha2, hr_lt, hagree, hrat1, _, hpos2, hlt2, hnotZ⟩ :=
      sameTotals_prefix_ambiguity r
    exact ⟨sameTotalsIntegralCompletion r, sameTotalsNonIntegralCompletion r,
      hy, hx, ha1, ha2, hr_lt, hagree, hrat1, hpos2, hlt2, hnotZ⟩

/-- **Universal `(2, 3, ∞)` No-Wraparound Subsumption and Contracting-Block Periodic Rate Bounds
(advancing `arXiv:2607.10041v1`)**:
1. For every finite accelerated exponent code `C` and canonical representatives `r` and `M` with
   `2^k * r ≤ 2^{A_k} * (2^k - 1)`, `2^{A_k} * M = 3^k * r + codeOffsetNat C` holds without
   modulo-`3^k` wraparound, forcing
   `2^k * r / 2^{A_k} < M / (3 / 2)^k < 2^k * r / 2^{A_k} + 1`.
2. For every non-integral odd-anchored *contracting* (`3^y < 2^x`) periodic block `w^m` under
   `m ≥ 2` and `cycleKernelNat 3 P < 3^(m * P.y)`, Kramer's start and endpoint residue rates obey
   `ρ_r(m y) > (x / y) log 2 - log(2^x - 3^y) / (m y)` (strictly positive for all `m ≥ 2`) and
   `ρ_M(m y) > log 2 - log(2^x - 3^y) / (m y)` (eventually positive: strictly positive iff
   `2^x - 3^y < 2^(m y)`), whereas the expanding one-letter periodic code `(1)^k` (`2^1 < 3^1`) has
   `r_k = 2^k - 1` and exact start rate `log 2 ∈ (0, log 3]` at every length `k ≥ 1`. -/
@[open_question, search_keys "Collatz conjecture" "Oliver Kramer 2607.10041" "2-adic 3-adic exponent code residue rate" "contracting periodic exponent code"]
def KramerTwoThreeInfinitySubsumptionAndContractingPeriodicRates : Prop :=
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
        0 < ((P.x : ℝ) / (P.y : ℝ)) * Real.log 2 -
            Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) ∧
        ((P.x : ℝ) / (P.y : ℝ)) * Real.log 2 -
            Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
          Real.log (1 + (r : ℝ)) / ((m * P.y : ℕ) : ℝ) ∧
        Real.log 2 - Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
          Real.log (1 + (M : ℝ) / ((3 : ℝ) / 2) ^ (m * P.y)) / ((m * P.y : ℕ) : ℝ) ∧
        (0 < Real.log 2 - Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) ↔
          cycleDenomInt 3 P < (2 : ℤ) ^ (m * P.y))) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k),
    IsTwoAdicStartRep (oneLetterExpandingCode k hk) (2 ^ k - 1) ∧
      Real.log (1 + ((2 ^ k - 1 : ℕ) : ℝ)) / (k : ℝ) = Real.log 2)

theorem kramerTwoThreeInfinitySubsumptionAndContractingPeriodicRates_proved :
    KramerTwoThreeInfinitySubsumptionAndContractingPeriodicRates := by
  refine ⟨?_, ?_, ?_⟩
  · intro C r M hr hM hslice
    obtain ⟨_, _, hsub⟩ := kramer_two_three_subsumption_law C hr hM
    obtain ⟨_, hmul, hlo, hhi⟩ := hsub hslice
    exact ⟨hmul, hlo, hhi⟩
  · intro P hanc hnd m hm2 r M hr hM hlt3
    obtain ⟨hr_bd, hM_bd⟩ :=
      periodicCode_nonIntegral_rate_lower_bounds P hanc hnd hm2 hr hM hlt3
    obtain ⟨hpos_r, hiff_M⟩ := periodicCode_rate_lower_bounds_positivity P
    exact ⟨hpos_r hm2, hr_bd, hM_bd, hiff_M (by omega : 1 ≤ m)⟩
  · intro k hk
    obtain ⟨_, hrep, hrate⟩ := oneLetterExpandingCode_exact_startRate_log_two k hk
    exact ⟨hrep, hrate⟩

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
