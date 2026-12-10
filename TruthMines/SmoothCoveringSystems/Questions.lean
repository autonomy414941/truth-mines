import TruthMines.Frontier
import TruthMines.SmoothCoveringSystems.BonferroniCounterexamples
import TruthMines.SmoothCoveringSystems.ClusterBonferroniBound
import TruthMines.SmoothCoveringSystems.MinModulusSixStabilization

/-!
# Named Questions and Frontier for `{2, 3, 5}`-Smooth and Coprime-Bonferroni Covering Systems

This module registers our formally proved negative and positive resolutions of Open Problem 4 of
Harrington, Klein, Lowrance, and Trifonov (`arXiv:2605.18644`, May 2026), together with our
all-`a` constant-`52` uncovered-residue stabilization theorem and sharp `a ∈ {0, 1}` lower bounds
toward Open Problem 2 (`arXiv:2605.18644`, Sections 2 and 6), alongside the remaining open
minimum-modulus conjectures (Open Problems 1 and 2 of `arXiv:2605.18644`).
-/

set_option autoImplicit false

namespace TruthMines.SmoothCoveringSystems

/-! ## Settled questions -/

/-- **Unrestricted Coprime Bonferroni Question (Harrington–Klein–Lowrance–Trifonov, Open Problem 4, Part 1)**:
does Theorem 1.9 of `arXiv:2605.18644` (`coveredDensity S ≤ coprimeBonferroniBound S` for every
finite distinct congruence system `S`) remain valid when the three-prime LCM condition
`L = 2^a * 3^b * 5^c` is dropped? -/
@[open_question, search_keys "covering system" "Harrington" "Klein" "Lowrance" "Trifonov" "2605.18644" "Theorem 1.9" "Open Problem 4"]
def UnrestrictedCoprimeBonferroniQuestion : Prop :=
  ∀ S : Finset Congruence, ValidModuli S → IsDistinctModuli S →
    coveredDensity S ≤ coprimeBonferroniBound S

/-- Unconditional formal refutation of `UnrestrictedCoprimeBonferroniQuestion`. -/
theorem unrestrictedCoprimeBonferroniQuestion_refuted :
    ¬ UnrestrictedCoprimeBonferroniQuestion := by
  intro h
  rcases exists_distinct_covering_bonferroni_neg with
    ⟨S, hval, hdist, _, _, _, _, hlt⟩
  exact not_le_of_gt hlt (h S hval hdist)

/-- **Arbitrarily Negative Triangle-Free Covering Failure of Theorem 1.9**:
for every rational threshold `K : ℚ`, there exists a finite distinct covering system `S` of `ℤ`
(`CoversAllInt S`, `coveredDensity S = 1`) whose coprime graph is triangle-free
(`coprimeTripleSum S = 0`) and yet satisfies `coprimeBonferroniBound S < K`. -/
@[open_question, search_keys "distinct covering system" "triangle-free coprime graph" "Bonferroni bound" "2605.18644" "Open Problem 4"]
def TriangleFreeCoveringArbitrarilyNegativeBonferroni : Prop :=
  ∀ K : ℚ, ∃ S : Finset Congruence,
    ValidModuli S ∧ IsDistinctModuli S ∧ CoversAllInt S ∧
      coveredDensity S = 1 ∧ coprimeTripleSum S = 0 ∧ coprimeBonferroniBound S < K

/-- Unconditional formal proof of `TriangleFreeCoveringArbitrarilyNegativeBonferroni`. -/
theorem triangleFreeCoveringArbitrarilyNegativeBonferroni_proved :
    TriangleFreeCoveringArbitrarilyNegativeBonferroni :=
  exists_distinct_covering_bonferroni_lt_any

/-- **Unrestricted Three-Modulus Coprime Bonferroni Bound (`arXiv:2605.18644`, Open Problem 4)**:
`coveredDensity S ≤ coprimeBonferroniBound S` holds unconditionally for every valid congruence
system `S` of cardinality `|S| ≤ 3`, without any prime-factor restriction on `systemLcm S`. -/
@[open_question, search_keys "covering system" "three moduli" "coprime Bonferroni" "2605.18644" "Theorem 1.9"]
def ThreeModulusCoprimeBonferroniBound : Prop :=
  ∀ S : Finset Congruence, ValidModuli S → S.card ≤ 3 →
    coveredDensity S ≤ coprimeBonferroniBound S

/-- Unconditional formal proof of `ThreeModulusCoprimeBonferroniBound`. -/
theorem threeModulusCoprimeBonferroniBound_proved :
    ThreeModulusCoprimeBonferroniBound :=
  fun _ hS hcard => coveredDensity_le_bonferroni_of_card_le_three hS hcard

/-- **Arbitrary-Prime Hub-Plus-Coprime-Tail Bonferroni Theorem (`arXiv:2605.18644`, Open Problem 4, Part 2)**:
for any internally non-coprime valid hub `H` (of arbitrary reciprocal sum) and any disjoint finite
set `T` of distinct pairwise-coprime valid congruences cross-coprime to `H` (allowing `ω(L)` to be
arbitrarily large), `coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T)`. -/
@[open_question, search_keys "covering system" "coprime tail" "Bonferroni bound" "Harrington" "Trifonov" "2605.18644"]
def HubPlusCoprimeTailBonferroniBound : Prop :=
  ∀ H T : Finset Congruence,
    IsNonCoprimeCluster H → ValidModuli T → IsDistinctModuli T → IsPairwiseCoprimeModuli T →
      Disjoint H T → (∀ a ∈ H, ∀ t ∈ T, Nat.Coprime a.modulus t.modulus) →
      coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T)

/-- Unconditional formal proof of `HubPlusCoprimeTailBonferroniBound`. -/
theorem hubPlusCoprimeTailBonferroniBound_proved :
    HubPlusCoprimeTailBonferroniBound :=
  fun _ _ hH hTv hTd hTc hdisj hcross =>
    coveredDensity_le_bonferroni_of_hub_plus_coprime_tail hH hTv hTd hTc hdisj hcross

/-- **All-`a` Constant-`52` Stabilization for Minimum-Modulus-Six `{2, 3, 5}`-Smooth Systems**:
at `a = 0` (`L = 45`) and `a = 1` (`L = 90`), the exact minimum uncovered residue counts among
distinct congruence systems with moduli `≥ 6` dividing `45 * 2^a` are `36` and `40`, respectively,
and for **every** `a ≥ 3` there exists a finite distinct system with minimum modulus `6` and
`systemLcm S = 45 * 2^a` leaving exact constant `52` uncovered residues modulo `45 * 2^a`. -/
@[open_question, search_keys "covering system" "minimum modulus 6" "2^a 3^2 5" "52 uncovered" "Harrington" "2605.18644"]
def SmoothMinSixConstantFiftyTwoStabilization : Prop :=
  (∀ S : Finset Congruence, IsTwoThreeFiveMinSixSystem 0 S → 36 ≤ uncoveredCount 45 S) ∧
    (∀ S : Finset Congruence, IsTwoThreeFiveMinSixSystem 1 S → 40 ≤ uncoveredCount 90 S) ∧
    (∀ a : ℕ, 3 ≤ a → ∃ S : Finset Congruence,
      IsTwoThreeFiveMinSixSystem a S ∧ systemLcm S = 45 * 2 ^ a ∧
        uncoveredCount (45 * 2 ^ a) S = 52)

/-- Unconditional formal proof of `SmoothMinSixConstantFiftyTwoStabilization`. -/
theorem smoothMinSixConstantFiftyTwoStabilization_proved :
    SmoothMinSixConstantFiftyTwoStabilization :=
  ⟨fun _ hS => uncoveredCount_45_ge_36 hS,
    fun _ hS => uncoveredCount_90_ge_40 hS,
    fun a ha => ⟨minModSixChainSystem a, isTwoThreeFiveMinSixSystem_chain ha,
      systemLcm_minModSixChainSystem ha, uncoveredCount_minModSixChainSystem_eq_52 ha⟩⟩

/-! ## Open frontier questions -/

/-- **No Finite Distinct Covering System with Minimum Modulus `6` and `L = 2^a * 3^2 * 5`
(Harrington–Klein–Lowrance–Trifonov, `arXiv:2605.18644`, Section 2, Open Problem 2)**:
for every exponent `a : ℕ`, there is no finite distinct covering system `S` of `ℤ` with minimum
modulus `≥ 6` whose moduli all divide `45 * 2^a = 2^a * 3^2 * 5`. -/
@[open_question, search_keys "distinct covering system" "minimum modulus 6" "2^a 3^2 5" "Open Problem 2" "Harrington" "Trifonov" "2605.18644"]
def SmoothMinSixNoFiniteCovering : Prop :=
  ∀ a : ℕ, ∀ S : Finset Congruence, IsTwoThreeFiveMinSixSystem a S → ¬ CoversAllInt S

/-- **Maximum Minimum Modulus `8` for `{2, 3, 5}`-Smooth Distinct Covering Systems
(Harrington–Klein–Lowrance–Trifonov, `arXiv:2605.18644`, Section 2, Open Problem 1)**:
no finite distinct covering system `S` of `ℤ` whose moduli all divide `2^a * 3^b * 5^c` has
minimum modulus `≥ 9` (Theorem 1.11 of `arXiv:2605.18644` constructs `m = 8` at `L = 2^8 * 3^3 * 5^2`,
and Theorem 1.12 proves `m ≤ 9`). -/
@[open_question, search_keys "covering system" "2 3 5" "minimum modulus 9" "Open Problem 1" "Harrington" "Trifonov" "2605.18644"]
def SmoothCoveringNoMinModulusNine : Prop :=
  ¬ ∃ a b c : ℕ, ∃ S : Finset Congruence,
    IsDistinctModuli S ∧ MinModulusGe S 9 ∧ ModuliDivide S (2 ^ a * 3 ^ b * 5 ^ c) ∧ CoversAllInt S

end TruthMines.SmoothCoveringSystems
