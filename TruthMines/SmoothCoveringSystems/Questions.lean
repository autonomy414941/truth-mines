import TruthMines.SmoothCoveringSystems.BonferroniCounterexamples
import TruthMines.SmoothCoveringSystems.ClusterBonferroniBound
import TruthMines.SmoothCoveringSystems.MinModulus6Stabilization

/-!
# Named Questions and Frontier for `{2, 3, 5}`-Smooth and Coprime-Bonferroni Covering Systems

This module registers:

* Our new **all-`a` constant-`52` uncovered-residue upper bound** (`a ≥ 3`) and sharp `a ∈ {0, 1}`
  optima (`36` and `40`) toward Open Problem 2 and Table 2 of Harrington, Klein, Lowrance, and
  Trifonov (`arXiv:2605.18644v1`, May 18, 2026), together with our **non-chordal pointwise
  single-heavy-cluster Bonferroni theorem** extending Theorem 1.9 to arbitrary-part complete
  multipartite coprime graphs containing induced `4`-cycles whenever at most one cluster has
  reciprocal sum `> 1` (strictly beyond the chordal coprime-graph theorem of Filip Majchrzak,
  `doi:10.5281/zenodo.24408596`, November 21, 2026, Section 4).
* Independent Lean 4 formalizations of Majchrzak's triangle-free covering counterexamples with
  arbitrarily negative Bonferroni expression (`doi:10.5281/zenodo.24408596`, Sections 1–3),
  Majchrzak's chordal split-graph hub-plus-coprime-tail corollary (Section 4), and
  Harrington–Klein–Lowrance–Trifonov's three-modulus bound (`arXiv:2605.18644v1`, Section 2).
* The remaining open minimum-modulus conjectures (`SmoothMin6NoFiniteCovering`, Open Problem 2,
  and `SmoothCoveringNoMinModulus9`, Open Problem 1 of `arXiv:2605.18644v1`).
-/

set_option autoImplicit false

namespace TruthMines.SmoothCoveringSystems

/-! ## Settled questions -/

/-- **All-`a` Constant-`52` Upper Bound and Sharp `a ∈ {0, 1}` Optima for Minimum-Modulus-6
`{2, 3, 5}`-Smooth Systems (`arXiv:2605.18644v1`, Sections 2 and 6, Table 2)**:
at `a = 0` (`L = 45`) and `a = 1` (`L = 90`), the exact minimum uncovered residue counts among
distinct congruence systems with moduli `≥ 6` dividing `45 * 2^a` are `36` and `40`, respectively,
and for **every** `a ≥ 3` there exists an explicit finite distinct system with minimum modulus `6`
and `systemLcm S = 45 * 2^a` leaving exact constant `52` uncovered residues modulo `45 * 2^a`
(giving an unconditional upper bound `≤ 52` on the minimum uncovered count for every `a ≥ 3`). -/
def SmoothMin6Constant52Stabilization : Prop :=
  (∀ S : Finset Congruence, IsSmooth235Min6System 0 S → 36 ≤ uncoveredCount 45 S) ∧
    (∀ S : Finset Congruence, IsSmooth235Min6System 1 S → 40 ≤ uncoveredCount 90 S) ∧
    (∀ a : ℕ, 3 ≤ a → ∃ S : Finset Congruence,
      IsSmooth235Min6System a S ∧ systemLcm S = 45 * 2 ^ a ∧
        uncoveredCount (45 * 2 ^ a) S = 52)

/-- Unconditional formal proof of `SmoothMin6Constant52Stabilization`. -/
theorem smoothMin6Constant52Stabilization_proved :
    SmoothMin6Constant52Stabilization :=
  ⟨fun _ hS => uncoveredCount_45_ge_36 hS,
    fun _ hS => uncoveredCount_90_ge_40 hS,
    fun a ha => ⟨minMod6ChainSystem a, isSmooth235Min6System_chain ha,
      systemLcm_minMod6ChainSystem ha, uncoveredCount_minMod6ChainSystem_eq_52 ha⟩⟩

/-- **Non-Chordal Pointwise Single-Heavy-Cluster Coprime Bonferroni Bound (Beyond Chordal Coprime Graphs)**:
for any heavy internally non-coprime cluster `C₀` with `|C₀| ≥ 2` (of unrestricted reciprocal sum)
and any non-empty list `C₁ :: rest` of internally non-coprime clusters with `|C₁| ≥ 2` such that
`C₀ :: C₁ :: rest` is pairwise disjoint and cross-coprime and `reciprocalSum C ≤ 1` pointwise for
every `C ∈ C₁ :: rest`, the union `S = C₀ ∪ clusterUnion (C₁ :: rest)` has a non-chordal coprime
graph containing an induced `4`-cycle (`HasInducedCoprimeFourCycle S`) and satisfies
`coveredDensity S ≤ coprimeBonferroniBound S` (and any failure on a complete multipartite coprime
graph requires two distinct clusters with `1 < reciprocalSum`). -/
def NonChordalSingleHeavyClusterBonferroniBound : Prop :=
  (∀ (C₀ C₁ : Finset Congruence) (rest : List (Finset Congruence)),
    IsNonCoprimeCluster C₀ → 2 ≤ C₀.card →
      (∀ C ∈ (C₁ :: rest), IsNonCoprimeCluster C) → 2 ≤ C₁.card →
      PairwiseCrossCoprime (C₀ :: C₁ :: rest) →
      (∀ C ∈ (C₁ :: rest), reciprocalSum C ≤ 1) →
      HasInducedCoprimeFourCycle (C₀ ∪ clusterUnion (C₁ :: rest)) ∧
        coveredDensity (C₀ ∪ clusterUnion (C₁ :: rest)) ≤
          coprimeBonferroniBound (C₀ ∪ clusterUnion (C₁ :: rest))) ∧
    (∀ Cs : List (Finset Congruence),
      (∀ C ∈ Cs, IsNonCoprimeCluster C) → PairwiseCrossCoprime Cs →
      coprimeBonferroniBound (clusterUnion Cs) < coveredDensity (clusterUnion Cs) →
      ∃ pre A mid B post, Cs = pre ++ A :: mid ++ B :: post ∧
        1 < reciprocalSum A ∧ 1 < reciprocalSum B)

/-- Unconditional formal proof of `NonChordalSingleHeavyClusterBonferroniBound`. -/
theorem nonChordalSingleHeavyClusterBonferroniBound_proved :
    NonChordalSingleHeavyClusterBonferroniBound :=
  ⟨fun _ _ _ h₀ hc₀ htail hc₁ hpair hpt =>
    nonchordal_single_heavy_cluster_bonferroni h₀ hc₀ htail hc₁ hpair hpt,
   fun _ hcl hpair hfail =>
    exists_two_heavy_clusters_of_bonferroni_failure hcl hpair hfail⟩

/-- **Unrestricted Coprime Bonferroni Question (`arXiv:2605.18644v1`, Open Problem 4, Part 1;
resolved negatively by Majchrzak, `doi:10.5281/zenodo.24408596`, §§1–3)**:
does Theorem 1.9 of `arXiv:2605.18644v1` (`coveredDensity S ≤ coprimeBonferroniBound S` for every
finite distinct congruence system `S`) remain valid without `L = 2^a * 3^b * 5^c`? -/
def UnrestrictedCoprimeBonferroniQuestion : Prop :=
  ∀ S : Finset Congruence, ValidModuli S → IsDistinctModuli S →
    coveredDensity S ≤ coprimeBonferroniBound S

/-- Independent formal refutation of `UnrestrictedCoprimeBonferroniQuestion`. -/
theorem unrestrictedCoprimeBonferroniQuestion_refuted :
    ¬ UnrestrictedCoprimeBonferroniQuestion := by
  intro h
  rcases exists_distinct_covering_bonferroni_neg with
    ⟨S, hval, hdist, _, _, _, _, hlt⟩
  exact not_le_of_gt hlt (h S hval hdist)

/-- **Arbitrarily Negative Triangle-Free Covering Failure of Theorem 1.9
(Independent Formalization of Majchrzak, `doi:10.5281/zenodo.24408596`, §§1–3)**:
for every rational threshold `K : ℚ`, there exists a finite distinct covering system `S` of `ℤ`
(`CoversAllInt S`, `coveredDensity S = 1`) whose coprime graph is triangle-free
(`coprimeTripleSum S = 0`) and yet satisfies `coprimeBonferroniBound S < K`. -/
def TriangleFreeCoveringArbitrarilyNegativeBonferroni : Prop :=
  ∀ K : ℚ, ∃ S : Finset Congruence,
    ValidModuli S ∧ IsDistinctModuli S ∧ CoversAllInt S ∧
      coveredDensity S = 1 ∧ coprimeTripleSum S = 0 ∧ coprimeBonferroniBound S < K

/-- Independent formal proof of `TriangleFreeCoveringArbitrarilyNegativeBonferroni`. -/
theorem triangleFreeCoveringArbitrarilyNegativeBonferroni_proved :
    TriangleFreeCoveringArbitrarilyNegativeBonferroni :=
  exists_distinct_covering_bonferroni_lt_any

/-- **Unrestricted Three-Modulus Coprime Bonferroni Bound
(Independent Formalization of Harrington–Klein–Lowrance–Trifonov, `arXiv:2605.18644v1`, §2)**:
`coveredDensity S ≤ coprimeBonferroniBound S` holds unconditionally for every valid congruence
system `S` of cardinality `|S| ≤ 3`, without any prime-factor restriction on `systemLcm S`. -/
def ThreeModulusCoprimeBonferroniBound : Prop :=
  ∀ S : Finset Congruence, ValidModuli S → S.card ≤ 3 →
    coveredDensity S ≤ coprimeBonferroniBound S

/-- Independent formal proof of `ThreeModulusCoprimeBonferroniBound`. -/
theorem threeModulusCoprimeBonferroniBound_proved :
    ThreeModulusCoprimeBonferroniBound :=
  fun _ hS hcard => coveredDensity_le_bonferroni_of_card_le_3 hS hcard

/-- **Hub-Plus-Coprime-Tail Bonferroni Bound (Split-Graph Special Case of Majchrzak,
`doi:10.5281/zenodo.24408596`, §4; Independent Formalization)**:
for any internally non-coprime valid hub `H` (of arbitrary reciprocal sum) and any disjoint finite
set `T` of distinct pairwise-coprime valid congruences cross-coprime to `H`,
`coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T)`. -/
def HubPlusCoprimeTailBonferroniBound : Prop :=
  ∀ H T : Finset Congruence,
    IsNonCoprimeCluster H → ValidModuli T → IsDistinctModuli T → IsPairwiseCoprimeModuli T →
      Disjoint H T → (∀ a ∈ H, ∀ t ∈ T, Nat.Coprime a.modulus t.modulus) →
      coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T)

/-- Independent formal proof of `HubPlusCoprimeTailBonferroniBound`. -/
theorem hubPlusCoprimeTailBonferroniBound_proved :
    HubPlusCoprimeTailBonferroniBound :=
  fun _ _ hH hTv hTd hTc hdisj hcross =>
    coveredDensity_le_bonferroni_of_hub_plus_coprime_tail hH hTv hTd hTc hdisj hcross

/-! ## Open frontier questions -/

/-- **No Finite Distinct Covering System with Minimum Modulus `6` and `L = 2^a * 3^2 * 5`
(Harrington–Klein–Lowrance–Trifonov, `arXiv:2605.18644v1`, Section 2, Open Problem 2)**:
for every exponent `a : ℕ`, there is no finite distinct covering system `S` of `ℤ` with minimum
modulus `≥ 6` whose moduli all divide `45 * 2^a = 2^a * 3^2 * 5`. -/
def SmoothMin6NoFiniteCovering : Prop :=
  ∀ a : ℕ, ∀ S : Finset Congruence, IsSmooth235Min6System a S → ¬ CoversAllInt S

/-- **Maximum Minimum Modulus `8` for `{2, 3, 5}`-Smooth Distinct Covering Systems
(Harrington–Klein–Lowrance–Trifonov, `arXiv:2605.18644v1`, Section 2, Open Problem 1)**:
no finite distinct covering system `S` of `ℤ` whose moduli all divide `2^a * 3^b * 5^c` has
minimum modulus `≥ 9` (Theorem 1.11 of `arXiv:2605.18644v1` constructs `m = 8` at
`L = 2^8 * 3^3 * 5^2`, and Theorem 1.12 proves `m ≤ 9`). -/
def SmoothCoveringNoMinModulus9 : Prop :=
  ¬ ∃ a b c : ℕ, ∃ S : Finset Congruence,
    IsDistinctModuli S ∧ MinModulusGe S 9 ∧ ModuliDivide S (2 ^ a * 3 ^ b * 5 ^ c) ∧ CoversAllInt S

end TruthMines.SmoothCoveringSystems
