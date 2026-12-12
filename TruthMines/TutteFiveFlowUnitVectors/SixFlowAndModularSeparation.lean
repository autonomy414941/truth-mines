import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowUnitVectors.Defs
import TruthMines.TutteFiveFlowUnitVectors.AnalyticSphericalIdentities
import TruthMines.TutteFiveFlowUnitVectors.AlgebraicSphereConfig
import TruthMines.TutteFiveFlowUnitVectors.LratSoundness
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuintupleFlowCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuadruplePart1Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuadruplePart2Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuadruplePart3Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTriplePart1Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTriplePart2Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTriplePart3Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTriplePart4Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTriplePart5Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoublePart1Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoublePart2Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoublePart3Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoublePart4Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoublePart5Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart1Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart2Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart3Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart4Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart5Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart6Cert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitPart7Cert

/-!
# Six-Flow Obstruction and Modular-vs-Integer Flow Separation on the Unit Sphere `S^2`

Combines the real quadratic-radical embedding over `K = ℚ(√2, √3)` (adjoining the square roots of
the five positive `ℤ[√2, √3]` radicands) and witness flows of the `238`-point configuration
`X_238 ⊂ S^2(ℝ)` (`AlgebraicSphereConfig`), the pure-kernel sliced static-DAG LRAT soundness theorem
(`LratSoundness`), and the five primary-axis LRAT refutation certificates (`q(e₁) ∈ {1, 2, 3, 4, 5}`)
to resolve Open Questions #1 and #4 of Nikolay Ulyanov (`arXiv:2603.23328v1`, §4):

1. `not_hasSubsetSphereIntFlow_six_configSphereSet`: `X_238 ⊂ S^2` admits no nowhere-zero integer
   `6`-flow, hence `¬ HasGlobalSphereIntFlow k` for every `k ≤ 6` (`not_hasGlobalSphereIntFlow_of_le_six`).
2. `exists_finite_sphereSubset_modFlow_six_without_intFlow_six`: `X_238` admits a nowhere-zero
   modular `ℤ/6ℤ`-flow and a nowhere-zero integer `7`-flow, yet no nowhere-zero integer `6`-flow,
   demonstrating that Tutte's classical equivalence between nowhere-zero modular `ℤ/kℤ`-flows and
   nowhere-zero integer `k`-flows fails on subsets of `S^2` at `k = 6`.
3. `IsBridgeless` and `isBridgeless_of_hasNowhereZeroGroupFlow` / `isBridgeless_of_hasUnitSphereFlow`:
   cut-set bridgelessness for finite oriented graphs and its necessity for nowhere-zero abelian
   group flows, integer flows, and `S^2` unit-vector flows.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

private lemma extend_learned_sat
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    {vIdx : Nat} (hv_lo : 5 ≤ vIdx) (hv_hi : vIdx ≤ 9)
    (hq_anchor : q ⟨0, by decide⟩ = domValAt vIdx)
    {learned : ClauseTrie} {startIdx cnt : Nat} {words : List Nat}
    (hprev : AllLearnedUpToSat q learned startIdx)
    (hslice : verifyStepSlice vIdx learned startIdx cnt words = true) :
    AllLearnedUpToSat q learned (startIdx + cnt) :=
  allLearnedUpToSat_of_verifyStepSlice hq hv_lo hv_hi hq_anchor hprev hslice

private lemma refute_primaryAxis_quintuple
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 9) : False := by
  have hv_lo : 5 ≤ 9 := by decide
  have hv_hi : 9 ≤ 9 := by decide
  rcases primaryAxisQuintupleFlow_unsat_slices with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have s := allLearnedUpToSat_zero q quintupleLearnedTrie
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h7
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisQuintupleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_quadruple
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 8) : False := by
  have hv_lo : 5 ≤ 8 := by decide
  have hv_hi : 8 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q quadrupleLearnedTrie
  rcases primaryAxisQuadruplePart1_slices with ⟨p1_1, p1_2, p1_3, p1_4, p1_5⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_5
  rcases primaryAxisQuadruplePart2_slices with ⟨p2_1, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_7
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_8
  rcases primaryAxisQuadruplePart3_slices with ⟨p3_1, p3_2, p3_3, p3_4, p3_5⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_5
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisQuadrupleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_triple
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 7) : False := by
  have hv_lo : 5 ≤ 7 := by decide
  have hv_hi : 7 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q tripleLearnedTrie
  rcases primaryAxisTriplePart1_slices with ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_6
  rcases primaryAxisTriplePart2_slices with ⟨p2_1, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8, p2_9⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_7
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_8
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_9
  rcases primaryAxisTriplePart3_slices with ⟨p3_1, p3_2, p3_3, p3_4, p3_5⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_5
  rcases primaryAxisTriplePart4_slices with ⟨p4_1, p4_2, p4_3, p4_4, p4_5, p4_6, p4_7⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_7
  rcases primaryAxisTriplePart5_slices with ⟨p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_7
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisTripleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_double
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 6) : False := by
  have hv_lo : 5 ≤ 6 := by decide
  have hv_hi : 6 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q doubleLearnedTrie
  rcases primaryAxisDoublePart1_slices with ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_6
  rcases primaryAxisDoublePart2_slices with ⟨p2_1, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8, p2_9⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_7
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_8
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_9
  rcases primaryAxisDoublePart3_slices with ⟨p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_6
  rcases primaryAxisDoublePart4_slices with ⟨p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_6
  rcases primaryAxisDoublePart5_slices with ⟨p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_7
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisDoubleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_unit
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 5) : False := by
  have hv_lo : 5 ≤ 5 := by decide
  have hv_hi : 5 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q unitLearnedTrie
  rcases primaryAxisUnitPart1_slices with ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p1_6
  rcases primaryAxisUnitPart2_slices with ⟨p2_1, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8, p2_9⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_7
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_8
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p2_9
  rcases primaryAxisUnitPart3_slices with ⟨p3_1, p3_2, p3_3, p3_4, p3_5⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p3_5
  rcases primaryAxisUnitPart4_slices with ⟨p4_1, p4_2, p4_3, p4_4, p4_5⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p4_5
  rcases primaryAxisUnitPart5_slices with ⟨p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p5_6
  rcases primaryAxisUnitPart6_slices with ⟨p6_1, p6_2, p6_3, p6_4, p6_5, p6_6⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p6_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p6_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p6_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p6_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p6_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p6_6
  rcases primaryAxisUnitPart7_slices with ⟨p7_1, p7_2, p7_3, p7_4, p7_5, p7_6, p7_7⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_1
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_2
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_3
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_4
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_5
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_6
  have s := extend_learned_sat hq hv_lo hv_hi hanch s p7_7
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisUnitFlow_unsat_finalEmpty

private lemma refute_positive_primaryAxis
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hpos : 1 ≤ q ⟨0, by decide⟩) (hle : q ⟨0, by decide⟩ ≤ 5) : False := by
  have hcases :
      q ⟨0, by decide⟩ = 1 ∨ q ⟨0, by decide⟩ = 2 ∨ q ⟨0, by decide⟩ = 3 ∨
      q ⟨0, by decide⟩ = 4 ∨ q ⟨0, by decide⟩ = 5 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h5
  · exact refute_primaryAxis_unit hq (h1.trans (by decide : (1 : ℤ) = domValAt 5))
  · exact refute_primaryAxis_double hq (h2.trans (by decide : (2 : ℤ) = domValAt 6))
  · exact refute_primaryAxis_triple hq (h3.trans (by decide : (3 : ℤ) = domValAt 7))
  · exact refute_primaryAxis_quadruple hq (h4.trans (by decide : (4 : ℤ) = domValAt 8))
  · exact refute_primaryAxis_quintuple hq (h5.trans (by decide : (5 : ℤ) = domValAt 9))

private lemma isConfigIntSixFlowTuple_neg
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q) :
    IsConfigIntSixFlowTuple (fun i => -q i) := by
  refine ⟨fun i => ?_, fun tid htid => ?_⟩
  · rcases hq.1 i with ⟨hnz, habs⟩
    exact ⟨neg_ne_zero.mpr hnz, by simpa only [abs_neg] using habs⟩
  · have htr := hq.2 tid htid
    cases hlook : configTripleTrie.lookup 7 tid with
    | none => trivial
    | some t =>
      rcases t with ⟨⟨i1, s1⟩, ⟨i2, s2⟩, ⟨i3, s3⟩⟩
      rw [hlook] at htr
      intro h1 h2 h3
      specialize htr h1 h2 h3
      cases s1 <;> cases s2 <;> cases s3 <;> simp at htr ⊢ <;> omega

/-- No `119`-tuple `q : Fin 119 → ℤ` satisfies the nowhere-zero integer `6`-flow constraints on
the `109`-triple incidence system of `X_238`. -/
theorem not_exists_isConfigIntSixFlowTuple :
    ¬ ∃ q : Fin 119 → ℤ, IsConfigIntSixFlowTuple q := by
  rintro ⟨q, hq⟩
  rcases hq.1 ⟨0, by decide⟩ with ⟨hnz, habs⟩
  rw [abs_le] at habs
  by_cases hpos : 0 < q ⟨0, by decide⟩
  · exact refute_positive_primaryAxis hq (by omega) habs.2
  · have hneg_hq : IsConfigIntSixFlowTuple (fun i => -q i) := isConfigIntSixFlowTuple_neg hq
    have hneg_lo : 1 ≤ -q ⟨0, by decide⟩ := by omega
    have hneg_hi : -q ⟨0, by decide⟩ ≤ 5 := by omega
    exact refute_positive_primaryAxis hneg_hq hneg_lo hneg_hi

private lemma sphereFlow_eval_signedConfigVec
    {Q : (Fin 3 → ℝ) → ℤ} (hQ : IsSubsetSphereFlowMap configSphereSet Q)
    (h : Fin 119) (s : Bool) :
    Q (signedConfigVec h s) = if s then Q (signedConfigVec h true) else -Q (signedConfigVec h true) := by
  cases s
  · have hneg_vec : signedConfigVec h false = -signedConfigVec h true := by
      unfold signedConfigVec; simp
    rw [hneg_vec, hQ.map_neg (signedConfigVec h true) ⟨h, true, rfl⟩ (signedConfigVec_onUnitSphere h true)]
    simp
  · simp

/-- **Ulyanov Open Question #1 Settled (`X_238 ⊂ S^2` Has No Nowhere-Zero Integer `6`-Flow)**:
the `238`-point subset `configSphereSet ⊂ S^2` admits no nowhere-zero integer `6`-flow. -/
theorem not_hasSubsetSphereIntFlow_six_configSphereSet :
    ¬ HasSubsetSphereIntFlow configSphereSet 6 := by
  rintro ⟨Q, hQ, hb⟩
  apply not_exists_isConfigIntSixFlowTuple
  refine ⟨fun h => Q (signedConfigVec h true), ⟨fun h => ?_, fun tid htid => ?_⟩⟩
  · have hmem : signedConfigVec h true ∈ configSphereSet := ⟨h, true, rfl⟩
    have hunit : OnUnitSphere (signedConfigVec h true) := signedConfigVec_onUnitSphere h true
    have hnz : Q (signedConfigVec h true) ≠ 0 := hQ.nowhere_zero _ hmem hunit
    have hlt : |Q (signedConfigVec h true)| < 6 := hb _ hmem hunit
    dsimp only
    exact ⟨hnz, by omega⟩
  · cases hlook : configTripleTrie.lookup 7 tid with
    | none => trivial
    | some t =>
      rcases t with ⟨⟨i1, s1⟩, ⟨i2, s2⟩, ⟨i3, s3⟩⟩
      intro h1 h2 h3
      have hsum0 := configTriple_sum_eq_zero htid hlook h1 h2 h3
      have hQ0 := hQ.map_triple
        (signedConfigVec ⟨i1, h1⟩ s1) ⟨⟨i1, h1⟩, s1, rfl⟩
        (signedConfigVec ⟨i2, h2⟩ s2) ⟨⟨i2, h2⟩, s2, rfl⟩
        (signedConfigVec ⟨i3, h3⟩ s3) ⟨⟨i3, h3⟩, s3, rfl⟩
        (signedConfigVec_onUnitSphere ⟨i1, h1⟩ s1)
        (signedConfigVec_onUnitSphere ⟨i2, h2⟩ s2)
        (signedConfigVec_onUnitSphere ⟨i3, h3⟩ s3)
        hsum0
      rwa [sphereFlow_eval_signedConfigVec hQ ⟨i1, h1⟩ s1,
           sphereFlow_eval_signedConfigVec hQ ⟨i2, h2⟩ s2,
           sphereFlow_eval_signedConfigVec hQ ⟨i3, h3⟩ s3] at hQ0

theorem not_hasSubsetSphereIntFlow_of_le_six_configSphereSet {k : ℕ} (hk : k ≤ 6) :
    ¬ HasSubsetSphereIntFlow configSphereSet k :=
  fun h => not_hasSubsetSphereIntFlow_six_configSphereSet (hasSubsetSphereIntFlow_mono hk h)

/-- **Global `S^2` Six-Flow Impossibility**: the unit sphere `S^2` admits no global nowhere-zero
integer `6`-flow coloring. -/
theorem not_hasGlobalSphereIntFlow_six : ¬ HasGlobalSphereIntFlow 6 :=
  fun h => not_hasSubsetSphereIntFlow_six_configSphereSet
    (hasSubsetSphereIntFlow_of_global configSphereSet h)

/-- For every `k ≤ 6`, `S^2` admits no global nowhere-zero integer `k`-flow coloring. -/
theorem not_hasGlobalSphereIntFlow_of_le_six {k : ℕ} (hk : k ≤ 6) :
    ¬ HasGlobalSphereIntFlow k :=
  fun h => not_hasGlobalSphereIntFlow_six (hasGlobalSphereIntFlow_mono hk h)

/-- **Affirmative Resolution of Ulyanov's Open Question #1 (`arXiv:2603.23328v1`, §4)**:
there exists a finite, antipodally symmetric subset `X ⊂ S^2` that admits no nowhere-zero
integer `6`-flow. -/
theorem exists_finite_sphereSubset_no_six_flow :
    ∃ X : Set (Fin 3 → ℝ),
      X.Finite ∧
      (∀ x ∈ X, OnUnitSphere x) ∧
      (∀ x ∈ X, -x ∈ X) ∧
      ¬ HasSubsetSphereIntFlow X 6 :=
  ⟨configSphereSet,
   configSphereSet_finite,
   fun _ hx => configSphereSet_subset_unitSphere hx,
   fun _ hx => configSphereSet_neg_mem hx,
   not_hasSubsetSphereIntFlow_six_configSphereSet⟩

/-- **Resolution of Ulyanov's Open Question #4 (`arXiv:2603.23328v1`, §4 — Failure of Tutte's
Modular/Integer Flow Equivalence on `S^2`)**:
there exists a finite, antipodally symmetric subset `X ⊂ S^2` (`X_238`) that admits a nowhere-zero
modular `ℤ/6ℤ`-flow and a sharp nowhere-zero integer `7`-flow, yet admits *no* nowhere-zero
integer `6`-flow. -/
theorem exists_finite_sphereSubset_modFlow_six_without_intFlow_six :
    ∃ X : Set (Fin 3 → ℝ),
      X.Finite ∧
      (∀ x ∈ X, OnUnitSphere x) ∧
      (∀ x ∈ X, -x ∈ X) ∧
      HasSubsetSphereModFlow X 6 ∧
      ¬ HasSubsetSphereIntFlow X 6 ∧
      HasSubsetSphereIntFlow X 7 :=
  ⟨configSphereSet,
   configSphereSet_finite,
   fun _ hx => configSphereSet_subset_unitSphere hx,
   fun _ hx => configSphereSet_neg_mem hx,
   hasSubsetSphereModFlow_six_configSphereSet,
   not_hasSubsetSphereIntFlow_six_configSphereSet,
   hasSubsetSphereIntFlow_seven_configSphereSet⟩

/-! ### Cut-Set Bridgelessness and Its Necessity for Group, Integer, and `S^2` Flows -/

/-- Edge `e` crosses the vertex cut `(S, V \ S)` in an oriented graph `G`. -/
def CrossesCut {V E : Type} [DecidableEq V] (G : OrientedGraph V E) (S : Finset V) (e : E) : Prop :=
  (G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.src e ∉ S ∧ G.dst e ∈ S)

/-- A finite oriented graph `G` is **bridgeless** (`2`-edge-connected on every component, i.e., has
no cut-edge / bridge) when no edge `e₀` is the unique edge crossing any vertex cut `(S, V \ S)`. -/
def IsBridgeless {V E : Type} [DecidableEq V] (G : OrientedGraph V E) : Prop :=
  ∀ (S : Finset V) (e₀ : E), CrossesCut G S e₀ → ∃ e' : E, e' ≠ e₀ ∧ CrossesCut G S e'

private lemma sum_cut_indicator_eq {V E A : Type} [Fintype E] [DecidableEq V] [AddCommGroup A]
    (S : Finset V) (ep : E → V) (f : E → A) :
    (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => ep e = v), f e) =
    ∑ e : E, (if ep e ∈ S then f e else 0) := by
  have hrew :
      ∀ v ∈ S,
        (∑ e ∈ Finset.univ.filter (fun e => ep e = v), f e) =
        ∑ e : E, (if ep e = v then f e else 0) := by
    intro v _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hmem : ep e ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (ep e)]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot hmem)
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hne : ep e ≠ v := fun heq => hmem (heq ▸ hv)
    simp [hne]

/-- **Necessity of Bridgelessness for Nowhere-Zero Abelian Group Flows**:
every finite oriented graph admitting a nowhere-zero `A`-flow is bridgeless. -/
theorem isBridgeless_of_hasNowhereZeroGroupFlow
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} (hflow : HasNowhereZeroGroupFlow G A) :
    IsBridgeless G := by
  rcases hflow with ⟨f, hcirc, hnz⟩
  intro S e₀ hcross₀
  by_contra hnone
  let net : E → A := fun e =>
    (if G.dst e ∈ S then f e else 0) - (if G.src e ∈ S then f e else 0)
  have hsum_zero : ∑ e : E, net e = 0 := by
    dsimp [net]
    rw [Finset.sum_sub_distrib,
        ← sum_cut_indicator_eq S G.dst f,
        ← sum_cut_indicator_eq S G.src f]
    have heq_v :
        (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e) =
        (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e) :=
      Finset.sum_congr rfl fun v _ => hcirc v
    rw [heq_v, sub_self]
  have hother_zero : ∀ e : E, e ≠ e₀ → net e = 0 := by
    intro e hne
    have hnc : ¬ CrossesCut G S e := fun hc => hnone ⟨e, hne, hc⟩
    unfold CrossesCut at hnc
    dsimp [net]
    by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S
    · simp [hs, hd]
    · exact False.elim (hnc (Or.inl ⟨hs, hd⟩))
    · exact False.elim (hnc (Or.inr ⟨hs, hd⟩))
    · simp [hs, hd]
  have hsingle : ∑ e : E, net e = net e₀ :=
    Finset.sum_eq_single e₀ (fun e _ hne => hother_zero e hne)
      (fun hnot => False.elim (hnot (Finset.mem_univ e₀)))
  rw [hsingle] at hsum_zero
  dsimp [net] at hsum_zero
  rcases hcross₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp only [hd, ↓reduceIte, hs, zero_sub, neg_eq_zero] at hsum_zero
    exact hnz e₀ hsum_zero
  · simp only [hd, ↓reduceIte, hs, sub_zero] at hsum_zero
    exact hnz e₀ hsum_zero

theorem isBridgeless_of_hasNowhereZeroIntFlow
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {k : ℕ} (hflow : HasNowhereZeroIntFlow G k) :
    IsBridgeless G := by
  rcases hflow with ⟨f, hcirc, hfb⟩
  exact isBridgeless_of_hasNowhereZeroGroupFlow ⟨f, hcirc, fun e => (hfb e).1⟩

theorem isBridgeless_of_hasUnitSphereFlow
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hflow : HasUnitSphereFlow G) :
    IsBridgeless G := by
  rcases hflow with ⟨φ, hunit, hcirc⟩
  refine isBridgeless_of_hasNowhereZeroGroupFlow ⟨φ, hcirc, fun e hzero => ?_⟩
  have hu := hunit e
  unfold OnUnitSphere at hu
  rw [hzero] at hu
  norm_num at hu

end TruthMines.TutteFiveFlowUnitVectors
