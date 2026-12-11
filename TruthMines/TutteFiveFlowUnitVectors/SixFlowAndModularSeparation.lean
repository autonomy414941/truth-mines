import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowUnitVectors.Defs
import TruthMines.TutteFiveFlowUnitVectors.AnalyticSphericalIdentities
import TruthMines.TutteFiveFlowUnitVectors.AlgebraicSphereConfig
import TruthMines.TutteFiveFlowUnitVectors.LratSoundness
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuintupleFlowCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuadrupleOpeningCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuadrupleMidCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisQuadrupleClosingCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTripleOpeningCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTripleEarlyCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTripleMidCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTripleLateCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisTripleClosingCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoubleOpeningCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoubleEarlyCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoubleMidCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoubleLateCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisDoubleClosingCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitOpeningCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitForeEarlyCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitAftEarlyCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitMidCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitForeLateCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitAftLateCert
import TruthMines.TutteFiveFlowUnitVectors.PrimaryAxisUnitClosingCert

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
  rcases primaryAxisQuintupleFlow_unsat_slices with ⟨h_α, h_β, h_γ, h_δ, h_ε, h_ζ, h_η⟩
  have s := allLearnedUpToSat_zero q quintupleLearnedTrie
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_η
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisQuintupleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_quadruple
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 8) : False := by
  have hv_lo : 5 ≤ 8 := by decide
  have hv_hi : 8 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q quadrupleLearnedTrie
  rcases primaryAxisQuadrupleOpening_slices with ⟨h_α, h_β, h_γ, h_δ, h_ε⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s h_ε
  rcases primaryAxisQuadrupleMid_slices with ⟨m_α, m_β, m_γ, m_δ, m_ε, m_ζ, m_η, m_θ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_η
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_θ
  rcases primaryAxisQuadrupleClosing_slices with ⟨c_α, c_β, c_γ, c_δ, c_ε⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ε
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisQuadrupleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_triple
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 7) : False := by
  have hv_lo : 5 ≤ 7 := by decide
  have hv_hi : 7 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q tripleLearnedTrie
  rcases primaryAxisTripleOpening_slices with ⟨o_α, o_β, o_γ, o_δ, o_ε, o_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_ζ
  rcases primaryAxisTripleEarly_slices with ⟨e_α, e_β, e_γ, e_δ, e_ε, e_ζ, e_η, e_θ, e_ι⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_η
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_θ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_ι
  rcases primaryAxisTripleMid_slices with ⟨m_α, m_β, m_γ, m_δ, m_ε⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_ε
  rcases primaryAxisTripleLate_slices with ⟨l_α, l_β, l_γ, l_δ, l_ε, l_ζ, l_η⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_η
  rcases primaryAxisTripleClosing_slices with ⟨c_α, c_β, c_γ, c_δ, c_ε, c_ζ, c_η⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_η
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisTripleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_double
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 6) : False := by
  have hv_lo : 5 ≤ 6 := by decide
  have hv_hi : 6 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q doubleLearnedTrie
  rcases primaryAxisDoubleOpening_slices with ⟨o_α, o_β, o_γ, o_δ, o_ε, o_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_ζ
  rcases primaryAxisDoubleEarly_slices with ⟨e_α, e_β, e_γ, e_δ, e_ε, e_ζ, e_η, e_θ, e_ι⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_η
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_θ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s e_ι
  rcases primaryAxisDoubleMid_slices with ⟨m_α, m_β, m_γ, m_δ, m_ε, m_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_ζ
  rcases primaryAxisDoubleLate_slices with ⟨l_α, l_β, l_γ, l_δ, l_ε, l_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s l_ζ
  rcases primaryAxisDoubleClosing_slices with ⟨c_α, c_β, c_γ, c_δ, c_ε, c_ζ, c_η⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_η
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisDoubleFlow_unsat_finalEmpty

private lemma refute_primaryAxis_unit
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hanch : q ⟨0, by decide⟩ = domValAt 5) : False := by
  have hv_lo : 5 ≤ 5 := by decide
  have hv_hi : 5 ≤ 9 := by decide
  have s := allLearnedUpToSat_zero q unitLearnedTrie
  rcases primaryAxisUnitOpening_slices with ⟨o_α, o_β, o_γ, o_δ, o_ε, o_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s o_ζ
  rcases primaryAxisUnitForeEarly_slices with ⟨fe_α, fe_β, fe_γ, fe_δ, fe_ε, fe_ζ, fe_η, fe_θ, fe_ι⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_η
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_θ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fe_ι
  rcases primaryAxisUnitAftEarly_slices with ⟨ae_α, ae_β, ae_γ, ae_δ, ae_ε⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s ae_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s ae_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s ae_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s ae_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s ae_ε
  rcases primaryAxisUnitMid_slices with ⟨m_α, m_β, m_γ, m_δ, m_ε⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s m_ε
  rcases primaryAxisUnitForeLate_slices with ⟨fl_α, fl_β, fl_γ, fl_δ, fl_ε, fl_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fl_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fl_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fl_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fl_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fl_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s fl_ζ
  rcases primaryAxisUnitAftLate_slices with ⟨al_α, al_β, al_γ, al_δ, al_ε, al_ζ⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s al_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s al_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s al_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s al_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s al_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s al_ζ
  rcases primaryAxisUnitClosing_slices with ⟨c_α, c_β, c_γ, c_δ, c_ε, c_ζ, c_η⟩
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_α
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_β
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_γ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_δ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ε
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_ζ
  have s := extend_learned_sat hq hv_lo hv_hi hanch s c_η
  exact false_of_allLearnedUpToSat_empty s (by decide) primaryAxisUnitFlow_unsat_finalEmpty

private lemma refute_positive_primaryAxis
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    (hpos : 1 ≤ q ⟨0, by decide⟩) (hle : q ⟨0, by decide⟩ ≤ 5) : False := by
  have hcases :
      q ⟨0, by decide⟩ = 1 ∨ q ⟨0, by decide⟩ = 2 ∨ q ⟨0, by decide⟩ = 3 ∨
      q ⟨0, by decide⟩ = 4 ∨ q ⟨0, by decide⟩ = 5 := by omega
  rcases hcases with h_α | h_β | h_γ | h_δ | h_ε
  · exact refute_primaryAxis_unit hq (h_α.trans (by decide : (1 : ℤ) = domValAt 5))
  · exact refute_primaryAxis_double hq (h_β.trans (by decide : (2 : ℤ) = domValAt 6))
  · exact refute_primaryAxis_triple hq (h_γ.trans (by decide : (3 : ℤ) = domValAt 7))
  · exact refute_primaryAxis_quadruple hq (h_δ.trans (by decide : (4 : ℤ) = domValAt 8))
  · exact refute_primaryAxis_quintuple hq (h_ε.trans (by decide : (5 : ℤ) = domValAt 9))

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
