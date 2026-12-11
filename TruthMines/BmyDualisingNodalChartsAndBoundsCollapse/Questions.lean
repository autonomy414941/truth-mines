import TruthMines.Frontier
import TruthMines.BmyDualisingNodalChartsAndBoundsCollapse.ParshinBoundsCollapseAndSectionAlgebra

set_option autoImplicit false

/-!
# Frontier Registry — Complete-Intersection Dualising/Nodal Charts & Scheme-Level BMY Reductions

Registers three settled structural reduction / obstruction suites and the reduced open conjecture
for Levent Alpöge's `BogomolovMiyaokaYau` scheme-setting hierarchy (December 7, 2026 41-statement
archive).
-/

namespace TruthMines.BmyDualisingNodalChartsAndBoundsCollapse

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential
open scoped TensorProduct

/-- **Settled Suite 1 — Complete-Intersection Dualising Jacobians, `NodeRing` Unramified Charts,
and Separate `IsDualising` / `IsNodal` Cusp Witnesses**:
1. Every complete-intersection presentation `P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)`
   induces a unique `A`-derivation satisfying `P`'s Jacobian formula
   (`existsUnique_derivation_of_presentation`), certifying `AlpogeIsDualising`;
2. Over every commutative ring `A` and for every `b : A`, `AlpogeNodeRing b = A[X₀, X₁]/(X₀ X₁ - b)`
   carries an explicit `A`-derivation satisfying both `AlpogeIsDualising` and `AlpogeIsNodal`
   (`nodeRing_isDualising_and_isNodal`);
3. Over every nontrivial commutative ring `k`, every `AlpogeCuspRing k`-multiple of the canonical
   planar dualising derivation on `AlpogeCuspRing k = k[X₀, X₁]/(X₀² - X₁³)` fails `AlpogeIsNodal`
   (`not_alpogeIsNodal_smul_cuspDualisingDerivation`, refuting `AlpogeIsDualising → AlpogeIsNodal`),
   whereas whenever `IsUnit (6 : k)` the weighted `(3, 2)` Euler derivation **is** `AlpogeIsNodal`
   (`alpogeIsNodal_cuspEulerDerivation`), so `AlpogeCuspRing k` admits each predicate separately. -/
@[open_question, search_keys "BogomolovMiyaokaYau" "IsDualising" "IsNodal" "NodeRing" "jacobianWith"]
def DualisingJacobianNodeRingAndCuspSeparation : Prop :=
  (∀ {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
      (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
      ∃! δ : Derivation A B B,
        ∀ p : MvPolynomial (Fin (n + 1)) A,
          δ (MvPolynomial.aeval P.val p) =
            MvPolynomial.aeval P.val (alpogeJacobianWith P.relation p)) ∧
  (∀ {A : Type} [CommRing A] (b : A),
      AlpogeIsDualising (nodeRingDualisingDerivation b) ∧
      AlpogeIsNodal (nodeRingDualisingDerivation b)) ∧
  (∀ (k : Type) [CommRing k] [Nontrivial k] (c : AlpogeCuspRing k),
      ¬ AlpogeIsNodal (c • cuspDualisingDerivation k)) ∧
  (∀ {k : Type} [CommRing k], IsUnit (6 : k) → AlpogeIsNodal (cuspEulerDerivation k))

/-- Proof settling `DualisingJacobianNodeRingAndCuspSeparation`. -/
theorem dualisingJacobianNodeRingAndCuspSeparation_holds :
    DualisingJacobianNodeRingAndCuspSeparation := by
  exact ⟨existsUnique_derivation_of_presentation,
    nodeRing_isDualising_and_isNodal,
    not_alpogeIsNodal_smul_cuspDualisingDerivation,
    alpogeIsNodal_cuspEulerDerivation⟩

/-- **Settled Suite 2 — Unconditional Settlement of `SectionIdentities` Clause 2, `NodeIdentities`
Thickness Positivity, and Conditional Positive-Rank Persistence of `GlobalSections`**:
1. Over every commutative ring `A`, `AlpogeBmyIsNode f y b` forces `b ∈ (f y).asIdeal` and refutes
   `IsUnit b`, so `AlpogeBmyIsThick f P y m → 0 < m` holds unconditionally (`alpogeBmyIsThick_pos`)
   and drops out of `AlpogeBmyNodeIdentities` (`alpogeBmyNodeIdentities_iff_without_pos`);
2. Clause 2 of `AlpogeBmySectionIdentities` holds unconditionally for every integral model
   `AlpogeBmyIsModel C f i` and every weight `m : ℕ`
   (`alpogeBmyGlobalSections_mem_iff_forall_isGenerator`), collapsing `AlpogeBmySectionIdentities`
   from 5 clauses to 4 (`alpogeBmySectionIdentities_iff_four_clauses`);
3. Under the hypotheses `AlpogeBmyIsModel C' f i`,
   `finrank (𝓞 E) (alpogeBmyGlobalSections C' f i 1) = 1`, and
   `Module.Finite (𝓞 E) (alpogeBmyGlobalSections C' f i m)`, tensor-power persistence forces
   `1 ≤ finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m)` (and hence
   `finrank ≠ (2 * m - 1) * (1 - 1)` for `m ≥ 2`, `genus_one_obstruction_to_bmyRankEq`). -/
@[open_question, search_keys "BogomolovMiyaokaYau" "SectionIdentities" "GlobalSections" "IsThick" "RankEq"]
def SchemeSectionIdentitiesThicknessAndGenusOneBarrier : Prop :=
  (∀ {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)
      (y : 𝒳) {m : ℕ}, AlpogeBmyIsThick f P y m → 0 < m) ∧
  (∀ {E : Type} [Field E] [NumberField E] (C : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
      (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ),
      AlpogeBmyIsModel C f i →
      ∀ ω : ⨂[C.field]^m Ω[C.field⁄E],
        ω ∈ alpogeBmyGlobalSections C f i m ↔
          ∀ U h ϑ, AlpogeBmyIsGenerator C f i U h ϑ →
            ∃ a, ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ) ∧
  (AlpogeBmySectionIdentities ↔ AlpogeBmySectionIdentitiesReduced) ∧
  (∀ {E : Type} [Field E] [NumberField E] (C' : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
      (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      AlpogeBmyIsModel C' f i →
      finrank (𝓞 E) (alpogeBmyGlobalSections C' f i 1) = 1 →
      ∀ (m : ℕ) [Module.Finite (𝓞 E) (alpogeBmyGlobalSections C' f i m)],
        1 ≤ finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m) ∧
        (2 ≤ m → finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m) ≠ (2 * m - 1) * (1 - 1)))

/-- Proof settling `SchemeSectionIdentitiesThicknessAndGenusOneBarrier`. -/
theorem schemeSectionIdentitiesThicknessAndGenusOneBarrier_holds :
    SchemeSectionIdentitiesThicknessAndGenusOneBarrier := by
  exact ⟨alpogeBmyIsThick_pos,
    alpogeBmyGlobalSections_mem_iff_forall_isGenerator,
    alpogeBmySectionIdentities_iff_four_clauses,
    genus_one_obstruction_to_bmyRankEq⟩

/-- **Settled Suite 3 — Unconditional Scheme-Level 5-to-3 `BoundsWith` / `ComputableBounds`
Collapse and Master Top-Level `BogomolovMiyaokaYau.Statement` Equivalence**:
1. For every `2 ≤ C.genus` and every prime `l` with `alpogeBmyNu C l ≠ 0`,
   `0 ≤ alpogeBmyTau C l ≤ 2 * C.genus - 2` and
   `alpogeBmyTau C l ≤ ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat : ℝ)`
   without assuming `NodeIdentities`;
2. For all `2 ≤ g`, `d : ℕ`, `0 ≤ ε`, and `A : ℝ`, `AlpogeBmyBoundsWith g d ε A` (5 clauses) is
   unconditionally equivalent (`↔`) to the 3-clause `AlpogeBmyBoundsTauOnly g d ε A`, and
   `AlpogeBmyComputableBounds ↔ AlpogeBmyComputableTauBounds`;
3. `AlpogeBmyStatement ↔ AlpogeBmyStatementReduced` combines all three unconditional scheme-level
   simplifications without weakening (`↔`). -/
@[open_question, search_keys "BogomolovMiyaokaYau" "BoundsWith" "ComputableBounds" "NodeIdentities" "Alpoge"]
def SchemeLevelBmyBoundsAndStatementCollapse : Prop :=
  (∀ {g d : ℕ} {ε A : ℝ}, 2 ≤ g → 0 ≤ ε →
      (AlpogeBmyBoundsWith g d ε A ↔ AlpogeBmyBoundsTauOnly g d ε A)) ∧
  (AlpogeBmyComputableBounds ↔ AlpogeBmyComputableTauBounds) ∧
  (AlpogeBmyNodeIdentities ↔ AlpogeBmyNodeIdentitiesReduced) ∧
  (AlpogeBmyStatement ↔ AlpogeBmyStatementReduced)

/-- Proof settling `SchemeLevelBmyBoundsAndStatementCollapse`. -/
theorem schemeLevelBmyBoundsAndStatementCollapse_holds :
    SchemeLevelBmyBoundsAndStatementCollapse := by
  exact ⟨fun hg hε => alpogeBmyBoundsWith_iff_three_clauses hg hε,
    alpogeBmyComputableBounds_iff_tauOnly,
    alpogeBmyNodeIdentities_iff_without_pos,
    alpogeBmyStatement_iff_reduced⟩

/-- **Open Reduced Frontier Target — Simplified Scheme-Theoretic Bogomolov–Miyaoka–Yau /
Parshin–Zhang Conjecture (`AlpogeBmyStatementReduced`)**:
unconditionally equivalent to Levent Alpöge's seven-clause `BogomolovMiyaokaYau.Statement` via
`alpogeBmyStatement_iff_reduced`, with the two redundant Parshin `nu`-clauses eliminated from
`ComputableBounds`, Clause 2 and forward Clause 3 eliminated from `SectionIdentities`, and `0 < m`
eliminated from `NodeIdentities`. -/
@[open_question, search_keys "BogomolovMiyaokaYau" "ComputableTauBounds" "SectionIdentitiesReduced" "DegreeIdentities" "Alpoge"]
def AlpogeBmyReducedConjecture : Prop :=
  AlpogeBmyStatementReduced

end TruthMines.BmyDualisingNodalChartsAndBoundsCollapse
