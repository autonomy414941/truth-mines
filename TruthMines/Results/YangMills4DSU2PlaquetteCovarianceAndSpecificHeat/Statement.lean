module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson

/-!
# Result Statement: All-Coupling Sharp-Order Specific-Heat Floor, Two-Sided Internal-Energy Sandwich, and Full-Rank `6|Λ|` Plaquette Covariance Positivity in 4D `SU(2)` Wilson Lattice Yang–Mills Theory

States three linked, finite-volume-uniform all-coupling (`β ≥ 0`) thermodynamic and fluctuation
theorems (`Claim.allCouplingPlaquetteCovarianceAndSpecificHeatSU2`) directly on the native 4D
periodic `SU(2)` Wilson partition function `partitionFunction 2 L β` and Gibbs probability measure
`wilsonMeasure 2 L β` on `(ℤ / L₀ ℤ) × (ℤ / L₁ ℤ) × (ℤ / L₂ ℤ) × (ℤ / L₃ ℤ)`:

1. **All-Coupling Partition-Function Free-Energy Floor, Elementary-Plaquette Griffiths I Bessel
   Domination, and Sharp-Order Two-Sided Internal-Energy Sandwich (`∀ μ, 2 ≤ L μ`, `β ≥ 0`)**:
   `(wilsonCharacterCoeff 0 β) ^ |Plaquette4D L| ≤ partitionFunction 2 L β`,
   `wilsonNormalizedCoeff 1 β ≤ ∫ U, ½ Re Tr(U_p) ∂μ_{L,β}` for every oriented plaquette `p`, and
   `|Plaquette4D L| / (1 + 4 β) ≤ ∫ U, wilsonAction 1 U ∂μ_{L,β} ≤
     (1 - wilsonNormalizedCoeff 1 β) * |Plaquette4D L|`
   (attaining exact equality on both sides at `β = 0` and pinching the internal energy at sharp
   `Θ(|Λ| / (1 + β))` order across all `β ≥ 0`, uniformly in `L`).
2. **Pointwise All-Coupling Sharp-Order `Θ(|Λ| / (1 + β)²)` Specific-Heat / Action-Variance Floor
   with Zero Exceptional Coupling Set (`∀ μ, 4 ≤ L μ ∧ Even (L μ)`, `β ≥ 0`)**:
   `max (54 |Λ| (4 + 12 β) / ((4 + 6 β)² (3 + 12 β)²))
        (108 |Λ| (wilsonNormalizedCoeff 1 β)² / ((4 + 6 β) (3 + 12 β)))
      ≤ Var_{μ_{L,β}}(wilsonAction 1)`
   together with the closed-form rational envelope
   `(3 / 20) * |Λ| / (1 + β)² ≤ Var_{μ_{L,β}}(wilsonAction 1)` (attaining the exact Haar variance
   `(3 / 2) |Λ|` at `β = 0` and sharp weak-coupling scaling `(3 / 2) |Λ| β⁻²` as `β → ∞`, within a
   factor of `3` of the `(9 / 2) |Λ| β⁻²` perturbative Gaussian equipartition limit).
3. **All-Coupling Full-Rank `6|Λ| × 6|Λ|` Plaquette Covariance Operator Positivity — Elimination of
   All `4|Λ|` Bianchi Null Modes (`∀ μ, 4 ≤ L μ ∧ Even (L μ)`, `β ≥ 0`)**:
   For every real coefficient vector `c : Plaquette4D L → ℝ`,
   `(9 (4 + 12 β) / ((4 + 6 β)² (3 + 12 β)²)) * ∑_p c_p² ≤
     Var_{μ_{L,β}}(∑_p c_p * ½ Re Tr(U_p))`
   (attaining the exact Haar eigenvalue `1 / 4` at `β = 0` and proving strict positive-definiteness
   of the full `6|Λ| × 6|Λ|` plaquette trace covariance matrix at every finite coupling `β ≥ 0`).

## Mathematical Scope and Literature Context
- **Elementary-plaquette Griffiths I positivity vs. non-Abelian loop Griffiths disproofs**:
  For general simple Wilson loops in 4D non-Abelian lattice gauge theory, Griffiths' first and
  second correlation inequalities fail: **L. Eriksson** (`ARR-2026-1F8QB3DZFZ8HEVF9`, Dec 2026)
  disproved Griffiths I and II in 4D `SU(2)` using a 32-link simple closed loop, and
  `TruthMines.Results.YangMills4DSU3Griffiths` (PR `#800`) formalized a 62-link simple closed loop
  counterexample in 4D `SU(3)`. Clause 1 establishes the positive counterpart for every elementary
  plaquette across all `β ≥ 0` and `L_μ ≥ 2`, dominating the interacting 4D `SU(2)` plaquette
  expectation below by the exact single-plaquette Bessel ratio `wilsonNormalizedCoeff 1 β =
  I₂(β) / I₁(β)` and combining it with the global `SU(2)` Dyson–Schwinger force bound to obtain an
  explicit all-coupling `Θ(|Λ| / (1 + β))` two-sided internal-energy sandwich (extending the
  asymptotic weak-coupling leading free-energy analyses of **S. Chatterjee**, *J. Funct. Anal.*
  **271** (2016), 2944–3005, `arXiv:1602.01222`, and *Commun. Math. Phys.* **377** (2020),
  307–340, `arXiv:1811.09770` §1.2, and complementing numerical bootstrap positivity bounds in
  **Z. Li and S. Zhou**, *JHEP* **08** (2024) 154, `arXiv:2404.17071`, and **V. Kazakov and
  Z. Zheng**, `arXiv:2404.16925`).
- **Elimination of exceptional low-variance coupling sets in 4D `SU(2)` specific heat**:
  In the Nov 2026 4D `SU(2)` two-period partition-zero manuscript (`https://zenodo.org/records/24210329`,
  `doi:10.20944/preprints202611.1282.v3`, Propositions 19.27–19.28), action-variance lower bounds
  derived via free-energy differentiation `Var(S_W(1)) = ∂²_β log Z_{2,L}(β)` leave an uncontrolled
  exceptional set of low-variance couplings `E_L ⊂ [0, ∞)` where `∂_β ⟨S_W(1)⟩_{L,β}` could a priori
  flatten. Clause 2 eliminates any exceptional coupling set pointwise for every `β ≥ 0` and every
  even periodic torus `L_μ ≥ 4` with a uniform `Θ(|Λ| / (1 + β)²)` lower bound.
- **Non-Abelian elimination of `4|Λ|` Bianchi null modes and relation to continuum constructions**:
  Although the `6|Λ|` plaquette holonomies `U_p ∈ SU(2)` obey `4|Λ|` exact 3-cube non-Abelian
  Bianchi identities (cf. multilevel plaquette-space parameterizations, `arXiv:2609.35722` §2.1,
  Sept 2026), Clause 3 proves that the `6|Λ| × 6|Λ|` real-trace covariance matrix `Cov_{μ_{L,β}}(½
  Re Tr U_p, ½ Re Tr U_q)` has trivial kernel at every coupling `β ≥ 0`. These results are strictly
  finite-volume-uniform all-coupling lattice theorems on `(ℤ / L ℤ)⁴`; they do not overlap with the
  subsequential UV continuum Wightman limit formalized in `yang-mills-group/OpenAI-YM-20261028`
  (`PublicView.lean`, Oct 2026; Douglas, Jaffe, Nissim, and Rajasekaran, *Assessment 1*, Nov 2026)
  or with existing repository packages (`WilsonAdjointEdge`, `WilsonElectricTail`,
  `WilsonSlabOverlap`, `YangMills4DStationaryGap`), and no continuum-limit or Clay Millennium
  mass-gap claim is asserted here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Results.YangMills4DSU2PlaquetteCovarianceAndSpecificHeat

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open scoped BigOperators

/-- Normalized fundamental `SU(2)` real plaquette trace
`u(U_p) = (1 / 2) Re Tr(U_p) ∈ [-1, 1]`. -/
def plaquetteHalfTrace {L : Fin 4 → ℕ} (U : GaugeConfig 2 L) (p : Plaquette4D L) : ℝ :=
  (plaquetteHolonomy U p).1.trace.re / 2

/-- Arbitrary real linear combination `∑_{p ∈ Plaquette4D L} c_p · (1 / 2) Re Tr(U_p)` of the
`6 |Site4D L|` elementary plaquette traces on the 4D periodic torus `(ℤ / L ℤ)⁴`. -/
def plaquetteLinearObservable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : Plaquette4D L → ℝ) (U : GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L, c p * plaquetteHalfTrace U p

/-- Variance `Var_{μ_{L,β}}(F) = ∫ (F(U) - ∫ F ∂μ_{L,β})² ∂μ_{L,β}` under the native finite-volume
4D `SU(2)` Wilson Gibbs probability measure `wilsonMeasure 2 L β`. -/
def wilsonVariance2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    (F : GaugeConfig 2 L → ℝ) : ℝ :=
  ∫ U : GaugeConfig 2 L,
    (F U - ∫ V : GaugeConfig 2 L, F V ∂(wilsonMeasure 2 L β)) ^ 2 ∂(wilsonMeasure 2 L β)

/-- **All-Coupling Sharp-Order Specific-Heat Floor, Two-Sided Internal-Energy Sandwich, and
Full-Rank `6|Λ|` Plaquette Covariance Positivity in 4D `SU(2)` Wilson Lattice Yang–Mills Theory**:
1. *(All-coupling free-energy floor, elementary-plaquette Griffiths I Bessel bound, and sharp-order
   two-sided internal-energy sandwich)*:
   For every 4D periodic torus `L` with `∀ μ, 2 ≤ L μ` and every coupling `β ≥ 0`,
   `(wilsonCharacterCoeff 0 β) ^ |Plaquette4D L| ≤ partitionFunction 2 L β`, every oriented
   elementary plaquette `p : Plaquette4D L` satisfies
   `wilsonNormalizedCoeff 1 β ≤ ∫ U, plaquetteHalfTrace U p ∂(wilsonMeasure 2 L β)`, and the
   unnormalized Wilson defect action `wilsonAction 1` satisfies
   `|Plaquette4D L| / (1 + 4 * β) ≤ ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) ≤
     (1 - wilsonNormalizedCoeff 1 β) * |Plaquette4D L|`.
2. *(Pointwise all-coupling sharp-order `Θ(|Λ| / (1 + β)²)` specific-heat / action-variance floor
   with zero exceptional coupling set)*:
   For every even 4D periodic torus `L` with `∀ μ, 4 ≤ L μ` and `∀ μ, Even (L μ)` and every
   coupling `β ≥ 0`,
   `(((3 : ℝ) / 20) * |Site4D L|) / (1 + β) ^ 2 ≤
     max ((54 * |Site4D L| * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2))
         ((108 * |Site4D L| * (wilsonNormalizedCoeff 1 β) ^ 2) / ((4 + 6 * β) * (3 + 12 * β))) ≤
     wilsonVariance2 L β (wilsonAction 1)`.
3. *(All-coupling full-rank `6|Λ| × 6|Λ|` plaquette covariance operator positivity — zero Bianchi
   null modes)*:
   For every even 4D periodic torus `L` with `∀ μ, 4 ≤ L μ` and `∀ μ, Even (L μ)`, every coupling
   `β ≥ 0`, and every real coefficient vector `c : Plaquette4D L → ℝ`,
   `((9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) * ∑_p (c p) ^ 2 ≤
     wilsonVariance2 L β (plaquetteLinearObservable c)`. -/
def Claim.allCouplingPlaquetteCovarianceAndSpecificHeatSU2 : Prop :=
  (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 2 ≤ L μ) →
    ∀ {β : ℝ}, 0 ≤ β →
      (wilsonCharacterCoeff 0 β) ^ Fintype.card (Plaquette4D L) ≤ partitionFunction 2 L β ∧
      (∀ p : Plaquette4D L,
        wilsonNormalizedCoeff 1 β ≤
          ∫ U : GaugeConfig 2 L, plaquetteHalfTrace U p ∂(wilsonMeasure 2 L β)) ∧
      (Fintype.card (Plaquette4D L) : ℝ) / (1 + 4 * β) ≤
        ∫ U : GaugeConfig 2 L, wilsonAction 1 U ∂(wilsonMeasure 2 L β) ∧
      ∫ U : GaugeConfig 2 L, wilsonAction 1 U ∂(wilsonMeasure 2 L β) ≤
        (1 - wilsonNormalizedCoeff 1 β) * (Fintype.card (Plaquette4D L) : ℝ)) ∧
  (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 4 ≤ L μ) →
    (∀ μ : Fin 4, Even (L μ)) →
    ∀ {β : ℝ}, 0 ≤ β →
      (((3 : ℝ) / 20) * (Fintype.card (Site4D L) : ℝ)) / (1 + β) ^ 2 ≤
        max
          ((54 * (Fintype.card (Site4D L) : ℝ) * (4 + 12 * β)) /
            ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2))
          ((108 * (Fintype.card (Site4D L) : ℝ) * (wilsonNormalizedCoeff 1 β) ^ 2) /
            ((4 + 6 * β) * (3 + 12 * β))) ∧
      max
        ((54 * (Fintype.card (Site4D L) : ℝ) * (4 + 12 * β)) /
          ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2))
        ((108 * (Fintype.card (Site4D L) : ℝ) * (wilsonNormalizedCoeff 1 β) ^ 2) /
          ((4 + 6 * β) * (3 + 12 * β))) ≤
        wilsonVariance2 L β (wilsonAction 1)) ∧
  (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 4 ≤ L μ) →
    (∀ μ : Fin 4, Even (L μ)) →
    ∀ {β : ℝ}, 0 ≤ β →
    ∀ c : Plaquette4D L → ℝ,
      ((9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) *
          (∑ p : Plaquette4D L, (c p) ^ 2) ≤
        wilsonVariance2 L β (plaquetteLinearObservable c))

end TruthMines.Results.YangMills4DSU2PlaquetteCovarianceAndSpecificHeat

end
