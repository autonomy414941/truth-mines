import TruthMines.Frontier
import TruthMines.TutteFiveFlowUnitVectors.SixFlowAndModularSeparation

set_option autoImplicit false

/-!
# Settled Spherical Flow Theorems and Open Frontier Questions for Tutte's 5-Flow Programme

Kernel-checked main theorems and open frontier questions on Tutte's `5`-Flow Conjecture (1954),
K. Jain's `S^2` unit-vector flows programme, and Nikolay Ulyanov's `S^2` spherical flow questions
(`arXiv:2603.23328v1`, §4):

* `UlyanovSphereSixFlowObstructionQuestion` (settled, proved): Open Question #1 of Ulyanov
  (`arXiv:2603.23328v1`, §4), asking whether there exists a subset of `S^2` admitting no
  nowhere-zero integer `6`-flow; settled affirmatively via the explicit `238`-point (`119`
  antipodal pairs, `109` zero-sum triples) configuration `X_238 ⊂ S^2(ℝ)` whose encoded
  coefficients and five positive radicands lie in `ℤ[√2, √3] ⊂ K = ℚ(√2, √3)` and whose point
  coordinates lie in the real extension `K(√β_1, ..., √β_5) ⊂ ℝ` obtained by adjoining their
  square roots.
* `UlyanovSphereModularIntegerSixFlowEquivalenceQuestion` (settled, refuted): Open Question #4 of
  Ulyanov (`arXiv:2603.23328v1`, §4) at `k = 6`, asking whether nowhere-zero modular `ℤ/kℤ`-flows
  and nowhere-zero integer `k`-flows agree on finite antipodally symmetric subsets of `S^2` (as
  Tutte proved for all finite graphs in 1954); refuted via `X_238`, which admits a nowhere-zero
  `ℤ/6ℤ`-flow and a sharp nowhere-zero integer `7`-flow, yet no nowhere-zero integer `6`-flow.
* `SphericalFlowPullbackAndDyadicBalanceTheorem` (settled, proved): packages Jain's cubic
  unit-sphere pullback reduction (`HasSubsetUnitSphereFlow G X → HasSubsetSphereIntFlow X k →
  HasNowhereZeroIntFlow G k`), universal zero-measurability dyadic latitude sign-balance lower
  bounds `2^m - (k - 1) ≤ k * card` on `z = 1 / 2^m`, necessity of bridgelessness for group and
  `S^2` flows, and global impossibility `¬ HasGlobalSphereIntFlow k` for all `k ≤ 6`.
* `TutteFiveFlowConjecture` (open): Tutte's `5`-Flow Conjecture (1954) for finite bridgeless
  oriented graphs.
* `JainCubicUnitSphereFlowConjecture` (open): Jain's `S^2` unit-vector flow conjecture for finite
  bridgeless loopless cubic oriented graphs.
* `GlobalSphereSevenIntFlowQuestion` (open): whether the unit sphere `S^2` globally admits a
  nowhere-zero integer `7`-flow (`HasGlobalSphereIntFlow 7`), sharpening the spherical integer-flow
  threshold after ruling out all `k ≤ 6`.
-/

namespace TruthMines.TutteFiveFlowUnitVectors

/-- **Theorem A — Resolution of Ulyanov's Open Question #1 (`arXiv:2603.23328v1`, §4)**:
there exists a finite, antipodally symmetric subset `X ⊂ S^2` (`|X| = 238`) that admits no
nowhere-zero integer `6`-flow. -/
@[open_question, search_keys "unit vector flows" "nowhere-zero 6-flow" "Ulyanov"
  "2603.23328" "Jain conjecture" "subset of S^2"]
def UlyanovSphereSixFlowObstructionQuestion : Prop :=
  ∃ X : Set (Fin 3 → ℝ),
    X.Finite ∧
    (∀ x ∈ X, OnUnitSphere x) ∧
    (∀ x ∈ X, -x ∈ X) ∧
    ¬ HasSubsetSphereIntFlow X 6

theorem ulyanovSphereSixFlowObstructionQuestion_proved :
    UlyanovSphereSixFlowObstructionQuestion :=
  exists_finite_sphereSubset_no_six_flow

/-- **Theorem B — Refutation of Modular/Integer `6`-Flow Equivalence on `S^2` (Ulyanov
`arXiv:2603.23328v1`, §4 Open Question #4)**:
tests whether every finite, antipodally symmetric subset `X ⊂ S^2` admitting a nowhere-zero
modular `ℤ/6ℤ`-flow also admits a nowhere-zero integer `6`-flow (the spherical analogue of Tutte's
1954 graph flow equivalence). Refuted by `X_238 ⊂ S^2`. -/
@[open_question, search_keys "modular k-flow" "nowhere-zero k-flow" "unit vector flows"
  "Ulyanov" "2603.23328" "ZMod 6"]
def UlyanovSphereModularIntegerSixFlowEquivalenceQuestion : Prop :=
  ∀ X : Set (Fin 3 → ℝ),
    X.Finite →
    (∀ x ∈ X, OnUnitSphere x) →
    (∀ x ∈ X, -x ∈ X) →
    HasSubsetSphereModFlow X 6 →
    HasSubsetSphereIntFlow X 6

theorem not_ulyanovSphereModularIntegerSixFlowEquivalenceQuestion :
    ¬ UlyanovSphereModularIntegerSixFlowEquivalenceQuestion := by
  intro hall
  rcases exists_finite_sphereSubset_modFlow_six_without_intFlow_six with
    ⟨X, hfin, hsphere, hneg, hmod6, hnot6, _⟩
  exact hnot6 (hall X hfin hsphere hneg hmod6)

/-- **Theorem C — Jain's Cubic `S^2` Pullback Reduction, Universal Dyadic Sign-Balance Law, and
Sharp `(Mod 6, ¬ Int 6, Int 7)` Threshold on `X_238`**:
1. Every finite loopless cubic graph with an `X`-valued unit-sphere flow (`X = -X`) inherits a
   nowhere-zero integer `k`-flow from any integer `k`-flow on `X`.
2. Every global nowhere-zero integer `k`-flow `(q, hq, hb)` on `S^2` (with zero measurability
   hypotheses) satisfies `2^m - (k - 1) ≤ k * card` for both negative and positive values along
   every `2^m`-point dyadic binary tree on latitude `z = 1 / 2^m`.
3. `S^2` admits no global nowhere-zero integer `k`-flow for any `k ≤ 6`, while `X_238` satisfies
   `HasSubsetSphereModFlow configSphereSet 6 ∧ ¬ HasSubsetSphereIntFlow configSphereSet 6 ∧
   HasSubsetSphereIntFlow configSphereSet 7`. -/
@[open_question, search_keys "Tutte 5-flow conjecture" "unit vector flows"
  "dyadic latitude" "nowhere-zero 7-flow" "Ulyanov 2603.23328"]
def SphericalFlowPullbackAndDyadicBalanceTheorem : Prop :=
  (∀ (n m : ℕ) (G : OrientedGraph (Fin n) (Fin m)) (X : Set (Fin 3 → ℝ)) (k : ℕ),
    IsLooplessCubic G → (∀ x ∈ X, -x ∈ X) →
    HasSubsetUnitSphereFlow G X → HasSubsetSphereIntFlow X k →
    HasNowhereZeroIntFlow G k) ∧
  (∀ (q : (Fin 3 → ℝ) → ℤ) (k m : ℕ) (φ : ℝ),
    IsGlobalSphereFlowMap q →
    (∀ x : Fin 3 → ℝ, OnUnitSphere x → |q x| < (k : ℤ)) →
    let g : ℕ → ℤ := fun r => q (latPoint (1 / (2 : ℝ) ^ m) (dyadicTreeLon m 1 φ r))
    let S := Finset.range (2 ^ m)
    (2 ^ m : ℤ) - ((k : ℤ) - 1) ≤ (k : ℤ) * ((S.filter (fun r => g r < 0)).card : ℤ) ∧
    (2 ^ m : ℤ) - ((k : ℤ) - 1) ≤ (k : ℤ) * ((S.filter (fun r => 0 < g r)).card : ℤ)) ∧
  ((∀ k : ℕ, k ≤ 6 → ¬ HasGlobalSphereIntFlow k) ∧
    HasSubsetSphereModFlow configSphereSet 6 ∧
    ¬ HasSubsetSphereIntFlow configSphereSet 6 ∧
    HasSubsetSphereIntFlow configSphereSet 7)

theorem sphericalFlowPullbackAndDyadicBalanceTheorem_proved :
    SphericalFlowPullbackAndDyadicBalanceTheorem :=
  ⟨fun _ _ _ _ _ hcub hneg hφ hq =>
    hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow hcub hneg hφ hq,
   fun _ _ m φ hq hb => dyadic_latitude_sign_balance_bounds hq hb m φ,
   ⟨fun _ hk => not_hasGlobalSphereIntFlow_of_le_six hk,
    hasSubsetSphereModFlow_six_configSphereSet,
    not_hasSubsetSphereIntFlow_six_configSphereSet,
    hasSubsetSphereIntFlow_seven_configSphereSet⟩⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — Tutte's `5`-Flow Conjecture (Tutte 1954)**:
every finite bridgeless oriented graph admits a nowhere-zero integer `5`-flow. -/
@[open_question, search_keys "Tutte's 5-flow conjecture" "Tutte 5-flow"
  "nowhere-zero 5-flow" "Seymour 6-flow"]
def TutteFiveFlowConjecture : Prop :=
  ∀ (n m : ℕ) (G : OrientedGraph (Fin n) (Fin m)),
    IsBridgeless G → HasNowhereZeroIntFlow G 5

/-- **Open Frontier — Jain's Cubic `S^2` Unit-Vector Flow Conjecture**:
every finite bridgeless loopless cubic oriented graph admits a unit-sphere vector flow in `S^2`. -/
@[open_question, search_keys "Jain's unit vector flows conjecture" "unit vector flows"
  "cubic graph" "S^2 flow" "2603.23328"]
def JainCubicUnitSphereFlowConjecture : Prop :=
  ∀ (n m : ℕ) (G : OrientedGraph (Fin n) (Fin m)),
    IsBridgeless G → IsLooplessCubic G → HasUnitSphereFlow G

/-- **Open Frontier — Existence of a Global Nowhere-Zero Integer `7`-Flow on `S^2`**:
does the unit sphere `S^2` admit a global nowhere-zero integer `7`-flow coloring (`q(x) ∈
{±1, ..., ±6}`), now that all `k ≤ 6` are ruled out by `not_hasGlobalSphereIntFlow_of_le_six`
while `X_238` admits `k = 7`? -/
@[open_question, search_keys "unit vector flows" "nowhere-zero 7-flow"
  "S^2 nowhere-zero flow" "Ulyanov 2603.23328"]
def GlobalSphereSevenIntFlowQuestion : Prop :=
  HasGlobalSphereIntFlow 7

end TruthMines.TutteFiveFlowUnitVectors
