import TruthMines.Frontier
import TruthMines.ZilberPinkHeightsAndShimuraBarriers.CartanObstructionsAndCompactModels
import TruthMines.ZilberPinkHeightsAndShimuraBarriers.HeightToConjectureAndMixedUnipotent

/-!
# Named Questions and Frontier for Zilber–Pink Heights and Shimura Domains

This module registers the verbatim open statements of Levent Alpöge's December 7, 2026 Lean 4
problems `ZilberPinkHeights.lean` and `ZilberPinkConjecture.lean`, together with the formally
verified Cartan Killing-kernel obstructions, complete `n ≤ 2` and arbitrary-dimension compact
Lie-lattice settlements (with an explicit non-abelian 3D `so(3, ℤ)` witness), cross-file Pure
Shimura structural discharges from `ModelHeights`, and Mixed Shimura 3-step unipotent
weight-grading and Clause-2 hull dichotomy theorems.

## Open frontier questions
* `AlpogeZilberPinkHeightsConjecture`: verbatim `Statement` of `ZilberPinkHeights.lean`
  (`PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧
    MixedShimuraBounds.Models.Heights`).
* `AlpogeZilberPinkShimuraConjecture`: verbatim `Statement` of `ZilberPinkConjecture.lean`
  (`PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧
    MixedShimuraBounds.EffectiveBound`).
* `AlpogePureShimuraScaleSProjectiveModelQuestion`: existence of a scale-`s` projective model on
  `Γ ⊓ congruenceSubgroup L J₀ M` across `ForAllData`, bridging `AnyModelBounds` to
  `ModelHeights`.

## Settled questions
* `PureShimuraCartanObstructionAndDimLeTwoSettlement`: Cartan Killing-kernel obstruction
  (`∃ z ≠ 0, killingMatrix L ℝ *ᵥ z = 0 → periodPoints L = ∅`), unconditional emptiness of
  `periodPoints L` for all `L : LieLattice 1` and `L : LieLattice 2`, and complete unconditional
  settlement of `ModelHeights`, `PureShimura.ZilberPink`, and `PureShimuraBounds.EffectiveBound`
  for all `n ≤ 2`.
* `PureShimuraCompactCollapseAndModelHeightsSettlement`: arbitrary-dimension compact Lie-lattice
  collapse (`(-killingMatrix L ℝ).PosDef → periodPoints L = {0}`), explicit 3D non-abelian
  `so(3, ℤ)` witness `so3LieLattice`, and unconditional settlement of `ModelHeights`,
  `PureShimura.ZilberPink`, and `PureShimuraBounds.EffectiveBound` on all compact Lie lattices.
* `PureShimuraModelHeightsThreeClauseReduction`: unconditional discharge from `ModelHeights` of
  Clause 4 of `PureShimura.WellDefined` (`∃ S, IsLeast {S | Special S ∧ W ⊆ S} S`) and `OptFinite`
  for all arithmetic `(n, L, J₀, Γ)`, deduction of `AtypFinite` under `BddAbove (chains ...)`
  alone, and exact collapse of `PureShimura.ZilberPink` under `ModelHeights` to Clauses 1–3 of
  `WellDefined`.
* `MixedShimuraUnipotentGradingAndHullDichotomy`: 3-step Mixed Shimura weight-grading
  decomposition, `ad(s₁) * ad(s₂) = 0` on `gradedPart 2`, `ad(v)^3 = 0` on `gradedPart 1`,
  unipotent Lie-automorphism conjugation, `Equivalence (OrbitEquivalent D Γ)`, invariance of
  `hermitianDomain D μ₀`, frame transport, and the exact iff dichotomy for Clause 2
  (`∀ W, Closed W → hull (OrbitEquivalent D Γ) W = W`) of `OptimalSubvarieties.ZilberPinkHolds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ZilberPinkHeightsAndShimuraBarriers

open Matrix PureShimura PureShimuraBounds OptimalSubvarieties MixedShimura

/-! ## Open frontier questions -/

/-- **Alpöge's Zilber–Pink Heights Conjecture (`ZilberPinkHeights.lean`):**
Does the verbatim 3-part statement `ModelHeights ∧ AnyModelBounds ∧ MixedShimuraBounds.Models.Heights`
hold for all Pure and Mixed Shimura varieties with Ackermann / iterated-tower projective-model and
optimal-subvariety height bounds? -/
@[open_question, search_keys "Zilber-Pink conjecture" "ZilberPinkHeights" "PureShimuraBounds" "MixedShimuraBounds" "optimal subvarieties height bounds"]
def AlpogeZilberPinkHeightsConjecture : Prop :=
  ZilberPinkHeightsStatement

/-- **Alpöge's Qualitative & Effective Zilber–Pink Conjecture (`ZilberPinkConjecture.lean`):**
Does the verbatim 4-part statement `PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧
PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound` hold across all Pure and Mixed
Shimura data? -/
@[open_question, search_keys "Zilber-Pink conjecture" "ZilberPinkConjecture" "Shimura varieties" "atypical intersections" "Habegger Pila"]
def AlpogeZilberPinkShimuraConjecture : Prop :=
  ZilberPinkConjectureStatement

/-- **Scale-`s` Pure Shimura Projective Model Existence Question:**
Does every Pure Shimura datum `(n, L, J₀, M, s, Γ)` satisfying `ForAllData` and `Index L J₀ Γ s`
admit a projective Baily–Borel model `(r, θ, ζ)` on `Γ ⊓ congruenceSubgroup L J₀ M` of complexity
at most `s` (the exact input hypothesis of `PureShimuraBounds.AnyModelBounds`)? -/
@[open_question, search_keys "Baily-Borel compactification" "projective model" "Shimura variety" "ZilberPinkHeights" "automorphic forms"]
def AlpogePureShimuraScaleSProjectiveModelQuestion : Prop :=
  ScaleSProjectiveModelExists

/-! ## Settled questions -/

/-- **Cartan Killing-Kernel Obstruction and Complete `n ≤ 2` Pure Shimura Settlement:**
Every nontrivial real Killing kernel vector forces `periodPoints L = ∅`; every 1-dimensional and
2-dimensional integral Lie lattice unconditionally has `periodPoints L = ∅`; and `ModelHeights`,
`PureShimura.ZilberPink`, and `PureShimuraBounds.EffectiveBound` all hold unconditionally for every
dimension `n ≤ 2`. -/
@[open_question, search_keys "Zilber-Pink conjecture" "Cartan criterion" "Killing form" "Shimura period domain" "low-dimensional Lie lattice"]
def PureShimuraCartanObstructionAndDimLeTwoSettlement : Prop :=
  (∀ (n : ℕ) (L : LieLattice n),
    (∃ z : Fin n → ℝ, z ≠ 0 ∧ killingMatrix L ℝ *ᵥ z = 0) → periodPoints L = ∅) ∧
  (∀ L : LieLattice 1, periodPoints L = ∅) ∧
  (∀ L : LieLattice 2, periodPoints L = ∅) ∧
  ((∀ (n : ℕ), n ≤ 2 → ∀ (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ),
      J₀ ∈ periodPoints L → Small L s → 0 < M → 3 ∣ M → M ≤ s →
        ∀ Γ, Index L J₀ Γ s →
          ∃ (r : ℕ) (θ : Fin r → PureShimura.FrameMatrix L J₀ → ℂ), ∃ ζ,
            ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
            ModelBound L J₀ θ Γ ζ
              (towerBound n (ackermannBound (ackermannBound s)))
              (ackermannBound (ackermannBound s)) ∧
            OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)) ∧
    (∀ (n : ℕ), n ≤ 2 → ∀ (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ periodPoints L → PureShimura.Arithmetic L J₀ Γ →
        WellDefined L J₀ Γ ∧
        (∀ V, PureShimura.Subvariety L J₀ Γ V → {W | PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        PureShimura.AtypFinite L J₀ Γ) ∧
    (∀ (n : ℕ), n ≤ 2 →
      ∀ (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
        J₀ ∈ periodPoints L → Small L s → Index L J₀ Γ s →
          PureShimuraBounds.OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)))

/-- Unconditional proof of `PureShimuraCartanObstructionAndDimLeTwoSettlement`. -/
theorem pureShimuraCartanObstructionAndDimLeTwoSettlement_proved :
    PureShimuraCartanObstructionAndDimLeTwoSettlement :=
  ⟨fun _ L hker => periodPoints_empty_of_killingMatrix_ker L hker,
    periodPoints_fin_one_empty,
    periodPoints_fin_two_empty,
    pureShimura_settled_le_dim_two⟩

/-- **Arbitrary-Dimension Compact Lie-Lattice Collapse and Explicit Model Settlement:**
Whenever `(-killingMatrix L ℝ).PosDef` holds, `periodPoints L = {0}`, the explicit 3D non-abelian
cross-product Lie lattice `so3LieLattice` satisfies `(-killingMatrix so3LieLattice ℝ).PosDef`, and
every compact integral Lie lattice in every dimension `n` unconditionally satisfies `ModelHeights`,
`PureShimura.ZilberPink`, and `PureShimuraBounds.OptimalBound`. -/
@[open_question, search_keys "Zilber-Pink conjecture" "compact Lie algebra" "Killing form negative definite" "Baily-Borel projective model" "ZilberPinkHeights"]
def PureShimuraCompactCollapseAndModelHeightsSettlement : Prop :=
  (∀ (n : ℕ) (L : LieLattice n), (-killingMatrix L ℝ).PosDef → periodPoints L = {0}) ∧
  ((-killingMatrix so3LieLattice ℝ).PosDef ∧ periodPoints so3LieLattice = {0}) ∧
  (∀ (n : ℕ) (L : LieLattice n), (-killingMatrix L ℝ).PosDef →
    ∀ (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ periodPoints L →
      ∀ (Γ : Subgroup (GL (Fin n) ℤ)),
        (∃ (r : ℕ) (θ : Fin r → PureShimura.FrameMatrix L J₀ → ℂ), ∃ ζ,
          ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
          ModelBound L J₀ θ Γ ζ
            (towerBound n (ackermannBound (ackermannBound s)))
            (ackermannBound (ackermannBound s)) ∧
          OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)) ∧
        (WellDefined L J₀ Γ ∧
          (∀ V, PureShimura.Subvariety L J₀ Γ V → {W | PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
          PureShimura.AtypFinite L J₀ Γ) ∧
        PureShimuraBounds.OptimalBound L J₀ Γ (fun δ => ack 22 (δ + s + 1)))

/-- Unconditional proof of `PureShimuraCompactCollapseAndModelHeightsSettlement`. -/
theorem pureShimuraCompactCollapseAndModelHeightsSettlement_proved :
    PureShimuraCompactCollapseAndModelHeightsSettlement := by
  refine ⟨fun _ L hK => periodPoints_eq_singleton_zero_of_neg_killing_posDef L hK,
    ⟨neg_killingMatrix_so3LieLattice_posDef, periodPoints_so3LieLattice⟩, ?_⟩
  intro n L hK J₀ M s hJ₀ Γ
  exact ⟨pureShimura_modelHeights_of_neg_killing_posDef L hK J₀ M s hJ₀ Γ,
    pureShimura_zilberPink_of_neg_killing_posDef L hK J₀ Γ hJ₀,
    pureShimura_optimalBound_of_neg_killing_posDef L hK J₀ Γ hJ₀
      (fun δ => ack 22 (δ + s + 1)) (fun δ => Nat.succ_le_of_lt (ack_pos 22 (δ + s + 1)))⟩

/-- **Cross-File Structural Discharge from `PureShimuraBounds.ModelHeights`:**
`ZilberPinkHeights.PureShimuraBounds.ModelHeights` unconditionally discharges Clause 4 of
`PureShimura.WellDefined` (`∃ S, IsLeast {S | Special S ∧ W ⊆ S} S`) and `OptFinite` for all
arithmetic `(n, L, J₀, Γ)`, deduces `AtypFinite` from `BddAbove (chains ...)` alone (Clause 3 only,
without Clauses 1 or 2), and collapses `PureShimura.ZilberPink` under `ModelHeights` strictly to
Clauses 1–3 of `WellDefined`. -/
@[open_question, search_keys "Zilber-Pink conjecture" "ModelHeights" "optimal subvarieties" "atypical intersections" "Habegger Pila"]
def PureShimuraModelHeightsThreeClauseReduction : Prop :=
  ModelHeights →
    (∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ periodPoints L → PureShimura.Arithmetic L J₀ Γ →
        (∀ W, PureShimura.Subvariety L J₀ Γ W →
          ∃ S, IsLeast {S | PureShimura.Special L J₀ Γ S ∧ W ⊆ S} S) ∧
        (∀ V, PureShimura.Subvariety L J₀ Γ V → {W | PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        (BddAbove (PureShimura.chains L J₀ Γ (PureShimura.hermitianDomain L J₀)) →
          PureShimura.AtypFinite L J₀ Γ)) ∧
    (PureShimura.ZilberPink ↔
      ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
        J₀ ∈ periodPoints L → PureShimura.Arithmetic L J₀ Γ →
          (∀ J ∈ PureShimura.hermitianDomain L J₀,
            PureShimura.Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}) ∧
          (∀ S, PureShimura.Special L J₀ Γ S → PureShimura.Subvariety L J₀ Γ S) ∧
          IsGreatest (PureShimura.chains L J₀ Γ (PureShimura.hermitianDomain L J₀))
            (PureShimura.complexDimension L J₀))

/-- Unconditional proof of `PureShimuraModelHeightsThreeClauseReduction`. -/
theorem pureShimuraModelHeightsThreeClauseReduction_proved :
    PureShimuraModelHeightsThreeClauseReduction :=
  modelHeights_reduces_pureShimura_zilberPink_to_three_base_clauses

/-- **Mixed Shimura 3-Step Unipotent Weight-Grading and Clause-2 Hull Dichotomy Theorem:**
Every Mixed Shimura datum `D : MixedShimura.Datum n` decomposes `Fin n → ℂ` into
`gradedPart 0 ⊕ gradedPart 1 ⊕ gradedPart 2` with `gradedPart k = {0}` for all `k ≥ 3`, satisfies
`ad(s₁) * ad(s₂) = 0` on `gradedPart 2`, `ad(v)^3 = 0` on `gradedPart 1`, and
`(1 + ad(s)) * ad(x) * (1 - ad(s)) = ad((1 + ad(s)) *ᵥ x)`; under `MixedShimura.Arithmetic D μ₀ Γ`,
`OrbitEquivalent D Γ` is an equivalence relation preserving `hermitianDomain D μ₀` and transporting
frames; and Clause 2 (`∀ W, Closed W → hull (OrbitEquivalent D Γ) W = W`) of
`OptimalSubvarieties.ZilberPinkHolds` holds if and only if every distinct `OrbitEquivalent D Γ`
pair in `hermitianDomain D μ₀` admits Mixed Shimura frames. -/
@[open_question, search_keys "Mixed Shimura varieties" "Zilber-Pink conjecture" "weight filtration" "unipotent radical" "Pink conjecture"]
def MixedShimuraUnipotentGradingAndHullDichotomy : Prop :=
  (∀ (n : ℕ) (D : Datum n),
    (∀ x : Fin n → ℂ,
      weightProj0 D ℂ x ∈ gradedPart D.L D.w ℂ 0 ∧
      weightProj1 D ℂ x ∈ gradedPart D.L D.w ℂ 1 ∧
      weightProj2 D ℂ x ∈ gradedPart D.L D.w ℂ 2 ∧
      x = weightProj0 D ℂ x + weightProj1 D ℂ x + weightProj2 D ℂ x) ∧
    (∀ {k : ℕ}, 3 ≤ k → ∀ {x : Fin n → ℂ}, x ∈ gradedPart D.L D.w ℂ k → x = 0) ∧
    (∀ {s₁ s₂ : Fin n → ℂ},
      s₁ ∈ gradedPart D.L D.w ℂ 2 → s₂ ∈ gradedPart D.L D.w ℂ 2 →
        adjointMatrix D.L ℂ s₁ * adjointMatrix D.L ℂ s₂ = 0) ∧
    (∀ {v : Fin n → ℂ}, v ∈ gradedPart D.L D.w ℂ 1 → adjointMatrix D.L ℂ v ^ 3 = 0) ∧
    (∀ {s : Fin n → ℂ}, s ∈ gradedPart D.L D.w ℂ 2 → ∀ x : Fin n → ℂ,
      (1 + adjointMatrix D.L ℂ s) * adjointMatrix D.L ℂ x * (1 - adjointMatrix D.L ℂ s) =
        adjointMatrix D.L ℂ ((1 + adjointMatrix D.L ℂ s) *ᵥ x))) ∧
  (∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
    MixedShimura.Arithmetic D μ₀ Γ →
      Equivalence (OrbitEquivalent D Γ) ∧
      (∀ {μ μ' : Fin n → ℂ}, μ ∈ MixedShimura.hermitianDomain D μ₀ →
        OrbitEquivalent D Γ μ μ' → μ' ∈ MixedShimura.hermitianDomain D μ₀) ∧
      (∀ {μ μ' : Fin n → ℂ}, OrbitEquivalent D Γ μ μ' →
        ((∃ B, MixedShimura.IsFrame D μ₀ μ B) ↔ (∃ B', MixedShimura.IsFrame D μ₀ μ' B'))) ∧
      ((∀ W, OptimalSubvarieties.Closed
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W →
        OptimalSubvarieties.hull (OrbitEquivalent D Γ) W = W) ↔
       (∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀,
        ∀ μ₂ ∈ MixedShimura.hermitianDomain D μ₀,
          OrbitEquivalent D Γ μ₁ μ₂ → μ₁ ≠ μ₂ →
            ∃ B, MixedShimura.IsFrame D μ₀ μ₁ B)))

/-- Unconditional proof of `MixedShimuraUnipotentGradingAndHullDichotomy`. -/
theorem mixedShimuraUnipotentGradingAndHullDichotomy_proved :
    MixedShimuraUnipotentGradingAndHullDichotomy := by
  refine ⟨fun _ D => ⟨mixed_weight_decomposition D ℂ,
    fun hk _ hx => gradedPart_eq_zero_of_three_le D ℂ hk hx,
    fun hs₁ hs₂ => adjointMatrix_mul_eq_zero_of_gradedPart_two D ℂ hs₁ hs₂,
    fun hv => adjointMatrix_pow_three_eq_zero_of_gradedPart_one D ℂ hv,
    fun hs x => unipotent_gradedTwo_conj_adjoint D ℂ hs x⟩, ?_⟩
  intro _ D μ₀ Γ hArith
  exact ⟨orbitEquivalent_equivalence D μ₀ Γ hArith,
    fun hμ horb => hermitianDomain_mem_of_orbitEquivalent D μ₀ Γ hArith hμ horb,
    fun horb => exists_isFrame_iff_of_orbitEquivalent D μ₀ Γ hArith horb,
    mixedShimura_closed_hull_invariance_iff D μ₀ Γ hArith⟩

end TruthMines.ZilberPinkHeightsAndShimuraBarriers
