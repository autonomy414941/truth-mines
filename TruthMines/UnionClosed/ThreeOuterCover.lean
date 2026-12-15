import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import TruthMines.UnionClosed.AllAtomReduction

/-!
# Three-Outer Union-Cover Layer Inequalities, Pairwise Surplus & Duffus–Sands Potential

This module strengthens the 3-outer-generator union-cover analysis beyond private-element existence
(`three_outer_cover_private_elem_obstruction` in `TwoOuterCover.lean`) and formalizes the exact
non-negativity threshold of the Duffus–Sands exponential potential on non-trivial antimatroids:

1. **General `k`-Generator Outer-Cover Upper-Filter Bound
   (`card_contract_filter_le_avoid_of_outer_cover`)**:
   For *any* subset `U : Finset α` covering `outerContractSupIrreds 𝒜 a`
   (`∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ U`), at most `b = |antimatroidAvoid 𝒜 a|` sets in
   `𝒞 = antimatroidContract 𝒜 a` contain `U`. Specializing to `U = R₁ ∪ R₂ ∪ R₃` yields `N₃ ≤ b`.
2. **Exact 3-Outer Layer Decomposition & Pairwise Surplus Identities
   (`threeOuterHitCount`, `threeOuterLayer`, `card_contract_eq_sum_threeOuterLayers`,
   `sum_filter_threeOuter_eq_weighted_layers`, `pairwise_outer_sum_add_neither_add_avoid_eq`)**:
   Decomposing `𝒞` into `Nᵢ = |{Z ∈ 𝒞 : threeOuterHitCount R₁ R₂ R₃ Z = i}|` (`i = 0, 1, 2, 3`)
   proves `|𝒞| = N₀ + N₁ + N₂ + N₃`, `u_𝒞(R₁) + u_𝒞(R₂) + u_𝒞(R₃) = N₁ + 2 * N₂ + 3 * N₃`, and
   for every pair `(R₁, R₂)` with third candidate `R₃`,
   `u_𝒞(R₁) + u_𝒞(R₂) + n_{¬1,¬2} + b = |𝒜| + n_{1,2,¬3} + N₃`.
3. **Necessary Pairwise / Triple Failure Bounds & Non-Inductive 3-Outer Cover Closure
   (`three_outer_cover_pairwise_only_gt`, `three_outer_cover_layer_two_gt`,
   `exists_supIrred_two_mul_le_of_three_outer_cover_pair_le`,
   `exists_supIrred_two_mul_le_of_three_outer_cover_layer_two_le`,
   `exists_supIrred_two_mul_le_of_three_outer_cover_simple`)**:
   Whenever `R₁, R₂, R₃ ∈ outerContractSupIrreds 𝒜 a` cover `outerContractSupIrreds 𝒜 a`
   (including `(maxOuterContractSupIrreds 𝒜 a).card = 3`):
   - failure of all three outer candidates forces `N₃ ≤ b`,
     `n_{i,j,¬k} > n_{¬i,¬j} + (b - N₃)` for every pair `{i, j}`, and
     `N₂ > 3 * N₀ + N₁ + 3 * (b - N₃)`;
   - conversely, `N₂ ≤ 3 * N₀ + N₁ + 3 * (b - N₃)`—and in particular `N₂ ≤ 3 * N₀ + N₁`, or
     `n_{1,2,¬3} ≤ n_{¬1,¬2} + (b - N₃)` for any pair—unconditionally yields `Q ∈ J(𝒜)` with
     `2 * |↑Q| ≤ |𝒜|` with **zero inductive hypotheses**.
4. **Duffus–Sands Exponential Potential Sufficiency (`duffusSandsPotential`,
   `duffusSandsPotential_eq_zero_of_all_half`,
   `exists_supIrred_two_mul_le_of_duffusSandsPotential_nonneg`)**:
   Formalizes `Ω(𝒜) = ∑_{Q ∈ J(𝒜)} (2^|𝒜| / 2^(2|↑Q|) - 1) ∈ ℚ`, proving `Ω(𝒜) = 0` whenever
   every `Q ∈ J(𝒜)` has exact frequency `1/2` (Boolean lattices) and that for every non-trivial
   finite antimatroid (`2 ≤ 𝒜.card`), `0 ≤ Ω(𝒜)` suffices for `∃ Q ∈ J(𝒜), 2 * |↑Q| ≤ |𝒜|`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section ThreeOuterCoverAndPotential

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- **General Outer-Cover Upper-Filter Bound**:
For any subset `U : Finset α` covering all outer contraction join-irreducibles
(`∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ U`), at most `|antimatroidAvoid 𝒜 a|` sets in
`antimatroidContract 𝒜 a` contain `U`. -/
theorem card_contract_filter_le_avoid_of_outer_cover
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {U : Finset α}
    (hcov : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ U) :
    ((antimatroidContract 𝒜 a).filter (fun Z => U ⊆ Z)).card ≤
      (antimatroidAvoid 𝒜 a).card := by
  have hcov2 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ U ∪ U := by
    intro R hR
    rw [Finset.union_idempotent]
    exact hcov R hR
  have hboth := card_contract_both_le_avoid_of_two_outer_cover ha hcov2
  have heq :
      (antimatroidContract 𝒜 a).filter (fun Z => U ⊆ Z ∧ U ⊆ Z) =
        (antimatroidContract 𝒜 a).filter (fun Z => U ⊆ Z) := by
    ext Z
    simp
  rwa [heq] at hboth

/-- Number of candidates among `(R₁, R₂, R₃)` contained in `Z`. -/
noncomputable def threeOuterHitCount (R₁ R₂ R₃ Z : Finset α) : ℕ :=
  (if R₁ ⊆ Z then 1 else 0) + (if R₂ ⊆ Z then 1 else 0) + (if R₃ ⊆ Z then 1 else 0)

/-- The `i`-th containment layer `Nᵢ = {Z ∈ antimatroidContract 𝒜 a : threeOuterHitCount = i}`. -/
noncomputable def threeOuterLayer (𝒜 : Finset (Finset α)) (a : α) (R₁ R₂ R₃ : Finset α) (i : ℕ) :
    Finset (Finset α) :=
  (antimatroidContract 𝒜 a).filter (fun Z => threeOuterHitCount R₁ R₂ R₃ Z = i)

theorem threeOuterHitCount_le_three (R₁ R₂ R₃ Z : Finset α) :
    threeOuterHitCount R₁ R₂ R₃ Z ≤ 3 := by
  dsimp [threeOuterHitCount]
  split_ifs <;> omega

theorem threeOuterLayer_three_eq_filter_union
    (𝒜 : Finset (Finset α)) (a : α) (R₁ R₂ R₃ : Finset α) :
    threeOuterLayer 𝒜 a R₁ R₂ R₃ 3 =
      (antimatroidContract 𝒜 a).filter (fun Z => R₁ ∪ R₂ ∪ R₃ ⊆ Z) := by
  ext Z
  rw [threeOuterLayer, Finset.mem_filter, Finset.mem_filter, Finset.union_subset_iff,
    Finset.union_subset_iff]
  constructor
  · intro h
    rcases h with ⟨hZ, hcnt⟩
    dsimp [threeOuterHitCount] at hcnt
    refine ⟨hZ, ?_⟩
    split_ifs at hcnt with h1 h2 h3
    · exact ⟨⟨h1, h2⟩, h3⟩
    all_goals omega
  · intro h
    rcases h with ⟨hZ, ⟨h1, h2⟩, h3⟩
    refine ⟨hZ, ?_⟩
    dsimp [threeOuterHitCount]
    simp [h1, h2, h3]

/-- **`N₃ ≤ b` under a 3-Outer Union Cover**:
Whenever `R₁ ∪ R₂ ∪ R₃` covers `outerContractSupIrreds 𝒜 a`, the joint layer `N₃` satisfies
`N₃ ≤ |antimatroidAvoid 𝒜 a|`. -/
theorem card_threeOuterLayer_three_le_avoid
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃) :
    (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card ≤ (antimatroidAvoid 𝒜 a).card := by
  rw [threeOuterLayer_three_eq_filter_union]
  exact card_contract_filter_le_avoid_of_outer_cover ha hcov3

/-- Exact partition of `antimatroidContract 𝒜 a` across the four layers `N₀, N₁, N₂, N₃`. -/
theorem card_contract_eq_sum_threeOuterLayers
    (𝒜 : Finset (Finset α)) (a : α) (R₁ R₂ R₃ : Finset α) :
    (antimatroidContract 𝒜 a).card =
      (threeOuterLayer 𝒜 a R₁ R₂ R₃ 0).card +
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 1).card +
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card +
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card := by
  simp only [threeOuterLayer, card_filter_eq_sum_ite]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl ?_
  intro Z _
  unfold threeOuterHitCount
  by_cases h1 : R₁ ⊆ Z <;> by_cases h2 : R₂ ⊆ Z <;> by_cases h3 : R₃ ⊆ Z <;> simp [h1, h2, h3]

/-- Exact degree-weighted sum identity `u_𝒞(R₁) + u_𝒞(R₂) + u_𝒞(R₃) = N₁ + 2 * N₂ + 3 * N₃`. -/
theorem sum_filter_threeOuter_eq_weighted_layers
    (𝒜 : Finset (Finset α)) (a : α) (R₁ R₂ R₃ : Finset α) :
    ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card +
        ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card +
        ((antimatroidContract 𝒜 a).filter (fun Z => R₃ ⊆ Z)).card =
      (threeOuterLayer 𝒜 a R₁ R₂ R₃ 1).card +
        2 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card +
        3 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card := by
  have h2mul :
      2 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card =
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card + (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card := by
    omega
  have h3mul :
      3 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card =
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card +
          (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card +
          (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card := by
    omega
  rw [h2mul, h3mul]
  simp only [threeOuterLayer, card_filter_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro Z _
  unfold threeOuterHitCount
  by_cases h1 : R₁ ⊆ Z <;> by_cases h2 : R₂ ⊆ Z <;> by_cases h3 : R₃ ⊆ Z <;> simp [h1, h2, h3]

/-- **Pairwise Exact Surplus Identity**:
For any pair `(R₁, R₂)` and third candidate `R₃`,
`u_𝒞(R₁) + u_𝒞(R₂) + n_{¬1,¬2} + |𝒜_ā| = |𝒜| + n_{1,2,¬3} + N₃`. -/
theorem pairwise_outer_sum_add_neither_add_avoid_eq
    (𝒜 : Finset (Finset α)) (a : α) (R₁ R₂ R₃ : Finset α) :
    ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card +
        ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card +
        ((antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card +
        (antimatroidAvoid 𝒜 a).card =
      𝒜.card +
        ((antimatroidContract 𝒜 a).filter
          (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z ∧ ¬ R₃ ⊆ Z)).card +
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card := by
  have hpoint :
      ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card +
          ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card +
          ((antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card =
        (antimatroidContract 𝒜 a).card +
          ((antimatroidContract 𝒜 a).filter
            (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z ∧ ¬ R₃ ⊆ Z)).card +
          (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card := by
    simp only [threeOuterLayer, card_filter_eq_sum_ite]
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro Z _
    unfold threeOuterHitCount
    by_cases h1 : R₁ ⊆ Z <;> by_cases h2 : R₂ ⊆ Z <;> by_cases h3 : R₃ ⊆ Z <;> simp [h1, h2, h3]
  have hpart := card_antimatroidContract_add_avoid 𝒜 a
  omega

/-- **Necessary Pairwise Inequality Under 3-Outer Cover Failure**:
If `R₁ ∪ R₂ ∪ R₃` covers `outerContractSupIrreds 𝒜 a` and `|𝒜| < u_𝒞(R₁) + u_𝒞(R₂)` (in particular
if `|𝒜| < 2 * u_𝒞(R₁)` and `|𝒜| < 2 * u_𝒞(R₂)`), then the number of sets in `𝒞` containing
`R₁` and `R₂` *only* (`¬ R₃ ⊆ Z`) strictly exceeds the number containing neither `R₁` nor `R₂`
plus `b - N₃`. -/
theorem three_outer_cover_pairwise_only_gt
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃)
    (hpair_gt :
      𝒜.card <
        ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card +
          ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card) :
    ((antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card +
        ((antimatroidAvoid 𝒜 a).card - (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card) <
      ((antimatroidContract 𝒜 a).filter
        (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z ∧ ¬ R₃ ⊆ Z)).card := by
  have hN3_le := card_threeOuterLayer_three_le_avoid ha hcov3
  have hid := pairwise_outer_sum_add_neither_add_avoid_eq 𝒜 a R₁ R₂ R₃
  omega

/-- **Necessary Layer-2 Inequality Under 3-Outer Cover Failure**:
If `R₁, R₂, R₃` cover `outerContractSupIrreds 𝒜 a` and all three exceed `1/2` of `|𝒜|`
(`|𝒜| < 2 * u_𝒞(Rᵢ)` for `i = 1, 2, 3`), then `N₂ > 3 * N₀ + N₁ + 3 * (b - N₃)` (with `N₃ ≤ b`). -/
theorem three_outer_cover_layer_two_gt
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃)
    (h1 : 𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card)
    (h2 : 𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card)
    (h3 : 𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₃ ⊆ Z)).card) :
    3 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 0).card +
        (threeOuterLayer 𝒜 a R₁ R₂ R₃ 1).card +
        3 * ((antimatroidAvoid 𝒜 a).card - (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card) <
      (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card := by
  have hN3_le := card_threeOuterLayer_three_le_avoid ha hcov3
  have hlayers := card_contract_eq_sum_threeOuterLayers 𝒜 a R₁ R₂ R₃
  have hsum := sum_filter_threeOuter_eq_weighted_layers 𝒜 a R₁ R₂ R₃
  have hpart := card_antimatroidContract_add_avoid 𝒜 a
  omega

/-- **Non-Inductive Pairwise 3-Outer Cover Exact `1/2` Closure**:
Whenever `R₁, R₂, R₃ ∈ outerContractSupIrreds 𝒜 a` cover `outerContractSupIrreds 𝒜 a` and the pair
`(R₁, R₂)` satisfies `n_{1,2,¬3} ≤ n_{¬1,¬2} + (b - N₃)`, one of `insert a R₁, insert a R₂` is a
join-irreducible of `𝒜` with `2 * |↑Q| ≤ |𝒜|`. -/
theorem exists_supIrred_two_mul_le_of_three_outer_cover_pair_le
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hR₁ : R₁ ∈ outerContractSupIrreds 𝒜 a)
    (hR₂ : R₂ ∈ outerContractSupIrreds 𝒜 a)
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃)
    (hpair_le :
      ((antimatroidContract 𝒜 a).filter
          (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z ∧ ¬ R₃ ⊆ Z)).card ≤
        ((antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card +
          ((antimatroidAvoid 𝒜 a).card - (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card)) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  have hN3_le := card_threeOuterLayer_three_le_avoid ha hcov3
  have hid := pairwise_outer_sum_add_neither_add_avoid_eq 𝒜 a R₁ R₂ R₃
  have hsum_le :
      ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card +
          ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card ≤
        𝒜.card := by
    omega
  by_cases h1 : 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card ≤ 𝒜.card
  · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₁ with
      ⟨Q, hQi, _, hQup⟩
    exact ⟨Q, hQi, by omega⟩
  · have h2 : 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card ≤ 𝒜.card := by
      omega
    rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₂ with
      ⟨Q, hQi, _, hQup⟩
    exact ⟨Q, hQi, by omega⟩

/-- **Non-Inductive 3-Outer Cover Exact `1/2` Closure (`N₂ ≤ 3 * N₀ + N₁ + 3 * (b - N₃)`)**:
Whenever `R₁, R₂, R₃ ∈ outerContractSupIrreds 𝒜 a` cover `outerContractSupIrreds 𝒜 a` and
`N₂ ≤ 3 * N₀ + N₁ + 3 * (b - N₃)`, at least one of `insert a R₁, insert a R₂, insert a R₃` is a
join-irreducible of `𝒜` with `2 * |↑Q| ≤ |𝒜|` (requiring **zero inductive hypotheses**). -/
theorem exists_supIrred_two_mul_le_of_three_outer_cover_layer_two_le
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hR₁ : R₁ ∈ outerContractSupIrreds 𝒜 a)
    (hR₂ : R₂ ∈ outerContractSupIrreds 𝒜 a)
    (hR₃ : R₃ ∈ outerContractSupIrreds 𝒜 a)
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃)
    (hN2_le :
      (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card ≤
        3 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 0).card +
          (threeOuterLayer 𝒜 a R₁ R₂ R₃ 1).card +
          3 * ((antimatroidAvoid 𝒜 a).card - (threeOuterLayer 𝒜 a R₁ R₂ R₃ 3).card)) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases h1 : 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card ≤ 𝒜.card
  · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₁ with
      ⟨Q, hQi, _, hQup⟩
    exact ⟨Q, hQi, by omega⟩
  · by_cases h2 : 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card ≤ 𝒜.card
    · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₂ with
        ⟨Q, hQi, _, hQup⟩
      exact ⟨Q, hQi, by omega⟩
    · by_cases h3 : 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₃ ⊆ Z)).card ≤ 𝒜.card
      · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₃ with
          ⟨Q, hQi, _, hQup⟩
        exact ⟨Q, hQi, by omega⟩
      · exfalso
        have hgt :=
          three_outer_cover_layer_two_gt ha hcov3
            (Nat.lt_of_not_le h1) (Nat.lt_of_not_le h2) (Nat.lt_of_not_le h3)
        omega

/-- **Simplified Non-Inductive 3-Outer Cover Exact `1/2` Closure (`N₂ ≤ 3 * N₀ + N₁`)**:
Since `N₃ ≤ b` holds automatically for any 3-outer union cover, `N₂ ≤ 3 * N₀ + N₁` alone guarantees
`∃ Q ∈ J(𝒜), 2 * |↑Q| ≤ |𝒜|`. -/
theorem exists_supIrred_two_mul_le_of_three_outer_cover_simple
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hR₁ : R₁ ∈ outerContractSupIrreds 𝒜 a)
    (hR₂ : R₂ ∈ outerContractSupIrreds 𝒜 a)
    (hR₃ : R₃ ∈ outerContractSupIrreds 𝒜 a)
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃)
    (hsimple :
      (threeOuterLayer 𝒜 a R₁ R₂ R₃ 2).card ≤
        3 * (threeOuterLayer 𝒜 a R₁ R₂ R₃ 0).card +
          (threeOuterLayer 𝒜 a R₁ R₂ R₃ 1).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card :=
  exists_supIrred_two_mul_le_of_three_outer_cover_layer_two_le ha hR₁ hR₂ hR₃ hcov3 (by omega)

/-- **Duffus–Sands Exponential Potential** on a finite antimatroid `𝒜`:
`Ω(𝒜) = ∑_{Q ∈ J(𝒜)} (2^|𝒜| / 2^(2 * |↑Q|) - 1) ∈ ℚ`. -/
noncomputable def duffusSandsPotential (𝒜 : Finset (Finset α)) [IsAntimatroid 𝒜] : ℚ :=
  ∑ Q ∈ Finset.univ.filter (fun Q : AntimatroidLattice 𝒜 => SupIrred Q),
    (((2 : ℚ) ^ 𝒜.card) / ((2 : ℚ) ^ (2 * (upperFilter Q).card)) - 1)

/-- On Boolean-type antimatroids where every join-irreducible has exact frequency `1/2`
(`2 * |↑Q| = |𝒜|`), `Ω(𝒜) = 0` (so `0 ≤ Ω(𝒜)`, rather than strict `0 < Ω(𝒜)`, is the universal
non-trivial potential threshold). -/
theorem duffusSandsPotential_eq_zero_of_all_half
    [IsAntimatroid 𝒜]
    (hhalf : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 2 * (upperFilter Q).card = 𝒜.card) :
    duffusSandsPotential 𝒜 = 0 := by
  unfold duffusSandsPotential
  refine Finset.sum_eq_zero ?_
  intro Q hQ
  have hQi : SupIrred Q := (Finset.mem_filter.mp hQ).2
  rw [hhalf Q hQi]
  have htwo_ne : (2 : ℚ) ≠ 0 := by decide
  have hpos : ((2 : ℚ) ^ 𝒜.card) ≠ 0 := pow_ne_zero 𝒜.card htwo_ne
  rw [div_self hpos, sub_self]

/-- **Non-Negativity of `Ω(𝒜)` Suffices for Non-Trivial Antimatroids (`2 ≤ |𝒜|`)**:
For every finite antimatroid `𝒜` with `2 ≤ |𝒜|`, `0 ≤ duffusSandsPotential 𝒜` guarantees the
existence of `Q ∈ J(𝒜)` satisfying `2 * |↑Q| ≤ |𝒜|` (because if every `Q ∈ J(𝒜)` exceeded `1/2`,
every summand would be strictly negative over a nonempty index set). -/
theorem exists_supIrred_two_mul_le_of_duffusSandsPotential_nonneg
    [IsAntimatroid 𝒜] (h2 : 2 ≤ 𝒜.card)
    (hnonneg : 0 ≤ duffusSandsPotential 𝒜) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_contra hno
  push Not at hno
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two h2) with
    ⟨X₁, hX₁, X₂, hX₂, hne12⟩
  have hex_ne : ∃ X ∈ 𝒜, X ≠ ∅ := by
    by_cases h1 : X₁ = ∅
    · exact ⟨X₂, hX₂, fun h2e => hne12 (h1.trans h2e.symm)⟩
    · exact ⟨X₁, hX₁, h1⟩
  rcases hex_ne with ⟨X, hX, hXne⟩
  have hneX : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXne
  rcases exists_mem_antimatroidAtoms_of_nonempty hX hneX with ⟨a, ha_atom, _⟩
  have ha_mem : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
  let Qa : AntimatroidLattice 𝒜 := ⟨{a}, ha_mem⟩
  have hQa_irr : SupIrred Qa := supIrred_singleton_of_mem ha_mem
  have hJ_ne :
      (Finset.univ.filter (fun Q : AntimatroidLattice 𝒜 => SupIrred Q)).Nonempty :=
    ⟨Qa, Finset.mem_filter.mpr ⟨Finset.mem_univ Qa, hQa_irr⟩⟩
  have hsum_neg : duffusSandsPotential 𝒜 < 0 := by
    unfold duffusSandsPotential
    refine Finset.sum_neg (fun Q hQ => ?_) hJ_ne
    have hQi : SupIrred Q := (Finset.mem_filter.mp hQ).2
    have hlt_exp : 𝒜.card < 2 * (upperFilter Q).card := hno Q hQi
    have hone_lt_two : (1 : ℚ) < 2 := by decide
    have hzero_lt_two : (0 : ℚ) < 2 := by decide
    have hpow_lt : ((2 : ℚ) ^ 𝒜.card) < ((2 : ℚ) ^ (2 * (upperFilter Q).card)) :=
      pow_lt_pow_right₀ hone_lt_two hlt_exp
    have hden_pos : (0 : ℚ) < ((2 : ℚ) ^ (2 * (upperFilter Q).card)) :=
      pow_pos hzero_lt_two _
    have hdiv_lt : ((2 : ℚ) ^ 𝒜.card) / ((2 : ℚ) ^ (2 * (upperFilter Q).card)) < 1 :=
      (div_lt_one hden_pos).mpr hpow_lt
    exact sub_neg.mpr hdiv_lt
  exact absurd hsum_neg (not_lt_of_ge hnonneg)

end ThreeOuterCoverAndPotential

end TruthMines.UnionClosed
