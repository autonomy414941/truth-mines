module

public import TruthMines.Results.CliqueGeometrySplitting.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Randomized List Progress and Logarithmic Potential-Decay Splitting

Abstract finite probability distributions and randomized witness-list progress over an arbitrary
finite carrier `R` (such as lines of a multi-type clique geometry on an edge-colored configuration)
with multi-vertex individualization tuples of bounded length `k`:

* `FinProb Ω`: exact finite probability mass functions over a finite outcome space `Ω`.
* `IsColWitnessList`, `colElemWeight`, `colPairWeight`, and `colPotential` (with undirected-graph
  specializations `IsWitnessList`, `elemWeight`, and `pairWeight`): reciprocal shortest-list weights
  tracking partial progress toward distinguishing every pair of vertices under an arbitrary refining
  coloring `col : List V → V → ℕ`.
* `ObeysColListRules` (and its symmetric `wlColor G` specialization `ObeysListRules`): abstract
  restriction and transfer rules along a random label `ρ : Ω → R → ℝ` and random bounded-degree
  relation `Γ : Ω → R → Finset R`.
* `col_progress_lemma`, `exists_discrete_pins_of_col_progress`, and the `wlColor G` wrapper
  `exists_discrete_pins_of_progress`: expected `1 / (64 B^4)` relative potential drop per random
  step and logarithmic tuple existence.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Finite Probability Distributions and Expectation Inequalities -/

/-- A finite probability distribution over a finite outcome type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω : Ω, 0 ≤ prob ω
  sum_prob : ∑ ω : Ω, prob ω = 1

/-- Expectation of a real-valued random variable `X : Ω → ℝ` under `μ : FinProb Ω`. -/
def FinProb.expect {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.prob ω * X ω

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)

lemma expect_const (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_prob, one_mul]

lemma expect_add (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  unfold expect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

lemma expect_sub (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω - Y ω) = μ.expect X - μ.expect Y := by
  unfold expect
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib (f := fun ω => μ.prob ω * X ω) (g := fun ω => μ.prob ω * Y ω)

lemma expect_const_mul (c : ℝ) (X : Ω → ℝ) :
    μ.expect (fun ω => c * X ω) = c * μ.expect X := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma expect_mul_const (X : Ω → ℝ) (c : ℝ) :
    μ.expect (fun ω => X ω * c) = μ.expect X * c := by
  unfold expect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_nonneg {X : Ω → ℝ} (hX : ∀ ω : Ω, 0 ≤ X ω) : 0 ≤ μ.expect X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.prob_nonneg ω) (hX ω)

lemma expect_mono {X Y : Ω → ℝ} (hXY : ∀ ω : Ω, X ω ≤ Y ω) :
    μ.expect X ≤ μ.expect Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hXY ω) (μ.prob_nonneg ω)

lemma exists_prob_pos : ∃ ω : Ω, 0 < μ.prob ω := by
  by_contra h
  have hle : ∀ ω : Ω, μ.prob ω ≤ 0 := fun ω => not_lt.1 fun hp => h ⟨ω, hp⟩
  have hzero : ∑ ω : Ω, μ.prob ω = 0 :=
    Finset.sum_eq_zero fun ω _ => le_antisymm (hle ω) (μ.prob_nonneg ω)
  linarith [μ.sum_prob]

/-- Probabilistic method: some outcome `ω` achieves `X ω ≤ 𝔼[X]`. -/
lemma exists_le_expect (X : Ω → ℝ) : ∃ ω : Ω, X ω ≤ μ.expect X := by
  by_contra h
  have hgt : ∀ ω : Ω, μ.expect X < X ω := fun ω => not_le.1 fun hle => h ⟨ω, hle⟩
  rcases μ.exists_prob_pos with ⟨ω₀, hω₀⟩
  have hlt : ∑ ω : Ω, μ.prob ω * μ.expect X < ∑ ω : Ω, μ.prob ω * X ω := by
    refine Finset.sum_lt_sum ?_ ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hgt ω₀) hω₀⟩
    intro ω _
    exact mul_le_mul_of_nonneg_left (le_of_lt (hgt ω)) (μ.prob_nonneg ω)
  have hlhs : ∑ ω : Ω, μ.prob ω * μ.expect X = μ.expect X := μ.expect_const (μ.expect X)
  have hrhs : ∑ ω : Ω, μ.prob ω * X ω = μ.expect X := rfl
  linarith

/-- Square-root-free weighted Cauchy–Schwarz inequality: if `0 ≤ U ω`, `0 ≤ V ω`, `0 ≤ Z ω`, and
`(Z ω)^2 ≤ U ω * V ω` for every `ω`, then `(𝔼[Z])^2 ≤ 𝔼[U] * 𝔼[V]`. -/
lemma sq_expect_le_expect_mul {Z U V : Ω → ℝ}
    (hZ : ∀ ω : Ω, 0 ≤ Z ω) (hU : ∀ ω : Ω, 0 ≤ U ω) (hV : ∀ ω : Ω, 0 ≤ V ω)
    (hpt : ∀ ω : Ω, (Z ω) ^ 2 ≤ U ω * V ω) :
    (μ.expect Z) ^ 2 ≤ μ.expect U * μ.expect V := by
  have hquad : ∀ (t : ℝ), 0 < t → ∀ ω : Ω, 2 * t * Z ω ≤ t ^ 2 * U ω + V ω := by
    intro t ht ω
    by_cases hU0 : U ω = 0
    · have hZ0 : Z ω = 0 := by
        have hsq : (Z ω) ^ 2 ≤ 0 := by simpa [hU0] using hpt ω
        nlinarith [hZ ω]
      have hVω := hV ω
      simp [hU0, hZ0, hVω]
    · have hUp : 0 < U ω := lt_of_le_of_ne (hU ω) (Ne.symm hU0)
      have h1 : 0 ≤ (t * U ω - Z ω) ^ 2 := sq_nonneg _
      have h2 : U ω * (2 * t * Z ω) ≤ U ω * (t ^ 2 * U ω + V ω) := by
        nlinarith [h1, hpt ω]
      exact le_of_mul_le_mul_left h2 hUp
  have hEZ_nonneg : 0 ≤ μ.expect Z := μ.expect_nonneg hZ
  have hEU_nonneg : 0 ≤ μ.expect U := μ.expect_nonneg hU
  have hEV_nonneg : 0 ≤ μ.expect V := μ.expect_nonneg hV
  by_cases hEZ0 : μ.expect Z = 0
  · rw [hEZ0]
    nlinarith
  · have hEZ_pos : 0 < μ.expect Z := lt_of_le_of_ne hEZ_nonneg (Ne.symm hEZ0)
    by_cases hEU0 : μ.expect U = 0
    · have hZ_zero_ae : μ.expect Z = 0 := by
        refine le_antisymm ?_ hEZ_nonneg
        unfold expect at hEU0 ⊢
        refine le_of_eq (Finset.sum_eq_zero fun ω _ => ?_)
        by_cases hp : μ.prob ω = 0
        · simp [hp]
        · have hterm0 : μ.prob ω * U ω = 0 := by
            have hsum_le : μ.prob ω * U ω ≤ ∑ ω' : Ω, μ.prob ω' * U ω' :=
              Finset.single_le_sum (fun ω' _ => mul_nonneg (μ.prob_nonneg ω') (hU ω'))
                (Finset.mem_univ ω)
            linarith [mul_nonneg (μ.prob_nonneg ω) (hU ω)]
          have hUω0 : U ω = 0 := (mul_eq_zero.1 hterm0).resolve_left hp
          have hsq : (Z ω) ^ 2 ≤ 0 := by simpa [hUω0] using hpt ω
          have hZω0 : Z ω = 0 := by nlinarith [hZ ω]
          simp [hZω0]
      exact False.elim (hEZ0 hZ_zero_ae)
    · have hEU_pos : 0 < μ.expect U := lt_of_le_of_ne hEU_nonneg (Ne.symm hEU0)
      let t : ℝ := μ.expect Z / μ.expect U
      have ht : 0 < t := div_pos hEZ_pos hEU_pos
      have hexp : μ.expect (fun ω => 2 * t * Z ω) ≤
          μ.expect (fun ω => t ^ 2 * U ω + V ω) := μ.expect_mono (hquad t ht)
      rw [μ.expect_const_mul, μ.expect_add, μ.expect_const_mul] at hexp
      have hcalc : 2 * ((μ.expect Z) ^ 2 / μ.expect U) ≤
          (μ.expect Z) ^ 2 / μ.expect U + μ.expect V := by
        have ht1 : 2 * t * μ.expect Z = 2 * ((μ.expect Z) ^ 2 / μ.expect U) := by
          dsimp [t]; ring
        have ht2 : t ^ 2 * μ.expect U = (μ.expect Z) ^ 2 / μ.expect U := by
          dsimp [t]
          field_simp [hEU0]
        linarith
      have hdiv : (μ.expect Z) ^ 2 / μ.expect U ≤ μ.expect V := by linarith
      have hmul : (μ.expect Z) ^ 2 ≤ μ.expect V * μ.expect U := (div_le_iff₀ hEU_pos).1 hdiv
      rwa [mul_comm] at hmul

end FinProb

/-! ## Witness Lists, Element/Pair Weights, and Global Potential -/

/-- A set `S : Finset R` (not containing `r`) is a witness list for `r : R` with respect to an
undistinguished vertex pair `(x, y)`, current pins `pins`, and an admissible family `Vis` of
readable subsets of `R`, if every `Vis`-admissible set containing `r` intersects `S` on every
further refinement that still fails to distinguish `x` and `y`. -/
def IsColWitnessList {V R : Type*} [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (col : List V → V → ℕ)
    (pins : List V) (x y : V) (r : R) (S : Finset R) : Prop :=
  r ∉ S ∧
    ∀ more : List V,
      col (pins ++ more) x = col (pins ++ more) y →
      ∀ T : Finset R, Vis (col (pins ++ more)) T → r ∈ T → (S ∩ T).Nonempty

/-- Set of cardinalities of all witness lists for `r : R` under `(Vis, G, pins, x, y)`. -/
noncomputable def colElemWeightSizes {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (col : List V → V → ℕ)
    (pins : List V) (x y : V) (r : R) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset R)).filter
    (fun S => IsColWitnessList Vis col pins x y r S)).image Finset.card

/-- Reciprocal length `1 / |S|` of a shortest witness list `S` for `r : R`, or `0` if none exists. -/
noncomputable def colElemWeight {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (col : List V → V → ℕ)
    (pins : List V) (x y : V) (r : R) : ℝ :=
  if h : (colElemWeightSizes Vis col pins x y r).Nonempty then
    1 / (((colElemWeightSizes Vis col pins x y r).min' h : ℕ) : ℝ)
  else 0

/-- Total witness-list weight summed over all tracked elements `r ∈ tracked`. -/
noncomputable def colPairWeight {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ)
    (pins : List V) (x y : V) : ℝ :=
  ∑ r ∈ tracked, colElemWeight Vis col pins x y r

/-- Global reciprocal-weight potential summed over all ordered undistinguished pairs `(x, y)`. -/
noncomputable def colPotential {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ) [Fintype V] [DecidableEq V]
    (pins : List V) : ℝ :=
  ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : V × V => p.1 ≠ p.2 ∧ col pins p.1 = col pins p.2),
    1 / colPairWeight Vis tracked col pins p.1 p.2

/-- Union of `Γ r` over `r ∈ S`. -/
def relImage {R : Type*} [DecidableEq R] (Γ : R → Finset R) (S : Finset R) : Finset R :=
  S.biUnion Γ

/-- Random step `(stepPins, ρ, Γ)` obeys the abstract restriction and transfer rules on `R` with
degree cap `D ≥ 1`. -/
structure ObeysColListRules {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (col : List V → V → ℕ)
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R) (D : ℕ) : Prop where
  D_pos : 1 ≤ D
  col_append_refines : ∀ pins more : List V, Refines (col (pins ++ more)) (col pins)
  vis_univ : ∀ pins : List V, Vis (col pins) Finset.univ
  rho_nonneg : ∀ (ω : Ω) (r : R), 0 ≤ ρ ω r
  gamma_recip_self : ∀ (ω : Ω) (u w : R), w ∈ Γ ω u → w ∈ Γ ω w
  gamma_card_le : ∀ (ω : Ω) (r : R), (Γ ω r).card ≤ D
  restriction : ∀ (ω : Ω) (pins : List V) (x y : V) (r : R) (S : Finset R),
    x ≠ y →
    col (pins ++ stepPins ω) x = col (pins ++ stepPins ω) y →
    IsColWitnessList Vis col pins x y r S →
    0 < ρ ω r →
    IsColWitnessList Vis col (pins ++ stepPins ω) x y r (S.filter (fun r' => ρ ω r' = ρ ω r))
  transfer : ∀ (ω : Ω) (pins : List V) (x y : V) (r w : R) (S : Finset R),
    x ≠ y →
    col (pins ++ stepPins ω) x = col (pins ++ stepPins ω) y →
    IsColWitnessList Vis col pins x y r S →
    w ∈ Γ ω r \ relImage (Γ ω) S →
    IsColWitnessList Vis col (pins ++ stepPins ω) x y w (relImage (Γ ω) S)

/-- Relative decrease `1 - W / W'` of `1 / W` for a fixed undistinguished pair `(x, y)` after
appending `stepPins ω` (equal to `1` when `(x, y)` becomes distinguished). -/
noncomputable def colPairRelDrop {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ)
    (pins more : List V) (x y : V) : ℝ :=
  if col (pins ++ more) x = col (pins ++ more) y then
    1 - colPairWeight Vis tracked col pins x y / colPairWeight Vis tracked col (pins ++ more) x y
  else
    1

/-! ## Structural Properties of Witness Lists and Weights -/

lemma isColWitnessList_append {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {col : List V → V → ℕ}
    {pins : List V} (more₀ : List V) {x y : V} {r : R} {S : Finset R}
    (hS : IsColWitnessList Vis col pins x y r S) :
    IsColWitnessList Vis col (pins ++ more₀) x y r S := by
  refine ⟨hS.1, fun more₁ hEq T hT hr => ?_⟩
  rw [List.append_assoc] at hEq hT
  exact hS.2 (more₀ ++ more₁) hEq T hT hr

lemma isColWitnessList_card_pos {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {col : List V → V → ℕ}
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins : List V} {x y : V} {r : R} {S : Finset R}
    (hundist : col pins x = col pins y)
    (hS : IsColWitnessList Vis col pins x y r S) :
    1 ≤ S.card := by
  have hEq : col (pins ++ []) x = col (pins ++ []) y := by simpa using hundist
  have hVis : Vis (col (pins ++ [])) Finset.univ := hUniv (pins ++ [])
  have hne := hS.2 [] hEq Finset.univ hVis (Finset.mem_univ r)
  rw [Finset.inter_univ] at hne
  exact Finset.one_le_card.2 hne

lemma colElemWeight_nonneg {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (col : List V → V → ℕ)
    (pins : List V) (x y : V) (r : R) :
    0 ≤ colElemWeight Vis col pins x y r := by
  unfold colElemWeight
  split_ifs with h
  · positivity
  · exact le_rfl

lemma colElemWeight_le_one {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {col : List V → V → ℕ}
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins : List V} {x y : V} (hundist : col pins x = col pins y) (r : R) :
    colElemWeight Vis col pins x y r ≤ 1 := by
  classical
  unfold colElemWeight
  split_ifs with h
  · have hmem : (colElemWeightSizes Vis col pins x y r).min' h ∈ colElemWeightSizes Vis col pins x y r :=
      Finset.min'_mem _ h
    unfold colElemWeightSizes at hmem
    rcases Finset.mem_image.1 hmem with ⟨S, hSf, hScard⟩
    have hWL : IsColWitnessList Vis col pins x y r S := (Finset.mem_filter.1 hSf).2
    have h1 : 1 ≤ S.card := isColWitnessList_card_pos hUniv hundist hWL
    have hmin_ge : (1 : ℝ) ≤ (((colElemWeightSizes Vis col pins x y r).min' h : ℕ) : ℝ) := by
      exact_mod_cast (hScard ▸ h1)
    exact div_le_one_of_le₀ hmin_ge (by positivity)
  · norm_num

lemma le_colElemWeight_of_isColWitnessList {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {col : List V → V → ℕ}
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins : List V} {x y : V} {r : R} {S : Finset R}
    (hundist : col pins x = col pins y)
    (hS : IsColWitnessList Vis col pins x y r S) :
    1 / (S.card : ℝ) ≤ colElemWeight Vis col pins x y r := by
  classical
  have hmem : S.card ∈ colElemWeightSizes Vis col pins x y r := by
    unfold colElemWeightSizes
    exact Finset.mem_image.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩, rfl⟩
  have hne : (colElemWeightSizes Vis col pins x y r).Nonempty := ⟨S.card, hmem⟩
  unfold colElemWeight
  simp only [hne, ↓reduceDIte]
  have hmin_mem := Finset.min'_mem (colElemWeightSizes Vis col pins x y r) hne
  have hmin_mem' := hmin_mem
  unfold colElemWeightSizes at hmin_mem'
  rcases Finset.mem_image.1 hmin_mem' with ⟨S₀, hS₀f, hS₀c⟩
  have hmin_pos : (0 : ℝ) < (((colElemWeightSizes Vis col pins x y r).min' hne : ℕ) : ℝ) := by
    have h1 : 1 ≤ S₀.card := isColWitnessList_card_pos hUniv hundist (Finset.mem_filter.1 hS₀f).2
    have h1' : 1 ≤ (colElemWeightSizes Vis col pins x y r).min' hne := hS₀c ▸ h1
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1')
  have hmin_le : (((colElemWeightSizes Vis col pins x y r).min' hne : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (Finset.min'_le _ S.card hmem)
  exact one_div_le_one_div_of_le hmin_pos hmin_le

lemma exists_shortest_colWitnessList {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {col : List V → V → ℕ}
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins : List V} {x y : V} {r : R}
    (hundist : col pins x = col pins y)
    (hpos : 0 < colElemWeight Vis col pins x y r) :
    ∃ S : Finset R,
      IsColWitnessList Vis col pins x y r S ∧
      1 ≤ S.card ∧
      colElemWeight Vis col pins x y r = 1 / (S.card : ℝ) := by
  classical
  have hEq : colElemWeight Vis col pins x y r =
      if h : (colElemWeightSizes Vis col pins x y r).Nonempty then
        1 / (((colElemWeightSizes Vis col pins x y r).min' h : ℕ) : ℝ)
      else 0 := rfl
  by_cases hne : (colElemWeightSizes Vis col pins x y r).Nonempty
  · simp only [hne, ↓reduceDIte] at hEq
    have hmin_mem : (colElemWeightSizes Vis col pins x y r).min' hne ∈
        ((Finset.univ : Finset (Finset R)).filter
          (fun S => IsColWitnessList Vis col pins x y r S)).image Finset.card :=
      Finset.min'_mem (colElemWeightSizes Vis col pins x y r) hne
    rcases Finset.mem_image.1 hmin_mem with ⟨S, hSf, hSc⟩
    have hWL : IsColWitnessList Vis col pins x y r S := (Finset.mem_filter.1 hSf).2
    refine ⟨S, hWL, isColWitnessList_card_pos hUniv hundist hWL, ?_⟩
    rw [hEq, ← hSc]
  · simp only [hne, ↓reduceDIte] at hEq
    linarith

lemma colElemWeight_mono_append {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {col : List V → V → ℕ}
    (hRef : ∀ p m : List V, Refines (col (p ++ m)) (col p))
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins more : List V} {x y : V}
    (hundist' : col (pins ++ more) x = col (pins ++ more) y) (r : R) :
    colElemWeight Vis col pins x y r ≤ colElemWeight Vis col (pins ++ more) x y r := by
  have hundist : col pins x = col pins y := hRef pins more x y hundist'
  by_cases hpos : 0 < colElemWeight Vis col pins x y r
  · rcases exists_shortest_colWitnessList hUniv hundist hpos with ⟨S, hWL, _, hEq⟩
    rw [hEq]
    exact le_colElemWeight_of_isColWitnessList hUniv hundist' (isColWitnessList_append more hWL)
  · have h0 : colElemWeight Vis col pins x y r = 0 :=
      le_antisymm (not_lt.1 hpos) (colElemWeight_nonneg Vis col pins x y r)
    rw [h0]
    exact colElemWeight_nonneg Vis col (pins ++ more) x y r

lemma colPairWeight_mono_append {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} (tracked : Finset R)
    {col : List V → V → ℕ}
    (hRef : ∀ p m : List V, Refines (col (p ++ m)) (col p))
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins more : List V} {x y : V}
    (hundist' : col (pins ++ more) x = col (pins ++ more) y) :
    colPairWeight Vis tracked col pins x y ≤ colPairWeight Vis tracked col (pins ++ more) x y :=
  Finset.sum_le_sum fun r _ => colElemWeight_mono_append hRef hUniv hundist' r

lemma colPairWeight_le_card {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} (tracked : Finset R)
    {col : List V → V → ℕ}
    (hUniv : ∀ p : List V, Vis (col p) Finset.univ)
    {pins : List V} {x y : V} (hundist : col pins x = col pins y) :
    colPairWeight Vis tracked col pins x y ≤ (tracked.card : ℝ) := by
  calc
    colPairWeight Vis tracked col pins x y = ∑ r ∈ tracked, colElemWeight Vis col pins x y r := rfl
    _ ≤ ∑ _r ∈ tracked, (1 : ℝ) :=
      Finset.sum_le_sum fun r _ => colElemWeight_le_one hUniv hundist r
    _ = (tracked.card : ℝ) := by simp

/-! ## Proof of the Randomized List Progress Lemma -/

private lemma col_progress_light_bound {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ)
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D : ℕ) (B η : ℝ)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hRules : ObeysColListRules Vis col stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → col pins x = col pins y →
      1 / B ≤ colPairWeight Vis tracked col pins x y)
    (hPosLabel : ∀ (ω : Ω) (r : R), 0 < ρ ω r → 4 * B ≤ ρ ω r)
    (hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ ω r))
    (hExpPair : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ρ ω r * ρ ω r') ≤ B)
    (hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ ω r) ^ 2) ≤ B)
    (pins : List V) (x y : V) (hne : x ≠ y) (hundist : col pins x = col pins y) :
    let W := colPairWeight Vis tracked col pins x y
    let b : R → ℝ := fun u => colElemWeight Vis col pins x y u / W
    let light := tracked.filter (fun u => b u ≤ 4 * B ^ 2 * η)
    (∑ u ∈ light, b u) ≤
      (8 * B + 20 * B ^ 3) * μ.expect (fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) x y) := by
  classical
  have hBpos : 0 < B := by linarith
  let W : ℝ := colPairWeight Vis tracked col pins x y
  have hW_lb : 1 / B ≤ W := hWeightLB pins x y hne hundist
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lb
  let a : R → ℝ := fun u => colElemWeight Vis col pins x y u
  let b : R → ℝ := fun u => a u / W
  have ha_nonneg : ∀ u : R, 0 ≤ a u := fun u => colElemWeight_nonneg Vis col pins x y u
  have hb_nonneg : ∀ u : R, 0 ≤ b u := fun u => div_nonneg (ha_nonneg u) (le_of_lt hW_pos)
  have hsum_b : ∑ u ∈ tracked, b u = 1 := by
    dsimp [b]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hW_pos)
  let light : Finset R := tracked.filter (fun u => b u ≤ 4 * B ^ 2 * η)
  let β : ℝ := ∑ u ∈ light, b u
  have hβ_nonneg : 0 ≤ β := Finset.sum_nonneg fun u _ => hb_nonneg u
  have hβ_le_one : β ≤ 1 := by
    calc
      β ≤ ∑ u ∈ tracked, b u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u _ _ => hb_nonneg u)
      _ = 1 := hsum_b
  let S : R → Finset R := fun u =>
    if h : 0 < a u then
      Classical.choose (exists_shortest_colWitnessList hRules.vis_univ hundist h)
    else ∅
  have hS_spec : ∀ u : R, 0 < a u →
      IsColWitnessList Vis col pins x y u (S u) ∧
      1 ≤ (S u).card ∧
      a u = 1 / ((S u).card : ℝ) := by
    intro u hu
    dsimp [S]
    simp only [hu, ↓reduceDIte]
    exact Classical.choose_spec (exists_shortest_colWitnessList hRules.vis_univ hundist hu)
  let δ : Ω → ℝ := fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) x y
  have hδ_nonneg : ∀ ω : Ω, 0 ≤ δ ω := by
    intro ω
    dsimp [δ, colPairRelDrop]
    split_ifs with hEq
    · have hmono := colPairWeight_mono_append tracked hRules.col_append_refines hRules.vis_univ hEq
      have hW'_pos : 0 < colPairWeight Vis tracked col (pins ++ stepPins ω) x y :=
        lt_of_lt_of_le hW_pos hmono
      have hdiv : W / colPairWeight Vis tracked col (pins ++ stepPins ω) x y ≤ 1 :=
        div_le_one_of_le₀ hmono (le_of_lt hW'_pos)
      linarith
    · norm_num
  let lightPos : Finset R := light.filter (fun u => 0 < a u)
  have hsum_lightPos : ∑ u ∈ lightPos, b u = β := by
    dsimp [β, lightPos]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u hu hnot
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    have ha0 : a u = 0 := le_antisymm (hnot hu) (ha_nonneg u)
    dsimp [b]
    simp [ha0]
  let avg : R → Ω → ℝ := fun u ω => (∑ v ∈ S u, ρ ω v) / ((S u).card : ℝ)
  let hit : R → Ω → Prop := fun u ω => 0 < ρ ω u ∧ avg u ω ≤ 2 * B
  let Z : Ω → ℝ := fun ω => ∑ u ∈ lightPos, if hit u ω then b u * ρ ω u else 0
  have hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω := by
    intro ω
    refine Finset.sum_nonneg fun u _ => ?_
    split_ifs with hh
    · exact mul_nonneg (hb_nonneg u) (hRules.rho_nonneg ω u)
    · exact le_rfl
  have hHitExp : ∀ u ∈ lightPos, 1 / 2 ≤ μ.expect (fun ω => if hit u ω then ρ ω u else 0) := by
    intro u hu
    have hu_light : u ∈ light := (Finset.mem_filter.1 hu).1
    have hu_tr : u ∈ tracked := (Finset.mem_filter.1 hu_light).1
    have hu_pos : 0 < a u := (Finset.mem_filter.1 hu).2
    rcases hS_spec u hu_pos with ⟨hWL, hScard, _⟩
    have hScard_pos : (0 : ℝ) < ((S u).card : ℝ) := by exact_mod_cast hScard
    have hExpProd : μ.expect (fun ω => ρ ω u * avg u ω) ≤ B := by
      have hrew : (fun ω => ρ ω u * avg u ω) =
          (fun ω => (∑ v ∈ S u, ρ ω u * ρ ω v) / ((S u).card : ℝ)) := by
        funext ω
        dsimp [avg]
        rw [← mul_div_assoc, Finset.mul_sum]
      rw [hrew]
      have hdiv_exp : μ.expect (fun ω => (∑ v ∈ S u, ρ ω u * ρ ω v) / ((S u).card : ℝ)) =
          (∑ v ∈ S u, μ.expect (fun ω => ρ ω u * ρ ω v)) / ((S u).card : ℝ) := by
        simp_rw [div_eq_mul_inv]
        rw [μ.expect_mul_const, μ.expect_sum]
      rw [hdiv_exp, div_le_iff₀ hScard_pos]
      calc
        ∑ v ∈ S u, μ.expect (fun ω => ρ ω u * ρ ω v) ≤ ∑ _v ∈ S u, B := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvu : v ≠ u := fun hEq => hWL.1 (hEq ▸ hv)
          exact hExpPair u hu_tr v hvu
        _ = B * ((S u).card : ℝ) := by simp [mul_comm]
    have hBad : μ.expect (fun ω => if 2 * B < avg u ω then ρ ω u else 0) ≤ 1 / 2 := by
      have hpt : ∀ ω : Ω,
          2 * B * (if 2 * B < avg u ω then ρ ω u else 0) ≤ ρ ω u * avg u ω := by
        intro ω
        have hρ0 := hRules.rho_nonneg ω u
        have havg0 : 0 ≤ avg u ω :=
          div_nonneg (Finset.sum_nonneg fun v _ => hRules.rho_nonneg ω v) (le_of_lt hScard_pos)
        split_ifs with hgt
        · nlinarith
        · rw [mul_zero]
          exact mul_nonneg hρ0 havg0
      have hexp_le := μ.expect_mono hpt
      rw [μ.expect_const_mul] at hexp_le
      have h2B_le : 2 * B * μ.expect (fun ω => if 2 * B < avg u ω then ρ ω u else 0) ≤ B :=
        hexp_le.trans hExpProd
      nlinarith [hBpos, h2B_le]
    have hDecomp : ∀ ω : Ω,
        ρ ω u = (if hit u ω then ρ ω u else 0) + (if 2 * B < avg u ω then ρ ω u else 0) := by
      intro ω
      have hρ0 := hRules.rho_nonneg ω u
      by_cases hgt : 2 * B < avg u ω
      · have hnhit : ¬ hit u ω := fun hh => not_lt.2 hh.2 hgt
        simp [hgt, hnhit]
      · have hle : avg u ω ≤ 2 * B := not_lt.1 hgt
        by_cases hρp : 0 < ρ ω u
        · have hhit : hit u ω := ⟨hρp, hle⟩
          simp [hgt, hhit]
        · have hρz : ρ ω u = 0 := le_antisymm (not_lt.1 hρp) hρ0
          have hnhit : ¬ hit u ω := fun hh => hρp hh.1
          simp [hgt, hnhit, hρz]
    have hSumEq : μ.expect (fun ω => ρ ω u) =
        μ.expect (fun ω => if hit u ω then ρ ω u else 0) +
          μ.expect (fun ω => if 2 * B < avg u ω then ρ ω u else 0) := by
      conv_lhs => rw [show (fun ω => ρ ω u) = _ from funext hDecomp]
      exact μ.expect_add _ _
    have hRho1 := hExpRho u hu_tr
    linarith
  have hEZ_lb : β / 2 ≤ μ.expect Z := by
    dsimp [Z]
    rw [μ.expect_sum]
    have hterm : ∀ u ∈ lightPos,
        b u * (1 / 2) ≤ μ.expect (fun ω => if hit u ω then b u * ρ ω u else 0) := by
      intro u hu
      have hpull : (fun ω => if hit u ω then b u * ρ ω u else 0) =
          (fun ω => b u * (if hit u ω then ρ ω u else 0)) := by
        funext ω
        split_ifs <;> ring
      rw [hpull, μ.expect_const_mul]
      exact mul_le_mul_of_nonneg_left (hHitExp u hu) (hb_nonneg u)
    calc
      β / 2 = ∑ u ∈ lightPos, b u * (1 / 2) := by
        rw [← hsum_lightPos, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u ∈ lightPos, μ.expect (fun ω => if hit u ω then b u * ρ ω u else 0) :=
        Finset.sum_le_sum hterm
  have hEZ2_ub : μ.expect (fun ω => (Z ω) ^ 2) ≤ 5 * B ^ 3 * β := by
    let Zfull : Ω → ℝ := fun ω => ∑ u ∈ lightPos, b u * ρ ω u
    have hZ_le_full : ∀ ω : Ω, (Z ω) ^ 2 ≤ (Zfull ω) ^ 2 := by
      intro ω
      have hle : Z ω ≤ Zfull ω := by
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hb_nonneg u) (hRules.rho_nonneg ω u)
      nlinarith [hZ_nonneg ω]
    have hexpand : (fun ω => (Zfull ω) ^ 2) =
        (fun ω => ∑ u ∈ lightPos, ∑ v ∈ lightPos, (b u * b v) * (ρ ω u * ρ ω v)) := by
      funext ω
      dsimp [Zfull]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have hPairBound : ∀ u ∈ lightPos,
        ∑ v ∈ lightPos, (b u * b v) * μ.expect (fun ω => ρ ω u * ρ ω v) ≤
          B * b u * β + 4 * B ^ 3 * b u := by
      intro u hu
      have hu_light : u ∈ light := (Finset.mem_filter.1 hu).1
      have hu_tr : u ∈ tracked := (Finset.mem_filter.1 hu_light).1
      have hu_bu : b u ≤ 4 * B ^ 2 * η := (Finset.mem_filter.1 hu_light).2
      rw [← Finset.add_sum_erase _ _ hu]
      have hdiag : (b u * b u) * μ.expect (fun ω => ρ ω u * ρ ω u) ≤ 4 * B ^ 3 * b u := by
        have hsq_u : μ.expect (fun ω => (ρ ω u) ^ 2) ≤ B / η := by
          have := hExpSq u hu_tr
          rw [le_div_iff₀ hη]
          linarith
        have hrew_sq : (fun ω => ρ ω u * ρ ω u) = (fun ω => (ρ ω u) ^ 2) := by
          funext ω; ring
        have h1 : b u * μ.expect (fun ω => (ρ ω u) ^ 2) ≤ (4 * B ^ 2 * η) * (B / η) :=
          mul_le_mul hu_bu hsq_u (μ.expect_nonneg fun ω => sq_nonneg _) (by positivity)
        have h2 : (4 * B ^ 2 * η) * (B / η) = 4 * B ^ 3 := by
          field_simp [ne_of_gt hη]
        rw [h2] at h1
        calc
          (b u * b u) * μ.expect (fun ω => ρ ω u * ρ ω u)
              = b u * (b u * μ.expect (fun ω => (ρ ω u) ^ 2)) := by rw [hrew_sq]; ring
          _ ≤ b u * (4 * B ^ 3) := mul_le_mul_of_nonneg_left h1 (hb_nonneg u)
          _ = 4 * B ^ 3 * b u := by ring
      have hoff : ∑ v ∈ lightPos.erase u, (b u * b v) * μ.expect (fun ω => ρ ω u * ρ ω v) ≤
          B * b u * β := by
        calc
          ∑ v ∈ lightPos.erase u, (b u * b v) * μ.expect (fun ω => ρ ω u * ρ ω v)
              ≤ ∑ v ∈ lightPos.erase u, (b u * b v) * B := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvu : v ≠ u := (Finset.mem_erase.1 hv).1
                exact mul_le_mul_of_nonneg_left (hExpPair u hu_tr v hvu)
                  (mul_nonneg (hb_nonneg u) (hb_nonneg v))
          _ ≤ ∑ v ∈ lightPos, (b u * b v) * B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u lightPos)
              (fun v _ _ => mul_nonneg (mul_nonneg (hb_nonneg u) (hb_nonneg v)) (le_of_lt hBpos))
          _ = B * b u * (∑ v ∈ lightPos, b v) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            ring
          _ = B * b u * β := by rw [hsum_lightPos]
      linarith
    calc
      μ.expect (fun ω => (Z ω) ^ 2) ≤ μ.expect (fun ω => (Zfull ω) ^ 2) :=
        μ.expect_mono hZ_le_full
      _ = ∑ u ∈ lightPos, ∑ v ∈ lightPos, (b u * b v) * μ.expect (fun ω => ρ ω u * ρ ω v) := by
        rw [hexpand, μ.expect_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [μ.expect_sum]
        refine Finset.sum_congr rfl fun v _ => μ.expect_const_mul _ _
      _ ≤ ∑ u ∈ lightPos, (B * b u * β + 4 * B ^ 3 * b u) :=
        Finset.sum_le_sum hPairBound
      _ = B * β * (∑ u ∈ lightPos, b u) + 4 * B ^ 3 * (∑ u ∈ lightPos, b u) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ = B * β ^ 2 + 4 * B ^ 3 * β := by rw [hsum_lightPos]; ring
      _ ≤ 5 * B ^ 3 * β := by
        have hB3 : B ≤ B ^ 3 := by
          have hB2_ge1 : 1 ≤ B ^ 2 := by nlinarith [hB]
          have : B ^ 3 - B = B * (B ^ 2 - 1) := by ring
          nlinarith [hB, hB2_ge1]
        have hβ2 : β ^ 2 ≤ β := by nlinarith [hβ_nonneg, hβ_le_one]
        have hident : 5 * B ^ 3 * β - (B * β ^ 2 + 4 * B ^ 3 * β) =
            (B ^ 3 - B) * β + B * (β - β ^ 2) := by ring
        nlinarith [hB3, hβ2, hβ_nonneg, hBpos]
  have hδ_light_pt : ∀ ω : Ω, (Z ω) ^ 2 ≤ δ ω * (Z ω * (4 * B + Z ω)) := by
    intro ω
    have hZ0 := hZ_nonneg ω
    have hden_pos : 0 < 4 * B + Z ω := by linarith
    suffices hfrac : Z ω / (4 * B + Z ω) ≤ δ ω by
      have hmul := mul_le_mul_of_nonneg_right hfrac (mul_nonneg hZ0 (le_of_lt hden_pos))
      have hlhs : Z ω / (4 * B + Z ω) * (Z ω * (4 * B + Z ω)) = (Z ω) ^ 2 := by
        rw [mul_left_comm, div_mul_cancel₀ _ (ne_of_gt hden_pos), sq]
      linarith
    dsimp [δ, colPairRelDrop]
    split_ifs with hundist'
    · let W' : ℝ := colPairWeight Vis tracked col (pins ++ stepPins ω) x y
      have hW'_ge : W ≤ W' := colPairWeight_mono_append tracked hRules.col_append_refines hRules.vis_univ hundist'
      have hW'_pos : 0 < W' := lt_of_lt_of_le hW_pos hW'_ge
      have hgain : W * (Z ω / (4 * B)) ≤ W' - W := by
        let a' : R → ℝ := fun u => colElemWeight Vis col (pins ++ stepPins ω) x y u
        have ha'_mono : ∀ u : R, a u ≤ a' u :=
          fun u => colElemWeight_mono_append hRules.col_append_refines hRules.vis_univ hundist' u
        have hhit_gain : ∀ u ∈ lightPos,
            (if hit u ω then a u * ρ ω u / (4 * B) else 0) ≤ a' u - a u := by
          intro u hu
          split_ifs with hhit
          · have hu_pos : 0 < a u := (Finset.mem_filter.1 hu).2
            rcases hS_spec u hu_pos with ⟨hWL, hScard, haEq⟩
            have hρp : 0 < ρ ω u := hhit.1
            have havg_le : avg u ω ≤ 2 * B := hhit.2
            have hρ_4B : 4 * B ≤ ρ ω u := hPosLabel ω u hρp
            let S' : Finset R := (S u).filter (fun r' => ρ ω r' = ρ ω u)
            have hWL' : IsColWitnessList Vis col (pins ++ stepPins ω) x y u S' :=
              hRules.restriction ω pins x y u (S u) hne hundist' hWL hρp
            have hS'pos : (0 : ℝ) < (S'.card : ℝ) := by
              exact_mod_cast (isColWitnessList_card_pos hRules.vis_univ hundist' hWL')
            have ha'_lb : 1 / (S'.card : ℝ) ≤ a' u :=
              le_colElemWeight_of_isColWitnessList hRules.vis_univ hundist' hWL'
            have hScard_pos : (0 : ℝ) < ((S u).card : ℝ) := by exact_mod_cast hScard
            have hS'_card_mul : (S'.card : ℝ) * ρ ω u ≤ ((S u).card : ℝ) * (2 * B) := by
              have hsum_eq : (S'.card : ℝ) * ρ ω u = ∑ r' ∈ S', ρ ω r' := by
                have hcongr : ∑ r' ∈ S', ρ ω r' = ∑ _r' ∈ S', ρ ω u :=
                  Finset.sum_congr rfl fun r' hr' => (Finset.mem_filter.1 hr').2
                rw [hcongr, Finset.sum_const, nsmul_eq_mul]
              have hsum_le : ∑ r' ∈ S', ρ ω r' ≤ ∑ r' ∈ S u, ρ ω r' :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun r' _ _ => hRules.rho_nonneg ω r')
              have hsum_avg : ∑ r' ∈ S u, ρ ω r' = ((S u).card : ℝ) * avg u ω := by
                dsimp [avg]
                exact (mul_div_cancel₀ _ (ne_of_gt hScard_pos)).symm
              nlinarith
            have hrec_lb : a u * ρ ω u / (2 * B) ≤ 1 / (S'.card : ℝ) := by
              rw [haEq, div_le_div_iff₀ (mul_pos (by norm_num) hBpos) hS'pos]
              have h1 : 1 / ((S u).card : ℝ) * ρ ω u * (S'.card : ℝ) =
                  ((S'.card : ℝ) * ρ ω u) / ((S u).card : ℝ) := by ring
              rw [h1, div_le_iff₀ hScard_pos]
              linarith
            have ha_half : a u ≤ a u * ρ ω u / (4 * B) := by
              rw [le_div_iff₀ (mul_pos (by norm_num) hBpos)]
              nlinarith [ha_nonneg u, hρ_4B]
            have h2x : a u * ρ ω u / (2 * B) = 2 * (a u * ρ ω u / (4 * B)) := by ring
            linarith
          · linarith [ha'_mono u]
        calc
          W * (Z ω / (4 * B))
              = ∑ u ∈ lightPos, (if hit u ω then a u * ρ ω u / (4 * B) else 0) := by
                dsimp [Z]
                rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun u _ => ?_
                split_ifs
                · dsimp [b]
                  have hWb : W * (a u / W * ρ ω u) = a u * ρ ω u := by
                    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hW_pos)]
                  rw [hWb]
                · simp
          _ ≤ ∑ u ∈ lightPos, (a' u - a u) := Finset.sum_le_sum hhit_gain
          _ ≤ ∑ u ∈ tracked, (a' u - a u) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => by linarith [ha'_mono u])
            exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          _ = W' - W := by rw [Finset.sum_sub_distrib]; rfl
      have hW'_lb : W * ((4 * B + Z ω) / (4 * B)) ≤ W' := by
        have : W + W * (Z ω / (4 * B)) = W * ((4 * B + Z ω) / (4 * B)) := by
          have h4B : (4 : ℝ) * B ≠ 0 := ne_of_gt (mul_pos (by norm_num) hBpos)
          field_simp [h4B]
        linarith
      have hratio : W / W' ≤ (4 * B) / (4 * B + Z ω) := by
        rw [div_le_div_iff₀ hW'_pos hden_pos]
        have h4B : (4 : ℝ) * B ≠ 0 := ne_of_gt (mul_pos (by norm_num) hBpos)
        have : W * ((4 * B + Z ω) / (4 * B)) * (4 * B) = W * (4 * B + Z ω) := by
          rw [mul_assoc, div_mul_cancel₀ _ h4B]
        nlinarith [hW'_lb, hBpos]
      have h1 : 1 - (4 * B) / (4 * B + Z ω) = Z ω / (4 * B + Z ω) := by
        rw [one_sub_div (ne_of_gt hden_pos)]
        ring
      linarith
    · exact div_le_one_of_le₀ (by linarith) (le_of_lt hden_pos)
  by_cases hβ0 : β = 0
  · change β ≤ (8 * B + 20 * B ^ 3) * μ.expect δ
    rw [hβ0]
    exact mul_nonneg (by positivity) (μ.expect_nonneg hδ_nonneg)
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg (Ne.symm hβ0)
    have hEZ_pos : 0 < μ.expect Z := lt_of_lt_of_le (by positivity) hEZ_lb
    have hCS := μ.sq_expect_le_expect_mul hZ_nonneg hδ_nonneg
      (fun ω => mul_nonneg (hZ_nonneg ω) (by linarith [hZ_nonneg ω])) hδ_light_pt
    have hRHS_eq : μ.expect (fun ω => Z ω * (4 * B + Z ω)) =
        4 * B * μ.expect Z + μ.expect (fun ω => (Z ω) ^ 2) := by
      have hrew : (fun ω => Z ω * (4 * B + Z ω)) =
          (fun ω => 4 * B * Z ω + (Z ω) ^ 2) := by funext ω; ring
      rw [hrew, μ.expect_add, μ.expect_const_mul]
    rw [hRHS_eq] at hCS
    have hdivZ : μ.expect Z ≤
        μ.expect δ * (4 * B + μ.expect (fun ω => (Z ω) ^ 2) / μ.expect Z) := by
      have h1 : μ.expect Z * μ.expect Z ≤
          μ.expect Z * (μ.expect δ * (4 * B + μ.expect (fun ω => (Z ω) ^ 2) / μ.expect Z)) := by
        have hident :
            μ.expect Z * (μ.expect δ * (4 * B + μ.expect (fun ω => (Z ω) ^ 2) / μ.expect Z)) =
              μ.expect δ * (4 * B * μ.expect Z + μ.expect (fun ω => (Z ω) ^ 2)) := by
          have hneZ := ne_of_gt hEZ_pos
          calc
            μ.expect Z * (μ.expect δ * (4 * B + μ.expect (fun ω => (Z ω) ^ 2) / μ.expect Z))
                = μ.expect δ * (4 * B * μ.expect Z +
                    (μ.expect (fun ω => (Z ω) ^ 2) / μ.expect Z) * μ.expect Z) := by ring
            _ = μ.expect δ * (4 * B * μ.expect Z + μ.expect (fun ω => (Z ω) ^ 2)) := by
                rw [div_mul_cancel₀ _ hneZ]
        rw [hident]
        simpa [sq] using hCS
      exact le_of_mul_le_mul_left h1 hEZ_pos
    have hratioZ : μ.expect (fun ω => (Z ω) ^ 2) / μ.expect Z ≤ 10 * B ^ 3 := by
      rw [div_le_iff₀ hEZ_pos]
      calc
        μ.expect (fun ω => (Z ω) ^ 2) ≤ 5 * B ^ 3 * β := hEZ2_ub
        _ = 10 * B ^ 3 * (β / 2) := by ring
        _ ≤ 10 * B ^ 3 * μ.expect Z := mul_le_mul_of_nonneg_left hEZ_lb (by positivity)
    have hδ0 : 0 ≤ μ.expect δ := μ.expect_nonneg hδ_nonneg
    change β ≤ (8 * B + 20 * B ^ 3) * μ.expect δ
    nlinarith

private lemma col_progress_heavy_bound {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ)
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D : ℕ) (B η : ℝ)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hRules : ObeysColListRules Vis col stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → col pins x = col pins y →
      1 / B ≤ colPairWeight Vis tracked col pins x y)
    (hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)))
    (hExpOverlap : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ))
    (pins : List V) (x y : V) (hne : x ≠ y) (hundist : col pins x = col pins y) :
    let W := colPairWeight Vis tracked col pins x y
    let b : R → ℝ := fun u => colElemWeight Vis col pins x y u / W
    let light := tracked.filter (fun u => b u ≤ 4 * B ^ 2 * η)
    1 ≤ 4 * B * μ.expect (fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) x y) +
      (1 + 2 * B) * (∑ u ∈ light, b u) := by
  classical
  have hBpos : 0 < B := by linarith
  let W : ℝ := colPairWeight Vis tracked col pins x y
  have hW_lb : 1 / B ≤ W := hWeightLB pins x y hne hundist
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lb
  let a : R → ℝ := fun u => colElemWeight Vis col pins x y u
  let b : R → ℝ := fun u => a u / W
  have ha_nonneg : ∀ u : R, 0 ≤ a u := fun u => colElemWeight_nonneg Vis col pins x y u
  have hb_nonneg : ∀ u : R, 0 ≤ b u := fun u => div_nonneg (ha_nonneg u) (le_of_lt hW_pos)
  have hsum_b : ∑ u ∈ tracked, b u = 1 := by
    dsimp [b]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hW_pos)
  let light : Finset R := tracked.filter (fun u => b u ≤ 4 * B ^ 2 * η)
  let heavy : Finset R := tracked.filter (fun u => 4 * B ^ 2 * η < b u)
  have hdisj_lh : Disjoint light heavy := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [light, heavy, Finset.mem_filter] at hu₁ hu₂
    linarith
  have hunion_lh : light ∪ heavy = tracked := by
    ext u
    simp only [light, heavy, Finset.mem_union, Finset.mem_filter]
    by_cases h : b u ≤ 4 * B ^ 2 * η <;> simp [h, not_le.1]
  let β : ℝ := ∑ u ∈ light, b u
  have hβ_nonneg : 0 ≤ β := Finset.sum_nonneg fun u _ => hb_nonneg u
  have hsum_heavy : ∑ u ∈ heavy, b u = 1 - β := by
    have hsplit : ∑ u ∈ tracked, b u = (∑ u ∈ light, b u) + (∑ u ∈ heavy, b u) := by
      rw [← hunion_lh, Finset.sum_union hdisj_lh]
    linarith
  let S : R → Finset R := fun u =>
    if h : 0 < a u then
      Classical.choose (exists_shortest_colWitnessList hRules.vis_univ hundist h)
    else ∅
  have hS_spec : ∀ u : R, 0 < a u →
      IsColWitnessList Vis col pins x y u (S u) ∧
      1 ≤ (S u).card ∧
      a u = 1 / ((S u).card : ℝ) := by
    intro u hu
    dsimp [S]
    simp only [hu, ↓reduceDIte]
    exact Classical.choose_spec (exists_shortest_colWitnessList hRules.vis_univ hundist hu)
  let δ : Ω → ℝ := fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) x y
  have hHeavyPos : ∀ u ∈ heavy, 0 < a u := by
    intro u hu
    have hbu : 4 * B ^ 2 * η < b u := (Finset.mem_filter.1 hu).2
    have hb_pos : 0 < b u := lt_trans (by positivity) hbu
    dsimp [b] at hb_pos
    by_contra hnp
    have ha0 : a u = 0 := le_antisymm (not_lt.1 hnp) (ha_nonneg u)
    rw [ha0, zero_div] at hb_pos
    exact lt_irrefl 0 hb_pos
  have hHeavyCard : (heavy.card : ℝ) ≤ 1 / (4 * B ^ 2 * η) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      (heavy.card : ℝ) * (4 * B ^ 2 * η) = ∑ _u ∈ heavy, (4 * B ^ 2 * η) := by simp
      _ ≤ ∑ u ∈ heavy, b u :=
        Finset.sum_le_sum fun u hu => le_of_lt (Finset.mem_filter.1 hu).2
      _ = 1 - β := hsum_heavy
      _ ≤ 1 := by linarith
  let excl : R → Finset R := fun u => S u ∪ heavy.erase u
  have hexcl_not_mem : ∀ u ∈ heavy, u ∉ excl u := by
    intro u hu hmem
    rcases Finset.mem_union.1 hmem with hSu | hHe
    · exact (hS_spec u (hHeavyPos u hu)).1.1 hSu
    · exact (Finset.mem_erase.1 hHe).1 rfl
  have hexcl_card : ∀ u ∈ heavy, ((excl u).card : ℝ) ≤ 1 / (2 * B * η) := by
    intro u hu
    rcases hS_spec u (hHeavyPos u hu) with ⟨_, hSc, haEq⟩
    have hSc_pos : (0 : ℝ) < ((S u).card : ℝ) := by exact_mod_cast hSc
    have hbu : 4 * B ^ 2 * η < b u := (Finset.mem_filter.1 hu).2
    have hSc_ub : ((S u).card : ℝ) ≤ 1 / (4 * B * η) := by
      have ha_lb : (4 * B ^ 2 * η) * (1 / B) ≤ a u := by
        calc
          (4 * B ^ 2 * η) * (1 / B) ≤ b u * W :=
            mul_le_mul (le_of_lt hbu) hW_lb (by positivity) (le_of_lt (lt_trans (by positivity) hbu))
          _ = a u := by dsimp [b]; exact div_mul_cancel₀ _ (ne_of_gt hW_pos)
      have ha_lb' : 4 * B * η ≤ 1 / ((S u).card : ℝ) := by
        rw [← haEq]
        have hident : (4 * B ^ 2 * η) * (1 / B) = 4 * B * η := by
          calc
            (4 * B ^ 2 * η) * (1 / B) = (4 * B * η) * (B / B) := by ring
            _ = 4 * B * η := by rw [div_self (ne_of_gt hBpos), mul_one]
        linarith
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hSc_pos).1 ha_lb'
      linarith
    have hunion_card : ((excl u).card : ℝ) ≤ ((S u).card : ℝ) + (heavy.card : ℝ) := by
      have hnat : (excl u).card ≤ (S u).card + heavy.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_erase_le) _)
      exact_mod_cast hnat
    have h1 : 1 / (4 * B ^ 2 * η) ≤ 1 / (4 * B * η) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : 4 * B ^ 2 * η - 4 * B * η = (4 * B * η) * (B - 1) := by ring
      have hBη_pos : 0 < 4 * B * η := by positivity
      nlinarith [hB, hBη_pos]
    have h2 : 1 / (4 * B * η) + 1 / (4 * B * η) = 1 / (2 * B * η) := by
      have hneB : B ≠ 0 := ne_of_gt hBpos
      have hneη : η ≠ 0 := ne_of_gt hη
      field_simp [hneB, hneη]; ring
    linarith
  let recip : R → Ω → Finset R := fun u ω =>
    ((Γ ω u ∩ tracked).erase u) \ relImage (Γ ω) (excl u)
  have hrecip_sub_light : ∀ u ∈ heavy, ∀ ω : Ω, recip u ω ⊆ light := by
    intro u _ ω w hw
    rcases Finset.mem_sdiff.1 hw with ⟨hw_er, hw_not⟩
    rcases Finset.mem_erase.1 hw_er with ⟨hwu, hw_in⟩
    rcases Finset.mem_inter.1 hw_in with ⟨hw_γ, hw_tr⟩
    have hw_not_heavy : w ∉ heavy := by
      intro hwh
      apply hw_not
      rw [relImage, Finset.mem_biUnion]
      refine ⟨w, Finset.mem_union.2 (Or.inr (Finset.mem_erase.2 ⟨hwu, hwh⟩)), ?_⟩
      exact hRules.gamma_recip_self ω u w hw_γ
    have hnot : ¬ (4 * B ^ 2 * η < b w) := fun hlt =>
      hw_not_heavy (Finset.mem_filter.2 ⟨hw_tr, hlt⟩)
    exact Finset.mem_filter.2 ⟨hw_tr, not_lt.1 hnot⟩
  have hrecip_disj : ∀ ω : Ω,
      Set.PairwiseDisjoint (heavy : Set R) (fun u => recip u ω) := by
    intro ω u₁ _ u₂ hu₂ hne12
    change Disjoint (recip u₁ ω) (recip u₂ ω)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_sdiff.1 hw₁ with ⟨_, hw₁_not⟩
    rcases Finset.mem_sdiff.1 hw₂ with ⟨hw₂_er, _⟩
    have hw_γ2 : w ∈ Γ ω u₂ := (Finset.mem_inter.1 (Finset.mem_erase.1 hw₂_er).2).1
    apply hw₁_not
    rw [relImage, Finset.mem_biUnion]
    exact ⟨u₂, Finset.mem_union.2 (Or.inr (Finset.mem_erase.2 ⟨hne12.symm, hu₂⟩)), hw_γ2⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hRules.D_pos
  have hrecip_exp : ∀ u ∈ heavy,
      (D : ℝ) / (2 * B) ≤ μ.expect (fun ω => ((recip u ω).card : ℝ)) := by
    intro u hu
    have hu_tr : u ∈ tracked := (Finset.mem_filter.1 hu).1
    have hpt : ∀ ω : Ω,
        (((Γ ω u ∩ tracked).erase u).card : ℝ) -
          ∑ v ∈ excl u, ((Γ ω u ∩ Γ ω v).card : ℝ) ≤ ((recip u ω).card : ℝ) := by
      intro ω
      let A := (Γ ω u ∩ tracked).erase u
      let E := relImage (Γ ω) (excl u)
      have hsub : A \ (A \ E) ⊆ (excl u).biUnion (fun v => Γ ω u ∩ Γ ω v) := by
        intro w hw
        rcases Finset.mem_sdiff.1 hw with ⟨hwA, hwNot⟩
        have hwE : w ∈ E := by
          by_contra hneE
          exact hwNot (Finset.mem_sdiff.2 ⟨hwA, hneE⟩)
        have hwγu : w ∈ Γ ω u := (Finset.mem_inter.1 (Finset.mem_erase.1 hwA).2).1
        rcases Finset.mem_biUnion.1 hwE with ⟨v, hv, hwγv⟩
        exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_inter.2 ⟨hwγu, hwγv⟩⟩
      have hcard_nat : A.card ≤ (A \ E).card + ∑ v ∈ excl u, (Γ ω u ∩ Γ ω v).card := by
        have h1 : A.card = (A \ (A \ E)).card + (A \ E).card :=
          (Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset : A \ E ⊆ A)).symm
        have h2 : (A \ (A \ E)).card ≤ ∑ v ∈ excl u, (Γ ω u ∩ Γ ω v).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        omega
      have hcard_real : (A.card : ℝ) ≤ ((A \ E).card : ℝ) +
          ∑ v ∈ excl u, ((Γ ω u ∩ Γ ω v).card : ℝ) := by exact_mod_cast hcard_nat
      change (A.card : ℝ) - ∑ v ∈ excl u, ((Γ ω u ∩ Γ ω v).card : ℝ) ≤ ((A \ E).card : ℝ)
      linarith
    have hexp := μ.expect_mono hpt
    rw [μ.expect_sub, μ.expect_sum] at hexp
    have hover_sum : ∑ v ∈ excl u, μ.expect (fun ω => ((Γ ω u ∩ Γ ω v).card : ℝ)) ≤
        (D : ℝ) / (2 * B) := by
      calc
        ∑ v ∈ excl u, μ.expect (fun ω => ((Γ ω u ∩ Γ ω v).card : ℝ))
            ≤ ∑ _v ∈ excl u, (η * (D : ℝ)) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvu : v ≠ u := fun hEq => hexcl_not_mem u hu (hEq ▸ hv)
              exact hExpOverlap u hu_tr v hvu
        _ = ((excl u).card : ℝ) * (η * (D : ℝ)) := by simp
        _ ≤ (1 / (2 * B * η)) * (η * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (hexcl_card u hu) (by positivity)
        _ = (D : ℝ) / (2 * B) := by field_simp [ne_of_gt hη, ne_of_gt hBpos]
    have hreach_u := hExpReach u hu_tr
    have hdiff : (D : ℝ) / B - (D : ℝ) / (2 * B) = (D : ℝ) / (2 * B) := by
      field_simp [ne_of_gt hBpos]; ring
    linarith
  let Y : Ω → ℝ := fun ω => ∑ u ∈ heavy, b u * ((recip u ω).card : ℝ) / (D : ℝ)
  have hY_le_one : ∀ ω : Ω, Y ω ≤ 1 := by
    intro ω
    calc
      Y ω ≤ ∑ u ∈ heavy, b u * 1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hrc : ((recip u ω).card : ℝ) ≤ (D : ℝ) := by
          have hsub : recip u ω ⊆ Γ ω u := fun w hw =>
            (Finset.mem_inter.1 (Finset.mem_erase.1 (Finset.mem_sdiff.1 hw).1).2).1
          exact_mod_cast ((Finset.card_le_card hsub).trans (hRules.gamma_card_le ω u))
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hrc (le_of_lt hD_pos)) (hb_nonneg u)
      _ = 1 - β := by simp only [mul_one]; exact hsum_heavy
      _ ≤ 1 := by linarith
  have hEY_lb : (1 - β) / (2 * B) ≤ μ.expect Y := by
    dsimp [Y]
    rw [μ.expect_sum]
    calc
      (1 - β) / (2 * B) = ∑ u ∈ heavy, b u * (((D : ℝ) / (2 * B)) / (D : ℝ)) := by
        have hsimp : ((D : ℝ) / (2 * B)) / (D : ℝ) = 1 / (2 * B) := by
          field_simp [ne_of_gt hD_pos, ne_of_gt hBpos]
        rw [hsimp, ← Finset.sum_mul, hsum_heavy]
        ring
      _ ≤ ∑ u ∈ heavy, μ.expect (fun ω => b u * ((recip u ω).card : ℝ) / (D : ℝ)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hrew : (fun ω => b u * ((recip u ω).card : ℝ) / (D : ℝ)) =
            (fun ω => (b u / (D : ℝ)) * ((recip u ω).card : ℝ)) := by funext ω; ring
        rw [hrew, μ.expect_const_mul]
        have := mul_le_mul_of_nonneg_left (hrecip_exp u hu)
          (div_nonneg (hb_nonneg u) (le_of_lt hD_pos))
        linarith [show (b u / (D : ℝ)) * ((D : ℝ) / (2 * B)) =
          b u * (((D : ℝ) / (2 * B)) / (D : ℝ)) by ring]
  have hδ_heavy_pt : ∀ ω : Ω, (Y ω - β) / 2 ≤ δ ω := by
    intro ω
    dsimp [δ, colPairRelDrop]
    split_ifs with hundist'
    · by_cases hYβ : Y ω ≤ β
      · have hmono := colPairWeight_mono_append tracked hRules.col_append_refines hRules.vis_univ hundist'
        have hW'_pos : 0 < colPairWeight Vis tracked col (pins ++ stepPins ω) x y :=
          lt_of_lt_of_le hW_pos hmono
        have hdiv : W / colPairWeight Vis tracked col (pins ++ stepPins ω) x y ≤ 1 :=
          div_le_one_of_le₀ hmono (le_of_lt hW'_pos)
        linarith
      · have hYgt : β < Y ω := lt_of_not_ge hYβ
        let W' : ℝ := colPairWeight Vis tracked col (pins ++ stepPins ω) x y
        let a' : R → ℝ := fun w => colElemWeight Vis col (pins ++ stepPins ω) x y w
        have ha'_nonneg : ∀ w : R, 0 ≤ a' w :=
          fun w => colElemWeight_nonneg Vis col (pins ++ stepPins ω) x y w
        have ha'_mono : ∀ w : R, a w ≤ a' w :=
          fun w => colElemWeight_mono_append hRules.col_append_refines hRules.vis_univ hundist' w
        have hHeavyKeep : (1 - β) * W ≤ ∑ u ∈ heavy, a' u := by
          calc
            (1 - β) * W = ∑ u ∈ heavy, b u * W := by rw [← Finset.sum_mul, hsum_heavy]
            _ = ∑ u ∈ heavy, a u := by
              refine Finset.sum_congr rfl fun u _ => ?_
              dsimp [b]; exact div_mul_cancel₀ _ (ne_of_gt hW_pos)
            _ ≤ ∑ u ∈ heavy, a' u := Finset.sum_le_sum fun u _ => ha'_mono u
        have hLightGain : Y ω * W ≤ ∑ w ∈ light, a' w := by
          have hsub_union : heavy.biUnion (fun u => recip u ω) ⊆ light := by
            intro w hw
            rcases Finset.mem_biUnion.1 hw with ⟨u, hu, hwu⟩
            exact hrecip_sub_light u hu ω hwu
          have hRecipLower : ∀ u ∈ heavy, ∀ w ∈ recip u ω, a u / (D : ℝ) ≤ a' w := by
            intro u hu w hw
            rcases hS_spec u (hHeavyPos u hu) with ⟨hWL, _, haEq⟩
            rcases Finset.mem_sdiff.1 hw with ⟨hw_er, hw_not⟩
            have hw_γu : w ∈ Γ ω u := (Finset.mem_inter.1 (Finset.mem_erase.1 hw_er).2).1
            have hw_not_Su : w ∉ relImage (Γ ω) (S u) := fun hmem =>
              hw_not (Finset.mem_biUnion.2 <| by
                rcases Finset.mem_biUnion.1 hmem with ⟨v, hv, hwv⟩
                exact ⟨v, Finset.mem_union.2 (Or.inl hv), hwv⟩)
            have hWL' : IsColWitnessList Vis col (pins ++ stepPins ω) x y w (relImage (Γ ω) (S u)) :=
              hRules.transfer ω pins x y u w (S u) hne hundist' hWL
                (Finset.mem_sdiff.2 ⟨hw_γu, hw_not_Su⟩)
            have hT'pos : (0 : ℝ) < ((relImage (Γ ω) (S u)).card : ℝ) := by
              exact_mod_cast (isColWitnessList_card_pos hRules.vis_univ hundist' hWL')
            have hT'ub : ((relImage (Γ ω) (S u)).card : ℝ) ≤ (D : ℝ) * ((S u).card : ℝ) := by
              have hnat : (relImage (Γ ω) (S u)).card ≤ D * (S u).card := by
                calc
                  (relImage (Γ ω) (S u)).card ≤ ∑ v ∈ S u, (Γ ω v).card :=
                    Finset.card_biUnion_le
                  _ ≤ ∑ _v ∈ S u, D :=
                    Finset.sum_le_sum fun v _ => hRules.gamma_card_le ω v
                  _ = D * (S u).card := by simp [Nat.mul_comm]
              exact_mod_cast hnat
            have ha'w := le_colElemWeight_of_isColWitnessList hRules.vis_univ hundist' hWL'
            have h1 : a u / (D : ℝ) ≤ 1 / ((relImage (Γ ω) (S u)).card : ℝ) := by
              rw [haEq, div_div]
              refine one_div_le_one_div_of_le hT'pos ?_
              linarith
            exact h1.trans ha'w
          calc
            Y ω * W = ∑ u ∈ heavy, ((recip u ω).card : ℝ) * (a u / (D : ℝ)) := by
              dsimp [Y]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              dsimp [b]
              calc
                a u / W * ↑(recip u ω).card / ↑D * W
                    = (a u / W * W) * (↑(recip u ω).card / ↑D) := by ring
                _ = a u * (↑(recip u ω).card / ↑D) := by rw [div_mul_cancel₀ _ (ne_of_gt hW_pos)]
                _ = ↑(recip u ω).card * (a u / ↑D) := by ring
            _ = ∑ u ∈ heavy, ∑ _w ∈ recip u ω, (a u / (D : ℝ)) := by simp
            _ ≤ ∑ u ∈ heavy, ∑ w ∈ recip u ω, a' w :=
              Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hRecipLower u hu w hw
            _ = ∑ w ∈ heavy.biUnion (fun u => recip u ω), a' w :=
              (Finset.sum_biUnion (hrecip_disj ω)).symm
            _ ≤ ∑ w ∈ light, a' w :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun w _ _ => ha'_nonneg w)
        have hW'_split : W' = (∑ w ∈ light, a' w) + (∑ u ∈ heavy, a' u) := by
          dsimp [W', colPairWeight]
          rw [← hunion_lh, Finset.sum_union hdisj_lh]
        have hW'_lb : (1 - β + Y ω) * W ≤ W' := by linarith
        have h1pos : 1 < 1 - β + Y ω := by linarith
        have h1le2 : 1 - β + Y ω ≤ 2 := by linarith [hβ_nonneg, hY_le_one ω]
        have hW'_pos : 0 < W' := lt_of_lt_of_le (by nlinarith) hW'_lb
        have hratio : W / W' ≤ 1 / (1 - β + Y ω) := by
          rw [div_le_div_iff₀ hW'_pos (by linarith)]
          linarith
        have hfrac : (Y ω - β) / 2 ≤ 1 - 1 / (1 - β + Y ω) := by
          have hsub1 : 1 - 1 / (1 - β + Y ω) = (Y ω - β) / (1 - β + Y ω) := by
            rw [one_sub_div (show 1 - β + Y ω ≠ 0 by linarith)]
            ring
          rw [hsub1, div_le_div_iff₀ (by norm_num) (by linarith)]
          nlinarith
        linarith
    · have hY1 := hY_le_one ω
      linarith
  have hHeavyExp : (μ.expect Y - β) / 2 ≤ μ.expect δ := by
    have hexp := μ.expect_mono hδ_heavy_pt
    have hlhs : μ.expect (fun ω => (Y ω - β) / 2) = (μ.expect Y - β) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [μ.expect_mul_const, μ.expect_sub, μ.expect_const]
    linarith
  have h1 : ((1 - β) / (2 * B) - β) / 2 ≤ μ.expect δ := by
    have : ((1 - β) / (2 * B) - β) / 2 ≤ (μ.expect Y - β) / 2 := by linarith
    exact this.trans hHeavyExp
  have h2 : (1 - (1 + 2 * B) * β) / (4 * B) = ((1 - β) / (2 * B) - β) / 2 := by
    field_simp [ne_of_gt hBpos]; ring
  rw [← h2, div_le_iff₀ (by positivity)] at h1
  change 1 ≤ 4 * B * μ.expect δ + (1 + 2 * B) * β
  linarith

/-- Abstract randomized list-progress lemma over arbitrary finite witness carriers `R`. -/
theorem col_progress_lemma {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ)
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D : ℕ) (B η : ℝ)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hRules : ObeysColListRules Vis col stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → col pins x = col pins y →
      1 / B ≤ colPairWeight Vis tracked col pins x y)
    (hPosLabel : ∀ (ω : Ω) (r : R), 0 < ρ ω r → 4 * B ≤ ρ ω r)
    (hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ ω r))
    (hExpPair : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ρ ω r * ρ ω r') ≤ B)
    (hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ ω r) ^ 2) ≤ B)
    (hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)))
    (hExpOverlap : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ))
    (pins : List V) (x y : V) (hne : x ≠ y) (hundist : col pins x = col pins y) :
    1 / (64 * B ^ 4) ≤ μ.expect (fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) x y) := by
  classical
  have hBpos : 0 < B := by linarith
  have hW_pos : 0 < colPairWeight Vis tracked col pins x y :=
    lt_of_lt_of_le (by positivity) (hWeightLB pins x y hne hundist)
  let δ : Ω → ℝ := fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) x y
  have hδ_nonneg : ∀ ω : Ω, 0 ≤ δ ω := by
    intro ω
    dsimp [δ, colPairRelDrop]
    split_ifs with hEq
    · have hmono := colPairWeight_mono_append tracked hRules.col_append_refines hRules.vis_univ hEq
      have hW'_pos : 0 < colPairWeight Vis tracked col (pins ++ stepPins ω) x y :=
        lt_of_lt_of_le hW_pos hmono
      have hdiv := div_le_one_of_le₀ hmono (le_of_lt hW'_pos)
      linarith
    · norm_num
  have hLight := col_progress_light_bound μ Vis tracked col stepPins ρ Γ D B η hB hη hRules
    hWeightLB hPosLabel hExpRho hExpPair hExpSq pins x y hne hundist
  have hHeavy := col_progress_heavy_bound μ Vis tracked col stepPins ρ Γ D B η hB hη hRules
    hWeightLB hExpReach hExpOverlap pins x y hne hundist
  dsimp only at hLight hHeavy
  have hPoly : 1 ≤ (4 * B + (1 + 2 * B) * (8 * B + 20 * B ^ 3)) * μ.expect δ := by
    have hmul := mul_le_mul_of_nonneg_left hLight (show (0 : ℝ) ≤ 1 + 2 * B by positivity)
    linarith
  have h64 : 4 * B + (1 + 2 * B) * (8 * B + 20 * B ^ 3) ≤ 64 * B ^ 4 := by
    have hident : 64 * B ^ 4 - (4 * B + (1 + 2 * B) * (8 * B + 20 * B ^ 3)) =
        (B - 2) * (24 * B ^ 3 + 28 * B ^ 2 + 40 * B + 68) + 136 := by ring
    have hB3_pos : 0 < 24 * B ^ 3 + 28 * B ^ 2 + 40 * B + 68 := by positivity
    nlinarith [hB, hB3_pos]
  have hδ0 : 0 ≤ μ.expect δ := μ.expect_nonneg hδ_nonneg
  have hFinal : 1 ≤ 64 * B ^ 4 * μ.expect δ := by nlinarith
  have hB2 : 4 ≤ B ^ 2 := by nlinarith [hB]
  have h64pos : (0 : ℝ) < 64 * B ^ 4 := by nlinarith [hB2]
  rw [div_le_iff₀ h64pos]
  linarith

/-! ## Potential-Decay Iteration Theorem -/

/-- Potential-decay iteration theorem: bounded-length random steps satisfying `col_progress_lemma`
produce a discrete coloring `col pins` using at most
`k * (Nat.floor (64 * B^4 * Real.log (2 * B * |tracked| * |V|^2)) + 1)` individualized vertices. -/
theorem exists_discrete_pins_of_col_progress {Ω V R : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (col : List V → V → ℕ)
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D k : ℕ) (B η : ℝ)
    (hCardV : 2 ≤ Fintype.card V) (hTrackedPos : tracked.Nonempty)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hLen : ∀ ω : Ω, (stepPins ω).length ≤ k)
    (hRules : ObeysColListRules Vis col stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → col pins x = col pins y →
      1 / B ≤ colPairWeight Vis tracked col pins x y)
    (hPosLabel : ∀ (ω : Ω) (r : R), 0 < ρ ω r → 4 * B ≤ ρ ω r)
    (hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ ω r))
    (hExpPair : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ρ ω r * ρ ω r') ≤ B)
    (hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ ω r) ^ 2) ≤ B)
    (hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)))
    (hExpOverlap : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ)) :
    ∃ pins : List V,
      pins.length ≤
        k * (Nat.floor (64 * B ^ 4 *
          Real.log (2 * B * (tracked.card : ℝ) * ((Fintype.card V : ℝ) ^ 2))) + 1) ∧
      IsDiscrete (col pins) := by
  classical
  have hBpos : 0 < B := by linarith
  have hB2 : 4 ≤ B ^ 2 := by nlinarith [hB]
  have h64B4_ge1 : (1 : ℝ) ≤ 64 * B ^ 4 := by nlinarith [hB2]
  have h64B4_pos : (0 : ℝ) < 64 * B ^ 4 := lt_of_lt_of_le zero_lt_one h64B4_ge1
  let Φ : List V → ℝ := colPotential Vis tracked col
  let cDrop : ℝ := 1 - 1 / (64 * B ^ 4)
  have hcDrop_nonneg : 0 ≤ cDrop := by
    dsimp [cDrop]
    have hdiv : 1 / (64 * B ^ 4) ≤ 1 := div_le_one_of_le₀ h64B4_ge1 (le_of_lt h64B4_pos)
    linarith
  have hStep : ∀ pins : List V, ∃ ω : Ω, Φ (pins ++ stepPins ω) ≤ cDrop * Φ pins := by
    intro pins
    let U := (Finset.univ ×ˢ Finset.univ).filter
      (fun p : V × V => p.1 ≠ p.2 ∧ col pins p.1 = col pins p.2)
    have hPotEq : ∀ ω : Ω,
        Φ (pins ++ stepPins ω) =
          ∑ p ∈ U, (1 / colPairWeight Vis tracked col pins p.1 p.2) *
            (1 - colPairRelDrop Vis tracked col pins (stepPins ω) p.1 p.2) := by
      intro ω
      let U' := (Finset.univ ×ˢ Finset.univ).filter
        (fun p : V × V => p.1 ≠ p.2 ∧
          col (pins ++ stepPins ω) p.1 = col (pins ++ stepPins ω) p.2)
      have hsub : U' ⊆ U := by
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hmem, hne, hEq'⟩
        exact Finset.mem_filter.2 ⟨hmem, hne, hRules.col_append_refines pins (stepPins ω) p.1 p.2 hEq'⟩
      dsimp [Φ, colPotential]
      change ∑ p ∈ U', 1 / colPairWeight Vis tracked col (pins ++ stepPins ω) p.1 p.2 = _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases Finset.mem_filter.1 hp with ⟨_, hne, hEq'⟩
        have hEq : col pins p.1 = col pins p.2 :=
          hRules.col_append_refines pins (stepPins ω) p.1 p.2 hEq'
        have hWpos : 0 < colPairWeight Vis tracked col pins p.1 p.2 :=
          lt_of_lt_of_le (by positivity) (hWeightLB pins p.1 p.2 hne hEq)
        dsimp [colPairRelDrop]
        simp only [hEq', ↓reduceIte]
        have hW'pos : 0 < colPairWeight Vis tracked col (pins ++ stepPins ω) p.1 p.2 :=
          lt_of_lt_of_le hWpos (colPairWeight_mono_append tracked hRules.col_append_refines hRules.vis_univ hEq')
        field_simp [ne_of_gt hWpos, ne_of_gt hW'pos]
        ring
      · intro p hpU hpNotU'
        have hNotEq' : ¬ (col (pins ++ stepPins ω) p.1 =
            col (pins ++ stepPins ω) p.2) := by
          intro hEq'
          apply hpNotU'
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hpU).1, (Finset.mem_filter.1 hpU).2.1, hEq'⟩
        dsimp [colPairRelDrop]
        simp only [hNotEq', ↓reduceIte]
        ring
    have hExpPot : μ.expect (fun ω => Φ (pins ++ stepPins ω)) ≤ cDrop * Φ pins := by
      conv_lhs => rw [show (fun ω => Φ (pins ++ stepPins ω)) = _ from funext hPotEq]
      rw [μ.expect_sum]
      calc
        ∑ p ∈ U, μ.expect (fun ω =>
            (1 / colPairWeight Vis tracked col pins p.1 p.2) *
              (1 - colPairRelDrop Vis tracked col pins (stepPins ω) p.1 p.2))
            = ∑ p ∈ U, (1 / colPairWeight Vis tracked col pins p.1 p.2) *
                (1 - μ.expect (fun ω => colPairRelDrop Vis tracked col pins (stepPins ω) p.1 p.2)) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [μ.expect_const_mul, μ.expect_sub, μ.expect_const]
        _ ≤ ∑ p ∈ U, (1 / colPairWeight Vis tracked col pins p.1 p.2) * cDrop := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.1 hp with ⟨_, hne, hEq⟩
          have hWpos : 0 < colPairWeight Vis tracked col pins p.1 p.2 :=
            lt_of_lt_of_le (by positivity) (hWeightLB pins p.1 p.2 hne hEq)
          have hProg := col_progress_lemma μ Vis tracked col stepPins ρ Γ D B η hB hη hRules
            hWeightLB hPosLabel hExpRho hExpPair hExpSq hExpReach hExpOverlap pins p.1 p.2 hne hEq
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [cDrop]
          linarith
        _ = cDrop * Φ pins := by
          rw [← Finset.sum_mul, mul_comm]
          rfl
    rcases μ.exists_le_expect (fun ω => Φ (pins ++ stepPins ω)) with ⟨ω, hω⟩
    exact ⟨ω, hω.trans hExpPot⟩
  let M_arg : ℝ := 2 * B * (tracked.card : ℝ) * ((Fintype.card V : ℝ) ^ 2)
  let T : ℕ := Nat.floor (64 * B ^ 4 * Real.log M_arg) + 1
  have hIter : ∀ t : ℕ, ∃ pins : List V,
      pins.length ≤ k * t ∧ Φ pins ≤ cDrop ^ t * Φ [] := by
    intro t
    induction t with
    | zero =>
      refine ⟨[], by simp, by simp⟩
    | succ m ih =>
      rcases ih with ⟨pins, hlen, hpot⟩
      rcases hStep pins with ⟨ω, hω⟩
      refine ⟨pins ++ stepPins ω, ?_, ?_⟩
      · rw [List.length_append]
        have := hLen ω
        linarith
      · calc
          Φ (pins ++ stepPins ω) ≤ cDrop * Φ pins := hω
          _ ≤ cDrop * (cDrop ^ m * Φ []) := mul_le_mul_of_nonneg_left hpot hcDrop_nonneg
          _ = cDrop ^ (m + 1) * Φ [] := by rw [pow_succ']; ring
  rcases hIter T with ⟨pins, hlen, hpot⟩
  refine ⟨pins, hlen, ?_⟩
  have hΦ0 : Φ [] ≤ B * ((Fintype.card V : ℝ) ^ 2) := by
    dsimp [Φ, colPotential]
    let U0 := (Finset.univ ×ˢ Finset.univ).filter
      (fun p : V × V => p.1 ≠ p.2 ∧ col [] p.1 = col [] p.2)
    calc
      ∑ p ∈ U0, 1 / colPairWeight Vis tracked col [] p.1 p.2 ≤ ∑ _p ∈ U0, B := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_filter.1 hp with ⟨_, hne, hEq⟩
        have hWlb := hWeightLB [] p.1 p.2 hne hEq
        have hWpos : 0 < colPairWeight Vis tracked col [] p.1 p.2 :=
          lt_of_lt_of_le (by positivity) hWlb
        rw [div_le_iff₀ hWpos]
        have := (div_le_iff₀ hBpos).1 hWlb
        linarith
      _ = (U0.card : ℝ) * B := by simp
      _ ≤ (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).card : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hBpos)
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _))
      _ = B * ((Fintype.card V : ℝ) ^ 2) := by
        simp
        ring
  have hTrPosNat : 1 ≤ tracked.card := Finset.one_le_card.2 hTrackedPos
  have hTrPos : (0 : ℝ) < (tracked.card : ℝ) := by exact_mod_cast hTrPosNat
  have hVge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hCardV
  have hM_gt1 : 1 < M_arg := by
    dsimp [M_arg]
    have hTr1 : (1 : ℝ) ≤ (tracked.card : ℝ) := by exact_mod_cast hTrPosNat
    have hV2 : (4 : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2) := by nlinarith [hVge2]
    have hBT : 2 ≤ B * (tracked.card : ℝ) := by nlinarith [hB, hTr1]
    nlinarith [hV2, hBT]
  have hM_pos : 0 < M_arg := lt_trans zero_lt_one hM_gt1
  have hT_gt : 64 * B ^ 4 * Real.log M_arg < (T : ℝ) := by
    dsimp [T]
    push_cast
    exact Nat.lt_floor_add_one (64 * B ^ 4 * Real.log M_arg)
  have hcDrop_exp : cDrop ≤ Real.exp (- (1 / (64 * B ^ 4))) := by
    dsimp [cDrop]
    linarith [Real.add_one_le_exp (- (1 / (64 * B ^ 4)))]
  have hpow_exp : cDrop ^ T ≤ Real.exp (- ((T : ℝ) / (64 * B ^ 4))) := by
    calc
      cDrop ^ T ≤ (Real.exp (- (1 / (64 * B ^ 4)))) ^ T :=
        pow_le_pow_left₀ hcDrop_nonneg hcDrop_exp T
      _ = Real.exp ((T : ℝ) * (- (1 / (64 * B ^ 4)))) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp (- ((T : ℝ) / (64 * B ^ 4))) := by congr 1; ring
  have hexp_lt : Real.exp (- ((T : ℝ) / (64 * B ^ 4))) < 1 / M_arg := by
    have harg_lt : - ((T : ℝ) / (64 * B ^ 4)) < - Real.log M_arg := by
      have : Real.log M_arg < (T : ℝ) / (64 * B ^ 4) := by
        rw [lt_div_iff₀ h64B4_pos]
        linarith
      linarith
    calc
      Real.exp (- ((T : ℝ) / (64 * B ^ 4))) < Real.exp (- Real.log M_arg) :=
        Real.exp_lt_exp.2 harg_lt
      _ = (Real.exp (Real.log M_arg))⁻¹ := Real.exp_neg _
      _ = 1 / M_arg := by rw [Real.exp_log hM_pos, one_div]
  have hΦ_final_lt : Φ pins < 1 / (tracked.card : ℝ) := by
    have hBV_pos : 0 < B * ((Fintype.card V : ℝ) ^ 2) := by positivity
    calc
      Φ pins ≤ cDrop ^ T * Φ [] := hpot
      _ ≤ cDrop ^ T * (B * ((Fintype.card V : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hΦ0 (pow_nonneg hcDrop_nonneg T)
      _ ≤ Real.exp (- ((T : ℝ) / (64 * B ^ 4))) * (B * ((Fintype.card V : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpow_exp (le_of_lt hBV_pos)
      _ < (1 / M_arg) * (B * ((Fintype.card V : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_right hexp_lt hBV_pos
      _ = 1 / (2 * (tracked.card : ℝ)) := by
        dsimp [M_arg]
        field_simp [ne_of_gt hBpos, ne_of_gt hTrPos, show (Fintype.card V : ℝ) ≠ 0 by linarith]
      _ < 1 / (tracked.card : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hTrPos]
        linarith
  intro u v huv
  by_contra hne_uv
  let Uf := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : V × V => p.1 ≠ p.2 ∧ col pins p.1 = col pins p.2)
  have hmemUf : (u, v) ∈ Uf :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ u, Finset.mem_univ v⟩, hne_uv, huv⟩
  have hterm_ge : 1 / (tracked.card : ℝ) ≤ 1 / colPairWeight Vis tracked col pins u v := by
    have hWpos : 0 < colPairWeight Vis tracked col pins u v :=
      lt_of_lt_of_le (by positivity) (hWeightLB pins u v hne_uv huv)
    have hWub := colPairWeight_le_card tracked hRules.vis_univ huv
    exact one_div_le_one_div_of_le hWpos hWub
  have hΦ_ge : 1 / colPairWeight Vis tracked col pins u v ≤ Φ pins := by
    let fPot : V × V → ℝ := fun p => 1 / colPairWeight Vis tracked col pins p.1 p.2
    have hsingle : fPot (u, v) ≤ ∑ p ∈ Uf, fPot p := by
      refine Finset.single_le_sum (f := fPot) (fun p hp => ?_) hmemUf
      rcases Finset.mem_filter.1 hp with ⟨_, hne_p, hEq_p⟩
      have hWpos : 0 < colPairWeight Vis tracked col pins p.1 p.2 :=
        lt_of_lt_of_le (by positivity) (hWeightLB pins p.1 p.2 hne_p hEq_p)
      dsimp [fPot]
      positivity
    exact hsingle
  linarith

/-! ## Specialization to Undirected Simple Graphs (`wlColor G`) -/

/-- Witness list with respect to `wlColor G` on an undirected graph `G`. -/
abbrev IsWitnessList {V R : Type*} [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) (x y : V) (r : R) (S : Finset R) : Prop :=
  IsColWitnessList Vis (wlColor G) pins x y r S

/-- Shortest reciprocal witness-list weight for `r : R` under `wlColor G`. -/
noncomputable abbrev elemWeight {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) (x y : V) (r : R) : ℝ :=
  colElemWeight Vis (wlColor G) pins x y r

/-- Total witness-list weight over `tracked` under `wlColor G`. -/
noncomputable abbrev pairWeight {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) (x y : V) : ℝ :=
  colPairWeight Vis tracked (wlColor G) pins x y

lemma elemWeight_nonneg {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (G : SimpleGraph V) [DecidableRel G.Adj]
    (pins : List V) (x y : V) (r : R) :
    0 ≤ elemWeight Vis G pins x y r :=
  colElemWeight_nonneg Vis (wlColor G) pins x y r

lemma le_elemWeight_of_isWitnessList {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hUniv : ∀ p : List V, Vis (wlColor G p) Finset.univ)
    {pins : List V} {x y : V} {r : R} {S : Finset R}
    (hundist : wlColor G pins x = wlColor G pins y)
    (hS : IsWitnessList Vis G pins x y r S) :
    1 / (S.card : ℝ) ≤ elemWeight Vis G pins x y r :=
  le_colElemWeight_of_isColWitnessList hUniv hundist hS

/-- Symmetric graph specialization of `ObeysColListRules` for `wlColor G`. -/
structure ObeysListRules {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R) (D : ℕ) : Prop where
  D_pos : 1 ≤ D
  vis_univ : ∀ pins : List V, Vis (wlColor G pins) Finset.univ
  rho_nonneg : ∀ (ω : Ω) (r : R), 0 ≤ ρ ω r
  gamma_symm : ∀ (ω : Ω) (r₁ r₂ : R), r₂ ∈ Γ ω r₁ ↔ r₁ ∈ Γ ω r₂
  gamma_self : ∀ (ω : Ω) (r : R), (Γ ω r).Nonempty → r ∈ Γ ω r
  gamma_card_le : ∀ (ω : Ω) (r : R), (Γ ω r).card ≤ D
  restriction : ∀ (ω : Ω) (pins : List V) (x y : V) (r : R) (S : Finset R),
    x ≠ y →
    wlColor G (pins ++ stepPins ω) x = wlColor G (pins ++ stepPins ω) y →
    IsWitnessList Vis G pins x y r S →
    0 < ρ ω r →
    IsWitnessList Vis G (pins ++ stepPins ω) x y r (S.filter (fun r' => ρ ω r' = ρ ω r))
  transfer : ∀ (ω : Ω) (pins : List V) (x y : V) (r w : R) (S : Finset R),
    x ≠ y →
    wlColor G (pins ++ stepPins ω) x = wlColor G (pins ++ stepPins ω) y →
    IsWitnessList Vis G pins x y r S →
    w ∈ Γ ω r \ relImage (Γ ω) S →
    IsWitnessList Vis G (pins ++ stepPins ω) x y w (relImage (Γ ω) S)

lemma ObeysListRules.toObeysColListRules {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    {Vis : (V → ℕ) → Finset R → Prop} {G : SimpleGraph V} [DecidableRel G.Adj]
    {stepPins : Ω → List V} {ρ : Ω → R → ℝ} {Γ : Ω → R → Finset R} {D : ℕ}
    (h : ObeysListRules Vis G stepPins ρ Γ D) :
    ObeysColListRules Vis (wlColor G) stepPins ρ Γ D where
  D_pos := h.D_pos
  col_append_refines := wlColor_append_refines G
  vis_univ := h.vis_univ
  rho_nonneg := h.rho_nonneg
  gamma_recip_self := fun ω u w hw => h.gamma_self ω w ⟨u, (h.gamma_symm ω u w).1 hw⟩
  gamma_card_le := h.gamma_card_le
  restriction := h.restriction
  transfer := h.transfer

/-- Potential-decay iteration theorem for `wlColor G`. -/
theorem exists_discrete_pins_of_progress {Ω V R : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D k : ℕ) (B η : ℝ)
    (hCardV : 2 ≤ Fintype.card V) (hTrackedPos : tracked.Nonempty)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hLen : ∀ ω : Ω, (stepPins ω).length ≤ k)
    (hRules : ObeysListRules Vis G stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → wlColor G pins x = wlColor G pins y →
      1 / B ≤ pairWeight Vis tracked G pins x y)
    (hPosLabel : ∀ (ω : Ω) (r : R), 0 < ρ ω r → 4 * B ≤ ρ ω r)
    (hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ ω r))
    (hExpPair : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ρ ω r * ρ ω r') ≤ B)
    (hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ ω r) ^ 2) ≤ B)
    (hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)))
    (hExpOverlap : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ)) :
    ∃ pins : List V,
      pins.length ≤
        k * (Nat.floor (64 * B ^ 4 *
          Real.log (2 * B * (tracked.card : ℝ) * ((Fintype.card V : ℝ) ^ 2))) + 1) ∧
      IsDiscrete (wlColor G pins) :=
  exists_discrete_pins_of_col_progress μ Vis tracked (wlColor G) stepPins ρ Γ D k B η
    hCardV hTrackedPos hB hη hLen hRules.toObeysColListRules hWeightLB hPosLabel hExpRho
    hExpPair hExpSq hExpReach hExpOverlap

end TruthMines.Results.CliqueGeometrySplitting
