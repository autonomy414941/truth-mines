import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow

/-!
# Three-Color Cycle-Cover Necessity and Asymmetric Residual `5`-Flow Augmentation

Proves that any `(ZMod 2)`-cycle cover of `zeroEdges φ` avoiding at least one nonzero Klein-four
fiber collapses to `HasNowhereZeroIntFlow G 4` (`r_f(G) = 0`), and establishes the bidirectional
all-three-color `hasNowhereZeroIntFlow_five_of_signAlignedAugmentation` theorem for `r_f(G) ≥ 3`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Reusable Klein-Four Group Basis Helpers -/

lemma prod_fst_sum_zmod2 {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [ha, ih]

lemma prod_snd_sum_zmod2 {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2) :
    (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [ha, ih]

lemma klein_exists_second_nonzero :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ c₂ : ZMod 2 × ZMod 2, c₂ ≠ 0 ∧ c₂ ≠ c := by decide

/-- Linear automorphism of `ZMod 2 × ZMod 2` mapping two distinct nonzero elements `c₁, c₂` to
`(1, 0)` and `(0, 1)`, and `c₁ + c₂` to `(1, 1)`. -/
def kleinBasisMap (c₁ c₂ x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = 0 then (0, 0)
  else if x = c₁ then (1, 0)
  else if x = c₂ then (0, 1)
  else (1, 1)

lemma kleinBasisMap_zero :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, kleinBasisMap c₁ c₂ 0 = 0 := by decide

lemma kleinBasisMap_add :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∀ x y : ZMod 2 × ZMod 2,
        kleinBasisMap c₁ c₂ (x + y) = kleinBasisMap c₁ c₂ x + kleinBasisMap c₁ c₂ y := by decide

lemma kleinBasisMap_eq_zero_iff :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∀ x : ZMod 2 × ZMod 2, kleinBasisMap c₁ c₂ x = 0 ↔ x = 0 := by decide

lemma map_sum_klein {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2)
    (m : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (h0 : m 0 = 0) (hadd : ∀ x y, m (x + y) = m x + m y) :
    m (∑ a ∈ s, f a) = ∑ a ∈ s, m (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih => simp only [Finset.sum_insert ha, hadd, ih]

/-! ### Three-Color Necessity for `(ZMod 2)`-Cycle Covers of `zeroEdges φ` -/

private def zmod2ScaleKlein (c : ZMod 2 × ZMod 2) (x : ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = 0 then 0 else c

private lemma zmod2ScaleKlein_zero (c : ZMod 2 × ZMod 2) : zmod2ScaleKlein c 0 = 0 := rfl

private lemma zmod2ScaleKlein_add :
    ∀ (c : ZMod 2 × ZMod 2) (x y : ZMod 2),
      zmod2ScaleKlein c (x + y) = zmod2ScaleKlein c x + zmod2ScaleKlein c y := by decide

private lemma klein_add_ne_zero_of_ne :
    ∀ x c : ZMod 2 × ZMod 2, x ≠ c → x + c ≠ 0 := by decide

private lemma map_sum_zmod2_to_klein {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2) (c : ZMod 2 × ZMod 2) :
    zmod2ScaleKlein c (∑ a ∈ s, f a) = ∑ a ∈ s, zmod2ScaleKlein c (f a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, zmod2ScaleKlein_add, ih]

/-- **Color-Avoiding Cycle Cover Implies Nowhere-Zero `4`-Flow**:
if `φ : E → ZMod 2 × ZMod 2` is a Klein-four circulation on `G` and `η : E → ZMod 2` is a
`(ZMod 2)`-circulation covering `zeroEdges φ` whose support avoids a nonzero color `c ≠ 0`
(`∀ e, η e ≠ 0 → φ e ≠ c`), then shifting `φ` by `η · c` eliminates all zeros of `φ` and yields a
nowhere-zero integer `4`-flow on `G`. -/
theorem hasNowhereZeroIntFlow_four_of_kleinFour_cycleCover_avoiding_color
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {c : ZMod 2 × ZMod 2} (_hc : c ≠ 0)
    {η : E → ZMod 2} (hη : IsCirculation G η)
    (hcover : ∀ e ∈ zeroEdges φ, η e ≠ 0)
    (havoid : ∀ e : E, η e ≠ 0 → φ e ≠ c) :
    HasNowhereZeroIntFlow G 4 := by
  rw [hasNowhereZeroIntFlow_four_iff_kleinFour]
  let φ' : E → ZMod 2 × ZMod 2 := fun e => φ e + zmod2ScaleKlein c (η e)
  refine ⟨φ', ?_, fun e => ?_⟩
  · intro v
    dsimp [φ']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum_zmod2_to_klein _ _ c, ← map_sum_zmod2_to_klein _ _ c, hφ v, hη v]
  · dsimp [φ', zmod2ScaleKlein]
    by_cases hη0 : η e = 0
    · simp only [hη0, ↓reduceIte, add_zero]
      intro hφ0
      exact hcover e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hφ0⟩) hη0
    · simp only [hη0, ↓reduceIte]
      exact klein_add_ne_zero_of_ne (φ e) c (havoid e hη0)

/-- If a `(ZMod 2)`-circulation `η` covers `zeroEdges φ` while avoiding a nonzero color `c ≠ 0`,
then `flowResistance G = 0`. -/
theorem flowResistance_eq_zero_of_kleinFour_cycleCover_avoiding_color
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {c : ZMod 2 × ZMod 2} (hc : c ≠ 0)
    {η : E → ZMod 2} (hη : IsCirculation G η)
    (hcover : ∀ e ∈ zeroEdges φ, η e ≠ 0)
    (havoid : ∀ e : E, η e ≠ 0 → φ e ≠ c) :
    flowResistance G = 0 := by
  rcases hasNowhereZeroIntFlow_four_of_kleinFour_cycleCover_avoiding_color
      hφ hc hη hcover havoid with ⟨f, hf_circ, hf_nzb⟩
  have hle0 : flowResistance G ≤ 0 := by
    rw [flowResistance_le_iff]
    refine ⟨f, ⟨hf_circ, fun e => (hf_nzb e).2⟩, ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact (hf_nzb e).1 (Finset.mem_filter.mp he).2
  exact Nat.eq_zero_of_le_zero hle0

/-- **Three-Color Cycle-Cover Necessity on Graphs of Positive Flow Resistance (`r_f(G) ≥ 1`)**:
for any graph `G` with `1 ≤ flowResistance G`, any Klein-four circulation `φ` on `G`, any
`(ZMod 2)`-circulation `η` covering `zeroEdges φ`, and *every* nonzero Klein-four color `c ≠ 0`,
the support of `η` contains at least one edge of color `c`. -/
theorem exists_color_edge_of_kleinFour_cycleCover
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hrf : 1 ≤ flowResistance G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {η : E → ZMod 2} (hη : IsCirculation G η)
    (hcover : ∀ e ∈ zeroEdges φ, η e ≠ 0)
    (c : ZMod 2 × ZMod 2) (hc : c ≠ 0) :
    ∃ e : E, η e ≠ 0 ∧ φ e = c := by
  by_contra hno
  push Not at hno
  have h0 := flowResistance_eq_zero_of_kleinFour_cycleCover_avoiding_color hφ hc hη hcover hno
  omega

/-! ### All-Three-Color Asymmetric Residual Augmentation (`r_f(G) ≥ 3` Regime) -/

/-- **All-Three-Color Asymmetric Residual Augmentation for Nowhere-Zero `5`-Flows**:
if `ψ₁, ψ₂ : E → ℤ` are `{-1, 0, +1}`-circulations on `G` (lifting the two coordinates of a
Klein-four circulation `φ`) and `g : E → ℤ` is a residual integer circulation satisfying the
bidirectional slack bounds across all four `(ψ₁, ψ₂)` fibers—nonzero in `{±1, ±2, ±3, ±4}` on the
zero set `ψ₁ = ψ₂ = 0`, seven-value bidirectional slack on `(±1, 0)`, six-value bidirectional
slack on `(0, ±1)`, and sign-aligned `{0, ψ₂}` slack on `(±1, ±1)`—then `F = ψ₁ + 2 * ψ₂ + g` is
a nowhere-zero integer `5`-flow on `G`. -/
theorem hasNowhereZeroIntFlow_five_of_signAlignedAugmentation
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {ψ₁ ψ₂ g : E → ℤ}
    (hψ₁_circ : IsCirculation G ψ₁) (hψ₂_circ : IsCirculation G ψ₂) (hg_circ : IsCirculation G g)
    (hψ₁_abs : ∀ e : E, |ψ₁ e| ≤ 1) (hψ₂_abs : ∀ e : E, |ψ₂ e| ≤ 1)
    (hzero : ∀ e : E, ψ₁ e = 0 → ψ₂ e = 0 → g e ≠ 0 ∧ |g e| ≤ 4)
    (hboth : ∀ e : E, ψ₁ e ≠ 0 → ψ₂ e ≠ 0 → g e = 0 ∨ g e = ψ₂ e)
    (hψ₂_only : ∀ e : E, ψ₁ e = 0 → ψ₂ e ≠ 0 →
      g e = 0 ∨ g e = ψ₂ e ∨ g e = 2 * ψ₂ e ∨
      g e = -ψ₂ e ∨ g e = -3 * ψ₂ e ∨ g e = -4 * ψ₂ e)
    (hψ₁_only : ∀ e : E, ψ₂ e = 0 → ψ₁ e ≠ 0 →
      g e = 0 ∨ g e = ψ₁ e ∨ g e = 2 * ψ₁ e ∨ g e = 3 * ψ₁ e ∨
      g e = -2 * ψ₁ e ∨ g e = -3 * ψ₁ e ∨ g e = -4 * ψ₁ e) :
    HasNowhereZeroIntFlow G 5 := by
  let F : E → ℤ := fun e => ψ₁ e + 2 * ψ₂ e + g e
  have hF_circ : IsCirculation G F := by
    intro v
    dsimp [F]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ₁_circ v, hψ₂_circ v, hg_circ v]
  refine ⟨F, hF_circ, fun e => ?_⟩
  have h1 := hψ₁_abs e
  have h2 := hψ₂_abs e
  rw [abs_le] at h1 h2
  dsimp [F]
  by_cases h2z : ψ₂ e = 0
  · by_cases h1z : ψ₁ e = 0
    · rcases hzero e h1z h2z with ⟨hgnz, hgb⟩
      rw [abs_le] at hgb
      constructor
      · omega
      · rw [abs_lt]; omega
    · rcases hψ₁_only e h2z h1z with hg | hg | hg | hg | hg | hg | hg <;>
      · constructor
        · omega
        · rw [abs_lt]; omega
  · by_cases h1z : ψ₁ e = 0
    · rcases hψ₂_only e h1z h2z with hg | hg | hg | hg | hg | hg <;>
      · constructor
        · omega
        · rw [abs_lt]; omega
    · rcases hboth e h1z h2z with hg | hg <;>
      · constructor
        · omega
        · rw [abs_lt]; omega

end TruthMines.TutteFiveFlowConjecture
