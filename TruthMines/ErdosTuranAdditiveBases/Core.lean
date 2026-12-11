import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Erdős–Turán Conjecture on Additive Bases: Core Definitions & Non-Weakening Reductions

This module formalizes the ordered representation function `repCount A n` for subsets
`A : Set ℕ`, the notions of asymptotic and strict additive bases of order 2, the exact
Erdős–Turán Conjecture on Additive Bases (1941), and non-weakening reductions:

1. `erdosTuran_iff_limsup`: Unboundedness of `repCount A` is equivalent to
   `∀ K M, ∃ n ≥ M, K < repCount A n`.
2. `erdosTuran_iff_strictBasis`: The Erdős–Turán conjecture for asymptotic bases is
   equivalent to the same conjecture restricted to strict bases (`∀ n, 1 ≤ repCount A n`),
   because prepending `{0, ..., N₀ - 1}` increases `repCount` by at most `2 * N₀`.
3. `repCount_finiteWindow`: Finite-window truncation preserves `repCount` on `[0, L]`.
-/

namespace TruthMines.ErdosTuranAdditiveBases

open Classical

/-- The ordered representation count `r_A(n) = #{(a, b) ∈ A × A : a + b = n}`. -/
noncomputable def repCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ (n - a) ∈ A)).card

/-- Equivalent characterization via pairs `(a, b)` in `[0, n] × [0, n]`. -/
theorem repCount_eq_card_prod (A : Set ℕ) (n : ℕ) :
    repCount A n =
      (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
        (fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n)).card := by
  unfold repCount
  symm
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨ha, _⟩, hA1, hA2, hsum⟩
    refine ⟨ha, hA1, ?_⟩
    have : n - p.1 = p.2 := by omega
    rw [this]
    exact hA2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter] at hp₁ hp₂
    ext
    · exact h
    · have h1 : p₁.1 + p₁.2 = n := hp₁.2.2.2
      have h2 : p₂.1 + p₂.2 = n := hp₂.2.2.2
      omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    refine ⟨(a, n - a), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ha.1, by omega⟩, ha.2.1, ha.2.2, by omega⟩

/-- `A` is an asymptotic additive basis of order 2 if every sufficiently large `n`
has at least one representation `a + b = n` with `a, b ∈ A`. -/
def IsAsymptoticBasis2 (A : Set ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ repCount A n

/-- `A` is a strict additive basis of order 2 if every `n : ℕ` has at least one
representation `a + b = n` with `a, b ∈ A`. -/
def IsStrictBasis2 (A : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ repCount A n

lemma IsStrictBasis2.toAsymptotic {A : Set ℕ} (h : IsStrictBasis2 A) :
    IsAsymptoticBasis2 A :=
  ⟨0, fun n _ => h n⟩

/-- The Erdős–Turán Conjecture on Additive Bases (1941):
If `A ⊆ ℕ` is an asymptotic additive basis of order 2, then `repCount A` is unbounded. -/
def ErdosTuranAdditiveBasisConjecture : Prop :=
  ∀ A : Set ℕ, IsAsymptoticBasis2 A → ∀ K : ℕ, ∃ n : ℕ, K < repCount A n

/-- Strict-basis formulation of the Erdős–Turán Conjecture. -/
def ErdosTuranStrictBasisConjecture : Prop :=
  ∀ A : Set ℕ, IsStrictBasis2 A → ∀ K : ℕ, ∃ n : ℕ, K < repCount A n

/-- Boundedness of `repCount` on any finite prefix `[0, M)`. -/
lemma repCount_prefix_bounded (A : Set ℕ) (M : ℕ) :
    ∃ B : ℕ, ∀ n < M, repCount A n ≤ B := by
  induction M with
  | zero => exact ⟨0, fun n hn => by omega⟩
  | succ m ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max B (repCount A m), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact le_trans (hB n hlt) (le_max_left _ _)
    · exact le_max_right _ _

/-- Equivalence between unboundedness and `limsup = ∞` (`∀ K M, ∃ n ≥ M, K < repCount A n`). -/
theorem erdosTuran_iff_limsup (A : Set ℕ) :
    (∀ K : ℕ, ∃ n : ℕ, K < repCount A n) ↔
      (∀ K M : ℕ, ∃ n ≥ M, K < repCount A n) := by
  constructor
  · intro h K M
    rcases repCount_prefix_bounded A M with ⟨B, hB⟩
    rcases h (max K B) with ⟨n, hn⟩
    refine ⟨n, ?_, lt_of_le_of_lt (le_max_left K B) hn⟩
    by_contra hlt
    push Not at hlt
    have := hB n hlt
    omega
  · intro h K
    rcases h K 0 with ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- Adding `{0, ..., N₀ - 1}` to `A` increases `repCount` by at most `2 * N₀`. -/
lemma repCount_union_range_le (A : Set ℕ) (N₀ n : ℕ) :
    repCount (A ∪ {x | x < N₀}) n ≤ repCount A n + 2 * N₀ := by
  unfold repCount
  refine le_trans (Finset.card_le_card (t :=
    ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ (n - a) ∈ A)) ∪
      ((Finset.range N₀) ∪ (Finset.range N₀).image (fun b => n - b))) ?_) ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_union, Set.mem_ofPred_eq,
      Finset.mem_union, Finset.mem_image] at ha ⊢
    rcases ha with ⟨han, ha1, ha2⟩
    rcases ha1 with ha1 | ha1
    · rcases ha2 with ha2 | ha2
      · left; exact ⟨han, ha1, ha2⟩
      · right; right; refine ⟨n - a, ha2, by omega⟩
    · right; left; exact ha1
  · have hcard1 := Finset.card_union_le
      ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ (n - a) ∈ A))
      ((Finset.range N₀) ∪ (Finset.range N₀).image (fun b => n - b))
    have hcard2 := Finset.card_union_le (Finset.range N₀) ((Finset.range N₀).image (fun b => n - b))
    have himg : ((Finset.range N₀).image (fun b => n - b)).card ≤ N₀ :=
      le_trans Finset.card_image_le (by simp)
    have hrng : (Finset.range N₀).card = N₀ := Finset.card_range N₀
    omega

/-- Adding `{0, ..., N₀ - 1}` turns an asymptotic basis with threshold `N₀` into a strict basis. -/
lemma isStrictBasis2_union_range {A : Set ℕ} {N₀ : ℕ}
    (hA : ∀ n ≥ N₀, 1 ≤ repCount A n) :
    IsStrictBasis2 (A ∪ {x | x < N₀}) := by
  intro n
  by_cases hn : N₀ ≤ n
  · have hmono : repCount A n ≤ repCount (A ∪ {x | x < N₀}) n := by
      unfold repCount
      refine Finset.card_le_card ?_
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_union] at ha ⊢
      exact ⟨ha.1, Or.inl ha.2.1, Or.inl ha.2.2⟩
    exact le_trans (hA n hn) hmono
  · have hlt : n < N₀ := Nat.lt_of_not_le hn
    unfold repCount
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_union, Set.mem_ofPred_eq, Nat.sub_zero]
    exact ⟨Nat.zero_lt_succ n, Or.inr (by omega), Or.inr hlt⟩

/-- Non-weakening equivalence: Erdős–Turán for asymptotic bases holds if and only if
it holds for strict bases. -/
theorem erdosTuran_iff_strictBasis :
    ErdosTuranAdditiveBasisConjecture ↔ ErdosTuranStrictBasisConjecture := by
  constructor
  · intro h A hStrict K
    exact h A hStrict.toAsymptotic K
  · intro h A ⟨N₀, hN₀⟩ K
    let A' : Set ℕ := A ∪ {x | x < N₀}
    have hStrict : IsStrictBasis2 A' := isStrictBasis2_union_range hN₀
    rcases h A' hStrict (K + 2 * N₀) with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hbound := repCount_union_range_le A N₀ n
    dsimp [A'] at hn
    omega

/-- Finite-window preservation: truncating `A` to `A ∩ Set.Iic L` preserves `repCount A n`
for all `n ≤ L`. -/
theorem repCount_finiteWindow (A : Set ℕ) {L n : ℕ} (hn : n ≤ L) :
    repCount (A ∩ Set.Iic L) n = repCount A n := by
  unfold repCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨ha, ⟨haA, _⟩, ⟨hnaA, _⟩⟩
    exact ⟨ha, haA, hnaA⟩
  · rintro ⟨ha, haA, hnaA⟩
    exact ⟨ha, ⟨haA, by omega⟩, ⟨hnaA, by omega⟩⟩

end TruthMines.ErdosTuranAdditiveBases
