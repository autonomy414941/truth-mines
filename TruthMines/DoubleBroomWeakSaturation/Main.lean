import TruthMines.DoubleBroomWeakSaturation.Barriers
import TruthMines.DoubleBroomWeakSaturation.ConstructivePercolation

/-!
# Main Theorems: Disproof of Vasquez's Conjecture 10 and Complete Double-Broom Classification

This module combines the structural barriers (`Barriers.lean`) and constructive percolation proofs
(`ConstructivePercolation.lean`) to establish:

1. **Infinite family of totally minimum weakly saturated even-backbone double brooms**
   (`doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated`):
   for every `rightLeaves ≥ 1` and `halfSpine ≥ 1`, `doubleBroom 1 rightLeaves (2 * halfSpine)` is
   totally minimum weakly saturated (and symmetrically `doubleBroom leftLeaves 1 (2 * halfSpine)`).
2. **Definitive refutation of Vasquez's Conjecture 10** (`not_vasquez_doubleBroom_conjecture` and
   `not_vasquez_doubleBroom_conjecture_parametric`):
   Conjecture 10 (`\label{con:double-broom}`) of Roman Vasquez, *Minimum Weakly Saturated Graphs and
   Bootstrap Percolation in General Host Graphs* (`arXiv:2609.01851`), is false both parametrically
   and up to graph isomorphism, already witnessed by the non-path `6`-vertex double broom
   `doubleBroom 1 2 2`.
3. **Complete if-and-only-if classification** (`doubleBroom_isMinimumWeaklySaturated_iff`):
   for all `leftLeaves ≥ 1`, `rightLeaves ≥ 1`, and `spineLen ≥ 1`,
   `IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen)` holds if and only if
   `(spineLen = 1 ∧ (leftLeaves ≤ 2 ∨ rightLeaves ≤ 2)) ∨ (Even spineLen ∧ (leftLeaves = 1 ∨ rightLeaves = 1)) ∨ (Odd spineLen ∧ 3 ≤ spineLen)`.
-/

set_option autoImplicit false

namespace TruthMines.DoubleBroomWeakSaturation

open SimpleGraph

/-- Every even-backbone single-leaf double broom `B(1, rightLeaves, 2 * halfSpine)` with
`rightLeaves ≥ 1` and `halfSpine ≥ 1` is totally minimum weakly saturated. -/
theorem doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated
    {rightLeaves halfSpine : ℕ} (hright : 1 ≤ rightLeaves) (hhalf : 1 ≤ halfSpine) :
    IsTotallyMinimumWeaklySaturated (doubleBroom 1 rightLeaves (2 * halfSpine)) :=
  singleLeaf_isTotallyMinimumWeaklySaturated hright (by omega)

/-- Symmetric single-leaf family: `B(leftLeaves, 1, 2 * halfSpine)` is totally minimum weakly
saturated for all `leftLeaves ≥ 1` and `halfSpine ≥ 1`. -/
theorem doubleBroom_rightSingleLeaf_even_isTotallyMinimumWeaklySaturated
    {leftLeaves halfSpine : ℕ} (hleft : 1 ≤ leftLeaves) (hhalf : 1 ≤ halfSpine) :
    IsTotallyMinimumWeaklySaturated (doubleBroom leftLeaves 1 (2 * halfSpine)) :=
  (singleLeaf_isTotallyMinimumWeaklySaturated hleft (by omega)).congr
    (doubleBroom_symm 1 leftLeaves (2 * halfSpine))

/-- No nondegenerate even-backbone double broom is isomorphic to any nondegenerate odd-backbone
double broom. -/
theorem doubleBroom_even_not_iso_odd
    {leftLeaves rightLeaves halfSpine : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves) (hhalf : 1 ≤ halfSpine) :
    ¬ ∃ leftOther rightOther halfOther : ℕ,
      1 ≤ leftOther ∧ 1 ≤ rightOther ∧
      Nonempty (doubleBroom leftLeaves rightLeaves (2 * halfSpine) ≃g
        doubleBroom leftOther rightOther (2 * halfOther + 1)) := by
  rintro ⟨leftOther, rightOther, halfOther, hleftO, hrightO, ⟨iso⟩⟩
  have heq := doubleBroom_spineLen_eq_of_iso hleft hright (by omega) hleftO hrightO (by omega) iso
  omega

/-- Conjecture 10 (`\label{con:double-broom}`) of Roman Vasquez (`arXiv:2609.01851`), stated up to
graph isomorphism: every minimum weakly saturated double broom `B(leftLeaves, rightLeaves, spineLen)`
(`leftLeaves, rightLeaves, spineLen ≥ 1`) is isomorphic to an odd-backbone double broom
`B(leftOther, rightOther, 2 * halfOther + 1)` with `leftOther, rightOther ≥ 1`. -/
def vasquezDoubleBroomConjecture : Prop :=
  ∀ leftLeaves rightLeaves spineLen : ℕ,
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
    IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) →
    ∃ leftOther rightOther halfOther : ℕ,
      1 ≤ leftOther ∧ 1 ≤ rightOther ∧
      Nonempty (doubleBroom leftLeaves rightLeaves spineLen ≃g
        doubleBroom leftOther rightOther (2 * halfOther + 1))

/-- Concrete non-path counterexample `B(1, 2, 2)`: totally minimum weakly saturated, even backbone
length `2`, has a vertex of degree `3` (hence is not a path), and is not isomorphic to any
odd-backbone double broom. -/
theorem counterexample_nonPath_doubleBroom :
    IsTotallyMinimumWeaklySaturated (doubleBroom 1 2 2) ∧
    Even (2 : ℕ) ∧
    (∃ v : DoubleBroomVertex 1 2 2, 3 ≤ (doubleBroom 1 2 2).degree v) ∧
    ¬ ∃ leftOther rightOther halfOther : ℕ,
      1 ≤ leftOther ∧ 1 ≤ rightOther ∧
      Nonempty (doubleBroom 1 2 2 ≃g doubleBroom leftOther rightOther (2 * halfOther + 1)) := by
  classical
  refine ⟨doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated (rightLeaves := 2) (halfSpine := 1)
      (by omega) (by omega),
    ⟨1, rfl⟩, ?_,
    doubleBroom_even_not_iso_odd (leftLeaves := 1) (rightLeaves := 2) (halfSpine := 1)
      (by omega) (by omega) (by omega)⟩
  refine ⟨.spine ⟨2, by omega⟩, ?_⟩
  let witness : Fin 3 → DoubleBroomVertex 1 2 2
    | ⟨0, _⟩ => .spine ⟨1, by omega⟩
    | ⟨1, _⟩ => .rightLeaf ⟨0, by omega⟩
    | ⟨2, _⟩ => .rightLeaf ⟨1, by omega⟩
  have hle : (Finset.univ : Finset (Fin 3)).card ≤
      ((doubleBroom 1 2 2).neighborFinset (.spine ⟨2, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn witness ?_ ?_
    · intro idx _
      rw [Finset.mem_coe, mem_neighborFinset]
      fin_cases idx
      · exact Or.inr rfl
      · exact rfl
      · exact rfl
    · intro a _ b _ heq
      fin_cases a <;> fin_cases b <;> simp [witness] at heq ⊢
  rw [Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-- **Refutation of Vasquez's Conjecture 10** (up to graph isomorphism): `vasquezDoubleBroomConjecture`
is false, witnessed by `doubleBroom 1 2 2` (and in fact every `doubleBroom 1 m (2 * k)` with
`m ≥ 1`, `k ≥ 1`). -/
theorem not_vasquez_doubleBroom_conjecture : ¬ vasquezDoubleBroomConjecture := by
  intro hconj
  have hmin : IsMinimumWeaklySaturated (doubleBroom 1 2 2) :=
    counterexample_nonPath_doubleBroom.1.isMinimumWeaklySaturated
  exact counterexample_nonPath_doubleBroom.2.2.2 (hconj 1 2 2 (by omega) (by omega) (by omega) hmin)

/-- Parametric refutation of Vasquez's Conjecture 10: minimum weak saturation of
`doubleBroom leftLeaves rightLeaves spineLen` does NOT imply `Odd spineLen`. -/
theorem not_vasquez_doubleBroom_conjecture_parametric :
    ¬ (∀ leftLeaves rightLeaves spineLen : ℕ,
      1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
      IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) →
      Odd spineLen) := by
  intro hparam
  have hmin : IsMinimumWeaklySaturated (doubleBroom 1 2 2) :=
    counterexample_nonPath_doubleBroom.1.isMinimumWeaklySaturated
  rcases hparam 1 2 2 (by omega) (by omega) (by omega) hmin with ⟨k, hk⟩
  omega

/-- **Complete classification of minimum weakly saturated double brooms**:
for all `leftLeaves ≥ 1`, `rightLeaves ≥ 1`, and `spineLen ≥ 1`, the double broom
`doubleBroom leftLeaves rightLeaves spineLen` is minimum weakly saturated if and only if one of the
following three mutually exclusive conditions holds:
1. `spineLen = 1` (double star) and `leftLeaves ≤ 2 ∨ rightLeaves ≤ 2`;
2. `Even spineLen` (`spineLen ≥ 2`) and `leftLeaves = 1 ∨ rightLeaves = 1`;
3. `Odd spineLen` and `3 ≤ spineLen`. -/
theorem doubleBroom_isMinimumWeaklySaturated_iff
    {leftLeaves rightLeaves spineLen : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves) (hspine : 1 ≤ spineLen) :
    IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) ↔
      (spineLen = 1 ∧ (leftLeaves ≤ 2 ∨ rightLeaves ≤ 2)) ∨
      (Even spineLen ∧ (leftLeaves = 1 ∨ rightLeaves = 1)) ∨
      (Odd spineLen ∧ 3 ≤ spineLen) := by
  constructor
  · intro hmin
    rcases Nat.even_or_odd spineLen with ⟨halfSpine, htwice⟩ | ⟨halfSpine, hodd⟩
    · have hhalf : 1 ≤ halfSpine := by omega
      have heq : spineLen = 2 * halfSpine := by omega
      by_cases hsingleLeaf : leftLeaves = 1 ∨ rightLeaves = 1
      · exact Or.inr (Or.inl ⟨⟨halfSpine, htwice⟩, hsingleLeaf⟩)
      · exfalso
        have hleftGe : 2 ≤ leftLeaves := by omega
        have hrightGe : 2 ≤ rightLeaves := by omega
        rw [heq] at hmin
        exact not_isMinimumWeaklySaturated_evenBackbone hleftGe hrightGe hhalf hmin
    · by_cases hstar : spineLen = 1
      · by_cases hsmall : leftLeaves ≤ 2 ∨ rightLeaves ≤ 2
        · exact Or.inl ⟨hstar, hsmall⟩
        · exfalso
          have hleftGe : 3 ≤ leftLeaves := by omega
          have hrightGe : 3 ≤ rightLeaves := by omega
          rw [hstar] at hmin
          exact not_isMinimumWeaklySaturated_doubleStar hleftGe hrightGe hmin
      · exact Or.inr (Or.inr ⟨⟨halfSpine, hodd⟩, by omega⟩)
  · rintro (⟨rfl, hleftSmall | hrightSmall⟩ | ⟨⟨halfSpine, htwice⟩, rfl | rfl⟩ | ⟨⟨halfSpine, hodd⟩, hge⟩)
    · exact doubleStar_smallLeft_isMinimumWeaklySaturated hleft hleftSmall hright
    · exact (doubleStar_smallLeft_isMinimumWeaklySaturated hright hrightSmall hleft).congr
        (doubleBroom_symm rightLeaves leftLeaves 1)
    · have hgeTwo : 2 ≤ spineLen := by omega
      exact (singleLeaf_isTotallyMinimumWeaklySaturated hright hgeTwo).isMinimumWeaklySaturated
    · have hgeTwo : 2 ≤ spineLen := by omega
      exact ((singleLeaf_isTotallyMinimumWeaklySaturated hleft hgeTwo).congr
        (doubleBroom_symm 1 leftLeaves spineLen)).isMinimumWeaklySaturated
    · have hhalf : 1 ≤ halfSpine := by omega
      rw [hodd]
      exact oddBackbone_isMinimumWeaklySaturated hleft hright hhalf

end TruthMines.DoubleBroomWeakSaturation
