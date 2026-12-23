module

public import Mathlib.Analysis.SpecificLimits.Basic
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.Observable

/-!
# Generating functions of classes of walks

`walkSum P x` is the sum of `x ^ |l|` over the lists of labels `l` with the property `P`, with
values in `[0, ∞]`. If every list in `P` is the concatenation of a list in `Q` and a list in `R`,
then `walkSum P x ≤ walkSum Q x * walkSum R x`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Finset ENNReal

open Classical in
/-- The term `x ^ |l|` if the list `l` has the property `P`, and `0` otherwise. -/
noncomputable def walkTerm (P : List (Fin 3) → Prop) (x : ℝ≥0∞) (l : List (Fin 3)) : ℝ≥0∞ :=
  if P l then x ^ l.length else 0

/-- The sum of `x ^ |l|` over the lists of labels `l` with the property `P`. -/
noncomputable def walkSum (P : List (Fin 3) → Prop) (x : ℝ≥0∞) : ℝ≥0∞ := ∑' l, walkTerm P x l

open Classical in
/-- The number of lists of labels of length `n` with the property `P`. -/
noncomputable def wordCount (P : List (Fin 3) → Prop) (n : ℕ) : ℕ := #{l ∈ words n | P l}

variable {P Q R : List (Fin 3) → Prop} {x : ℝ≥0∞} {l : List (Fin 3)}

theorem walkTerm_of_pos (h : P l) : walkTerm P x l = x ^ l.length := by simp [walkTerm, h]

theorem walkTerm_of_neg (h : ¬ P l) : walkTerm P x l = 0 := by simp [walkTerm, h]

theorem walkSum_mono (h : ∀ l, P l → Q l) : walkSum P x ≤ walkSum Q x := by
  refine ENNReal.tsum_le_tsum fun l ↦ ?_
  by_cases h₁ : P l
  · rw [walkTerm_of_pos h₁, walkTerm_of_pos (h l h₁)]
  · rw [walkTerm_of_neg h₁]
    exact zero_le

theorem walkSum_or_le : walkSum (fun l ↦ P l ∨ Q l) x ≤ walkSum P x + walkSum Q x := by
  rw [walkSum, walkSum, walkSum, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l ↦ ?_
  by_cases h₁ : P l <;> by_cases h₂ : Q l <;> simp [walkTerm, h₁, h₂]

theorem walkSum_reverse : walkSum (fun l ↦ P l.reverse) x = walkSum P x := by
  rw [walkSum, walkSum, ← (List.reverse_involutive (α := Fin 3)).toPerm.tsum_eq (walkTerm P x)]
  refine tsum_congr fun l ↦ ?_
  change walkTerm (fun l ↦ P l.reverse) x l = walkTerm P x l.reverse
  by_cases h : P l.reverse
  · rw [walkTerm_of_pos h, walkTerm_of_pos (P := fun l ↦ P l.reverse) h, List.length_reverse]
  · rw [walkTerm_of_neg h, walkTerm_of_neg (P := fun l ↦ P l.reverse) h]

/-- A class of lists which are concatenations. -/
theorem walkSum_le_mul (h : ∀ l, P l → ∃ a b, l = a ++ b ∧ Q a ∧ R b) :
    walkSum P x ≤ walkSum Q x * walkSum R x := by
  choose! f g h₁ h₂ h₃ using h
  have hinj : Function.Injective fun l : {l // P l} ↦ (f l, g l) := fun l m hlm ↦ by
    have := Prod.ext_iff.1 hlm
    exact Subtype.ext ((h₁ l l.2).trans ((congrArg₂ _ this.1 this.2).trans (h₁ m m.2).symm))
  calc walkSum P x = ∑' l : {l // P l}, walkTerm P x l :=
        (tsum_subtype_eq_of_support_subset (s := {l | P l}) fun l hl ↦ by
          by_contra h
          exact hl (walkTerm_of_neg h)).symm
    _ = ∑' l : {l // P l}, (fun p : List (Fin 3) × List (Fin 3) ↦
          walkTerm Q x p.1 * walkTerm R x p.2) (f l, g l) := by
        refine tsum_congr fun l ↦ ?_
        dsimp only
        rw [walkTerm_of_pos l.2, walkTerm_of_pos (h₂ l l.2), walkTerm_of_pos (h₃ l l.2), ← pow_add,
          ← List.length_append, ← h₁ l l.2]
    _ ≤ ∑' p : List (Fin 3) × List (Fin 3), walkTerm Q x p.1 * walkTerm R x p.2 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun p ↦ walkTerm Q x p.1 * walkTerm R x p.2
    _ = walkSum Q x * walkSum R x := by
        rw [ENNReal.tsum_prod', walkSum, walkSum, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun a ↦ ENNReal.tsum_mul_left (a := walkTerm Q x a) (f := walkTerm R x)

theorem wordCount_eq_zero {n : ℕ} (h : ∀ l, l.length = n → ¬ P l) : wordCount P n = 0 := by
  classical
  rw [wordCount, card_eq_zero, filter_eq_empty_iff]
  exact fun l hl ↦ h l (mem_words.1 hl)

theorem walkSum_eq_tsum : walkSum P x = ∑' n, wordCount P n * x ^ n := by
  classical
  rw [walkSum, ← (Equiv.sigmaFiberEquiv (List.length (α := Fin 3))).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  have h₁ : ∑ l ∈ words n, walkTerm P x l = wordCount P n * x ^ n := by
    simp only [walkTerm]
    rw [← sum_filter, wordCount, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun l hl ↦ by rw [mem_words.1 (mem_filter.1 hl).1]
  rw [← h₁, ← Finset.tsum_subtype]
  let e : {l : List (Fin 3) // l.length = n} ≃ {l // l ∈ words n} :=
    Equiv.subtypeEquivRight fun l ↦ mem_words.symm
  rw [← e.tsum_eq]
  rfl

/-- If the lists in `P` with length at most `n` belong to `Q n` for every `n`, and if the sums over
the classes `Q n` are at most `C`, then the sum over `P` is at most `C`. -/
theorem walkSum_le_of_forall_length {C : ℝ≥0∞} {Q : ℕ → List (Fin 3) → Prop}
    (h : ∀ n l, P l → l.length ≤ n → Q n l) (hQ : ∀ n, walkSum (Q n) x ≤ C) :
    walkSum P x ≤ C := by
  classical
  rw [walkSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  refine le_trans ?_ (hQ (s.sup List.length))
  refine le_trans (sum_le_sum fun l hl ↦ ?_) (ENNReal.sum_le_tsum s)
  by_cases h₁ : P l
  · rw [walkTerm_of_pos h₁, walkTerm_of_pos (h _ l h₁ (le_sup (f := List.length) hl))]
  · rw [walkTerm_of_neg h₁]
    exact zero_le

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
