import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import TruthMines.TutteFiveFlowConjecture.Defs

/-!
# Subset Inclusion-Exclusion Identity for Nowhere-Zero Function Spaces

Proves the alternating-sum inclusion-exclusion formula `card_nowhereZero_on_eq_alternating_sum`
expressing the count of `S₀`-nowhere-zero `(E → ZMod 5)` valuations satisfying a predicate `P`
in terms of `T`-supported counts over `T ⊆ S₀`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators

private lemma sum_powerset_neg_one_pow {α : Type} [DecidableEq α] (B : Finset α) :
    ∑ U ∈ B.powerset, (-1 : ℤ) ^ U.card = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ U ∈ s.powerset.image (insert a), (-1 : ℤ) ^ U.card =
            - ∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card := by
        rw [Finset.sum_image]
        · calc
            ∑ U ∈ s.powerset, (-1 : ℤ) ^ (insert a U).card
              = ∑ U ∈ s.powerset, -((-1 : ℤ) ^ U.card) := by
                refine Finset.sum_congr rfl fun U hU => ?_
                have hna : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
                rw [Finset.card_insert_of_notMem hna, pow_succ]
                ring
            _ = - ∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card := by rw [Finset.sum_neg_distrib]
        · intro U₁ hU₁ U₂ hU₂ heq
          have hna₁ : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have hna₂ : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          have h1 : (insert a U₁).erase a = U₁ := Finset.erase_insert hna₁
          have h2 : (insert a U₂).erase a = U₂ := Finset.erase_insert hna₂
          rw [← h1, ← h2, heq]
      simp [himg]
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      rcases Finset.mem_image.mp hU₂ with ⟨W, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a W))

/-- General inclusion-exclusion identity expressing the count of `S₀`-nowhere-zero elements
satisfying `P` in terms of `T`-supported counts over `T ⊆ S₀`. -/
lemma card_nowhereZero_on_eq_alternating_sum
    {E : Type} [Fintype E] [DecidableEq E]
    (S₀ : Finset E) (P : (E → ZMod 5) → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ e ∈ S₀, φ e ≠ 0)).card : ℤ) =
      ∑ T ∈ S₀.powerset,
        (-1 : ℤ) ^ (S₀ \ T).card *
          ((Finset.univ.filter (fun φ : E → ZMod 5 =>
            P φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)).card : ℤ) := by
  have hfilter_eq :
      Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ e ∈ S₀, φ e ≠ 0) =
        (Finset.univ.filter P).filter (fun φ => ∀ e ∈ S₀, φ e ≠ 0) := by
    ext φ; simp
  have hterm_eq : ∀ T ∈ S₀.powerset,
      ((Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)).card : ℤ) =
        ∑ φ ∈ Finset.univ.filter P,
          if S₀.filter (fun e => φ e ≠ 0) ⊆ T then (1 : ℤ) else 0 := by
    intro T hT
    have hfeq :
        Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ e ∈ S₀ \ T, φ e = 0) =
          (Finset.univ.filter P).filter (fun φ => S₀.filter (fun e => φ e ≠ 0) ⊆ T) := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hzero e he
        rcases Finset.mem_filter.mp he with ⟨heS, hnz⟩
        by_contra hnotT
        exact hnz (hzero e (Finset.mem_sdiff.mpr ⟨heS, hnotT⟩))
      · intro hsub e he
        rcases Finset.mem_sdiff.mp he with ⟨heS, hnotT⟩
        by_contra hnz
        exact hnotT (hsub (Finset.mem_filter.mpr ⟨heS, hnz⟩))
    rw [hfeq, Finset.card_filter]; simp
  calc
    ((Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ e ∈ S₀, φ e ≠ 0)).card : ℤ)
      = ∑ φ ∈ Finset.univ.filter P, (if ∀ e ∈ S₀, φ e ≠ 0 then (1 : ℤ) else 0) := by
        rw [hfilter_eq, Finset.card_filter]; simp
    _ = ∑ φ ∈ Finset.univ.filter P,
          ∑ T ∈ S₀.powerset,
            (if S₀.filter (fun e => φ e ≠ 0) ⊆ T then (-1 : ℤ) ^ (S₀ \ T).card else 0) := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        set A := S₀.filter (fun e => φ e ≠ 0)
        have hA_sub : A ⊆ S₀ := Finset.filter_subset _ _
        -- Bijection `U ∈ (S₀ \ A).powerset ↔ T = S₀ \ U ∈ {T ⊆ S₀ | A ⊆ T}`
        have hbij :
            ∑ T ∈ S₀.powerset,
              (if A ⊆ T then (-1 : ℤ) ^ (S₀ \ T).card else 0) =
            ∑ U ∈ (S₀ \ A).powerset, (-1 : ℤ) ^ U.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun T _ => S₀ \ T) ?_ ?_ ?_ ?_
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨_, hAT⟩
            rw [Finset.mem_powerset]
            intro e he
            rcases Finset.mem_sdiff.mp he with ⟨heS, hnotT⟩
            exact Finset.mem_sdiff.mpr ⟨heS, fun heA => hnotT (hAT heA)⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : T₁ ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
            have h2 : T₂ ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
            ext e
            constructor <;> intro he
            · by_contra hnot2
              have : e ∈ S₀ \ T₂ := Finset.mem_sdiff.mpr ⟨h1 he, hnot2⟩
              rw [← heq] at this
              exact (Finset.mem_sdiff.mp this).2 he
            · by_contra hnot1
              have : e ∈ S₀ \ T₁ := Finset.mem_sdiff.mpr ⟨h2 he, hnot1⟩
              rw [heq] at this
              exact (Finset.mem_sdiff.mp this).2 he
          · intro U hU
            have hU_sub : U ⊆ S₀ \ A := Finset.mem_powerset.mp hU
            have hU_S0 : U ⊆ S₀ := hU_sub.trans Finset.sdiff_subset
            refine ⟨S₀ \ U, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
              intro e heA
              exact Finset.mem_sdiff.mpr ⟨hA_sub heA, fun heU => (Finset.mem_sdiff.mp (hU_sub heU)).2 heA⟩
            · ext e
              simp only [Finset.mem_sdiff]
              constructor
              · rintro ⟨heS, hnot⟩
                by_contra hneU
                exact hnot ⟨heS, hneU⟩
              · intro heU
                exact ⟨hU_S0 heU, fun h => h.2 heU⟩
          · intro T _; rfl
        rw [hbij, sum_powerset_neg_one_pow]
        have hempty_iff : (S₀ \ A = ∅) ↔ (∀ e ∈ S₀, φ e ≠ 0) := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          constructor
          · intro hsub e heS
            exact (Finset.mem_filter.mp (hsub heS)).2
          · intro hall e heS
            exact Finset.mem_filter.mpr ⟨heS, hall e heS⟩
        by_cases hall : ∀ e ∈ S₀, φ e ≠ 0
        · have hemp : S₀ \ A = ∅ := hempty_iff.mpr hall
          simp only [hemp, ↓reduceIte]
          exact ite_eq_left_of_eq_true _ _ (eq_true hall)
        · have hnemp : S₀ \ A ≠ ∅ := fun h => hall (hempty_iff.mp h)
          simp only [hnemp, ↓reduceIte]
          exact ite_eq_right_of_eq_false _ _ (eq_false hall)
    _ = ∑ T ∈ S₀.powerset,
          (-1 : ℤ) ^ (S₀ \ T).card *
            ((Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)).card : ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [hterm_eq T hT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ => ?_
        split_ifs <;> simp

end TruthMines.TutteFiveFlowConjecture
