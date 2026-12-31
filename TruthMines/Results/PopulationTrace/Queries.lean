module

public import TruthMines.Results.PopulationTrace.Statement
public import TruthMines.Results.PopulationTrace.Model

/-!
# A finite list of joint bit and length statistics
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.UniformAverage (ind_nonneg ind_le_one)
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

def Valid (n : ℕ) (U : Pattern) := ∀ a ∈ U, a.1 < n

lemma valid_cons {U : Pattern} (hu : Valid n U) (hi : i < n) (b : Sym) :
    Valid n ((i,b)::U) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hi
  exact hu _ ha

lemma mem_patterns (U : Pattern) : U ∈ patterns n k ↔ U.length ≤ k ∧ Valid n U := by
  induction k generalizing U with
  | zero => cases U <;> simp [patterns,Valid]
  | succ k ih =>
    cases U with
    | nil => simp [patterns,Valid]
    | cons a U =>
      rw [patterns,mem_insert]
      constructor
      · rintro (he|he)
        · contradiction
        obtain ⟨⟨b,V⟩,hh,he⟩ := mem_image.mp he
        change b :: V = a :: U at he
        cases he
        obtain ⟨hb,hv⟩ := mem_product.mp hh
        obtain ⟨hl,hu⟩ := (ih _).mp hv
        exact ⟨Nat.succ_le_succ hl,valid_cons hu
          (mem_range.mp (mem_product.mp hb).1) _⟩
      rintro ⟨hl,hu⟩
      exact Or.inr (mem_image.mpr ⟨(a,U),mem_product.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (hu a (by simp)),mem_univ _⟩,(ih _).mpr
          ⟨Nat.le_of_succ_le_succ hl,fun v hv => hu v (List.mem_cons_of_mem _ hv)⟩⟩,rfl⟩)

lemma queries_card (n k : ℕ) : (queries n k).card ≤ (n+1)*(n*2+1)^k := by
  rw [queries,card_product,card_range]
  apply Nat.mul_le_mul_left
  induction k with
  | zero => simp [patterns]
  | succ k ih =>
    rw [patterns]
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
    rw [card_product,card_product,card_range,card_univ,Fintype.card_fin,pow_succ]
    have ha : 1 ≤ (n*2+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (n*2) ih]

lemma feature_bounded (q : Query) : bounded (feature q) := by
  intro x
  unfold feature
  rw [abs_of_nonneg (ind_nonneg _)]
  exact ind_le_one _

end

end TruthMines.Results.PopulationTrace
