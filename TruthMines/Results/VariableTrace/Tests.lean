module

public import TruthMines.Results.VariableTrace.Bernoulli

/-!
# A finite family of mass tests indexed by possible faces
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

open scoped Classical

abbrev Index := Finset ℕ × Bits × Bits

def indices (n k : ℕ) : Finset Index :=
  ((range n).powerset.filter fun I => I.card ≤ k) ×ˢ (words 2 n ×ˢ words 2 n)

lemma indices_card (n k : ℕ) : (indices n k).card ≤ 8^n := by
  rw [indices,card_product,card_product,card_words]
  refine (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans ?_
  rw [card_powerset,card_range,← mul_pow,← mul_pow]
  exact le_rfl

def cost (S : ℝ) (k : ℕ) := 28*S^131 + ((5*(k:ℝ)+4)*2*k)*S

lemma cost_eq (h : Horizon p n R S) (k : ℕ) :
    amplification n k ^ k * exp (28*S^131) = exp (cost S k) := by
  rw [cost,exp_add,mul_comm (exp _),amplification,factorCost,← pow_mul,← pow_mul,
    ← h.scale,← exp_nat_mul]
  push_cast
  rw [← mul_assoc _ 2 (k:ℝ)]

structure Tests (p : Parameter) (n k : ℕ) (S : ℝ) (F : Index → Test) : Prop where
  bound : ∀ a ∈ indices n k, bounded (F a)
  mean : ∀ a ∈ indices n k, ∃ f : Test, Selects p a.2.2 (face n a.1 a.2.1) f ∧
    ∀ x ∈ words 2 n, (trace p x).E (F a) = exp (-(cost S k)) * (trace p x).E f

lemma tests_exist (h : Horizon p n R S) (k : ℕ) : ∃ F, Tests p n k S F := by
  have H := good_grid h
  have he (a : Index) : ∃ f : Test, a ∈ indices n k →
      Bound n f (exp (cost S k)) ∧ Selects p a.2.2 (face n a.1 a.2.1) f := by
    by_cases ha : a ∈ indices n k
    · obtain ⟨hi,hx⟩ := mem_product.mp ha
      obtain ⟨hi,hk⟩ := mem_filter.mp hi
      obtain ⟨f,hf,hs⟩ := select_face h (mem_product.mp hx).2 (filter_subset _ _)
        (mem_powerset.mp hi) (face_varies n a.1 a.2.1) hk
      refine ⟨f,fun _ => ⟨hf.weaken ?_,hs⟩⟩
      rw [← cost_eq h]
      have h₁ : 1 ≤ amplification n k := one_le_pow₀ (one_le_pow₀ H.one)
      gcongr
    exact ⟨fun _ => 0,fun h => (ha h).elim⟩
  choose f hf using he
  let F : Index → Test := fun a u => exp (-(cost S k))*f a (u.take n)
  refine ⟨F,fun a ha u => ?_,fun a ha => ⟨f a,(hf a ha).2,fun x hx => ?_⟩⟩
  · unfold F
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left ((hf a ha).1 _ (by simp)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,neg_add_cancel,exp_zero]
  unfold F
  rw [(trace p x).mul]
  exact congrArg (exp (-(cost S k))*·) (econgr (P := trace p x) fun u hu => by
    rw [List.take_of_length_le ((trace_le hu).trans ((mem_words x n).mp hx).le)])

end

end TruthMines.Results.VariableTrace
