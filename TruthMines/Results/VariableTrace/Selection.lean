module

public import TruthMines.Results.VariableTrace.Singleton

/-!
# Eliminating an unknown face one coordinate at a time
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {I : Finset ℕ} {T : Finset Bits}

lemma discard (ht : T ⊆ words 2 n) (hv : Varies (insert i I) T)
    (hi : i < n) (hm : i ∉ I) (x : Bits) :
    Varies I T ∨ ∃ y ∈ T, 1/(n:ℝ)^(4*I.card) ≤ 2*|probe n I x - probe n I y| := by
  by_cases hh : ∀ u ∈ T, ∀ v ∈ T, digit u i = digit v i
  · left
    intro u hu v hv' j hj
    by_cases h : j = i
    · exact h ▸ hh u hu v hv'
    exact hv _ hu _ hv' _ (by simp [h,hj])
  push Not at hh
  obtain ⟨u,hu,v,hv',hne⟩ := hh
  have he := probe_apart hi hm ((mem_words _ _).mp (ht hu))
    ((mem_words _ _).mp (ht hv')) (hv u hu v hv') hne
  have ha := he.trans (abs_sub_le _ (probe n I x) _)
  rw [abs_sub_comm (probe n I u)] at ha
  right
  rcases le_total |probe n I x - probe n I u| |probe n I x - probe n I v| with hh|hh
  · exact ⟨v,hv',by linarith⟩
  exact ⟨u,hu,by linarith⟩

lemma remaining (hv : Varies (insert i I) T) (y : Bits) :
    Varies I (T.filter fun u => digit u i ≠ digit y i) := by
  intro u hu v hv' j hj
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv',hh⟩ := mem_filter.mp hv'
  by_cases h : j = i
  · subst j
    rcases digit_cases y i with hy|hy <;> rcases digit_cases u i with ha|ha <;>
      rcases digit_cases v i with hb|hb <;> simp [ha,hb,hy] at hu' hh ⊢
  exact hv _ hu _ hv' _ (by simp [hj,h])

def amplification (n k : ℕ) := factorCost n k ^ 2

lemma select_face (h : Horizon p n R S) (hx : x ∈ words 2 n) (ht : T ⊆ words 2 n)
    (hi : I ⊆ range n) (hv : Varies I T) (hk : I.card ≤ k) :
    ∃ f : Test, Bound n f (amplification n k ^ I.card * exp (28*S^131)) ∧ Selects p x T f := by
  have H := good_grid h
  have ha : 1 ≤ amplification n k := one_le_pow₀ (one_le_pow₀ H.one)
  induction I using Finset.induction_on generalizing T with
  | empty =>
    simpa only [card_empty,pow_zero,one_mul] using single_word h hx ht
      (by simpa using varies_card ht hv)
  | @insert i I hm ih =>
    obtain ⟨hi,hi'⟩ := insert_subset_iff.mp hi
    have hi := mem_range.mp hi
    rw [card_insert_of_notMem hm] at hk ⊢
    have hk' : I.card ≤ k := by omega
    rcases discard ht hv hi hm x with hv'|⟨y,hy,hd⟩
    · obtain ⟨f,hf,hs⟩ := ih ht hi' hv' hk'
      exact ⟨f,hf.weaken (by gcongr; omega),hs⟩
    have hu := remaining hv y
    obtain ⟨f,hf,hs⟩ := ih ((filter_subset _ _).trans ht) hi' hu hk'
    have hy' := (mem_words _ _).mp (ht hy)
    obtain ⟨g,hg,he,hg',hz⟩ := eliminate H hi' hy' hd hf
    refine ⟨g,hg.weaken ?_,he.trans hs.at_target,fun u => hg' u (hs.nonneg _),fun u hu hn => ?_⟩
    · rw [pow_succ' (amplification n k),mul_assoc]
      have h₁ : factorCost n I.card ≤ factorCost n k :=
        pow_le_pow_right₀ H.one (by omega)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold factorCost; positivity)
        h₁ 2) (by positivity)
    apply hz
    by_cases hh : digit u i = digit y i
    · left
      apply sub_eq_zero.mp
      rw [probe_diff hi ((mem_words _ _).mp (ht hu)) hy' (hv _ hu _ hy),hh,sub_self,mul_zero]
    exact Or.inr (hs.vanishes _ (mem_filter.mpr ⟨hu,hh⟩) hn)

end

end TruthMines.Results.VariableTrace
