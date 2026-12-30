module

public import TruthMines.Core.Automata.PermutationWords.Placement.Average

/-!
# Additive weights in the permutation placement argument

Use the cost of missing the complement of each singleton, summed
with bounded nonnegative coefficients. It matters that the bound
on the table is the number of labels times the maximum coefficient,
independent of the number of states.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s t : Finset (Finset Q)} {F : Finset Q} {M L r C : ℕ}

def charges (t : Finset (Finset Q)) (g : Q → ℕ) : Table Q :=
  fun I V => ∑ x, (g x:ℚ) * missCost t (univ.erase x) 1 I V

def credits (t : Finset (Finset Q)) (g : Q → ℕ) (I : Finset Q) :=
  ∑ x, (g x:ℚ) * credit t (univ.erase x) 1 I

omit [DecidableEq Q] [Fintype Q] in
lemma weight_le (g : Q → ℕ) (hg : ∀ x, g x ≤ C) (V : Finset Q) (hV : #V ≤ r) :
    ∑ x ∈ V, g x ≤ C*r := by
  have hh := sum_le_sum (s := V) (fun x _ => hg x)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at hh
  exact hh.trans (Nat.mul_le_mul_left _ hV)

private lemma as_sum (g : Q → ℕ) (V : Finset Q) :
    (∑ x, (g x:ℚ) * #(V \ univ.erase x)) = (↑(∑ x ∈ V, g x):ℚ) := by
  have he (x) : #(V \ univ.erase x) = if x ∈ V then 1 else 0 := by
    have hu : V \ univ.erase x = V ∩ {x} := by ext y; simp
    rw [hu]
    split
    · next h => rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton]
    next h =>
      have hh : V ∩ {x} = ∅ := by ext y; simp; rintro _ rfl; contradiction
      simp [hh]
  simp only [he,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter,Nat.cast_sum]

lemma nonneg_credits (t : Finset (Finset Q)) (g : Q → ℕ) (I : Finset Q) :
    0 ≤ credits t g I :=
  sum_nonneg (fun _ _ => mul_nonneg (by positivity) (credit_nonneg ..))

namespace WeightedCosts

variable (H : Groups A F t s M L)
include H

lemma total_charges (G : Permutes A) (g : Q → ℕ) (w : List α) :
    total A s (charges t g) w = (↑(∑ x ∈ A.image F w, g x):ℚ) := by
  unfold total charges
  rw [sum_comm]
  refine Eq.trans ?_ (as_sum g (A.image F w))
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  have hh := H.total_misses G (univ.erase x) 1 w
  rw [Nat.cast_one,one_mul] at hh
  exact congrArg (fun z : ℚ => (g x:ℚ)*z) hh

lemma total_credits (g : Q → ℕ) :
    ∑ I ∈ s, credits t g I = (#F:ℚ)*(↑(∑ x, g x):ℚ)/Fintype.card Q := by
  unfold credits
  rw [sum_comm]
  have he (x : Q) : Fintype.card Q - #(univ.erase x) = 1 := by
    have hh := card_erase_add_one (mem_univ x)
    rw [card_univ] at hh
    omega
  simp only [← mul_sum,H.credit_sum,he,Nat.cast_one,one_mul,mul_one]
  rw [← sum_mul,← Nat.cast_sum]
  ring

lemma weighted_costs [Nonempty Q] (G : Permutes A) (hc : A.IsStronglyConnected)
    (g : Q → ℕ) (hg : ∀ x, g x ≤ C) (hr : #F ≤ r) :
    Costs A s (charges t g) (credits t g) (C*r) ((C*r)*M) L := by
  have hbound (I) (hi : I ∈ s) (V) (hv : V ∈ orbit A I) :
      0 ≤ charges t g I V ∧ charges t g I V ≤ (↑(C*r:ℕ):ℚ) := by
    by_cases hI : I ∈ t
    · simp only [charges,missCost,ite_eq_left hI,Nat.cast_one,one_mul,as_sum]
      exact ⟨by positivity,by exact_mod_cast weight_le g hg V ((G.size hv).le.trans
        ((card_le_card (mem_powerset.mp (H.within hi))).trans hr))⟩
    simp [charges,missCost,hI]
    positivity
  refine ⟨hbound,?_,?_⟩
  · intro I hi
    by_cases hI : I ∈ t
    · have h := sum_le_sum (s := orbit A I) (fun V hv => (hbound I hi V hv).2)
      rw [sum_const,nsmul_eq_mul] at h
      exact h.trans (by exact_mod_cast
        (Nat.mul_le_mul_right (C*r) (H.small I hI)).trans (le_of_eq (mul_comm ..)))
    simp [charges,missCost,hI]
    positivity
  intro I hi hl
  unfold charges credits
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_sum,mul_left_comm (#(orbit A I):ℚ)]
  exact mul_le_mul_of_nonneg_left
    ((H.initial_costs G hc (univ.erase x) 1 hr).small I hi hl) (by positivity)

end WeightedCosts
end TruthMines.Results.SubcubicSynchronization
