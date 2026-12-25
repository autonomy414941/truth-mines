module

public import TruthMines.Results.HighGirthDegeneracy.Factors

/-!
# An independent set hitting a prescribed family of subsets
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.OrderData

def Quiet {V : Type*} (A : OrderData V) (I : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ I → y ∈ I → y ∉ A.pred x

def Marked {V : Type*} (A : OrderData V) (k t : ℕ) (J : Finset (Finset V)) : Prop :=
  ∀ U ∈ J, #U = t ∧ ∃ v, U ⊆ A.layer k v

end TruthMines.Core.Combinatorics.OrderData

namespace TruthMines.Results.HighGirthDegeneracy

variable {V : Type*}

variable {A : OrderData V} {a : ℚ} {k d t : ℕ} {J : Finset (Finset V)}

namespace OrderData
export TruthMines.Core.Combinatorics.OrderData (Quiet Marked)
end OrderData

namespace Stage

def total (A : OrderData V) (a : ℚ) (J : Finset (Finset V)) (S : Stage V) : ℚ :=
  ∑ U ∈ J, ∏ y ∈ U, factor A a S y

private theorem finish (tree : A.Branches (k+2)) (marks : A.Marked k t J) (S : Stage V)
    (h : Valid A a S) :
    ∃ T : Stage V, Valid A a T ∧ T.todo = ∅ ∧ total A a J T ≤ total A a J S := by
  by_cases e : S.todo.Nonempty
  · obtain ⟨x, hx, first⟩ := S.todo.exists_min_image A.time e
    have n : Next A S x := ⟨hx, fun {_} hy hy' => (first _ hy').not_gt (A.earlier hy)⟩
    have law : Fair (S.prob x) (total A a J S) (total A a J (update A S x true))
        (total A a J (update A S x false)) := by
      apply Fair.sum
      intro U hu
      obtain ⟨v, sub⟩ := (marks U hu).2
      exact h.group_fair n tree sub
    have good : ∃ b, Valid A a (update A S x b) ∧ total A a J (update A S x b) ≤ total A a J S := by
      rcases law.choose (h.prob_nonneg x) (by linarith [S.prob_small x]) with ⟨hp, ht⟩ | ht
      · exact ⟨true, h.advance n true (fun _ => hp), ht⟩
      · exact ⟨false, h.advance n false (by simp), ht⟩
    obtain ⟨b, hv, ht⟩ := good
    obtain ⟨T, hv', he, ht'⟩ := finish tree marks (update A S x b) hv
    exact ⟨T, hv', he, ht'.trans ht⟩
  · exact ⟨S, h, not_nonempty_iff_eq_empty.mp e, le_rfl⟩
termination_by S.todo.card
decreasing_by exact card_erase_lt_of_mem hx

theorem Valid.terminal {S : Stage V} (h : Valid A a S) (e : S.todo = ∅)
    (J : Finset (Finset V)) :
    A.Quiet S.picked ∧ ((#(J.filter fun U => Disjoint U S.picked) : ℕ) : ℚ) ≤ total A a J S := by
  constructor
  · intro y z hy hz hzy
    rcases h.blocked hz hzy with h0 | hbig
    · exact (h.decided hy).2.1.ne' h0
    · exact (h.decided hy).2.2.not_gt hbig
  · let K := J.filter fun U => Disjoint U S.picked
    calc
      (#K : ℚ) = ∑ _ ∈ K, (1 : ℚ) := by simp
      _ ≤ ∑ U ∈ K, ∏ y ∈ U, factor A a S y := by
        apply sum_le_sum
        intro U hu
        have hdis := (mem_filter.mp hu).2
        have hh := prod_le_prod₀ (s := U) (f := fun _ => (1 : ℚ))
          (g := factor A a S) (fun _ _ => zero_le_one)
          (fun y hy => h.missed e (disjoint_left.mp hdis hy))
        simpa using hh
      _ ≤ total A a J S := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun U _ _ => prod_nonneg fun y _ => h.factor_nonneg y

variable [Fintype V]

def start (V : Type*) [Fintype V] (a : ℚ) : Stage V := ⟨univ, ∅, fun _ => a⟩

theorem valid_start (A : OrderData V) (lo : 0 ≤ a) (hi : a ≤ 1/4) :
    Valid A a (start V a) := by
  constructor
  · intro y z _ _
    exact mem_univ y
  · intro y
    exact ⟨lo, hi.trans (by norm_num)⟩
  · intro y
    simp [credit, start]
  · simp [start]
  · simp [start]

theorem one_round (limit : ∀ x, #(A.pred x) ≤ d) (tree : A.Branches (k+2))
    (marks : A.Marked k t J) (lo : 0 ≤ a) (hi : a ≤ 1/4)
    (budget : 16*a^2*(1+4*a)^d ≤ a/2) :
    ∃ I, A.Quiet I ∧
      ((#(J.filter fun U => Disjoint U I) : ℕ) : ℚ) ≤ #J * (1-a/2)^t := by
  have valid := valid_start A lo hi
  obtain ⟨T, hv, he, ht⟩ := finish tree marks (start V a) valid
  obtain ⟨quiet, missed⟩ := hv.terminal he J
  refine ⟨T.picked, quiet, missed.trans (ht.trans ?_)⟩
  have initial (y : V) : factor A a (start V a) y ≤ 1-a/2 := by
    have p := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + 4*a) (limit y)
    have h' := (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 16*a^2)).trans budget
    simp only [factor, read, start, mem_univ, true_or, ite_true, prod_const]
    linarith
  unfold total
  have b := sum_le_card_nsmul J (fun U => ∏ y ∈ U, factor A a (start V a) y) ((1-a/2)^t)
    (fun U hu => by
      have hh := prod_le_prod₀ (s := U) (f := factor A a (start V a))
        (g := fun _ => 1-a/2) (fun y _ => valid.factor_nonneg y) (fun y _ => initial y)
      simpa only [prod_const, (marks U hu).1] using hh)
  simpa only [nsmul_eq_mul] using b

end Stage

end TruthMines.Results.HighGirthDegeneracy
