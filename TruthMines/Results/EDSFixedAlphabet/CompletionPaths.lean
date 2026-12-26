module

public import TruthMines.Results.EDSFixedAlphabet.PermutationBridge
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Shortest completion paths and origin partitions

Shortest paths visit distinct origins. Grouping the origins by the
actual letter gives exactly the path-drift sum and an alphabet budget.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.CompletionPaths

open TruthMines.Core.Automata

variable {Q α : Type*}

def prefixState (A : Automaton Q α) (x : Q) (w : List α) (i : ℕ) : Q :=
  A.eval x (w.take i)

theorem prefixState_step (A : Automaton Q α) (x : Q) (w : List α) (i : Fin w.length) :
    prefixState A x w (i.val+1) = A.step (prefixState A x w i.val) (w.get i) := by
  unfold prefixState
  rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
    A.eval_append, A.eval_singleton, List.get_eq_getElem]

private theorem short_of_repeat (A : Automaton Q α) (x : Q) (w : List α)
    (i j : ℕ) (hij : i < j) (hj : j ≤ w.length)
    (hEq : prefixState A x w i = prefixState A x w j) :
    ∃ v : List α, v.length < w.length ∧ A.eval x v = A.eval x w := by
  refine ⟨w.take i ++ w.drop j,?_,?_⟩
  · rw [List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (hij.le.trans hj)]
    omega
  · rw [A.eval_append]
    change A.eval (prefixState A x w i) (w.drop j) = A.eval x w
    rw [hEq]
    change A.eval (A.eval x (w.take j)) (w.drop j) = A.eval x w
    rw [← A.eval_append, List.take_append_drop]

/-- Every shortest word witnessing a completion-reachable target
has distinct prefix states. -/
theorem shortest_prefixes_injective (A : Automaton Q α) (x : Q)
    (good : Q → Prop) (w : List α)
    (hmin : ∀ v, good (A.eval x v) → w.length ≤ v.length)
    (hw : good (A.eval x w)) :
    Function.Injective (fun i : Fin (w.length+1) => prefixState A x w i.val) := by
  intro i j hij
  apply Fin.ext
  have hi : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
  rcases lt_trichotomy i.val j.val with hlt | h | hgt
  · obtain ⟨v,hv,he⟩ := short_of_repeat A x w i.val j.val hlt hj hij
    exact False.elim ((Nat.not_le_of_gt hv) (hmin v (he.symm ▸ hw)))
  · exact h
  · obtain ⟨v,hv,he⟩ := short_of_repeat A x w j.val i.val hgt hi hij.symm
    exact False.elim ((Nat.not_le_of_gt hv) (hmin v (he.symm ▸ hw)))

theorem exists_shortest_simple (A : Automaton Q α) (x : Q) (good : Q → Prop)
    (h : ∃ w : List α, good (A.eval x w)) :
    ∃ w : List α, good (A.eval x w) ∧
      Function.Injective (fun i : Fin w.length => prefixState A x w i.val) := by
  classical
  obtain ⟨v,hv⟩ := h
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ good (A.eval x w) :=
    ⟨v.length,v,rfl,hv⟩
  obtain ⟨w,hlen,hw⟩ := Nat.find_spec hex
  have hm : ∀ u, good (A.eval x u) → w.length ≤ u.length := by
    intro u hu
    rw [hlen]
    exact Nat.find_min' hex ⟨u,rfl,hu⟩
  have hi := shortest_prefixes_injective A x good w hm hw
  refine ⟨w,hw,?_⟩
  intro i j hij
  apply Fin.ext
  exact congrArg (fun v : Fin (w.length+1) => v.val) (@hi ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
    ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩ hij)

section Grouped

variable [Fintype α] [DecidableEq α] [DecidableEq Q]

/-- Origins along the path at which the named letter is used. -/
def origins (A : Automaton Q α) (x : Q) (w : List α) (a : α) : Finset Q :=
  (Finset.univ.filter (fun i : Fin w.length => w.get i = a)).image
    (fun i : Fin w.length => prefixState A x w i.val)

theorem origins_card_le [Fintype Q] (A : Automaton Q α) (x : Q) (w : List α)
    (hinj : Function.Injective (fun i : Fin w.length => prefixState A x w i.val)) :
    (∑ a : α, (origins A x w a).card) ≤ Fintype.card Q := by
  calc
    _ = ∑ a : α, (Finset.univ.filter (fun i : Fin w.length => w.get i = a)).card := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.card_image_of_injective _ hinj
    _ = w.length := by
      simpa using (Finset.sum_fiberwise (Finset.univ : Finset (Fin w.length))
        (fun i => w.get i) (fun _ => (1 : ℕ)))
    _ ≤ Fintype.card Q := by
      simpa using Fintype.card_le_of_injective
        (fun i : Fin w.length => prefixState A x w i.val) hinj

/-- The grouping preserves the telescoping sum; there is no use of an
inverse completion as a word letter. -/
theorem path_telescopes {B : Type*} [AddCommGroup B]
    (A : Automaton Q α) (x : Q) (w : List α) (g : Q → B)
    (hinj : Function.Injective (fun i : Fin w.length => prefixState A x w i.val)) :
    g x - g (A.eval x w) = ∑ a : α, ∑ y ∈ origins A x w a, (g y - g (A.step y a)) := by
  calc
    g x - g (A.eval x w) =
        ∑ i : Fin w.length, (g (prefixState A x w i.val)
          - g (prefixState A x w (i.val+1))) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        g (prefixState A x w i) - g (prefixState A x w (i+1))) w.length]
      simpa [prefixState] using
        (Finset.sum_range_sub' (fun i => g (prefixState A x w i)) w.length).symm
    _ = ∑ i : Fin w.length, (g (prefixState A x w i.val)
          - g (A.step (prefixState A x w i.val) (w.get i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [prefixState_step]
    _ = _ := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin w.length)) (fun i => w.get i)]
      apply Finset.sum_congr rfl
      intro a _
      unfold origins
      rw [Finset.sum_image hinj.injOn]
      apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [h]

end Grouped
end TruthMines.Results.EDSFixedAlphabet.CompletionPaths
