module

public import TruthMines.Results.HighGirthDegeneracy.Layers
public import TruthMines.Results.HighGirthDegeneracy.Fair

/-!
# Stopped weights in an ordered independent set construction
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.HighGirthDegeneracy

variable {V : Type*}

/-- Unprocessed vertices, decisions so far and the weights. A processed vertex
keeps its pre-decision weight for use in its successors' estimates. -/
structure Stage (V : Type*) where
  todo : Finset V
  picked : Finset V
  w : V → ℚ

namespace Stage

variable {A : OrderData V} {x y : V} {S : Stage V} {a : ℚ}

def prob (S : Stage V) (x : V) : ℚ := if S.w x ≤ 1/4 then S.w x else 0

def update (A : OrderData V) (S : Stage V) (x : V) (b : Bool) : Stage V :=
  ⟨S.todo.erase x, if b then insert x S.picked else S.picked,
    fun y => if x ∈ A.pred y ∧ S.w y ≤ 1/4 then
      if b then 0 else S.w y / (1 - S.prob x)
    else S.w y⟩

/-- After a decision at y use its 0/1 outcome, except at stopped vertices. -/
def read (S : Stage V) (y : V) : ℚ :=
  if y ∈ S.todo ∨ 1/4 < S.w y then S.w y else if y ∈ S.picked then 1 else 0

/-- An accumulated product at y, taken over processed predecessors. -/
def credit (A : OrderData V) (S : Stage V) (y : V) : ℚ :=
  ∏ z ∈ A.pred y, if z ∈ S.todo then 1 else 1 + 4*S.w z

structure Valid (A : OrderData V) (a : ℚ) (S : Stage V) : Prop where
  future : ∀ ⦃y z⦄, z ∈ S.todo → z ∈ A.pred y → y ∈ S.todo
  bounded : ∀ y, 0 ≤ S.w y ∧ S.w y ≤ 1/2
  paid : ∀ y, S.w y ^ 2 ≤ a^2 * credit A S y
  decided : ∀ ⦃y⦄, y ∈ S.picked → y ∉ S.todo ∧ 0 < S.w y ∧ S.w y ≤ 1/4
  blocked : ∀ ⦃y z⦄, z ∈ S.picked → z ∈ A.pred y → S.w y = 0 ∨ 1/4 < S.w y

structure Next (A : OrderData V) (S : Stage V) (x : V) : Prop where
  mem : x ∈ S.todo
  ready : ∀ ⦃y⦄, y ∈ A.pred x → y ∉ S.todo

theorem pred_ne (h : x ∈ A.pred y) : x ≠ y :=
  fun eq => (A.earlier h).ne (congrArg A.time eq)

theorem Valid.prob_nonneg (h : Valid A a S) (x : V) : 0 ≤ S.prob x := by
  unfold prob
  split
  · exact (h.bounded x).1
  · exact le_rfl

theorem prob_small (S : Stage V) (x : V) : S.prob x ≤ 1/4 := by
  unfold prob
  split
  · assumption
  · norm_num

theorem Valid.prob_le (h : Valid A a S) (x : V) : S.prob x ≤ S.w x := by
  unfold prob
  split
  · exact le_rfl
  · exact (h.bounded x).1

theorem rest_pos (S : Stage V) (x : V) : 0 < 1 - S.prob x := by
  linarith [S.prob_small x]

theorem w_fixed (S : Stage V) (h : x ∉ A.pred y) (b : Bool) :
    (update A S x b).w y = S.w y := by simp [update, h]

theorem w_self (S : Stage V) (A : OrderData V) (x : V) (b : Bool) :
    (update A S x b).w x = S.w x :=
  S.w_fixed (fun h => pred_ne h rfl) b

theorem w_fair (A : OrderData V) (S : Stage V) (x y : V) :
    Fair (S.prob x) (S.w y) ((update A S x true).w y) ((update A S x false).w y) := by
  by_cases e : x ∈ A.pred y ∧ S.w y ≤ 1/4
  · simp only [update, ite_eq_left e]
    simpa [Fair] using
      mul_div_cancel₀ (S.w y) (S.rest_pos x).ne'
  · simpa only [update, ite_eq_right e] using Fair.same (S.prob x) (S.w y)

theorem read_fixed (S : Stage V) (hne : x ≠ y) (hn : x ∉ A.pred y) (b : Bool) :
    (update A S x b).read y = S.read y := by
  unfold read
  rw [S.w_fixed hn]
  cases b <;> simp [update, hne.symm]

theorem Valid.read_fair (h : Valid A a S) (n : Next A S x) (y : V) :
    Fair (S.prob x) (S.read y) ((update A S x true).read y) ((update A S x false).read y) := by
  by_cases e : x = y
  · subst y
    have nx : x ∉ S.picked := fun hmem => (h.decided hmem).1 n.mem
    unfold read
    rw [S.w_self, S.w_self]
    by_cases hw : 1/4 < S.w x
    · simp only [hw, or_true, ite_true]
      exact Fair.same _ _
    · simp only [prob, ite_eq_left (le_of_not_gt hw), hw, or_false]
      simp [Fair, update, n.mem, nx]
  by_cases hn : x ∈ A.pred y
  · have hy := h.future n.mem hn
    have h1 (b : Bool) : y ∈ (update A S x b).todo := mem_erase.mpr ⟨Ne.symm e, hy⟩
    simp only [read, hy, h1, true_or, ite_true]
    exact w_fair A S x y
  rw [S.read_fixed e hn, S.read_fixed e hn]
  exact Fair.same _ _

end Stage

end TruthMines.Results.HighGirthDegeneracy
