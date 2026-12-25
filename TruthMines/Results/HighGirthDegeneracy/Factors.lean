module

public import TruthMines.Results.HighGirthDegeneracy.Advance

/-!
# Compensating factors on a generation of predecessors
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.HighGirthDegeneracy

variable {V : Type*}

namespace Stage

variable {A : OrderData V} {x y : V} {S : Stage V} {a : ℚ}

/-- The extra product compensates for abandoning stopped vertices. -/
def factor (A : OrderData V) (a : ℚ) (S : Stage V) (y : V) : ℚ :=
  (1 + (-1) * S.read y) + 16 * a^2 * ∏ z ∈ A.pred y, (1 + 4*S.w z)

theorem Valid.factor_nonneg (h : Valid A a S) (y : V) :
    0 ≤ factor A a S y := by
  have hw : S.read y ≤ 1 := by
    unfold read
    split
    · linarith [(h.bounded y).2]
    · split <;> norm_num
  have hp : 0 ≤ ∏ z ∈ A.pred y, (1+4*S.w z) :=
    prod_nonneg fun z _ => by linarith [(h.bounded z).1]
  unfold factor
  exact add_nonneg (by linarith) (mul_nonneg (by positivity) hp)

theorem Valid.missed (h : Valid A a S) (done : S.todo = ∅)
    (hy : y ∉ S.picked) : 1 ≤ factor A a S y := by
  have hp : 0 ≤ ∏ z ∈ A.pred y, (1+4*S.w z) :=
    prod_nonneg fun z _ => by linarith [(h.bounded z).1]
  have pay := h.paid y
  simp [credit, done] at pay
  unfold factor read
  by_cases e : 1/4 < S.w y
  · rw [ite_eq_left (Or.inr e)]
    have := mul_pos (show 0 < S.w y by linarith) (show 0 < 16 * S.w y - 1 by linarith)
    nlinarith
  · simp only [done, notMem_empty, false_or, ite_eq_right e, ite_eq_right hy, mul_zero,
      add_zero, le_add_iff_nonneg_right]
    exact mul_nonneg (by positivity) hp

def nearby (A : OrderData V) (x y : V) : Prop :=
  ∃ i ≤ 2, x ∈ A.layer i y

private theorem first (h : x ∈ A.pred y) : x ∈ A.layer 1 y :=
  A.mem_step.mpr ⟨x, h, by simp [OrderData.layer]⟩

theorem factor_fixed (S : Stage V) (a : ℚ) (e : ¬ nearby A x y) (b : Bool) :
    factor A a (update A S x b) y = factor A a S y := by
  have hne : x ≠ y := by
    rintro rfl
    exact e ⟨0, by decide, by simp [OrderData.layer]⟩
  have hn : x ∉ A.pred y := fun h => e ⟨1, by decide, first h⟩
  have hp : (∏ z ∈ A.pred y, (1 + 4*(update A S x b).w z)) =
      ∏ z ∈ A.pred y, (1 + 4*S.w z) := by
    refine prod_congr rfl fun z hz => ?_
    have hnx : x ∉ A.pred z := fun h => e ⟨2, le_rfl, A.mem_step.mpr ⟨z, hz, first h⟩⟩
    rw [S.w_fixed hnx]
  unfold factor
  rw [hp, S.read_fixed hne hn]

variable {k : ℕ}

theorem Valid.factor_fair (h : Valid A a S) (n : Next A S x)
    (tree : A.Branches (k+2)) (y : V) :
    Fair (S.prob x) (factor A a S y)
      (factor A a (update A S x true) y) (factor A a (update A S x false) y) := by
  apply Fair.add ((h.read_fair n y).affine 1 (-1))
  have aux : Fair (S.prob x) (∏ z ∈ A.pred y, (1 + 4*S.w z))
      (∏ z ∈ A.pred y, (1 + 4*(update A S x true).w z))
      (∏ z ∈ A.pred y, (1 + 4*(update A S x false).w z)) := by
    refine Fair.prod (P := fun z => x ∈ A.pred z) ?_ ?_ ?_
    · intro z hz z' hz' hx hx'
      exact tree hz hz' (by omega : 1 < k+2) (by omega : 1 < k+2) (first hx) (first hx')
    · intro z _ hx
      simp [S.w_fixed hx]
    · exact fun z _ => (w_fair A S x z).affine 1 4
  simpa only [zero_add] using aux.affine 0 (16 * a^2)

/-- A decision may change a target's own weight or one of its predecessors'
weights. It cannot reach two different targets in a single generation. -/
theorem Valid.group_fair (h : Valid A a S) (n : Next A S x)
    (tree : A.Branches (k+2)) {v : V} {U : Finset V} (hu : U ⊆ A.layer k v) :
    Fair (S.prob x) (∏ y ∈ U, factor A a S y)
      (∏ y ∈ U, factor A a (update A S x true) y)
      (∏ y ∈ U, factor A a (update A S x false) y) := by
  refine Fair.prod (P := nearby A x) ?_ (fun _ _ hn => ⟨S.factor_fixed a hn _, S.factor_fixed a hn _⟩)
    (fun y _ => h.factor_fair n tree y)
  rintro y hy y' hy' ⟨i, hi, hz⟩ ⟨j, hj, hz'⟩
  exact tree.common (hu hy) (hu hy') (by omega : k+i ≤ k+2) (by omega : k+j ≤ k+2) hz hz'

end Stage

end TruthMines.Results.HighGirthDegeneracy
