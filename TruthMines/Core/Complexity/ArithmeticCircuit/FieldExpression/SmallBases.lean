module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.SynthesisJoins

/-!
# Sharp small bases for simultaneous ordinary and marked compilation

A marked two-leaf term is literally a rewiring. With three leaves it costs at
most one operation, including the two-frame case. The finite arithmetic here
only checks the small shapes of the four-entry compiler, not source names or
the values assigned to them.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K]

def tinyVW (n : ℕ) := 4*n-7
def tinyVT (n : ℕ) := 2*n-3
def tinyC (n : ℕ) := 4*n-11

private theorem tiny_node_work {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    tinyVW a+tinyVW b+binaryCharge a b ≤ tinyVW (a+b) ∧
    max (tinyVT a) (tinyVT b)+min 2 (binaryCharge a b) ≤ tinyVT (a+b) := by
  unfold tinyVW tinyVT binaryCharge; split_ifs <;> omega

private theorem small_node (o : Op 2) (xs : Fin 2 → Term V)
    (ih : ∀ i, occurrences (xs i) ≤ 4 → ∀ {m} (D : CircuitDag K V m),
      Nonempty (VPack D (xs i) (tinyVW (occurrences (xs i))) (tinyVT (occurrences (xs i))))) :
    occurrences (node o (xs 0) (xs 1)) ≤ 4 → ∀ {m} (D : CircuitDag K V m),
      Nonempty (VPack D (node o (xs 0) (xs 1))
        (tinyVW (occurrences (node o (xs 0) (xs 1)))) (tinyVT (occurrences (node o (xs 0) (xs 1))))) := by
  intro h m D
  rw [node_occurrences] at h ⊢
  have hl := occurrences_pos (xs 0); have hr := occurrences_pos (xs 1)
  obtain ⟨L⟩ := ih 0 (by omega) D
  obtain ⟨R⟩ := ih 1 (by omega) L.ext.dag
  obtain ⟨N⟩ := node_pack o L R
  obtain ⟨w,t⟩ := tiny_node_work hl hr
  exact ⟨N.relax w t⟩

theorem small_values (x : Term V) :
    occurrences x ≤ 4 → ∀ {m} (D : CircuitDag K V m),
      Nonempty (VPack D x (tinyVW (occurrences x)) (tinyVT (occurrences x))) := by
  induction x with
  | var v => intro _ m D; exact atom_pack D v
  | func o xs ih => cases o <;> rw [node_ext] <;> exact small_node _ xs ih

set_option maxRecDepth 4096 in
private theorem tiny_marked_work (o : PathOp) (s : Shape) {i j : ℕ}
    (hi : 2 ≤ i) (hj : 0 < j) (hn : i+j ≤ 4) (hr : s.representative = min i 3) :
    tinyC i+tinyVW j+fourCost o .identity s (decide (j=1)) ≤ tinyC (i+j) := by
  have h : (i=2 ∧ j=1) ∨ (i=2 ∧ j=2) ∨ (i=3 ∧ j=1) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    cases s <;> simp [Shape.representative] at hr <;> cases o <;>
      first | decide | rename_i a; cases a <;> decide

private theorem identity_of_repr (s : Shape) (h : s.representative=1) : s=.identity := by
  cases s <;> simp [Shape.representative] at *

private theorem pos_path {p : Path V} (hp : p ≠ []) : 0 < sideCount p := by
  cases p with
  | nil => contradiction
  | cons f p => have h := occurrences_pos f.side; simp; omega

theorem small_contexts (p : Path V) :
    sideCount p+1 ≤ 4 → ∀ {m} (D : CircuitDag K V m),
      Nonempty (CPack D p (tinyC (sideCount p+1)) (tinyC (sideCount p+1))) := by
  induction p using List.reverseRecOn with
  | nil => intro _ m D; exact empty_pack D
  | append_singleton p f ih =>
    intro hn m D
    have cnt : sideCount (p++[f])+1 = sideCount p+1+occurrences f.side := by simp; omega
    rw [cnt] at hn ⊢
    have hp := occurrences_pos f.side
    by_cases he : p=[]
    · subst p
      simp only [sideCount_nil, List.nil_append, Nat.zero_add] at hn ⊢
      obtain ⟨S⟩ := small_values f.side (by omega) D
      let Q := oneFrame f S
      exact ⟨Q.relax (by unfold tinyC tinyVW; omega) (by unfold tinyC tinyVT; omega)⟩
    · have hpi := pos_path he
      obtain ⟨I⟩ := ih (by omega) D
      obtain ⟨S⟩ := small_values f.side (by omega) I.data.ext.dag
      obtain ⟨O⟩ := empty_pack S.ext.dag
      have ho : O.shape = .identity := identity_of_repr O.shape O.repr
      have hwork := tiny_marked_work f.pathOp I.shape (i:=sideCount p+1)
        (j:=occurrences f.side) (by omega) hp hn I.repr
      have hvt : tinyVT (occurrences f.side) ≤ tinyVW (occurrences f.side) := by
        unfold tinyVT tinyVW; omega
      have ht := Nat.zero_le (fourCost f.pathOp Shape.identity I.shape (decide (occurrences f.side=1)))
      apply join_context p [] f I S O
      · simp; omega
      · rw [ho]; omega
      · omega
      · rw [ho]; omega

/-- The small work and depth bounds fit the same budgets used above the
induction threshold. The explicit field readout is accounted for elsewhere. -/
theorem tiny_fits {n : ℕ} (h₀ : 0<n) (h : n≤4) :
    tinyVW n ≤ valueWork n ∧ tinyVT n ≤ valueTicks n ∧
      tinyC n ≤ contextWork n ∧ tinyC n ≤ budget n := by
  have hn : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hn with rfl | rfl | rfl | rfl <;> decide

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
