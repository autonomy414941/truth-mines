module

public import TruthMines.Results.CaccettaHaggkvistGirth.DigraphGirth
public import Mathlib.Data.ZMod.Basic

/-!
# Six-step Caccetta–Häggkvist at independence four

This file defines the ordinary graph statement proved by `sixStepIndependenceFour_verified`
in `SixStepTheorem` and establishes the translation law for pure cyclic returns.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth

namespace Digraph

/-- Every set of mutually nonadjacent vertices has at most four members. -/
def independenceAtMostFour {V : Type*} (D : Digraph V) : Prop :=
  ∀ T : Finset V, (∀ a ∈ T, ∀ b ∈ T, ¬ D.Adj a b) → T.card ≤ 4

end Digraph

/-- Six-step Caccetta–Häggkvist with a global independence bound and no local assumptions. -/
def SixStepIndependenceFour : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    [DecidableRel D.Adj] (d : ℕ), 0 < d → ¬ D.HasCycleAtMost 6 →
    D.independenceAtMostFour → D.HasMinOutDegree d → 6*d < Fintype.card V

namespace Digraph.SixStep

variable {V : Type*} {D : Digraph V} {m : ℕ}

/-- Purity of the cyclic list: every child of its ith vertex points to its predecessor.
Neutrality and injectivity are separate hypotheses, not required for the implication below. -/
def PureReturn (D : Digraph V) (x : ZMod m → V) : Prop :=
  ∀ i y, D.Adj (x i) y → D.Adj y (x (i-1))

theorem slide_one {x : ZMod m → V} (hr : PureReturn D x) {i j : ZMod m}
    (h : D.Adj (x i) (x j)) : D.Adj (x (i-1)) (x (j-1)) :=
  hr j _ (hr i _ h)

theorem slide_nat {x : ZMod m → V} (hr : PureReturn D x) {i j : ZMod m}
    (h : D.Adj (x i) (x j)) (k : ℕ) :
    D.Adj (x (i-(k : ZMod m))) (x (j-(k : ZMod m))) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Nat.cast_succ, sub_add_eq_sub_sub] using slide_one hr ih

variable [NeZero m]

/-- Purity makes the induced arc relation on the indexed vertices translation invariant. -/
theorem slide {x : ZMod m → V} (hr : PureReturn D x) {i j : ZMod m}
    (h : D.Adj (x i) (x j)) (k : ZMod m) :
    D.Adj (x (i-k)) (x (j-k)) := by
  simpa using slide_nat hr h k.val

theorem adj_iff_step {x : ZMod m → V} (hr : PureReturn D x) (i j : ZMod m) :
    D.Adj (x i) (x j) ↔ D.Adj (x 0) (x (j-i)) := by
  constructor
  · intro h
    simpa using slide hr h i
  · intro h
    simpa using slide hr h (-i)

theorem step_reflection {x : ZMod m → V} (hr : PureReturn D x) {h : ZMod m}
    (ha : D.Adj (x 0) (x h)) : D.Adj (x 0) (x (-1-h)) := by
  have r : D.Adj (x h) (x (-1)) := by simpa using hr 0 _ ha
  exact (adj_iff_step hr h (-1)).mp r

omit [NeZero m] in
/-- If two rows hit a common column then a path of at most four steps from the first
predecessor to the second row would close to a forbidden cycle of length at most six. -/
theorem shared_column_excludes_short_walk {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) {i j : ZMod m} {y : V}
    (hi : D.Adj (x i) y) (hj : D.Adj (x j) y) {l : List V}
    (hw : D.IsWalk (x (i-1)) (x j) l) (hl : l.length ≤ 4) : False := by
  have back : D.IsWalk (x j) (x (i-1)) [y,x (i-1)] := ⟨hj,hr i y hi,rfl⟩
  have closed := hw.append back
  obtain ⟨c,hc,hcl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp) closed
  apply hg
  refine ⟨c,hc,le_trans hcl ?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end Digraph.SixStep
end TruthMines.Results.CaccettaHaggkvistGirth
