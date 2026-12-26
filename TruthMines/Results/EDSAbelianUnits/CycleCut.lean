module

public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-! Deleting a nonempty family of colored edges from a directed
cycle: each connected component is indexed by its next cut. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.CycleCut

open Function

variable {P I : Type*} (f : P → P) (colour : P → I) (j : I)

def Edge (x y : P) : Prop :=
  (y = f x ∧ colour x ≠ j) ∨ (x = f y ∧ colour y ≠ j)

theorem edge_symm {x y : P} (h : Edge f colour j x y) : Edge f colour j y x := h.symm

theorem path_symm {x y : P} (h : Relation.ReflTransGen (Edge f colour j) x y) :
    Relation.ReflTransGen (Edge f colour j) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (edge_symm f colour j he)).trans ih

def cutSetoid : Setoid P where
  r := Relation.ReflTransGen (Edge f colour j)
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, path_symm f colour j, fun h h' => h.trans h'⟩

variable (hCycle : ∀ x y : P, ∃ n : ℕ, f^[n] x = y)
  (hMark : ∃ x, colour x = j)

include hCycle hMark in
theorem eventual_mark (x : P) : ∃ n : ℕ, colour (f^[n] x) = j := by
  obtain ⟨y,hy⟩ := hMark
  obtain ⟨n,hn⟩ := hCycle x y
  exact ⟨n,by rw [hn]; exact hy⟩

variable [DecidableEq I]

noncomputable def steps (x : P) : ℕ :=
  Nat.find (eventual_mark f colour j hCycle hMark x)

noncomputable def endAt (x : P) : P :=
  f^[steps f colour j hCycle hMark x] x

theorem next_mark (x : P) : colour (endAt f colour j hCycle hMark x) = j :=
  Nat.find_spec (eventual_mark f colour j hCycle hMark x)

theorem steps_marked {x : P} (hx : colour x = j) :
    steps f colour j hCycle hMark x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (eventual_mark f colour j hCycle hMark x) hx)

theorem end_marked {x : P} (hx : colour x = j) :
    endAt f colour j hCycle hMark x = x := by
  rw [endAt,steps_marked f colour j hCycle hMark hx]
  rfl

theorem steps_next {x : P} (hx : colour x ≠ j) :
    steps f colour j hCycle hMark x = (steps f colour j hCycle hMark (f x)).succ := by
  have hPos := next_mark f colour j hCycle hMark x
  by_cases hz : steps f colour j hCycle hMark x = 0
  · exact (hx (by simpa only [endAt,hz,iterate_zero,id_eq] using hPos)).elim
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hle : steps f colour j hCycle hMark (f x) ≤ n := by
    apply Nat.find_min'
    simpa only [endAt,hn,iterate_succ_apply] using hPos
  have hle' : steps f colour j hCycle hMark x ≤ (steps f colour j hCycle hMark (f x)).succ := by
    apply Nat.find_min'
    simpa only [endAt,iterate_succ_apply] using next_mark f colour j hCycle hMark (f x)
  omega

theorem end_next {x : P} (hx : colour x ≠ j) :
    endAt f colour j hCycle hMark x = endAt f colour j hCycle hMark (f x) := by
  rw [endAt,steps_next f colour j hCycle hMark hx,iterate_succ_apply]
  rfl

theorem end_constant {x y : P} (hxy : (cutSetoid f colour j).r x y) :
    endAt f colour j hCycle hMark x = endAt f colour j hCycle hMark y := by
  change Relation.ReflTransGen _ x y at hxy
  induction hxy with
  | refl => rfl
  | tail _ he ih =>
    apply ih.trans
    rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact end_next f colour j hCycle hMark h
    · exact (end_next f colour j hCycle hMark h).symm

theorem path_to_end (x : P) :
    (cutSetoid f colour j).r x (endAt f colour j hCycle hMark x) := by
  have aux (n : ℕ) (hn : n ≤ steps f colour j hCycle hMark x) :
      Relation.ReflTransGen (Edge f colour j) x (f^[n] x) := by
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      apply (ih (by omega)).tail
      left
      refine ⟨iterate_succ_apply' f n x,?_⟩
      exact Nat.find_min (eventual_mark f colour j hCycle hMark x) (by
        change n < steps f colour j hCycle hMark x
        omega)
  exact aux _ le_rfl

/-- One label for each deleted-color component, with no choice of
an ordering of the other colors. -/
noncomputable def quotientEquivMarks :
    Quotient (cutSetoid f colour j) ≃ {x : P // colour x = j} where
  toFun := Quotient.lift (fun x => ⟨endAt f colour j hCycle hMark x, next_mark f colour j hCycle hMark x⟩)
    (fun _ _ h => Subtype.ext (end_constant f colour j hCycle hMark h))
  invFun := fun x => Quotient.mk _ x.val
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro p
    exact Quotient.sound (path_symm f colour j (path_to_end f colour j hCycle hMark p))
  right_inv := fun x => Subtype.ext (end_marked f colour j hCycle hMark x.property)

variable {f}

theorem proper_has_boundary
    (hCycle : ∀ x y : P, ∃ n : ℕ, f^[n] x = y) {Y : P → Prop}
    (hs : ∃ x, Y x) (hp : ∃ z, ¬Y z) :
    ∃ x, Y x ∧ ¬Y (f x) := by
  classical
  by_contra h
  have hstep (x : P) (hx : Y x) : Y (f x) := by
    by_contra hnext
    exact h ⟨x,hx,hnext⟩
  obtain ⟨x,hx⟩ := hs
  obtain ⟨z,hz⟩ := hp
  obtain ⟨n,rfl⟩ := hCycle x z
  have hAll (k : ℕ) : Y (f^[k] x) := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact hstep _ ih
  exact hz (hAll n)

end TruthMines.Results.EDSAbelianUnits.CycleCut
