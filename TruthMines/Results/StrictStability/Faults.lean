module

public import TruthMines.Results.StrictStability.Boundary

/-! Defect counts for full windows. Every contribution is attached
to the first position of a witness. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def test (f : Word → Bool) (a : Bool) (w : Word) : ℝ := mark (f (a::w))

def tally (f : Word → Bool) := total (test f)
def conflict (w : Word) := pairHit w 1
def hits := tally fault
def closePairs := tally conflict
def Clean (w : Word) := hits w = 0

@[simp] theorem tally_nil (f : Word → Bool) : tally f [] = 0 := rfl
theorem tally_cons (f : Word → Bool) (a : Bool) (w : Word) :
    tally f (a::w) = full (test f) a w + tally f w := rfl

theorem test_cases (f : Word → Bool) (a : Bool) (w : Word) :
    full (test f) a w = 0 ∨ full (test f) a w = 1 := by
  simp only [full,test,mark]
  split_ifs <;> simp

theorem test_zero (f : Word → Bool) (a : Bool) (w : Word) :
    full (test f) a w = 0 ↔ (8 ≤ w.length → f (a::w.take 8) = false) := by
  simp [full,test,mark]

theorem tally_nonneg (f : Word → Bool) (w : Word) : 0 ≤ tally f w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [tally_cons]
    rcases test_cases f a w with h|h <;> rw [h] <;> linarith

theorem tally_zero (f : Word → Bool) (a : Bool) (w : Word) :
    tally f (a::w) = 0 ↔ (8 ≤ w.length → f (a::w.take 8) = false) ∧ tally f w = 0 := by
  rw [tally_cons,←test_zero]
  have hp := tally_nonneg f w
  rcases test_cases f a w with h|h <;> rw [h] <;> constructor <;> intro he
  · exact ⟨rfl,by linarith⟩
  · rw [he.2,add_zero]
  · exfalso; linarith
  · linarith [he.1]

theorem tally_suffix (f : Word → Bool) (v w : Word) :
    tally f w ≤ tally f (v++w) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.cons_append,tally_cons]
    rcases test_cases f a (v++w) with h|h <;> rw [h] <;> linarith

theorem test_prefix (f : Word → Bool) (a : Bool) (v w : Word) :
    full (test f) a v ≤ full (test f) a (v++w) := by
  by_cases hv : 8 ≤ v.length
  · rw [full_append _ _ _ _ hv]
  have hh : full (test f) a v = 0 := by simp [full,hv]
  rcases test_cases f a (v++w) with h|h <;> rw [hh,h]; norm_num

theorem tally_prefix (f : Word → Bool) (v w : Word) :
    tally f v ≤ tally f (v++w) := by
  induction v with
  | nil => exact tally_nonneg f _
  | cons a v ih =>
    rw [List.cons_append,tally_cons,tally_cons]
    exact add_le_add (test_prefix _ _ _ _) ih

theorem tally_append (f : Word → Bool) (v w : Word) :
    tally f v + tally f w ≤ tally f (v++w) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.cons_append,tally_cons,tally_cons,add_assoc]
    exact add_le_add (test_prefix _ _ _ _) ih

theorem Clean.tail {a : Bool} {w : Word} (h : Clean (a::w)) : Clean w :=
  ((tally_zero _ _ _).mp h).2

theorem Clean.test {a : Bool} {w : Word} (h : Clean (a::w)) (hw : 8 ≤ w.length) :
    fault (a::w.take 8) = false := ((tally_zero _ _ _).mp h).1 hw

theorem Clean.sub {v w : Word} (h : Clean (v++w)) : Clean v ∧ Clean w :=
  ⟨le_antisymm ((tally_prefix _ _ _).trans_eq h) (tally_nonneg _ _),
   le_antisymm ((tally_suffix _ _ _).trans_eq h) (tally_nonneg _ _)⟩

/-- Cut just after the start of the first bad window. The preceding
piece is clean, and the remaining piece loses exactly one hit. -/
theorem first_cut (w : Word) (h : ¬Clean w) :
    ∃ v t : Word, w = v++t ∧ Clean v ∧ t.length < w.length ∧ hits w = hits t + 1 := by
  induction w with
  | nil => exact (h rfl).elim
  | cons a w ih =>
    rcases test_cases fault a w with he|he
    · have h' : ¬Clean w := by
        intro hh
        apply h
        rw [Clean,hits,tally_cons,he,zero_add]
        exact hh
      obtain ⟨v,t,rfl,hv,ht,hr⟩ := ih h'
      have hz := test_prefix fault a v t
      have hh : full (test fault) a v = 0 := by
        rcases test_cases fault a v with hh|hh
        · exact hh
        linarith
      refine ⟨a::v,t,rfl,?_,by rw [List.length_cons]; omega,?_⟩
      · rw [Clean,hits,tally_cons,hh,zero_add]
        exact hv
      · change full (test fault) a (v++t) + hits (v++t) = _
        rw [he,zero_add,hr]
    · refine ⟨[a],w,rfl,?_,by simp,?_⟩
      · simp [Clean,hits,tally,total_cons,full]
      · change full (test fault) a w + hits w = _
        rw [he,add_comm]

end TruthMines.Results.StrictStability
