module

public import TruthMines.Results.MultidegreeKernels.Statement
public import TruthMines.Results.MultidegreeKernels.Descent

/-! A finite set of independent degree variables, by currying one coordinate. -/

@[expose] public section

namespace TruthMines.Results.MultidegreeKernels

open Function Finset

variable {β : Type*} [PartialOrder β]


variable {ι : Type*} [DecidableEq ι]

/-- A fixed coordinate value leaves the grid inequalities in the others intact. -/
theorem Grid.slice {f : (ι → ℕ) → β} (hf : Grid f) (i : ι) (k : ℕ) :
    Grid (fun x => f (update x i k)) := by
  intro x j a b z ha hb
  dsimp only at ha hb ⊢
  by_cases h : j = i
  · subst j
    simpa only [update_idem] using ha
  · rw [update_comm h] at ha hb ⊢
    exact hf (update x i k) j a b z ha hb

/-- It is enough to have an order-reflecting comparison in a well-founded space. -/
theorem transfer_wf {α : Type*} [PartialOrder α] [WellFoundedLT β]
    (p : α → β) (hp : ∀ x y, p x ≤ p y ↔ x ≤ y) : WellFoundedLT α := by
  apply Subrelation.wf _ (InvImage.wf p (wellFounded_lt (α := β)))
  intro x y h
  exact lt_of_le_not_ge ((hp x y).mpr h.le) fun hy => h.not_ge ((hp y x).mp hy)

/-- Families determined by the values at a finite set of coordinates. -/
abbrev OnSet (s : Finset ι) (β : Type*) [PartialOrder β] :=
  {f : (ι → ℕ) → β // Grid f ∧ ∀ x y : ι → ℕ, (∀ i ∈ s, x i = y i) → f x = f y}

def sectionAt (i : ι) (s : Finset ι) (f : OnSet (insert i s) β) (k : ℕ) : OnSet s β :=
  ⟨fun x => f.val (update x i k), f.property.1.slice i k, by
    intro x y h
    apply f.property.2
    intro j hj
    by_cases he : j = i
    · subst j
      simp only [update_self]
    · rw [update_of_ne he, update_of_ne he]
      exact h j ((mem_insert.mp hj).resolve_left he)⟩

theorem section_add (i : ι) (s : Finset ι) (f : OnSet (insert i s) β) :
    AddBound (sectionAt i s f) := by
  intro a b z ha hb x
  exact f.property.1 x i a b (z.val x) (ha x) (hb x)

theorem finite_grid_wf [WellFoundedLT β] (s : Finset ι) : WellFoundedLT (OnSet s β) := by
  induction s using Finset.induction_on with
  | empty =>
    apply transfer_wf (β := β) (fun f : OnSet ∅ β => f.val 0)
    intro f g
    constructor
    · intro h x
      rw [f.property.2 x 0 (by simp), g.property.2 x 0 (by simp)]
      exact h
    · exact fun h => h 0
  | @insert i s _ ih =>
    let _ : WellFoundedLT (OnSet s β) := ih
    let _ : WellFoundedLT {u : ℕ → OnSet s β // AddBound u} := bounded_functions_wf
    let p : OnSet (insert i s) β → {u : ℕ → OnSet s β // AddBound u} :=
      fun f => ⟨sectionAt i s f, section_add i s f⟩
    apply transfer_wf p
    intro f g
    constructor
    · intro h x
      have he : f.val (update x i (x i)) ≤ g.val (update x i (x i)) := h (x i) x
      simpa only [update_eq_self] using he
    · exact fun h k x => h (update x i k)

theorem families_wf [Fintype ι] [WellFoundedLT β] : WellFoundedLT (Families ι β) := by
  let _ : WellFoundedLT (OnSet (univ : Finset ι) β) := finite_grid_wf univ
  let p : Families ι β → OnSet (univ : Finset ι) β := fun f =>
    ⟨f.val, f.property, by
      intro x y h
      rw [show x = y from funext fun i => h i (mem_univ i)]⟩
  exact transfer_wf p fun _ _ => Iff.rfl

/-- Treat all other variables as part of the ordered coefficient object. -/
def slot {f : (ι → ℕ) → β} (hf : Grid f) (i : ι) (k : ℕ) : Families ι β :=
  ⟨fun x => f (update x i k), hf.slice i k⟩

theorem slot_add {f : (ι → ℕ) → β} (hf : Grid f) (i : ι) : AddBound (slot hf i) := by
  intro a b z ha hb x
  exact hf x i a b (z.val x) (ha x) (hb x)


end TruthMines.Results.MultidegreeKernels
