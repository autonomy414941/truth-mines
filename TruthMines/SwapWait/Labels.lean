module

public import TruthMines.SwapWait.Iterate

/-!
# Coning terminal cells from their common decisions
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

variable {M : Protocol P A S D W} {i j : P} {U T : View P A S D W}
  {F : Frame X (History P A S D W)} {x : X}

open SetAgreement.Space (cone cone_boundary)

theorem tests {B : X → Prop} {c : Ch X} (h : On B c)
    {u v : X → ZMod 2} (e : ∀ z, B z → u z = v z) : c u = c v := by
  induction h with
  | zero => rfl
  | atom hz => exact e _ hz
  | add _ _ u v => exact congrArg₂ (· + ·) u v

theorem witness {B : X → Prop} {c : Ch X} (h : On B c)
    {u : X → ZMod 2} (e : c u ≠ 0) : ∃ z, B z ∧ u z ≠ 0 := by
  induction h with
  | zero => exact (e rfl).elim
  | atom hz => exact ⟨_,hz,e⟩
  | @add z w _ _ a b =>
    rw [Pi.add_apply] at e
    by_cases h : z u = (0 : ZMod 2)
    · apply b; simpa [h] using e
    exact a h

variable [DecidableEq D]

def rim (F : Frame X (History P A S D W)) (f : X → Chain D) (x : X) (R : Finset D) :=
  unitTerm (F.dim x) R + F.bd x (fun y => f y R)

noncomputable def L (F : Frame X (History P A S D W)) (M : Protocol P A S D W) :
    ℕ → X → Chain D := by
  classical
  exact Nat.rec (fun _ => 0) (fun _ f x =>
    if h : Done M (F.view x) then cone h.choose (rim F f x) else 0)

noncomputable def label (F : Frame X (History P A S D W)) (M : Protocol P A S D W)
    (x : X) := L F M (F.dim x+1) x

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem label_eq (h : F.good x) (g : Done M (F.view x)) :
    label F M x = cone g.choose (rim F (label F M) x) := by
  classical
  unfold label
  simp only [L,dite_eq_left g]
  congr 1
  funext R
  unfold rim
  apply congrArg (unitTerm (F.dim x) R + ·)
  apply tests (F.faces x h)
  intro y hy
  rw [← hy.2.1]

omit [DecidableEq D] [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem smaller {x y : X} (sub : F.view y ⊆ F.view x) (g : Done M (F.view x)) :
    Done M (F.view y) := by
  obtain ⟨d,h⟩ := g
  exact ⟨d,fun a ha => h a (sub ha)⟩

omit [Fintype P] in
theorem joint {x : X} (h : Sound F M) (hx : F.good x) (g : Done M (F.view x))
    {O : Finset D} (ne : label F M x O ≠ 0) :
    ∃ a ∈ F.view x, ∀ d ∈ O, M.Returns a d := by
  rw [label_eq hx g,cone] at ne
  split at ne
  next hd =>
    have w : ∃ a ∈ F.view x, ∀ d ∈ O.erase g.choose, M.Returns a d := by
      by_cases e : O.erase g.choose = ∅
      · obtain ⟨a,ha⟩ := (h x hx).1
        exact ⟨a,ha,by simp [e]⟩
      simp only [rim,unitTerm,e,and_false,ite_false,zero_add] at ne
      obtain ⟨y,hy,hy'⟩ := witness (F.faces x hx) ne
      obtain ⟨a,ha,hv⟩ := joint h hy.1 (smaller hy.2.2 g) hy'
      exact ⟨a,hy.2.2 ha,hv⟩
    obtain ⟨a,ha,hv⟩ := w
    refine ⟨a,ha,fun d hd' => ?_⟩
    by_cases e : d = g.choose
    · subst d; exact g.choose_spec a ha
    exact hv d (mem_erase.mpr ⟨e,hd'⟩)
  exact (ne rfl).elim
termination_by F.dim x
decreasing_by have := hy.2.1; omega

end TruthMines.SwapWait
