module

public import TruthMines.Results.EDSFixedAlphabet.Costs
public import TruthMines.Results.EDSFixedAlphabet.TransposeSplice
public import Mathlib.Logic.Equiv.Fintype

/-!
# Finite completions and access to an unused output

The complete action is used only to choose a path in the drift proof.
A path to an unused output is extracted from an actual killing word.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.PermutationBridge

open TruthMines.Core.Automata
open TruthMines.Results.EDSFixedAlphabet.Costs
open TruthMines.Results.EDSFixedAlphabet

variable {Q α : Type*}

def Completes (F : α → Q → Option Q) (P : α → Equiv.Perm Q) : Prop :=
  ∀ (a : α) (x y : Q), F a x = some y → P a x = y

/-- Every partial injection on a finite set extends to a permutation. -/
theorem complete_one [Finite Q] (f : Q → Option Q) (hf : IsPartialInjection f) :
    ∃ e : Equiv.Perm Q, ∀ x y : Q, f x = some y → e x = y := by
  classical
  let D := {x : Q // ∃ y, f x = some y}
  let g (x : D) : Q := Classical.choose x.property
  have hg (x : D) : f x.val = some (g x) := Classical.choose_spec x.property
  have hI : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact hf x.val y.val (g x) (hg x) ((hg y).trans (congrArg some hxy.symm))
  obtain ⟨P,hP⟩ := Equiv.Perm.exists_extending_pair (fun x : D => x.val) g
    Subtype.val_injective hI
  refine ⟨P, fun x y hxy => ?_⟩
  let a : D := ⟨x,y,hxy⟩
  change P a.val = y
  rw [hP a]
  exact Option.some.inj ((hg a).symm.trans hxy)

theorem exists_completion [Finite Q] (F : α → Q → Option Q)
    (hF : ∀ a : α, IsPartialInjection (F a)) :
    ∃ P : α → Equiv.Perm Q, Completes F P := by
  classical
  let p (a : α) := Classical.choose (complete_one (F a) (hF a))
  exact ⟨p, fun a => Classical.choose_spec (complete_one (F a) (hF a))⟩

/-- Transpose of a partial injection: choose its unique preimage if it has one. -/
noncomputable def transpose (F : α → Q → Option Q) (a : α) (y : Q) : Option Q := by
  classical
  exact if h : ∃ x : Q, F a x = some y then some (Classical.choose h) else none

theorem transpose_iff (F : α → Q → Option Q)
    (hF : ∀ a : α, IsPartialInjection (F a)) (a : α) (x y : Q) :
    F a x = some y ↔ transpose F a y = some x := by
  classical
  unfold transpose
  split_ifs with h
  · have hchoose := Classical.choose_spec h
    constructor
    · intro hx
      exact congrArg some (hF a _ _ y hchoose hx)
    · intro hx
      rwa [Option.some.inj hx] at hchoose
  · constructor
    · intro hx
      exact False.elim (h ⟨x,hx⟩)
    · intro hx
      cases hx

theorem transpose_is_inj (F : α → Q → Option Q)
    (hF : ∀ a : α, IsPartialInjection (F a)) (a : α) :
    IsPartialInjection (transpose F a) := by
  intro x y z hx hy
  exact Option.some.inj (((transpose_iff F hF a z x).mpr hx).symm.trans
    ((transpose_iff F hF a z y).mpr hy))

theorem transpose_mortal [Fintype Q] (F : α → Q → Option Q)
    (hF : ∀ a : α, IsPartialInjection (F a)) (hm : Mortal F) :
    Mortal (transpose F) := by
  obtain ⟨w,hw⟩ := hm
  refine ⟨w.reverse,?_⟩
  intro x hx
  cases he : runPartial (transpose F) w.reverse (some x) with
  | none => rfl
  | some y =>
    have hh := (run_reverse_of_transpose F (transpose F) (transpose_iff F hF) w y x).mpr he
    rw [hw y (Finset.mem_univ y)] at hh
    cases hh

def completeAction (P : α → Equiv.Perm Q) : Automaton Q α :=
  ⟨fun x a => P a x⟩

/-- A grounded point is an output missing from at least one true letter. -/
def Ground (F : α → Q → Option Q) (z : Q) : Prop :=
  ∃ a : α, ∀ x : Q, F a x ≠ some z

/-- Before its first true death the trajectory follows the completion.
The completed step at that first death goes to a missing output. -/
theorem ground_path_of_killed (F : α → Q → Option Q) (P : α → Equiv.Perm Q)
    (hP : Completes F P) (w : List α) (x : Q) (hkill : runPartial F w (some x) = none) :
    ∃ v : List α, Ground F ((completeAction P).eval x v) := by
  induction w generalizing x with
  | nil =>
    change some x = none at hkill
    cases hkill
  | cons a w ih =>
    change runPartial F w (F a x) = none at hkill
    cases he : F a x with
    | none =>
      refine ⟨[a],a,?_⟩
      intro y hy
      change F a y = some (P a x) at hy
      have hyx : y = x := (P a).injective (hP a y (P a x) hy)
      rw [hyx,he] at hy
      cases hy
    | some y =>
      rw [he] at hkill
      obtain ⟨v,hv⟩ := ih y hkill
      refine ⟨a :: v,?_⟩
      change Ground F ((completeAction P).eval (P a x) v)
      rw [hP a x y he]
      exact hv

theorem every_point_reaches_ground [Fintype Q] (F : α → Q → Option Q)
    (P : α → Equiv.Perm Q) (hP : Completes F P) (hF : Mortal F) (x : Q) :
    ∃ w : List α, Ground F ((completeAction P).eval x w) := by
  obtain ⟨w,hw⟩ := hF
  exact ground_path_of_killed F P hP w x (hw x (Finset.mem_univ x))

end TruthMines.Results.EDSFixedAlphabet.PermutationBridge
