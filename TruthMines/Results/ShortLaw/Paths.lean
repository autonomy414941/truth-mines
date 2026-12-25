module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Testing words by folding paths

A partial walk is enough. Determinism for both signs of each letter
allows completion to permutations. See Beker, Milićević and Mrazović,
arXiv:2607.08557, §2, for the labeled graph formulation.
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

abbrev Sym := Bool × Bool
abbrev Tape := ℕ → Sym

def bar (a : Sym) : Sym := (a.1, !a.2)
@[simp] theorem bar_bar (a : Sym) : bar (bar a) = a := by simp [bar]
@[simp] theorem bar_inj {a b : Sym} : bar a = bar b ↔ a = b :=
  ⟨fun h => by simpa using congrArg bar h, congrArg _⟩

def Reduced (w : Tape) (n : ℕ) := ∀ i, i+1 < n → w (i+1) ≠ bar (w i)

def IsLaw (w : Tape) (n N : ℕ) : Prop :=
  ∀ (σ : Bool → Equiv.Perm (Fin N)) (x : ℕ → Fin N),
    (∀ i, i < n → x (i+1) = if (w i).2 then σ (w i).1 (x i)
      else (σ (w i).1).symm (x i)) → x 0 = x n

inductive Step (w : Tape) (n : ℕ) : ℕ → Sym → ℕ → Prop
  | fwd (i : ℕ) (h : i < n) : Step w n i (w i) (i+1)
  | rev (i : ℕ) (h : i < n) : Step w n (i+1) (bar (w i)) i

variable {w : Tape} {n i j k l N : ℕ} {a : Sym}

theorem Step.bounds (h : Step w n i a j) : i ≤ n ∧ j ≤ n ∧ i ≤ j+1 ∧ j ≤ i+1 := by
  cases h <;> omega

theorem Step.back (h : Step w n i a j) : Step w n j (bar a) i := by
  cases h with
  | fwd i hi => exact .rev _ hi
  | rev i hi => rw [bar_bar]; exact .fwd _ hi

theorem Step.describe (h : Step w n i a j) :
    (i < n ∧ a = w i ∧ j = i+1) ∨ (j < n ∧ a = bar (w j) ∧ i = j+1) := by
  cases h <;> simp_all

theorem Step.unique (hw : Reduced w n) (h : Step w n i a j) (g : Step w n i a l) : j = l := by
  rcases h.describe with ⟨hi,hj,rfl⟩|⟨hj,ha,rfl⟩ <;>
    rcases g.describe with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · omega
  · subst i
    exact (hw l hi (hj.symm.trans h2)).elim
  · exact (hw j h1 (h2.symm.trans ha)).elim
  · omega

variable {X : Type*}

def Valid (w : Tape) (n : ℕ) (v : ℕ → X) : Prop :=
  ∀ ⦃i a j k l⦄, Step w n i a j → Step w n k a l → v i = v k → v j = v l

private theorem completion (r : Fin N → Fin N → Prop)
    (hu : ∀ ⦃x y z⦄, r x y → r x z → y = z) (hv : ∀ ⦃x y z⦄, r y x → r z x → y = z) :
    ∃ σ : Equiv.Perm (Fin N), ∀ ⦃x y⦄, r x y → σ x = y := by
  classical
  let p x := ∃ y, r x y
  let q y := ∃ x, r x y
  let f (x : Subtype p) : Subtype q := ⟨x.property.choose, x.val, x.property.choose_spec⟩
  let g (y : Subtype q) : Subtype p := ⟨y.property.choose, y.val, y.property.choose_spec⟩
  have hf (x : Subtype p) : r x (f x) := x.property.choose_spec
  have hg (y : Subtype q) : r (g y) y := y.property.choose_spec
  let e : Subtype p ≃ Subtype q :=
    ⟨f, g, fun x => Subtype.ext (hv (hg _) (hf x)), fun y => Subtype.ext (hu (hf _) (hg y))⟩
  refine ⟨e.extendSubtype, fun x y h => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e x (show p x from ⟨y,h⟩)]
  exact hu (hf _) h

theorem refute {v : ℕ → X} (hv : Valid w n v) (hd : v 0 ≠ v n)
    (s : Finset X) (hs : ∀ i, i ≤ n → v i ∈ s) (hN : s.card ≤ N) : ¬ IsLaw w n N := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin N) by simpa)
  let x (i : ℕ) := e ⟨v (min i n), hs _ (min_le_right _ _)⟩
  have hx {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : x i = x j ↔ v i = v j := by
    simp [x, min_eq_left hi, min_eq_left hj]
  let r (c : Bool) (z t : Fin N) := ∃ i j, Step w n i (c,true) j ∧ x i = z ∧ x j = t
  have hc (c : Bool) := completion (r c)
    (by
      rintro _ _ _ ⟨i,j,h,rfl,rfl⟩ ⟨k,l,g,hk,rfl⟩
      exact (hx h.bounds.2.1 g.bounds.2.1).2 (hv h g ((hx h.bounds.1 g.bounds.1).1 hk.symm)))
    (by
      rintro _ _ _ ⟨i,j,h,rfl,rfl⟩ ⟨k,l,g,rfl,hl⟩
      exact (hx h.bounds.1 g.bounds.1).2
        (hv h.back g.back ((hx h.bounds.2.1 g.bounds.2.1).1 hl.symm)))
  choose σ hσ using hc
  intro h
  apply hd
  apply (hx (Nat.zero_le n) le_rfl).mp
  apply h σ x
  intro i hi
  split
  next ht =>
    symm
    apply hσ
    refine ⟨i,i+1,?_,rfl,rfl⟩
    rw [← ht, Prod.mk.eta]
    exact .fwd i hi
  next ht =>
    apply (σ _).eq_symm_apply.mpr
    apply hσ
    refine ⟨i+1,i,?_,rfl,rfl⟩
    simpa [bar, ht] using Step.rev (w := w) i hi

end TruthMines.Results.ShortLaw
