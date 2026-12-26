module

public import TruthMines.Results.StanleyOscillation.Boundary

/-!
# Free spaces on a punctured three-variable orthant

Away from zero, either all three coordinates are positive or a
unique cyclic pair is positive then zero. Each case leaves at least
two coordinates free.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open Finset V Core.Combinatorics

inductive Shape
  | full | first | second | third | all
  deriving DecidableEq

namespace Shape

def low : Shape → Exp
  | full => 0
  | first => vec 0 0 0 0 0 0 1 0 0
  | second => vec 0 0 0 0 0 0 0 1 0
  | third => vec 0 0 0 0 0 0 0 0 1
  | all => vec 0 0 0 0 0 0 1 1 1

def free : Shape → Finset V
  | full | all => {p,q,r}
  | first => {p,r}
  | second => {q,p}
  | third => {r,q}

def cyclic (x : Exp) :=
  if 0 < x p ∧ x q = 0 then first else
  if 0 < x q ∧ x r = 0 then second else
  if 0 < x r ∧ x p = 0 then third else all

def Fits (s : Shape) (x : Exp) :=
  ∀ i ∈ ({p,q,r} : Finset V), s.low i ≤ x i ∧ (i ∉ s.free → x i = s.low i)

theorem fits_full (x : Exp) : full.Fits x := by
  simp [Fits, low, free]

theorem fits_cyclic {x : Exp} (h : C x ≠ 0) : (cyclic x).Fits x := by
  unfold C at h
  unfold cyclic
  split_ifs <;> simp [Fits, low, free, vec] <;> omega

theorem same {s : Shape} {x : Exp} (h : s.Fits x) (hn : s ≠ full) :
    C x ≠ 0 ∧ cyclic x = s := by
  cases s
  · exact False.elim (hn rfl)
  all_goals
    simp [Fits, low, free, vec] at h
    unfold C cyclic
    split_ifs <;> first | exact ⟨by omega, rfl⟩ | omega

theorem two (s : Shape) : 2 ≤ s.free.card := by
  cases s <;> decide

theorem outside (s : Shape) (i : V) (hi : i ∉ ({p,q,r} : Finset V)) :
    s.low i = 0 ∧ i ∉ s.free := by
  cases s <;> cases i <;> first | decide | exact False.elim (hi (by decide))

end Shape

open scoped Classical

noncomputable def shape (k : ℕ) (x : Exp) : Shape :=
  if side k x then Shape.cyclic x else .full

theorem shape_self {k : ℕ} {x : Exp} (h : ¬extra k x) : (shape k x).Fits x := by
  unfold shape
  split
  · exact Shape.fits_cyclic fun he => h ⟨by assumption, he⟩
  exact Shape.fits_full _

theorem shape_same {k : ℕ} {x y : Exp} (he : side k y ↔ side k x)
    (hy : (shape k x).Fits y) : ¬extra k y ∧ shape k y = shape k x := by
  unfold shape at *
  rw [he]
  by_cases hs : side k x
  · simp only [hs, ↓reduceIte] at hy
    have hn : Shape.cyclic x ≠ .full := by unfold Shape.cyclic; split_ifs <;> decide
    obtain ⟨hc,he'⟩ := Shape.same hy hn
    simp [extra, hc, hs, he']
  simp [extra, he, hs]

end TruthMines.Results.StanleyOscillation
