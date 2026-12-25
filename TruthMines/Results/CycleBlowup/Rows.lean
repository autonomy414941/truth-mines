module

public import TruthMines.Results.CycleBlowup.Extend

/-! If the next row fails injectivity or overlaps an adjacent row, it
provides a color incompatible with every neighboring choice there. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.CycleBlowup


variable {V : Type} {E : V → V → Prop} {m k L : ℕ} {N : ℕ → ℕ → Prop}

def Clean (N : ℕ → ℕ → Prop) (m : ℕ) (u : ℕ → ℕ → ℕ) (i : ℕ) :=
  Agree m (u i) (u i) ∧ ∀ p, N i p → ∀ j, j < m → Avoid m (u p) (u i j)

def Good (N : ℕ → ℕ → Prop) (m : ℕ) (A : V → ℕ → ℕ → ℕ) (l : ℕ) (x : V) :=
  ∀ i, i < l → Clean N m (A x) i

structure Rows (E : V → V → Prop) (N : ℕ → ℕ → Prop) (m k L : ℕ) (A : V → ℕ → ℕ → ℕ) : Prop where
  sym : ∀ x y, E x y → E y x
  lt : ∀ x i, i ≤ L → ∀ j, j < m → A x i j < 2*m+k
  same : ∀ x y, E x y → ∀ i, i ≤ L → Agree m (A x i) (A y i)
  parent : ∀ i, i+1 ≤ L → ∃ p, p ≤ i ∧ N p (i+1)
  next : ∀ x y, E x y → ∀ i p, N i p → ∀ j, j < m → Avoid m (A y p) (A x i j)
  impossible : ∀ x, ¬ Good N m A (L+1) x

variable {A : V → ℕ → ℕ → ℕ} (R : Rows E N m k L A)
include R

theorem broken {x : V} {i : ℕ} (hi : i ≤ L) (h : ¬Clean N m (A x) i) :
    ∃ j, j < m ∧ ∀ y, E x y → Avoid m (A y i) (A x i j) := by
  by_contra! h'
  apply h
  constructor
  · intro j l hj hl e
    obtain ⟨y, hy, hn⟩ := h' j hj
    unfold Avoid at hn
    push Not at hn
    obtain ⟨z, hz, he⟩ := hn
    exact (R.same x y hy i hi j z hj hz he).trans
      (R.same x y hy i hi l z hl hz (e.symm.trans he)).symm
  · intro p hp j hj l hl e
    obtain ⟨y, hy, hn⟩ := h' j hj
    unfold Avoid at hn
    push Not at hn
    obtain ⟨z, hz, he⟩ := hn
    exact R.next y x (R.sym x y hy) i p hp z hz l hl (he.symm.trans e)

theorem advance {i r : ℕ} (hi : i+1 ≤ L) (hr : m+k ≤ r)
    (sub : Paint E (Good N m A (i+2)) (r-k)) :
    Paint E (Good N m A (i+1)) r := by
  obtain ⟨p,hp,hnp⟩ := R.parent i hi
  let f x j := shrink m (m+k) (A x p) (A x (i+1) j)
  have link : ∀ x y, E x y → ∀ j l, j < m → l < m →
      f x j = f y l → A x (i+1) j = A y (i+1) l := by
    intro x y he j l hj hl e
    apply shrink_back (R.same x y he p (by omega)) _ _ e
    · exact fun z hz eq => R.next y x (R.sym x y he) p (i+1) hnp z hz j hj eq.symm
    · exact fun z hz eq => R.next x y he p (i+1) hnp z hz l hl eq.symm
  rw [show r-k = m + (r-(m+k)) by omega] at sub
  refine extend R.sym f ?_ ?_ ?_ hr sub
  · intro x hx j hj
    obtain ⟨ha, hb⟩ := hx p (by omega)
    apply shrink_lt _ ha _ (fun z hz e => hb (i+1) hnp z hz j hj e.symm)
    · intro z hz
      have := R.lt x p (by omega) z hz
      omega
    · have := R.lt x (i+1) hi j hj
      omega
  · intro x y _ _ he j l hj hl e
    exact R.same x y he (i+1) hi j l hj hl (link x y he j l hj hl e)
  · intro x hx hn
    have h : ¬Clean N m (A x) (i+1) := by
      intro hc
      apply hn
      intro z hz
      by_cases e : z = i+1
      · subst z; exact hc
      · exact hx z (by omega)
    obtain ⟨j, hj, hj'⟩ := broken R hi h
    exact ⟨j, hj, fun y _ he l hl e => hj' y he l hl (link x y he j l hj hl e)⟩

end TruthMines.Results.CycleBlowup
