module

public import TruthMines.Results.ExtremalCover.Counting
public import TruthMines.Results.ExtremalEmbedding.Induction
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Sum

/-!
# A table supported on affine lines

Each nonvertical line has its own block of columns. A point on the line
reads the row selected by the label of the incidence. Other points read
zeros throughout the block. Each point also has a private column.

The zero diagonal and positive off-diagonal entries of a four-crown
would put two common points on any two lines used by its columns.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalCover

open Finset IntersectionEmbedding ExtremalEmbedding

abbrev Point (K : Type) := K × K
abbrev Site (K X : Type) := Point K ⊕ (Point K × X)

variable {K R X : Type} [Field K]

/-- A line is recorded by its slope and intercept. -/
def through (i : Point K × K) : Point K := (i.2, i.1.2 - i.2 * i.1.1)

theorem unique_line {x y l l' : Point K} (hne : x ≠ y)
    (hx : through (x,l.1) = l) (hy : through (y,l.1) = l)
    (hx' : through (x,l'.1) = l') (hy' : through (y,l'.1) = l') : l = l' := by
  have intercept (z t : Point K) (h : through (z,t.1) = t) :
      z.2 - t.1 * z.1 = t.2 := congrArg Prod.snd h
  have hp : x.1 ≠ y.1 := by
    intro he
    have hh := (intercept x l hx).trans (intercept y l hy).symm
    rw [he] at hh
    exact hne (Prod.ext he (sub_left_inj.mp hh))
  have slope (t : Point K) (u : through (x,t.1) = t) (v : through (y,t.1) = t) :
      t.1 * (x.1 - y.1) = x.2 - y.2 := by
    conv_rhs => rw [← sub_sub_sub_cancel_right _ _ t.2]
    rw [mul_sub, ← intercept x t u, sub_sub_cancel]
    rw [intercept x t u, ← intercept y t v, sub_sub_cancel]
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr hp)
    ((slope l hx hy).trans (slope l' hx' hy').symm)
  exact (hx.symm.trans (congrArg (fun a => through (x,a)) hs)).trans hx'

def table (Z : R → X → Prop) (f : Point K × K → R) (x : Point K) : Site K X → Prop
  | .inl y => x = y
  | .inr (l,j) => through (x,l.1) = l ∧ Z (f (x,l.1)) j

variable {Z : R → X → Prop} {f : Point K × K → R}

theorem free_table (hz : CrownFree Z) : CrownFree (table Z f) := by
  intro u c h
  have away : ∀ a b : Fin 4, ∃ i j : Fin 4,
      i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by decide
  have inj : Function.Injective u := by
    intro i j he
    by_contra hn
    exact (h j j).mp (he ▸ (h i j).mpr hn) rfl
  have pick (i) : ∃ (l : Point K) (v : X), c i = .inr (l,v) := by
    cases hc : c i with
    | inr z => exact ⟨z.1, z.2, rfl⟩
    | inl z =>
      obtain ⟨a,b,hab,hai,_,hbi,_⟩ := away i i
      have ha := (h a i).mpr hai
      have hb := (h b i).mpr hbi
      rw [hc] at ha hb
      exact False.elim (hab (inj ((show u a = z from ha).trans
        (show u b = z from hb).symm)))
  choose l v hv using pick
  have hc (i j) : through (u i, (l j).1) = l j ∧ Z (f (u i, (l j).1)) (v j) ↔ i ≠ j := by
    have hh := h i j
    rw [hv j] at hh
    exact hh
  have eq (j) : l j = l 0 := by
    obtain ⟨a,b,hab,haj,ha,hbj,hb⟩ := away j 0
    exact unique_line (inj.ne hab) ((hc a j).mpr haj).1 ((hc b j).mpr hbj).1
      ((hc a 0).mpr ha).1 ((hc b 0).mpr hb).1
  apply hz (fun i => f (u i, (l 0).1)) v
  intro i j
  obtain ⟨a, _, _, hai, _⟩ := away i i
  have hi := ((hc i a).mpr hai.symm).1
  rw [eq a] at hi
  simpa only [eq j, hi, true_and] using hc i j

variable [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X]

omit [DecidableEq K] [DecidableEq X] in
theorem row_inj (Z : R → X → Prop) (f : Point K × K → R) :
    Function.Injective (row (table Z f)) := by
  intro x y he
  have h : Sum.inl y ∈ row (table Z f) x := he.symm ▸
    (mem_row.mpr (show table Z f y (.inl y) from rfl))
  exact (mem_row (Z := table Z f) (x := Sum.inl y)).mp h

/-- All labels on one line exhibit the original matrix on a coordinate block. -/
theorem realizes_of_line {D : Finset (Finset (Site K X))} {l : Point K}
    (h : ∀ r, ∃ x ∈ univ.filter (fun x => row (table Z f) x ∈ D),
      ∃ a, through (x,a) = l ∧ f (x,a) = r) :
    ∃ e : X ↪ Site K X, Realizes D e Z := by
  let e : X ↪ Site K X := ⟨fun i => .inr (l,i), fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2⟩
  refine ⟨e, fun r => ?_⟩
  obtain ⟨x, hx, a, ha, hr⟩ := h r
  have hq : a = l.1 := congrArg Prod.fst ha
  subst a
  refine ⟨_, (mem_filter.mp hx).2, fun i => ?_⟩
  rw [mem_row]
  change through (x,l.1) = l ∧ Z (f (x,l.1)) i ↔ Z r i
  simp [ha, hr]

end TruthMines.Results.ExtremalCover
