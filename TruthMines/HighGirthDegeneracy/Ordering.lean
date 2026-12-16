module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TruthMines.HighGirthDegeneracy.Iteration

/-!
# From degeneracy and girth to ordered predecessor sets
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.HighGirthDegeneracy

variable {V : Type*}

open SimpleGraph

variable {G : SimpleGraph V} {d k q : ℕ}

/-- Every nonempty induced subgraph has a vertex of degree at most d in it. -/
def Degenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ W : Finset V, W.Nonempty → ∃ x ∈ W, #(W.filter (G.Adj x)) ≤ d

theorem Degenerate.mono {d' : ℕ} (h : Degenerate G d) (le : d ≤ d') : Degenerate G d' := by
  intro W hw
  obtain ⟨x, hx, small⟩ := h W hw
  exact ⟨x, hx, small.trans le⟩

private theorem Degenerate.rank (h : Degenerate G d) (W : Finset V) :
    ∃ f : V → ℕ, (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ W, #(W.filter fun y => G.Adj x y ∧ f y < f x) ≤ d := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hw : W.Nonempty
    · obtain ⟨z, hz, deg⟩ := h W hw
      obtain ⟨f, strict, bound⟩ := ih (W.erase z) (erase_ssubset hz)
      let g (x) := if x = z then W.sup f + 1 else f x
      have eq {x} (nx : x ≠ z) : g x = f x := ite_eq_right nx
      have big {x} (hx : x ∈ W) (nx : x ≠ z) : g x < g z := by
        rw [eq nx]
        have hle : f x ≤ W.sup f := le_sup hx
        simpa [g] using Nat.lt_succ_of_le hle
      refine ⟨g, ?_, ?_⟩
      · intro x hx y hy he
        by_cases ex : x = z
        · subst x
          exact (big hy he.ne.symm).ne'
        by_cases ey : y = z
        · subst y
          exact (big hx ex).ne
        rw [eq ex, eq ey]
        exact strict x (mem_erase.mpr ⟨ex, hx⟩) y (mem_erase.mpr ⟨ey, hy⟩) he
      · intro x hx
        by_cases ex : x = z
        · subst x
          exact le_trans (card_le_card fun _ hy => mem_filter.mpr
            ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩) deg
        refine le_trans (card_le_card ?_) (bound x (mem_erase.mpr ⟨ex, hx⟩))
        intro y hy
        obtain ⟨hy, adj, lt⟩ := mem_filter.mp hy
        have ey : y ≠ z := by
          rintro rfl
          exact lt.not_ge (big hx ex).le
        rw [eq ey, eq ex] at lt
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ey, hy⟩, adj, lt⟩
    · rw [not_nonempty_iff_eq_empty.mp hw]
      exact ⟨fun _ => 0, by simp⟩

variable [Fintype V]

theorem Degenerate.ordered (h : Degenerate G d)
    (girth : (↑(2*k+5) : ℕ∞) ≤ G.egirth)
    (color : ∀ A : OrderData V, A.Branches (k+2) → A.Limit univ d → A.Paint univ q) :
    G.Colorable q := by
  obtain ⟨f, strict, bound⟩ := h.rank univ
  let A : OrderData V := {
    time := f
    pred := fun x => univ.filter fun y => G.Adj x y ∧ f y < f x
    earlier := fun {_ _} e => (mem_filter.mp e).2.2 }
  have adj : ∀ {x y}, y ∈ A.pred x → G.Adj x y := fun {_ _} e => (mem_filter.mp e).2.1
  have tree : A.Branches (k+2) := by
    apply A.branches_of_girth adj
    intro v p hp
    have hh := ENat.natCast_le_natCast.mp (le_egirth.mp girth v p hp)
    omega
  have limit : A.Limit univ d := by
    intro x hx
    rw [inter_univ]
    exact bound x hx
  obtain ⟨c, hc, good⟩ := color A tree limit
  refine ⟨Coloring.mk (fun v => ⟨c v, hc v (mem_univ _)⟩) ?_⟩
  intro x y he ce
  have eq : c x = c y := congrArg Fin.val ce
  rcases lt_or_gt_of_ne (strict x (mem_univ _) y (mem_univ _) he) with hlt | hgt
  · exact good y (mem_univ _) x (mem_univ _) (mem_filter.mpr ⟨mem_univ _, he.symm, hlt⟩) eq
  · exact good x (mem_univ _) y (mem_univ _) (mem_filter.mpr ⟨mem_univ _, he, hgt⟩) eq.symm

end TruthMines.HighGirthDegeneracy
