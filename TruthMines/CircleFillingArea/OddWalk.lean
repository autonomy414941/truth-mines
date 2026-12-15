module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# An odd-girth bound and a class of graphs

We isolate an asymptotic form of the question of Ngoc and Tuza on the least
order of a 4-chromatic graph of odd girth at least `2*k+1`. Their proposed
minimum is `2*k^2+k+1`. We use only the leading term, as a hypothesis.
See Ngoc and Tuza, *4-chromatic graphs with large odd girth* (1995),
and Esperet and Stehlík, arXiv:1509.07716.

The graphs here have height coordinates. Adjacent heights almost sum to
`L`. Away from the extreme heights, an extra bit gives a bipartition.
These two properties together exclude odd closed walks shorter than `L`.
-/

@[expose] public noncomputable section

open Filter SimpleGraph

namespace TruthMines.CircleFillingArea.Rectangles

def OddGirthAtLeast {V : Type} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), Odd p.length → L ≤ p.length

/-- Only graphs that admit no proper 3-coloring enter the estimate. -/
def NgocTuzaLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Odd L →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      OddGirthAtLeast G L → ¬G.Colorable 3 →
      (1 - ε) * L ^ 2 ≤ 2 * (Fintype.card V : ℝ)

namespace Lattice

abbrev Vertex := (ℕ → ℤ) × Bool

def Extreme (L : ℕ) (f : ℕ → ℤ) : Prop := ∃ i, f i = 0 ∨ f i = L

def Link (L : ℕ) (x y : Vertex) : Prop :=
  (∀ i, (L : ℤ) - 1 ≤ x.1 i + y.1 i ∧ x.1 i + y.1 i ≤ (L : ℤ) + 1) ∧
  (Extreme L x.1 ∨ Extreme L y.1 ∨ x.2 ≠ y.2)

variable {L : ℕ} {S : Finset Vertex}

def graph (S : Finset Vertex) (hL : 1 < L) : SimpleGraph S where
  Adj x y := Link L x.val y.val
  symm := by
    constructor
    intro x y h
    obtain ⟨hu, hv⟩ := h
    refine ⟨fun i ↦ by simpa only [add_comm (y.val.1 i)] using hu i, ?_⟩
    rcases hv with hi | hi | hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inl hi
    · exact Or.inr (Or.inr hi.symm)
  loopless := by
    constructor
    intro x h
    have he : Extreme L x.val.1 := by
      obtain ⟨_, he⟩ := h
      exact he.elim id fun h ↦ h.elim id fun hn ↦ (hn rfl).elim
    obtain ⟨i, hi⟩ := he
    have hm := h.1 i
    omega

variable {hL : 1 < L} {x y : S}

private lemma height_walk (p : (graph S hL).Walk x y) (i : ℕ) :
    let d := if p.length % 2 = 0 then x.val.1 i - y.val.1 i else x.val.1 i + y.val.1 i - L
    (-(p.length : ℤ)) ≤ d ∧ d ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have hu := h.1 i
    simp only [Walk.length_cons]
    split_ifs at ih ⊢ <;> omega

private lemma flag_walk (p : (graph S hL).Walk x y)
    (h : ∀ v ∈ p.support, ¬Extreme L v.val.1) :
    x.val.2 = y.val.2 ↔ p.length % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w he p ih =>
    have hu := h u (Walk.start_mem_support _)
    have hv (z : S) (hz : z ∈ p.support) := h z (p.support_subset_support_cons he hz)
    have hn := (he.2.resolve_left hu).resolve_left (hv v p.start_mem_support)
    specialize ih hv
    have hb : u.val.2 = w.val.2 ↔ v.val.2 ≠ w.val.2 := by
      rw [Bool.eq_not_of_ne hn]
      cases v.val.2 <;> cases w.val.2 <;> decide
    rw [hb, ne_eq, ih, Walk.length_cons]
    omega

theorem graph_odd_girth (S : Finset Vertex) (hL : 1 < L) :
    OddGirthAtLeast (graph S hL) L := by
  classical
  intro x p ho
  have hp := Nat.odd_iff.mp ho
  have he : ∃ v ∈ p.support, Extreme L v.val.1 := by
    by_contra! h
    have := (flag_walk p h).mp rfl
    omega
  obtain ⟨v, hv, i, hi⟩ := he
  have hm := height_walk (p.rotate v hv) i
  simp only [Walk.length_rotate, hp, show ¬(1:ℕ) = 0 by decide, ite_false] at hm
  omega

end Lattice
end TruthMines.CircleFillingArea.Rectangles
