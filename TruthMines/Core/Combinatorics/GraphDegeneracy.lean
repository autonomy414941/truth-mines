module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Graph Degeneracy, Strict Vertex Rankings, and Predecessor-Layer Trees

Shared graph-degeneracy and ordered predecessor-neighborhood foundations across graph coloring,
list coloring, and fractional/DP coloring packages:

* `OrderData V`: strict time-ordered predecessor sets (`time`, `pred`, `earlier`), iterated
  predecessor layers (`layer`, `mem_step`, `layer_card`), tree-like depth branching under girth
  hypotheses (`Branches`, `Branches.common`, `layer_path`, `branches_of_girth`), and induced
  backward-neighbor rankings (`OrderData.ofRanking`).
* `Degenerate G d`: `d`-degeneracy of a `SimpleGraph` (`Degenerate.mono`, `Degenerate.rank`).
* `Strict`, `back`, `Bound`, `Bound.induce`: edge-strict vertex rankings with bounded backward
  degree on a finite vertex subset, and induced-subgraph degeneracy (`Bound.induce`).
* `coloringOfRanking`, `roundUp_mul`: proper `SimpleGraph.Coloring` construction from directed
  backward-neighbor avoidance along a strict ranking, and rounded-up integer block sizing.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Core.Combinatorics

section OrderData

variable {V : Type*}

/-- The order need only be strict along the arcs. -/
structure OrderData (V : Type*) where
  time : V → ℕ
  pred : V → Finset V
  earlier : ∀ {x y}, y ∈ pred x → time y < time x

namespace OrderData

variable (A : OrderData V)

/-- Endpoints of decreasing walks of exactly the specified length. -/
def layer : ℕ → V → Finset V
  | 0, x => {x}
  | n + 1, x => (A.pred x).biUnion (layer n)

theorem mem_step {x z : V} {n : ℕ} :
    z ∈ A.layer (n + 1) x ↔ ∃ y ∈ A.pred x, z ∈ A.layer n y := by
  simp [layer]

theorem layer_card {d : ℕ} (limit : ∀ x, #(A.pred x) ≤ d) (n : ℕ) (x : V) :
    #(A.layer n x) ≤ d ^ n := by
  induction n generalizing x with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer, pow_succ']
    refine card_biUnion_le.trans ?_
    have t := sum_le_card_nsmul (A.pred x) (fun y => #(A.layer n y)) (d ^ n) (fun y _ => ih y)
    exact t.trans (by simpa using Nat.mul_le_mul_right (d ^ n) (limit x))

/-- Different first steps from the same vertex cannot merge within the depth bound. -/
def Branches (depth : ℕ) : Prop :=
  ∀ ⦃x y y' z : V⦄, y ∈ A.pred x → y' ∈ A.pred x →
    ∀ ⦃i j⦄, i < depth → j < depth → z ∈ A.layer i y → z ∈ A.layer j y' → y = y'

theorem Branches.common {depth : ℕ} {B : OrderData V} (sep : B.Branches depth)
    {h i j : ℕ} {x u u' z : V}
    (hu : u ∈ B.layer h x) (hu' : u' ∈ B.layer h x)
    (hi : h + i ≤ depth) (hj : h + j ≤ depth)
    (hz : z ∈ B.layer i u) (hz' : z ∈ B.layer j u') : u = u' := by
  have join : ∀ {a b : ℕ} {v w : V}, w ∈ B.layer a v → z ∈ B.layer b w →
      z ∈ B.layer (a + b) v := by
    intro a b v w hw hzw
    induction a generalizing v with
    | zero =>
      simp [layer] at hw
      subst v
      simpa using hzw
    | succ a ih =>
      obtain ⟨y, hy, hw'⟩ := B.mem_step.mp hw
      rw [Nat.succ_add]
      exact B.mem_step.mpr ⟨y, hy, ih hw'⟩
  induction h generalizing x with
  | zero =>
    simp [layer] at hu hu'
    exact hu.trans hu'.symm
  | succ h ih =>
    obtain ⟨y, hy, hu⟩ := B.mem_step.mp hu
    obtain ⟨y', hy', hu'⟩ := B.mem_step.mp hu'
    have eq := sep hy hy' (i := h + i) (j := h + j) (by omega) (by omega)
      (join hu hz) (join hu' hz')
    subst y'
    exact ih hu hu' (by omega) (by omega)

theorem layer_path {G : SimpleGraph V} (adj : ∀ {x y}, y ∈ A.pred x → G.Adj x y)
    {x z : V} {n : ℕ} (hz : z ∈ A.layer n x) :
    ∃ p : G.Walk x z, p.IsPath ∧ p.length = n ∧ ∀ v ∈ p.support, A.time v ≤ A.time x := by
  induction n generalizing x with
  | zero =>
    simp [layer] at hz
    subst z
    exact ⟨.nil, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hz⟩ := A.mem_step.mp hz
    obtain ⟨p, hp, hn, ht⟩ := ih hz
    have low := A.earlier hy
    refine ⟨.cons (adj hy) p, hp.cons (fun h => (ht _ h).not_gt low), by simp [hn], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · exact (ht v hv).trans low.le

theorem branches_of_girth {G : SimpleGraph V} {depth : ℕ}
    (adj : ∀ {x y}, y ∈ A.pred x → G.Adj x y)
    (long : ∀ v (p : G.Walk v v), p.IsCycle → 2 * depth < p.length) :
    A.Branches depth := by
  intro x y y' z hy hy' i j hi hj hz hz'
  obtain ⟨p, hp, hlen, ht⟩ := A.layer_path adj hz
  obtain ⟨q, hq, hlen', ht'⟩ := A.layer_path adj hz'
  have p' : (Walk.cons (adj hy) p).IsPath :=
    hp.cons (fun h => (ht _ h).not_gt (A.earlier hy))
  have q' : (Walk.cons (adj hy') q).IsPath :=
    hq.cons (fun h => (ht' _ h).not_gt (A.earlier hy'))
  by_contra hne
  obtain ⟨w, _, _, c, hc, bound⟩ :=
    p'.exists_isCycle_length_le_add_of_ne q' (fun e => hne (Walk.cons.inj e).1)
  simp only [Walk.length_cons, hlen, hlen'] at bound
  have := long w c hc
  omega

/-- `OrderData` induced by filtering `W` to earlier neighbors of `x` under `f : V → ℕ`. -/
def ofRanking (G : SimpleGraph V) (W : Finset V) (f : V → ℕ) : OrderData V where
  time := f
  pred x := W.filter fun y => G.Adj x y ∧ f y < f x
  earlier {_ _} e := (mem_filter.mp e).2.2

@[simp]
theorem mem_pred_ofRanking {G : SimpleGraph V} {W : Finset V} {f : V → ℕ} {x y : V} :
    y ∈ (ofRanking G W f).pred x ↔ y ∈ W ∧ G.Adj x y ∧ f y < f x :=
  mem_filter

theorem adj_of_mem_pred_ofRanking {G : SimpleGraph V} {W : Finset V} {f : V → ℕ}
    {x y : V} (h : y ∈ (ofRanking G W f).pred x) : G.Adj x y :=
  (mem_filter.mp h).2.1

end OrderData

end OrderData

section DegeneracyAndRankings

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {x y : V} {d d' : ℕ} {f : V → ℕ}

/-- Every nonempty induced subgraph has a vertex of degree at most d in it. -/
def Degenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ W : Finset V, W.Nonempty → ∃ x ∈ W, #(W.filter (G.Adj x)) ≤ d

theorem Degenerate.mono {d' : ℕ} (h : Degenerate G d) (le : d ≤ d') : Degenerate G d' := by
  intro W hw
  obtain ⟨x, hx, small⟩ := h W hw
  exact ⟨x, hx, small.trans le⟩

theorem Degenerate.rank (h : Degenerate G d) (W : Finset V) :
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

/-- `f : V → ℕ` assigns distinct values to the endpoints of every edge inside `S`. -/
def Strict (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

/-- Backward neighbors of `y` in `S` whose rank `f x` is strictly smaller than `f y`. -/
def back (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (y : V) :=
  S.filter fun x => G.Adj y x ∧ f x < f y

/-- Every vertex in `S` has at most `d` backward neighbors in `S` under `f`. -/
def Bound (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (d : ℕ) : Prop :=
  ∀ y ∈ S, #(back G f S y) ≤ d

theorem mem_back : x ∈ back G f S y ↔ x ∈ S ∧ G.Adj y x ∧ f x < f y := mem_filter

theorem Strict.restrict (h : Strict G f S) (s : T ⊆ S) : Strict G f T :=
  fun i hi j hj => h i (s hi) j (s hj)

theorem back_mono (G : SimpleGraph V) (f : V → ℕ) (s : T ⊆ S) (y : V) :
    back G f T y ⊆ back G f S y :=
  filter_subset_filter _ s

theorem Bound.restrict (h : Bound G f S d) (s : T ⊆ S) : Bound G f T d :=
  fun i hi => (card_le_card (back_mono G f s i)).trans (h i (s hi))

/-- Any edge-strict vertex ranking on `S` with backward-degree bound `d` certifies that
`G.induce S` is `d`-degenerate. -/
theorem Bound.induce (bound : Bound G f S d) (strict : Strict G f S) :
    Degenerate (G.induce (S : Set V)) d := by
  intro T ht
  obtain ⟨x, hx, maximal⟩ := T.exists_max_image (fun x => f x.val) ht
  refine ⟨x, hx, le_trans (card_le_card_of_injOn Subtype.val ?_
    (Set.injOn_of_injective Subtype.val_injective)) (bound x x.property)⟩
  intro y hy
  obtain ⟨hy, e⟩ := mem_filter.mp hy
  exact mem_back.mpr ⟨y.property, e, lt_of_le_of_ne (maximal y hy)
    (strict y y.property x x.property (SimpleGraph.induce_adj.mp e).symm)⟩

/-- Assemble a `SimpleGraph.Coloring` from backward-neighbor color avoidance along an edge-strict
vertex ranking `f : V → ℕ`. -/
def coloringOfRanking {K : Type*} (strict : ∀ u v, G.Adj u v → f u ≠ f v)
    (g : V → K) (proper : ∀ u v, G.Adj u v → f v < f u → g u ≠ g v) :
    G.Coloring K :=
  Coloring.mk g fun {u v} e => by
    rcases lt_or_gt_of_ne (strict u v e) with h | h
    · exact (proper v u e.symm h).symm
    · exact proper u v e h

/-- Rounded-up block-multiple sandwich `d ≤ (d / r + 1) * r ≤ 2 * d` for `0 < r ≤ d`. -/
theorem roundUp_mul {r : ℕ} (hr : 0 < r) (le : r ≤ d) :
    d ≤ (d / r + 1) * r ∧ (d / r + 1) * r ≤ 2 * d := by
  constructor
  · rw [mul_comm]
    exact (Nat.lt_mul_div_succ d hr).le
  · rw [add_mul, one_mul]
    have := Nat.div_mul_le_self d r
    omega

end DegeneracyAndRankings

end TruthMines.Core.Combinatorics
