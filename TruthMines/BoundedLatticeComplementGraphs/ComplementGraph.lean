import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Disjoint

/-!
# Complement Graphs of Bounded Lattices

For a bounded lattice `L`, this module defines:
* `complementGraph L`: the simple graph on `L` where `x` and `y` are adjacent iff `x ≠ y` and
  `IsCompl x y` (for nontrivial `L`, `IsCompl x y` automatically implies `x ≠ y`).
* `NonExtremal L`: the subtype `{ x : L // x ≠ ⊥ ∧ x ≠ ⊤ }` of non-extremal elements.
* `nonExtremalComplementGraph L`: the complement graph induced on `NonExtremal L`.
* `IsConnectedComponentIso`: the predicate stating that a simple graph `G` is isomorphic to a
  non-extremal connected component of `complementGraph L`.

We also establish that `⊥` and `⊤` are complements only of each other, so every connected
component of `complementGraph L` containing a non-extremal element is disjoint from `{⊥, ⊤}`.
-/

set_option autoImplicit false

namespace BoundedLatticeComplementGraphs

universe u v

/-- The subtype of non-extremal elements `L \ {⊥, ⊤}` of a bounded order. -/
abbrev NonExtremal (L : Type u) [Bot L] [Top L] : Type u :=
  { elem : L // elem ≠ ⊥ ∧ elem ≠ ⊤ }

/-- In a nontrivial bounded lattice, complementary elements are automatically distinct. -/
theorem isCompl_ne {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L]
    {left right : L} (hCompl : IsCompl left right) : left ≠ right := by
  intro hEq
  subst hEq
  have hBot : left = ⊥ := eq_bot_iff.mpr (hCompl.disjoint le_rfl le_rfl)
  have hTop : left = ⊤ := eq_top_iff.mpr (hCompl.codisjoint le_rfl le_rfl)
  exact bot_ne_top (hBot.symm.trans hTop)

/-- The complement graph of a bounded lattice `L`: vertices `left` and `right` are adjacent iff
they are distinct complements in `L`. -/
def complementGraph (L : Type u) [Lattice L] [BoundedOrder L] : SimpleGraph L where
  Adj left right := left ≠ right ∧ IsCompl left right
  symm := ⟨fun _ _ hAdj => ⟨hAdj.1.symm, hAdj.2.symm⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

@[simp]
theorem complementGraph_adj {L : Type u} [Lattice L] [BoundedOrder L] {left right : L} :
    (complementGraph L).Adj left right ↔ left ≠ right ∧ IsCompl left right :=
  Iff.rfl

/-- In a nontrivial bounded lattice, adjacency in `complementGraph L` is equivalent to `IsCompl`. -/
theorem complementGraph_adj_iff {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L]
    {left right : L} :
    (complementGraph L).Adj left right ↔ IsCompl left right :=
  ⟨fun hAdj => hAdj.2, fun hCompl => ⟨isCompl_ne hCompl, hCompl⟩⟩

/-- In any bounded lattice, the unique complement of `⊥` is `⊤`. -/
theorem isCompl_bot_iff_eq_top {L : Type u} [Lattice L] [BoundedOrder L] {elem : L} :
    IsCompl (⊥ : L) elem ↔ elem = ⊤ := by
  constructor
  · intro hCompl
    have hSup : (⊥ : L) ⊔ elem = ⊤ := codisjoint_iff.mp hCompl.codisjoint
    simpa [bot_sup_eq] using hSup
  · intro hEq
    subst hEq
    exact isCompl_bot_top

/-- In any bounded lattice, the unique complement of `⊤` is `⊥`. -/
theorem isCompl_top_iff_eq_bot {L : Type u} [Lattice L] [BoundedOrder L] {elem : L} :
    IsCompl (⊤ : L) elem ↔ elem = ⊥ := by
  constructor
  · intro hCompl
    have hInf : (⊤ : L) ⊓ elem = ⊥ := disjoint_iff.mp hCompl.disjoint
    simpa [top_inf_eq] using hInf
  · intro hEq
    subst hEq
    exact isCompl_top_bot

/-- Every neighbor of `⊥` in `complementGraph L` equals `⊤`. -/
theorem eq_top_of_complementGraph_adj_bot {L : Type u} [Lattice L] [BoundedOrder L] {elem : L}
    (hAdj : (complementGraph L).Adj ⊥ elem) : elem = ⊤ :=
  isCompl_bot_iff_eq_top.mp hAdj.2

/-- Every neighbor of `⊤` in `complementGraph L` equals `⊥`. -/
theorem eq_bot_of_complementGraph_adj_top {L : Type u} [Lattice L] [BoundedOrder L] {elem : L}
    (hAdj : (complementGraph L).Adj ⊤ elem) : elem = ⊥ :=
  isCompl_top_iff_eq_bot.mp hAdj.2

/-- A non-extremal vertex of `complementGraph L` cannot be adjacent to `⊥` or `⊤`. -/
theorem ne_extremal_of_complementGraph_adj {L : Type u} [Lattice L] [BoundedOrder L]
    {src dst : L} (hSrcBot : src ≠ ⊥) (hSrcTop : src ≠ ⊤)
    (hAdj : (complementGraph L).Adj src dst) :
    dst ≠ ⊥ ∧ dst ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · intro hDstBot
    subst hDstBot
    exact hSrcTop (eq_top_of_complementGraph_adj_bot hAdj.symm)
  · intro hDstTop
    subst hDstTop
    exact hSrcBot (eq_bot_of_complementGraph_adj_top hAdj.symm)

/-- Every vertex reachable in `complementGraph L` from a non-extremal vertex is non-extremal. -/
theorem ne_extremal_of_complementGraph_reachable {L : Type u} [Lattice L] [BoundedOrder L]
    {src dst : L} (hSrcBot : src ≠ ⊥) (hSrcTop : src ≠ ⊤)
    (hReach : (complementGraph L).Reachable src dst) :
    dst ≠ ⊥ ∧ dst ≠ ⊤ := by
  obtain ⟨walk⟩ := hReach
  induction walk with
  | nil => exact ⟨hSrcBot, hSrcTop⟩
  | @cons head mid tail hAdj _ ih =>
    have ⟨hMidBot, hMidTop⟩ := ne_extremal_of_complementGraph_adj hSrcBot hSrcTop hAdj
    exact ih hMidBot hMidTop

/-- The connected component of a non-extremal vertex in `complementGraph L` contains neither `⊥`
nor `⊤`. -/
theorem extremal_notMem_component_of_ne_extremal {L : Type u} [Lattice L] [BoundedOrder L]
    {root : L} (hBot : root ≠ ⊥) (hTop : root ≠ ⊤) :
    (⊥ : L) ∉ ((complementGraph L).connectedComponentMk root).supp ∧
    (⊤ : L) ∉ ((complementGraph L).connectedComponentMk root).supp := by
  refine ⟨?_, ?_⟩
  · intro hMem
    have hReach : (complementGraph L).Reachable root ⊥ :=
      (SimpleGraph.ConnectedComponent.eq.mp hMem).symm
    exact (ne_extremal_of_complementGraph_reachable hBot hTop hReach).1 rfl
  · intro hMem
    have hReach : (complementGraph L).Reachable root ⊤ :=
      (SimpleGraph.ConnectedComponent.eq.mp hMem).symm
    exact (ne_extremal_of_complementGraph_reachable hBot hTop hReach).2 rfl

/-- The non-extremal complement graph of a bounded lattice `L`, induced on `L \ {⊥, ⊤}`. -/
def nonExtremalComplementGraph (L : Type u) [Lattice L] [BoundedOrder L] :
    SimpleGraph (NonExtremal L) :=
  (complementGraph L).comap Subtype.val

@[simp]
theorem nonExtremalComplementGraph_adj {L : Type u} [Lattice L] [BoundedOrder L]
    {left right : NonExtremal L} :
    (nonExtremalComplementGraph L).Adj left right ↔
      left.val ≠ right.val ∧ IsCompl left.val right.val :=
  Iff.rfl

/-- Two distinct non-extremal elements are adjacent in `(nonExtremalComplementGraph L)ᶜ` iff they
are not complements in `L`. -/
theorem nonExtremalComplementGraph_compl_adj_iff {L : Type u} [Lattice L] [BoundedOrder L]
    {left right : NonExtremal L} :
    (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
      left ≠ right ∧ ¬ IsCompl left.val right.val := by
  simp only [SimpleGraph.compl_adj, nonExtremalComplementGraph_adj]
  constructor
  · rintro ⟨hNe, hNot⟩
    refine ⟨hNe, fun hCompl => hNot ⟨Subtype.coe_ne_coe.mpr hNe, hCompl⟩⟩
  · rintro ⟨hNe, hNotCompl⟩
    exact ⟨hNe, fun ⟨_, hCompl⟩ => hNotCompl hCompl⟩

/-- `graph` is isomorphic to a non-extremal connected component `comp` of `complementGraph L`,
meaning `comp` contains neither `⊥` nor `⊤` and its induced subgraph is isomorphic to `graph`. -/
def IsConnectedComponentIso {V : Type u} {L : Type v} [Lattice L] [BoundedOrder L]
    (graph : SimpleGraph V) (comp : (complementGraph L).ConnectedComponent) : Prop :=
  (⊥ : L) ∉ comp.supp ∧ (⊤ : L) ∉ comp.supp ∧
    Nonempty (graph ≃g (complementGraph L).induce comp.supp)

end BoundedLatticeComplementGraphs
