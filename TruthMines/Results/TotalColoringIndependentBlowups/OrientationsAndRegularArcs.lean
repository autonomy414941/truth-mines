module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import TruthMines.Results.TotalColoringIndependentBlowups.Defs
public import TruthMines.Results.TotalColoringIndependentBlowups.BalancedDetachment

/-!
# Graph Orientations, Directed Euler Parity Flips, and Odd-Multiplicity Regular Blowups

Establishes the positive direction `(Even t ∨ r ≤ t * gcd(r, 2)) → HasBlockListEdgeColoring G (fun _ => t) (r * t)`
for every connected, even-order, `r`-regular finite simple graph `G`:
* `exists_balanced_orientation`: every finite simple graph `G` admits an orientation `D` with
  `|(outDeg D v : ℤ) - (inDeg D v : ℤ)| ≤ 1` at every vertex (proved by minimizing
  `∑ v, (outDeg D v - inDeg D v)^2` and reversing a simple directed path in the reachable set).
* `exists_directed_euler_circuit`: every connected positive-degree balanced digraph `D` admits a
  cyclic arc-simple Euler circuit `C : List (V × V)` covering `D`.
* `exists_pm_two_orientation`: every connected, even-order, even-degree `r`-regular simple graph
  (`r ≥ 2`) admits an orientation `D'` with `(outDeg D' v : ℤ) - (inDeg D' v : ℤ) ∈ {-2, 2}` at
  every vertex, obtained by flipping arc directions along `C` where `# {v | pos v ≤ j}` is odd.
* `odd_multiplicity_regular_hasBlockListEdgeColoring`: combines the `±1` / `±2` orientations and
  the `4 ∣ r` Euler half-integral rounding to construct slot-balanced arc weights `(m, kL)` for
  `hasBlockListEdgeColoring_of_arcWeights`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TotalColoringIndependentBlowups

open SimpleGraph Finset

section BalancedOrientations

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D : Finset (V × V)` is an orientation of `G : SimpleGraph V` when `D` consists of directed
edges of `G` selecting exactly one direction `(u, v)` or `(v, u)` for every undirected edge `uv`. -/
def IsOrientation (G : SimpleGraph V) (D : Finset (V × V)) : Prop :=
  (∀ a ∈ D, G.Adj a.1 a.2) ∧
  (∀ u v : V, G.Adj u v → ((u, v) ∈ D ∧ (v, u) ∉ D) ∨ ((v, u) ∈ D ∧ (u, v) ∉ D))

/-- Outdegree of `v` in a directed arc set `D`. -/
def outDeg (D : Finset (V × V)) (v : V) : ℕ :=
  (D.filter (fun a => a.1 = v)).card

/-- Indegree of `v` in a directed arc set `D`. -/
def inDeg (D : Finset (V × V)) (v : V) : ℕ :=
  (D.filter (fun a => a.2 = v)).card

/-- Signed degree imbalance `outDeg D v - inDeg D v : ℤ`. -/
def imbalance (D : Finset (V × V)) (v : V) : ℤ :=
  (outDeg D v : ℤ) - (inDeg D v : ℤ)

lemma outDeg_add_inDeg {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset (V × V)}
    (hD : IsOrientation G D) (v : V) :
    outDeg D v + inDeg D v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree v]
  let outS : Finset V := Finset.univ.filter (fun u : V => (v, u) ∈ D)
  let inS : Finset V := Finset.univ.filter (fun u : V => (u, v) ∈ D)
  have hout_card : outDeg D v = outS.card := by
    refine Finset.card_bij (fun (a : V × V) _ => a.2)
      (fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haD, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haD⟩)
      (fun a₁ ha₁ a₂ ha₂ hEq => by
        have h1 : a₁.1 = v := (Finset.mem_filter.mp ha₁).2
        have h2 : a₂.1 = v := (Finset.mem_filter.mp ha₂).2
        exact Prod.ext (h1.trans h2.symm) hEq)
      (fun u hu => ⟨(v, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
  have hin_card : inDeg D v = inS.card := by
    refine Finset.card_bij (fun (a : V × V) _ => a.1)
      (fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haD, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haD⟩)
      (fun a₁ ha₁ a₂ ha₂ hEq => by
        have h1 : a₁.2 = v := (Finset.mem_filter.mp ha₁).2
        have h2 : a₂.2 = v := (Finset.mem_filter.mp ha₂).2
        exact Prod.ext hEq (h1.trans h2.symm))
      (fun u hu => ⟨(u, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
  have hdisj : Disjoint outS inS := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hm1 : (v, u) ∈ D := (Finset.mem_filter.mp h1).2
    have hm2 : (u, v) ∈ D := (Finset.mem_filter.mp h2).2
    rcases hD.2 v u (hD.1 (v, u) hm1) with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hm2
    · exact hnot hm1
  have hunion : outS ∪ inS = G.neighborFinset v := by
    ext u
    simp only [outS, inS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (h | h)
      · exact hD.1 (v, u) h
      · exact (hD.1 (u, v) h).symm
    · intro hadj
      rcases hD.2 v u hadj with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
  rw [hout_card, hin_card, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Any finite simple graph admits at least one orientation (orienting edges along `Fintype.equivFin`). -/
lemma exists_any_orientation (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset (V × V), IsOrientation G D := by
  let rk : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ rk p.1 < rk p.2)
  refine ⟨D, ?_, ?_⟩
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.1
  · intro u v hadj
    have hne : rk u ≠ rk v := fun h => G.ne_of_adj hadj (rk.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩,
        fun h => Nat.lt_asymm hlt (Finset.mem_filter.mp h).2.2⟩
    · right
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hgt⟩,
        fun h => Nat.lt_asymm hgt (Finset.mem_filter.mp h).2.2⟩

/-- Reversing every arc of an orientation produces an orientation with negated imbalances. -/
private lemma reverse_all_orientation {G : SimpleGraph V} {D : Finset (V × V)}
    (hD : IsOrientation G D) :
    let Drev := D.image Prod.swap
    IsOrientation G Drev ∧ ∀ v : V, imbalance Drev v = - imbalance D v := by
  let swapEmb : (V × V) ↪ (V × V) := ⟨Prod.swap, Prod.swap_injective⟩
  have himg : D.image Prod.swap = D.map swapEmb := by
    ext a; simp [swapEmb]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, hbD, rfl⟩
    exact (hD.1 b hbD).symm
  · intro u v hadj
    rcases hD.2 u v hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨Finset.mem_image.mpr ⟨(u, v), h1, rfl⟩, ?_⟩
      intro hm
      rcases Finset.mem_image.mp hm with ⟨⟨x, y⟩, hxy, hEq⟩
      cases hEq
      exact h2 hxy
    · left
      refine ⟨Finset.mem_image.mpr ⟨(v, u), h1, rfl⟩, ?_⟩
      intro hm
      rcases Finset.mem_image.mp hm with ⟨⟨x, y⟩, hxy, hEq⟩
      cases hEq
      exact h2 hxy
  · intro v
    have hout : outDeg (D.image Prod.swap) v = inDeg D v := by
      dsimp only [outDeg, inDeg]
      rw [himg, Finset.filter_map, Finset.card_map]
      rfl
    have hin : inDeg (D.image Prod.swap) v = outDeg D v := by
      dsimp only [outDeg, inDeg]
      rw [himg, Finset.filter_map, Finset.card_map]
      rfl
    dsimp only [imbalance]
    rw [hout, hin]
    ring

/-- Sum of `imbalance D w` over any subset `R : Finset V` closed under outgoing arcs of `D` is
at most `0` (and equals `- |(D.filter (fun a => a.1 ∉ R ∧ a.2 ∈ R)).card|`). -/
private lemma sum_imbalance_closed_eq {D : Finset (V × V)} {R : Finset V}
    (hclosed : ∀ ⦃u w : V⦄, u ∈ R → (u, w) ∈ D → w ∈ R) :
    ∑ w ∈ R, imbalance D w = - ((D.filter (fun a => a.1 ∉ R ∧ a.2 ∈ R)).card : ℤ) := by
  have hout_eq : ∑ w ∈ R, outDeg D w = (D.filter (fun a => a.1 ∈ R)).card := by
    dsimp only [outDeg]
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, hwR, haD, rfl⟩ => ⟨haD, hwR⟩, fun ⟨haD, haR⟩ => ⟨a.1, haR, haD, rfl⟩⟩
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hin_eq : ∑ w ∈ R, inDeg D w = (D.filter (fun a => a.2 ∈ R)).card := by
    dsimp only [inDeg]
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, hwR, haD, rfl⟩ => ⟨haD, hwR⟩, fun ⟨haD, haR⟩ => ⟨a.2, haR, haD, rfl⟩⟩
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hpart : D.filter (fun a => a.2 ∈ R) =
      D.filter (fun a => a.1 ∈ R) ∪ D.filter (fun a => a.1 ∉ R ∧ a.2 ∈ R) := by
    ext ⟨u, w⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨huwD, hwR⟩
      by_cases huR : u ∈ R
      · exact Or.inl ⟨huwD, huR⟩
      · exact Or.inr ⟨huwD, huR, hwR⟩
    · rintro (⟨huwD, huR⟩ | ⟨huwD, _, hwR⟩)
      · exact ⟨huwD, hclosed huR huwD⟩
      · exact ⟨huwD, hwR⟩
  have hdisj : Disjoint (D.filter (fun a => a.1 ∈ R)) (D.filter (fun a => a.1 ∉ R ∧ a.2 ∈ R)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hcard_in : (D.filter (fun a => a.2 ∈ R)).card =
      (D.filter (fun a => a.1 ∈ R)).card + (D.filter (fun a => a.1 ∉ R ∧ a.2 ∈ R)).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  dsimp only [imbalance]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hout_eq, hin_eq, hcard_in]
  push_cast
  ring

/-- Flipping a single arc `(u, w) ∈ D` of an orientation `D` yields an orientation updating
`imbalance` by `-2` at `u` and `+2` at `w`. -/
private lemma flip_single_arc {G : SimpleGraph V} {D : Finset (V × V)}
    (hD : IsOrientation G D) {u w : V} (huw : (u, w) ∈ D) :
    let D' := insert (w, u) (D.erase (u, w))
    IsOrientation G D' ∧
    imbalance D' u = imbalance D u - 2 ∧
    imbalance D' w = imbalance D w + 2 ∧
    (∀ x : V, x ≠ u → x ≠ w → imbalance D' x = imbalance D x) ∧
    (∀ a b : V, s(a, b) ≠ s(u, w) → ((a, b) ∈ D' ↔ (a, b) ∈ D)) := by
  have hadj : G.Adj u w := hD.1 (u, w) huw
  have hne : u ≠ w := G.ne_of_adj hadj
  have hwu_not : (w, u) ∉ D := by
    rcases hD.2 u w hadj with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact (hn huw).elim
  let D' := insert (w, u) (D.erase (u, w))
  have hmem_other : ∀ a b : V, s(a, b) ≠ s(u, w) → ((a, b) ∈ D' ↔ (a, b) ∈ D) := by
    intro a b hsne
    have h1 : (a, b) ≠ (w, u) := by
      intro hEq; cases hEq; exact hsne Sym2.eq_swap
    have h2 : (a, b) ≠ (u, w) := by
      intro hEq; cases hEq; exact hsne rfl
    simp [D', h1, h2]
  have horient' : IsOrientation G D' := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haE
      · exact hadj.symm
      · exact hD.1 a (Finset.mem_erase.mp haE).2
    · intro a b hab
      by_cases hs : s(a, b) = s(u, w)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          simp [D', Prod.ext_iff, hne]
        · left
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          simp [D', Prod.ext_iff, hne]
      · have hs' : s(b, a) ≠ s(u, w) := by rw [Sym2.eq_swap]; exact hs
        rw [hmem_other a b hs, hmem_other b a hs']
        exact hD.2 a b hab
  -- Compute `outDeg D' x` and `inDeg D' x`
  have hwu_not_erase : (w, u) ∉ D.erase (u, w) := fun h => hwu_not (Finset.mem_erase.mp h).2
  have hout_D' : ∀ x : V,
      (outDeg D' x : ℤ) = (outDeg D x : ℤ) +
        (if w = x then 1 else 0) - (if u = x then 1 else 0) := by
    intro x
    dsimp only [outDeg, D']
    rw [Finset.filter_insert]
    have herase : ((D.erase (u, w)).filter (fun a => a.1 = x)).card =
        (D.filter (fun a => a.1 = x)).card - (if u = x then 1 else 0) := by
      by_cases hux : u = x
      · subst hux
        have hmem_f : (u, w) ∈ D.filter (fun a => a.1 = u) :=
          Finset.mem_filter.mpr ⟨huw, rfl⟩
        have heq_e : (D.erase (u, w)).filter (fun a => a.1 = u) =
            (D.filter (fun a => a.1 = u)).erase (u, w) := Finset.filter_erase _ _ _
        rw [heq_e, Finset.card_erase_of_mem hmem_f]
        simp
      · have heq_e : (D.erase (u, w)).filter (fun a => a.1 = x) =
            D.filter (fun a => a.1 = x) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, haD⟩, hax⟩; exact ⟨haD, hax⟩
          · rintro ⟨haD, hax⟩
            refine ⟨⟨?_, haD⟩, hax⟩
            rintro rfl; exact hux hax
        rw [heq_e]
        simp [hux]
    have hpos_u : u = x → 1 ≤ (D.filter (fun a => a.1 = x)).card := by
      rintro rfl
      exact Finset.card_pos.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨huw, rfl⟩⟩
    split_ifs with hwx hux hux
    · exact (hne (hux.trans hwx.symm)).elim
    · rw [Finset.card_insert_of_notMem (fun h => hwu_not_erase (Finset.mem_filter.mp h).1), herase]
      simp [hux]
    · rw [herase]
      have hp := hpos_u hux
      simp only [hux, ↓reduceIte]
      omega
    · rw [herase]
      simp [hux]
  have hin_D' : ∀ x : V,
      (inDeg D' x : ℤ) = (inDeg D x : ℤ) +
        (if u = x then 1 else 0) - (if w = x then 1 else 0) := by
    intro x
    dsimp only [inDeg, D']
    rw [Finset.filter_insert]
    have herase : ((D.erase (u, w)).filter (fun a => a.2 = x)).card =
        (D.filter (fun a => a.2 = x)).card - (if w = x then 1 else 0) := by
      by_cases hwx : w = x
      · subst hwx
        have hmem_f : (u, w) ∈ D.filter (fun a => a.2 = w) :=
          Finset.mem_filter.mpr ⟨huw, rfl⟩
        have heq_e : (D.erase (u, w)).filter (fun a => a.2 = w) =
            (D.filter (fun a => a.2 = w)).erase (u, w) := Finset.filter_erase _ _ _
        rw [heq_e, Finset.card_erase_of_mem hmem_f]
        simp
      · have heq_e : (D.erase (u, w)).filter (fun a => a.2 = x) =
            D.filter (fun a => a.2 = x) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, haD⟩, hax⟩; exact ⟨haD, hax⟩
          · rintro ⟨haD, hax⟩
            refine ⟨⟨?_, haD⟩, hax⟩
            rintro rfl; exact hwx hax
        rw [heq_e]
        simp [hwx]
    have hpos_w : w = x → 1 ≤ (D.filter (fun a => a.2 = x)).card := by
      rintro rfl
      exact Finset.card_pos.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨huw, rfl⟩⟩
    split_ifs with hux hwx hwx
    · exact (hne (hux.trans hwx.symm)).elim
    · rw [Finset.card_insert_of_notMem (fun h => hwu_not_erase (Finset.mem_filter.mp h).1), herase]
      simp [hwx]
    · rw [herase]
      have hp := hpos_w hwx
      simp only [hwx, ↓reduceIte]
      omega
    · rw [herase]
      simp [hwx]
  refine ⟨horient', ?_, ?_, ?_, hmem_other⟩
  · dsimp only [imbalance]
    rw [hout_D' u, hin_D' u]
    simp [hne.symm]
    ring
  · dsimp only [imbalance]
    rw [hout_D' w, hin_D' w]
    simp [hne]
    ring
  · intro x hxu hxw
    dsimp only [imbalance]
    rw [hout_D' x, hin_D' x]
    simp [Ne.symm hxu, Ne.symm hxw]

/-- Directed path predicate along `D`: every consecutive vertex pair `(a, b)` in `L` belongs to `D`. -/
private def IsDirPath (D : Finset (V × V)) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => (u, v) ∈ D ∧ IsDirPath D (v :: rest)

private lemma isDirPath_take {D : Finset (V × V)} :
    ∀ (n : ℕ) {L : List V}, IsDirPath D L → IsDirPath D (L.take n)
  | 0, _, _ => trivial
  | 1, [], _ => trivial
  | 1, _ :: _, _ => trivial
  | _ + 2, [], _ => trivial
  | _ + 2, [_], _ => trivial
  | n + 2, _ :: _v :: _rest, ⟨huv, htail⟩ => ⟨huv, isDirPath_take (n + 1) htail⟩

private lemma isDirPath_snoc {D : Finset (V × V)} :
    ∀ {L : List V} {u w : V},
      IsDirPath D L → L.getLast? = some u → (u, w) ∈ D → IsDirPath D (L ++ [w])
  | [], _, _, _, hlast, _ => by simp at hlast
  | [x], u, w, _, hlast, huw => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact ⟨huw, trivial⟩
  | x :: y :: rest, u, w, ⟨hxy, htail⟩, hlast, huw =>
    ⟨hxy, isDirPath_snoc htail (by simpa using hlast) huw⟩

private lemma isDirPath_mono_off_edge {D D₁ : Finset (V × V)} {u v : V}
    (hmem_other : ∀ a b : V, s(a, b) ≠ s(u, v) → ((a, b) ∈ D₁ ↔ (a, b) ∈ D)) :
    ∀ {M : List V}, IsDirPath D M → u ∉ M → IsDirPath D₁ M
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, ⟨hab, htail⟩, hnot => by
    have hau : a ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_tail : u ∉ b :: rest := fun h => hnot (List.mem_cons_of_mem _ h)
    have hbu : b ≠ u := fun h => hnot_tail (h ▸ List.mem_cons_self)
    have hsne : s(a, b) ≠ s(u, v) := by
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨_, h⟩
      · exact hau h
      · exact hbu h
    exact ⟨(hmem_other a b hsne).mpr hab, isDirPath_mono_off_edge hmem_other htail hnot_tail⟩

/-- Reversing all arcs along a vertex-simple directed path `L` (`L.Nodup`, `IsDirPath D L`)
from `v₀` to `w ≠ v₀` yields an orientation `D'` updating `imbalance` by `-2` at `v₀` and `+2` at
`w` while preserving `imbalance` at every other vertex. -/
private lemma flip_simple_path {G : SimpleGraph V} :
    ∀ (L : List V) {D : Finset (V × V)},
      IsOrientation G D →
      L.Nodup →
      IsDirPath D L →
      ∀ {v₀ w : V}, L.head? = some v₀ → L.getLast? = some w → v₀ ≠ w →
      ∃ D' : Finset (V × V),
        IsOrientation G D' ∧
        imbalance D' v₀ = imbalance D v₀ - 2 ∧
        imbalance D' w = imbalance D w + 2 ∧
        (∀ x : V, x ≠ v₀ → x ≠ w → imbalance D' x = imbalance D x)
  | [], _, _, _, _, _, _, hhead, _, _ => by simp at hhead
  | [u], _, _, _, _, v₀, w, hhead, hlast, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact (hne (hhead.symm.trans hlast)).elim
  | u :: v :: rest, D, hD, hnodup, hchain, v₀, w, hhead, hlast, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases hchain with ⟨huv, hchain_tail⟩
    have hnodup_u : u ∉ v :: rest := (List.nodup_cons.mp hnodup).1
    have hnodup_tail : (v :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    have hlast_tail : (v :: rest).getLast? = some w := by
      simpa using hlast
    have hflip := flip_single_arc hD huv
    let D₁ := insert (v, u) (D.erase (u, v))
    have hD₁_or : IsOrientation G D₁ := hflip.1
    have himb_u : imbalance D₁ u = imbalance D u - 2 := hflip.2.1
    have himb_v : imbalance D₁ v = imbalance D v + 2 := hflip.2.2.1
    have himb_other : ∀ x : V, x ≠ u → x ≠ v → imbalance D₁ x = imbalance D x := hflip.2.2.2.1
    have hmem_other : ∀ a b : V, s(a, b) ≠ s(u, v) → ((a, b) ∈ D₁ ↔ (a, b) ∈ D) := hflip.2.2.2.2
    rcases rest with _ | ⟨z, zs⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast_tail
      subst hlast_tail
      exact ⟨D₁, hD₁_or, himb_u, himb_v, himb_other⟩
    · have hvw : v ≠ w := by
        intro hEq
        subst hEq
        have hlast_z : (z :: zs).getLast? = some v := by simpa using hlast_tail
        exact (List.nodup_cons.mp hnodup_tail).1 (List.mem_of_getLast? hlast_z)
      have hchain_D₁ : IsDirPath D₁ (v :: z :: zs) :=
        isDirPath_mono_off_edge hmem_other hchain_tail hnodup_u
      obtain ⟨D₂, hD₂_or, himb₂_v, himb₂_w, himb₂_other⟩ :=
        flip_simple_path (v :: z :: zs) hD₁_or hnodup_tail hchain_D₁ rfl hlast_tail hvw
      refine ⟨D₂, hD₂_or, ?_, ?_, ?_⟩
      · have huv_ne : u ≠ v := fun h => hnodup_u (h ▸ List.mem_cons_self)
        rw [himb₂_other u huv_ne hne, himb_u]
      · rw [himb₂_w, himb_other w hne.symm hvw.symm]
      · intro x hxu hxw
        by_cases hxv : x = v
        · subst hxv
          rw [himb₂_v, himb_v]
          ring
        · rw [himb₂_other x hxv hxw, himb_other x hxu hxv]

/-- Vertex-simple directed reachability in `D` from `v₀`. -/
private def ReachSimple (D : Finset (V × V)) (v₀ w : V) : Prop :=
  ∃ L : List V, L.Nodup ∧ IsDirPath D L ∧
    L.head? = some v₀ ∧ L.getLast? = some w

private lemma reachSimple_self (D : Finset (V × V)) (v₀ : V) : ReachSimple D v₀ v₀ :=
  ⟨[v₀], List.nodup_singleton v₀, trivial, rfl, rfl⟩

private lemma reachSimple_step {D : Finset (V × V)} {v₀ u w : V}
    (hu : ReachSimple D v₀ u) (huw : (u, w) ∈ D) :
    ReachSimple D v₀ w := by
  obtain ⟨L, hnodup, hchain, hhead, hlast⟩ := hu
  by_cases hwL : w ∈ L
  · let idx := L.idxOf w
    have hidx_lt : idx < L.length := List.idxOf_lt_length_iff.mpr hwL
    let L' := L.take (idx + 1)
    have hlen' : L'.length = idx + 1 := by
      simp [L', Nat.succ_le_of_lt hidx_lt]
    refine ⟨L', hnodup.sublist (List.take_sublist _ _), isDirPath_take (idx + 1) hchain, ?_, ?_⟩
    · cases L with
      | nil => simp at hidx_lt
      | cons x xs => simpa [L'] using hhead
    · rw [List.getLast?_eq_getElem?, hlen']
      simp only [Nat.add_sub_cancel, L']
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self idx)]
      rw [List.getElem?_eq_getElem hidx_lt]
      exact congrArg some (List.getElem_idxOf hidx_lt)
  · have hLne : L ≠ [] := by intro h; subst h; simp at hhead
    refine ⟨L ++ [w], ?_, isDirPath_snoc hchain hlast huw, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton w, fun x hx y hy hEq => ?_⟩
      subst hEq
      rw [List.mem_singleton.mp hy] at hx
      exact hwL hx
    · cases L with
      | nil => exact (hLne rfl).elim
      | cons x xs => simpa using hhead
    · simp

/-- **Every finite simple graph admits a balanced orientation** (`|imbalance D v| ≤ 1` for all `v`). -/
theorem exists_balanced_orientation (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset (V × V),
      IsOrientation G D ∧ ∀ v : V, |imbalance D v| ≤ 1 := by
  classical
  let pot : Finset (V × V) → ℕ := fun D => ∑ v : V, (imbalance D v).natAbs ^ 2
  have hpot_int : ∀ D : Finset (V × V), (pot D : ℤ) = ∑ v : V, (imbalance D v) ^ 2 := by
    intro D
    dsimp only [pot]
    push_cast
    refine Finset.sum_congr rfl fun v _ => sq_abs (imbalance D v)
  let allOrients : Finset (Finset (V × V)) :=
    Finset.univ.filter (fun D : Finset (V × V) => IsOrientation G D)
  obtain ⟨D₀, hD₀⟩ := exists_any_orientation G
  have hne : allOrients.Nonempty := ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₀⟩⟩
  obtain ⟨D, hDmem, hDmin⟩ := allOrients.exists_min_image pot hne
  have hD : IsOrientation G D := (Finset.mem_filter.mp hDmem).2
  refine ⟨D, hD, ?_⟩
  intro v₀
  by_contra hbad
  push Not at hbad
  have hreduce : ∃ (D₁ : Finset (V × V)) (u₀ : V),
      IsOrientation G D₁ ∧ pot D₁ = pot D ∧ 2 ≤ imbalance D₁ u₀ := by
    by_cases hpos : 2 ≤ imbalance D v₀
    · exact ⟨D, v₀, hD, rfl, hpos⟩
    · have hneg : imbalance D v₀ ≤ -2 := by
        rcases le_or_gt 0 (imbalance D v₀) with h0 | h0
        · rw [abs_of_nonneg h0] at hbad; omega
        · rw [abs_of_neg h0] at hbad; omega
      obtain ⟨hDrev, himb_rev⟩ := reverse_all_orientation hD
      refine ⟨D.image Prod.swap, v₀, hDrev, ?_, ?_⟩
      · apply Int.ofNat.inj
        change ((pot (D.image Prod.swap) : ℕ) : ℤ) = ((pot D : ℕ) : ℤ)
        rw [hpot_int, hpot_int]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [himb_rev v]
        ring
      · rw [himb_rev v₀]; omega
  obtain ⟨D₁, u₀, hD₁, hpot₁, hu₀_ge⟩ := hreduce
  let R : Finset V := Finset.univ.filter (fun w : V => ReachSimple D₁ u₀ w)
  have hclosed : ∀ ⦃u w : V⦄, u ∈ R → (u, w) ∈ D₁ → w ∈ R := by
    intro u w huR huw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      reachSimple_step (Finset.mem_filter.mp huR).2 huw⟩
  have hu₀R : u₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, reachSimple_self D₁ u₀⟩
  have hsum_le : ∑ w ∈ R, imbalance D₁ w ≤ 0 := by
    rw [sum_imbalance_closed_eq hclosed]
    omega
  -- Some `w₀ ∈ R` must have `imbalance D₁ w₀ ≤ -1`
  have hex_neg : ∃ w₀ ∈ R, imbalance D₁ w₀ ≤ -1 := by
    by_contra hall_nonneg
    push Not at hall_nonneg
    have hnonneg : ∀ w ∈ R.erase u₀, 0 ≤ imbalance D₁ w :=
      fun w hw => by have := hall_nonneg w (Finset.mem_erase.mp hw).2; omega
    have hsum_pos : 2 ≤ ∑ w ∈ R, imbalance D₁ w := by
      rw [← Finset.add_sum_erase _ _ hu₀R]
      have hrest : 0 ≤ ∑ w ∈ R.erase u₀, imbalance D₁ w :=
        Finset.sum_nonneg hnonneg
      omega
    omega
  obtain ⟨w₀, hw₀R, hw₀_le⟩ := hex_neg
  have huw_ne : u₀ ≠ w₀ := by intro h; subst h; omega
  obtain ⟨L, hLnodup, hLchain, hLhead, hLlast⟩ := (Finset.mem_filter.mp hw₀R).2
  obtain ⟨D₂, hD₂, himb₂_u, himb₂_w, himb₂_other⟩ :=
    flip_simple_path L hD₁ hLnodup hLchain hLhead hLlast huw_ne
  have hD₂mem : D₂ ∈ allOrients := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₂⟩
  have hle_min : (pot D : ℤ) ≤ (pot D₂ : ℤ) := by
    exact_mod_cast hDmin D₂ hD₂mem
  -- Compute `(pot D₂ : ℤ) - (pot D₁ : ℤ) < 0`, contradicting `pot D ≤ pot D₂` and `pot D₁ = pot D`!
  have hdiff_neg : (pot D₂ : ℤ) < (pot D₁ : ℤ) := by
    rw [hpot_int D₂, hpot_int D₁]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    have hw₀_er : w₀ ∈ (Finset.univ : Finset V).erase u₀ :=
      Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w₀⟩
    rw [← Finset.add_sum_erase _ _ hw₀_er]
    conv_rhs => rw [← Finset.add_sum_erase _ _ hw₀_er]
    have hrest_eq :
        ∑ x ∈ (Finset.univ.erase u₀).erase w₀, (imbalance D₂ x) ^ 2 =
        ∑ x ∈ (Finset.univ.erase u₀).erase w₀, (imbalance D₁ x) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxw : x ≠ w₀ := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [himb₂_other x hxu hxw]
    rw [hrest_eq, himb₂_u, himb₂_w]
    have hdu : (imbalance D₁ u₀ - 2) ^ 2 < (imbalance D₁ u₀) ^ 2 := by
      have : (imbalance D₁ u₀) ^ 2 - (imbalance D₁ u₀ - 2) ^ 2 = 4 * (imbalance D₁ u₀ - 1) := by ring
      omega
    have hdw : (imbalance D₁ w₀ + 2) ^ 2 ≤ (imbalance D₁ w₀) ^ 2 := by
      have : (imbalance D₁ w₀) ^ 2 - (imbalance D₁ w₀ + 2) ^ 2 = -4 * (imbalance D₁ w₀ + 1) := by ring
      omega
    omega
  rw [hpot₁] at hdiff_neg
  omega

end BalancedOrientations

section DirectedEulerAndParityFlip

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma orientation_arc_eq_of_sym2 {G : SimpleGraph V} {D : Finset (V × V)}
    (hD : IsOrientation G D) {a b : V × V} (ha : a ∈ D) (hb : b ∈ D)
    (hs : s(a.1, a.2) = s(b.1, b.2)) : a = b := by
  rcases a with ⟨u₁, v₁⟩
  rcases b with ⟨u₂, v₂⟩
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rcases hD.2 u₁ v₁ (hD.1 _ ha) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact (hn hb).elim
    · exact (hn ha).elim

/-- `C : List (V × V)` is a nonempty cyclic arc-simple directed trail in `E : Finset (V × V)`. -/
def IsClosedTrail (E : Finset (V × V)) (C : List (V × V)) : Prop :=
  0 < C.length ∧
  C.Nodup ∧
  (∀ a ∈ C, a ∈ E) ∧
  (∀ (i : ℕ) (hi : i < C.length),
    (C[i]'hi).2 = (C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1)

/-- Along any closed trail `C`, removing `C.toFinset` from a balanced arc set `E` preserves
`outDeg = inDeg` at every vertex. -/
private lemma balanced_sdiff_closedTrail {E : Finset (V × V)} {C : List (V × V)}
    (hbal : ∀ v : V, outDeg E v = inDeg E v) (hC : IsClosedTrail E C) :
    ∀ v : V, outDeg (E \ C.toFinset) v = inDeg (E \ C.toFinset) v := by
  rcases hC with ⟨hlen, hnodup, hsub, hcyc⟩
  intro v
  let L := C.length
  -- Bijection `i ∈ Fin L ↦ (i + 1) % L ∈ Fin L` equates `# {i | (C[i]).2 = v}` and `# {j | (C[j]).1 = v}`
  let shift : Fin L ≃ Fin L :=
    { toFun := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hlen⟩
      invFun := fun j => ⟨(j.1 + L - 1) % L, Nat.mod_lt _ hlen⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext
        dsimp only
        by_cases hlast : i + 1 = L
        · have hmod : (i + 1) % L = 0 := by rw [hlast, Nat.mod_self]
          rw [hmod, zero_add]
          have hsub1 : L - 1 = i := by omega
          rw [hsub1, Nat.mod_eq_of_lt hi]
        · have hlt : i + 1 < L := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hadd : i + 1 + L - 1 = i + L := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun ⟨j, hj⟩ => by
        apply Fin.ext
        dsimp only
        by_cases hj0 : j = 0
        · subst hj0
          have hlt : L - 1 < L := Nat.sub_lt hlen Nat.one_pos
          rw [zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hlen, Nat.mod_self]
        · have hlt : j - 1 < L := by omega
          have heq1 : j + L - 1 = (j - 1) + L := by omega
          rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have heq2 : j - 1 + 1 = j := by omega
          rw [heq2, Nat.mod_eq_of_lt hj] }
  have hC_bal : (C.toFinset.filter (fun a => a.1 = v)).card =
      (C.toFinset.filter (fun a => a.2 = v)).card := by
    let idxEmb : Fin L ↪ V × V :=
      ⟨fun i => C[i.1]'i.2, fun i₁ i₂ hEq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)⟩
    have htoFin : C.toFinset = (Finset.univ : Finset (Fin L)).map idxEmb := by
      ext a
      simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, idxEmb,
        List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, hEq⟩ => ⟨⟨i, hi⟩, hEq⟩, fun ⟨⟨i, hi⟩, hEq⟩ => ⟨i, hi, hEq⟩⟩
    rw [htoFin, Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
    symm
    refine Finset.card_bij (fun (i : Fin L) _ => shift i)
      (fun i hi => by
        have h2 : (C[i.1]'i.2).2 = v := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcyc i.1 i.2).symm.trans h2⟩)
      (fun _ _ _ _ h => shift.injective h)
      (fun j hj => by
        let i := shift.symm j
        have h1 : (C[j.1]'j.2).1 = v := (Finset.mem_filter.mp hj).2
        have hshift : shift i = j := shift.apply_symm_apply j
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hshift⟩
        have hc := hcyc i.1 i.2
        have hsh_val : (i.1 + 1) % C.length = j.1 := congrArg Fin.val hshift
        have hget := getElem_congr_idx C hsh_val (Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) j.2
        exact hc.trans ((congrArg Prod.fst hget).trans h1))
  have hsubF : C.toFinset ⊆ E := fun a ha => hsub a (List.mem_toFinset.mp ha)
  have hout_diff : outDeg (E \ C.toFinset) v =
      outDeg E v - (C.toFinset.filter (fun a => a.1 = v)).card := by
    dsimp only [outDeg]
    have heq : (E \ C.toFinset).filter (fun a => a.1 = v) =
        (E.filter (fun a => a.1 = v)) \ (C.toFinset.filter (fun a => a.1 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hsub1 : C.toFinset.filter (fun a => a.1 = v) ⊆ E.filter (fun a => a.1 = v) :=
      Finset.filter_subset_filter _ hsubF
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
  have hin_diff : inDeg (E \ C.toFinset) v =
      inDeg E v - (C.toFinset.filter (fun a => a.2 = v)).card := by
    dsimp only [inDeg]
    have heq : (E \ C.toFinset).filter (fun a => a.2 = v) =
        (E.filter (fun a => a.2 = v)) \ (C.toFinset.filter (fun a => a.2 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hsub2 : C.toFinset.filter (fun a => a.2 = v) ⊆ E.filter (fun a => a.2 = v) :=
      Finset.filter_subset_filter _ hsubF
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2]
  rw [hout_diff, hin_diff, hbal v, hC_bal]

/-- In any balanced arc set `E` (`outDeg E = inDeg E`) with no loops (`∀ a ∈ E, a.1 ≠ a.2`), any
vertex `v₀` with `0 < outDeg E v₀` begins a nonempty closed trail `C` in `E` with
`(C[0]).1 = v₀` and `(C[C.length - 1]).2 = v₀`. -/
private lemma exists_closedTrail_from {E : Finset (V × V)}
    (hbal : ∀ v : V, outDeg E v = inDeg E v) {v₀ : V} (hpos : 0 < outDeg E v₀) :
    ∃ C : List (V × V), IsClosedTrail E C ∧
      ∀ (h0 : 0 < C.length), (C[0]'h0).1 = v₀ ∧ (C[C.length - 1]'(Nat.sub_lt h0 Nat.one_pos)).2 = v₀ := by
  -- Greedy open arc-simple walk extension from `v₀`
  have extend : ∀ (rem : ℕ) (W : List (V × V)) (hw_pos : 0 < W.length),
      E.card - W.length ≤ rem →
      W.Nodup →
      (∀ a ∈ W, a ∈ E) →
      (W[0]'hw_pos).1 = v₀ →
      (∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(Nat.lt_of_succ_lt hi)).2 = (W[i + 1]'hi).1) →
      ∃ C : List (V × V), IsClosedTrail E C ∧
        ∀ (h0 : 0 < C.length),
          (C[0]'h0).1 = v₀ ∧ (C[C.length - 1]'(Nat.sub_lt h0 Nat.one_pos)).2 = v₀ := by
    intro rem
    induction rem with
    | zero =>
      intro W hw_pos hrem hnodup hsub hstart hchain
      let w := (W[W.length - 1]'(Nat.sub_lt hw_pos Nat.one_pos)).2
      by_cases hwv : w = v₀
      · refine ⟨W, ⟨hw_pos, hnodup, hsub, ?_⟩, fun _ => ⟨hstart, hwv⟩⟩
        intro i hi
        by_cases hlast : i + 1 = W.length
        · have hmod : (i + 1) % W.length = 0 := by rw [hlast, Nat.mod_self]
          have hi_eq : i = W.length - 1 := by omega
          subst hi_eq
          simpa [hmod] using hwv.trans hstart.symm
        · have hlt : i + 1 < W.length := by omega
          have hmod : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt hlt
          simpa [hmod] using hchain i hlt
      · -- Show `W.toFinset` uses `< outDeg E w` outgoing arcs at `w`, so `W.length < E.card`, contradiction!
        exfalso
        let idxEmb : Fin W.length ↪ V × V :=
          ⟨fun i => W[i.1]'i.2, fun i₁ i₂ hEq =>
            Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)⟩
        have htoFin : W.toFinset = (Finset.univ : Finset (Fin W.length)).map idxEmb := by
          ext a
          simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, idxEmb,
            List.mem_iff_getElem]
          exact ⟨fun ⟨i, hi, hEq⟩ => ⟨⟨i, hi⟩, hEq⟩, fun ⟨⟨i, hi⟩, hEq⟩ => ⟨i, hi, hEq⟩⟩
        -- Map `{i : Fin W.length | (W[i]).1 = w}` injectively into `{j : Fin W.length | (W[j]).2 = w} \ {last}`
        let outIdx : Finset (Fin W.length) := Finset.univ.filter (fun i => (W[i.1]'i.2).1 = w)
        let inIdx : Finset (Fin W.length) := Finset.univ.filter (fun j => (W[j.1]'j.2).2 = w)
        let lastIdx : Fin W.length := ⟨W.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩
        have hlast_in : lastIdx ∈ inIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hout_lt_in : outIdx.card < inIdx.card := by
          have hle : outIdx.card ≤ (inIdx.erase lastIdx).card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin W.length => ⟨i.1 - 1, by have := i.2; omega⟩) ?_ ?_
            · intro i hi
              have h1 : (W[i.1]'i.2).1 = w := (Finset.mem_filter.mp hi).2
              have hi0 : i.1 ≠ 0 := by
                intro h0
                have : (W[0]'hw_pos).1 = w := by simpa [h0] using h1
                exact hwv (this.symm.trans hstart)
              have hlt : (i.1 - 1) + 1 < W.length := by have := i.2; omega
              have hprev : (W[i.1 - 1]'(Nat.lt_of_succ_lt hlt)).2 = w := by
                have hc := hchain (i.1 - 1) hlt
                have heq1 : i.1 - 1 + 1 = i.1 := by omega
                have hget := getElem_congr_idx W heq1 hlt i.2
                exact hc.trans ((congrArg Prod.fst hget).trans h1)
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩⟩
              intro hEq
              have hval : i.1 - 1 = W.length - 1 := congrArg Fin.val hEq
              have := i.2; omega
            · intro i₁ hi₁ i₂ hi₂ hEq
              have h1 : i₁.1 ≠ 0 := by
                intro h0
                have h1w : (W[i₁.1]'i₁.2).1 = w := (Finset.mem_filter.mp hi₁).2
                have : (W[0]'hw_pos).1 = w := by simpa [h0] using h1w
                exact hwv (this.symm.trans hstart)
              have h2 : i₂.1 ≠ 0 := by
                intro h0
                have h2w : (W[i₂.1]'i₂.2).1 = w := (Finset.mem_filter.mp hi₂).2
                have : (W[0]'hw_pos).1 = w := by simpa [h0] using h2w
                exact hwv (this.symm.trans hstart)
              have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val hEq
              exact Fin.ext (by omega)
          have her := Finset.card_erase_of_mem hlast_in
          have hpos_in : 0 < inIdx.card := Finset.card_pos.mpr ⟨lastIdx, hlast_in⟩
          omega
        have houtW : (W.toFinset.filter (fun a => a.1 = w)).card = outIdx.card := by
          rw [htoFin, Finset.filter_map, Finset.card_map]; rfl
        have hinW : (W.toFinset.filter (fun a => a.2 = w)).card = inIdx.card := by
          rw [htoFin, Finset.filter_map, Finset.card_map]; rfl
        have hinW_le : (W.toFinset.filter (fun a => a.2 = w)).card ≤ inDeg E w :=
          Finset.card_le_card (Finset.filter_subset_filter _ (fun a ha => hsub a (List.mem_toFinset.mp ha)))
        have houtW_lt : (W.toFinset.filter (fun a => a.1 = w)).card < outDeg E w := by
          rw [houtW, hbal w]
          exact lt_of_lt_of_le (hinW ▸ hout_lt_in) hinW_le
        have hWsubE : W.toFinset ⊆ E := fun a ha => hsub a (List.mem_toFinset.mp ha)
        have hWcard : W.toFinset.card = W.length := List.toFinset_card_of_nodup hnodup
        have hWltE : W.toFinset.card < E.card := by
          refine Finset.card_lt_card ⟨hWsubE, fun hEW => ?_⟩
          have heq_f : W.toFinset.filter (fun a => a.1 = w) = E.filter (fun a => a.1 = w) :=
            Finset.Subset.antisymm (Finset.filter_subset_filter _ hWsubE)
              (Finset.filter_subset_filter _ hEW)
          exact Nat.lt_irrefl _ (heq_f ▸ houtW_lt)
        rw [hWcard] at hWltE
        omega
    | succ k ih =>
      intro W hw_pos hrem hnodup hsub hstart hchain
      let w := (W[W.length - 1]'(Nat.sub_lt hw_pos Nat.one_pos)).2
      by_cases hwv : w = v₀
      · refine ⟨W, ⟨hw_pos, hnodup, hsub, ?_⟩, fun _ => ⟨hstart, hwv⟩⟩
        intro i hi
        by_cases hlast : i + 1 = W.length
        · have hmod : (i + 1) % W.length = 0 := by rw [hlast, Nat.mod_self]
          have hi_eq : i = W.length - 1 := by omega
          subst hi_eq
          simpa [hmod] using hwv.trans hstart.symm
        · have hlt : i + 1 < W.length := by omega
          have hmod : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt hlt
          simpa [hmod] using hchain i hlt
      · -- Exact same counting gives an unused outgoing arc `a_next ∈ (E \ W.toFinset)` with `a_next.1 = w`!
        let idxEmb : Fin W.length ↪ V × V :=
          ⟨fun i => W[i.1]'i.2, fun i₁ i₂ hEq =>
            Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)⟩
        have htoFin : W.toFinset = (Finset.univ : Finset (Fin W.length)).map idxEmb := by
          ext a
          simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, idxEmb,
            List.mem_iff_getElem]
          exact ⟨fun ⟨i, hi, hEq⟩ => ⟨⟨i, hi⟩, hEq⟩, fun ⟨⟨i, hi⟩, hEq⟩ => ⟨i, hi, hEq⟩⟩
        let outIdx : Finset (Fin W.length) := Finset.univ.filter (fun i => (W[i.1]'i.2).1 = w)
        let inIdx : Finset (Fin W.length) := Finset.univ.filter (fun j => (W[j.1]'j.2).2 = w)
        let lastIdx : Fin W.length := ⟨W.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩
        have hlast_in : lastIdx ∈ inIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hout_lt_in : outIdx.card < inIdx.card := by
          have hle : outIdx.card ≤ (inIdx.erase lastIdx).card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin W.length => ⟨i.1 - 1, by have := i.2; omega⟩) ?_ ?_
            · intro i hi
              have h1 : (W[i.1]'i.2).1 = w := (Finset.mem_filter.mp hi).2
              have hi0 : i.1 ≠ 0 := by
                intro h0
                have : (W[0]'hw_pos).1 = w := by simpa [h0] using h1
                exact hwv (this.symm.trans hstart)
              have hlt : (i.1 - 1) + 1 < W.length := by have := i.2; omega
              have hprev : (W[i.1 - 1]'(Nat.lt_of_succ_lt hlt)).2 = w := by
                have hc := hchain (i.1 - 1) hlt
                have heq1 : i.1 - 1 + 1 = i.1 := by omega
                have hget := getElem_congr_idx W heq1 hlt i.2
                exact hc.trans ((congrArg Prod.fst hget).trans h1)
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩⟩
              intro hEq
              have hval : i.1 - 1 = W.length - 1 := congrArg Fin.val hEq
              have := i.2; omega
            · intro i₁ hi₁ i₂ hi₂ hEq
              have h1 : i₁.1 ≠ 0 := by
                intro h0
                have h1w : (W[i₁.1]'i₁.2).1 = w := (Finset.mem_filter.mp hi₁).2
                have : (W[0]'hw_pos).1 = w := by simpa [h0] using h1w
                exact hwv (this.symm.trans hstart)
              have h2 : i₂.1 ≠ 0 := by
                intro h0
                have h2w : (W[i₂.1]'i₂.2).1 = w := (Finset.mem_filter.mp hi₂).2
                have : (W[0]'hw_pos).1 = w := by simpa [h0] using h2w
                exact hwv (this.symm.trans hstart)
              have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val hEq
              exact Fin.ext (by omega)
          have her := Finset.card_erase_of_mem hlast_in
          have hpos_in : 0 < inIdx.card := Finset.card_pos.mpr ⟨lastIdx, hlast_in⟩
          omega
        have houtW : (W.toFinset.filter (fun a => a.1 = w)).card = outIdx.card := by
          rw [htoFin, Finset.filter_map, Finset.card_map]; rfl
        have hinW : (W.toFinset.filter (fun a => a.2 = w)).card = inIdx.card := by
          rw [htoFin, Finset.filter_map, Finset.card_map]; rfl
        have hinW_le : (W.toFinset.filter (fun a => a.2 = w)).card ≤ inDeg E w :=
          Finset.card_le_card (Finset.filter_subset_filter _ (fun a ha => hsub a (List.mem_toFinset.mp ha)))
        have houtW_lt : (W.toFinset.filter (fun a => a.1 = w)).card < outDeg E w := by
          rw [houtW, hbal w]
          exact lt_of_lt_of_le (hinW ▸ hout_lt_in) hinW_le
        have havail : ((E.filter (fun a => a.1 = w)) \ (W.toFinset.filter (fun a => a.1 = w))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub_f := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hle_f := Finset.card_le_card hsub_f
          dsimp only [outDeg] at houtW_lt
          omega
        obtain ⟨a_next, ha_next⟩ := havail
        rcases Finset.mem_sdiff.mp ha_next with ⟨haE_f, haNotW_f⟩
        rcases Finset.mem_filter.mp haE_f with ⟨haE, ha_tail⟩
        have haNotW : a_next ∉ W := fun hm =>
          haNotW_f (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, ha_tail⟩)
        let W' := W ++ [a_next]
        have hw'_pos : 0 < W'.length := by simp [W']
        have hWsubE : W.toFinset ⊆ E := fun a ha => hsub a (List.mem_toFinset.mp ha)
        have hWltE : W.length < E.card := by
          rw [← List.toFinset_card_of_nodup hnodup]
          exact Finset.card_lt_card ⟨hWsubE, fun hEW => haNotW (List.mem_toFinset.mp (hEW haE))⟩
        have hrem' : E.card - W'.length ≤ k := by
          simp only [W', List.length_append, List.length_singleton]
          omega
        have hnodup' : W'.Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
          subst hEq
          rw [List.mem_singleton.mp hy] at hx
          exact haNotW hx
        have hsub' : ∀ a ∈ W', a ∈ E := by
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · exact hsub a h1
          · exact (List.mem_singleton.mp h2) ▸ haE
        have hstart' : (W'[0]'hw'_pos).1 = v₀ := by
          rw [List.getElem_append_left hw_pos]
          exact hstart
        have hchain' : ∀ (i : ℕ) (hi : i + 1 < W'.length),
            (W'[i]'(Nat.lt_of_succ_lt hi)).2 = (W'[i + 1]'hi).1 := by
          intro i hi
          simp only [W', List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < W.length
          · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
            exact hchain i hlt
          · have hi_eq : i = W.length - 1 := by omega
            subst hi_eq
            have hi_lt : W.length - 1 < W.length := Nat.sub_lt hw_pos Nat.one_pos
            have hi1_eq : W.length - 1 + 1 = W.length := Nat.sub_add_cancel hw_pos
            rw [List.getElem_append_left hi_lt]
            conv_rhs => simp only [W', hi1_eq, List.getElem_append_right (le_refl W.length),
              Nat.sub_self, List.getElem_singleton]
            exact ha_tail.symm
        exact ih W' hw'_pos hrem' hnodup' hsub' hstart' hchain'
  obtain ⟨a₀, ha₀_f⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_filter.mp ha₀_f with ⟨ha₀E, ha₀_tail⟩
  exact extend (E.card - 1) [a₀] (by simp) (by simp) (List.nodup_singleton a₀)
    (fun a ha => (List.mem_singleton.mp ha) ▸ ha₀E) ha₀_tail (fun i hi => by simp at hi)

/-- Rotating a closed trail `C` at index `idx < C.length` yields a closed trail of the exact same
arc set starting at `(C[idx]).1` and ending at `(C[idx]).1`. -/
private lemma rotate_closedTrail {E : Finset (V × V)} {C : List (V × V)}
    (hC : IsClosedTrail E C) {idx : ℕ} (hidx : idx < C.length) :
    let Cr := C.drop idx ++ C.take idx
    Cr.toFinset = C.toFinset ∧
    IsClosedTrail E Cr ∧
    ∀ (h0 : 0 < Cr.length),
      (Cr[0]'h0).1 = (C[idx]'hidx).1 ∧
      (Cr[Cr.length - 1]'(Nat.sub_lt h0 Nat.one_pos)).2 = (C[idx]'hidx).1 := by
  rcases hC with ⟨hlen, hnodup, hsub, hcyc⟩
  let L := C.length
  let Cr := C.drop idx ++ C.take idx
  have hperm : Cr.Perm C := List.perm_append_comm.trans (by
    rw [List.take_append_drop] )
  have hlen_r : Cr.length = L := hperm.length_eq
  have htoFin : Cr.toFinset = C.toFinset := by
    ext a; simp [hperm.mem_iff]
  have hget_r : ∀ (j : ℕ) (hj : j < Cr.length),
      Cr[j]'hj = C[(j + idx) % L]'(Nat.mod_lt _ hlen) := by
    intro j hj
    have hjL : j < L := hlen_r ▸ hj
    have hdrop_len : (C.drop idx).length = L - idx := by simp [L]
    by_cases h1 : j < L - idx
    · have hj_drop : j < (C.drop idx).length := hdrop_len.symm ▸ h1
      rw [List.getElem_append_left hj_drop, List.getElem_drop]
      have hlt : idx + j < L := by omega
      have hmod : (j + idx) % L = idx + j := by rw [add_comm]; exact Nat.mod_eq_of_lt hlt
      simp [hmod]
    · have hle : (C.drop idx).length ≤ j := by omega
      rw [List.getElem_append_right hle, List.getElem_take]
      have hge : L ≤ j + idx := by omega
      have hlt2 : j + idx - L < L := by omega
      have hmod : (j + idx) % L = j - (C.drop idx).length := by
        have heq1 : j + idx = (j - (L - idx)) + L := by omega
        rw [hdrop_len, heq1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      simp [hmod]
  refine ⟨htoFin, ⟨hlen_r ▸ hlen, hperm.nodup_iff.mpr hnodup, fun a ha => hsub a (hperm.subset ha), ?_⟩, ?_⟩
  · intro j hj
    rw [hget_r j hj, hget_r ((j + 1) % Cr.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hj))]
    have hc := hcyc ((j + idx) % L) (Nat.mod_lt _ hlen)
    have hmod_eq : ((j + idx) % L + 1) % C.length = ((j + 1) % Cr.length + idx) % L := by
      dsimp only [L]
      rw [hlen_r]
      dsimp only [L]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    have hget := getElem_congr_idx C hmod_eq (Nat.mod_lt _ hlen) (Nat.mod_lt _ hlen)
    exact hc.trans (congrArg Prod.fst hget)
  · intro h0
    constructor
    · rw [hget_r 0 h0]
      have hmod0 : (0 + idx) % L = idx := by rw [zero_add]; exact Nat.mod_eq_of_lt hidx
      exact congrArg Prod.fst (getElem_congr_idx C hmod0 (Nat.mod_lt _ hlen) hidx)
    · have hlast_lt : Cr.length - 1 < Cr.length := Nat.sub_lt h0 Nat.one_pos
      rw [hget_r (Cr.length - 1) hlast_lt]
      by_cases hidx0 : idx = 0
      · subst hidx0
        have hm1 : (Cr.length - 1 + 0) % L = L - 1 := by
          rw [hlen_r, add_zero]; exact Nat.mod_eq_of_lt (Nat.sub_lt hlen Nat.one_pos)
        have hc := hcyc (L - 1) (Nat.sub_lt hlen Nat.one_pos)
        have hm2 : (L - 1 + 1) % C.length = 0 := by
          dsimp only [L]; rw [Nat.sub_add_cancel hlen, Nat.mod_self]
        have hg1 := getElem_congr_idx C hm1 (Nat.mod_lt _ hlen) (Nat.sub_lt hlen Nat.one_pos)
        have hg2 := getElem_congr_idx C hm2 (Nat.mod_lt _ hlen) hlen
        exact (congrArg Prod.snd hg1).trans (hc.trans (congrArg Prod.fst hg2))
      · have hm1 : (Cr.length - 1 + idx) % L = idx - 1 := by
          rw [hlen_r]
          have heq1 : L - 1 + idx = (idx - 1) + L := by omega
          rw [heq1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hc := hcyc (idx - 1) (by omega)
        have hm2 : (idx - 1 + 1) % C.length = idx := by
          have : idx - 1 + 1 = idx := by omega
          rw [this]; exact Nat.mod_eq_of_lt hidx
        have hg1 := getElem_congr_idx C hm1 (Nat.mod_lt _ hlen) (by omega)
        have hg2 := getElem_congr_idx C hm2 (Nat.mod_lt _ hlen) hidx
        exact (congrArg Prod.snd hg1).trans (hc.trans (congrArg Prod.fst hg2))

/-- **Directed Euler Circuit Theorem**: every orientation `D` of a nonempty connected finite simple
graph `G` with `outDeg D v = inDeg D v` and `0 < outDeg D v` at every vertex admits a cyclic
arc-simple Euler circuit `C : List (V × V)` with `C.toFinset = D`. -/
lemma exists_directed_euler_circuit [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset (V × V)} (hD : IsOrientation G D)
    (hbal : ∀ v : V, outDeg D v = inDeg D v) (hpos : ∀ v : V, 0 < outDeg D v) :
    ∃ C : List (V × V), IsClosedTrail D C ∧ C.toFinset = D := by
  -- Splice loop by induction on `D.card - C.length`
  have grow : ∀ (rem : ℕ) (C : List (V × V)),
      IsClosedTrail D C →
      D.card - C.length ≤ rem →
      ∃ C_full : List (V × V), IsClosedTrail D C_full ∧ C_full.toFinset = D := by
    intro rem
    induction rem with
    | zero =>
      intro C hC hrem
      have hsub : C.toFinset ⊆ D := fun a ha => hC.2.2.1 a (List.mem_toFinset.mp ha)
      have hcard_le : C.toFinset.card ≤ D.card := Finset.card_le_card hsub
      have hcard_eq : C.toFinset.card = D.card := by
        rw [List.toFinset_card_of_nodup hC.2.1] at hcard_le ⊢
        omega
      exact ⟨C, hC, Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)⟩
    | succ k ih =>
      intro C hC hrem
      by_cases hfull : C.toFinset = D
      · exact ⟨C, hC, hfull⟩
      -- Look for a vertex `v₀` visited by `C` that still has positive outdegree in `D \ C.toFinset`
      let E' := D \ C.toFinset
      have hbal' : ∀ v : V, outDeg E' v = inDeg E' v := balanced_sdiff_closedTrail hbal hC
      let visited : Finset V := C.toFinset.image Prod.fst
      have hvis_closed_C : ∀ a ∈ C, a.1 ∈ visited ∧ a.2 ∈ visited := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        refine ⟨Finset.mem_image.mpr ⟨C[i], List.mem_toFinset.mpr (List.getElem_mem hi), rfl⟩, ?_⟩
        rw [hC.2.2.2 i hi]
        exact Finset.mem_image.mpr
          ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1),
            List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ hC.1)), rfl⟩
      have hex_branch : ∃ v₀ ∈ visited, 0 < outDeg E' v₀ := by
        by_contra hno_branch
        push Not at hno_branch
        -- Every `v ∈ visited` has `outDeg E' v = 0 = inDeg E' v`, so NO edge of `G` leaves `visited`!
        have hall_vis : visited = Finset.univ := by
          by_contra hne_univ
          obtain ⟨w_out, hw_out⟩ : ∃ w : V, w ∉ visited := by
            by_contra hall
            push Not at hall
            exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
          have h0 : 0 < C.length := hC.1
          let v_in := (C[0]'h0).1
          have hv_in : v_in ∈ visited := (hvis_closed_C (C[0]'h0) (List.getElem_mem h0)).1
          -- Walk in connected `G` from `v_in ∈ visited` to `w_out ∉ visited` must cross a cut edge!
          obtain ⟨walk⟩ := hconn v_in w_out
          have hwalk_cross : ∀ {x y : V} (p : G.Walk x y),
              x ∈ visited → y ∉ visited → ∃ u ∈ visited, ∃ z ∉ visited, G.Adj u z := by
            intro x y p
            induction p with
            | nil => intro hx hy; exact (hy hx).elim
            | @cons x m y hxm rest ihp =>
              intro hx hy
              by_cases hm : m ∈ visited
              · exact ihp hm hy
              · exact ⟨x, hx, m, hm, hxm⟩
          obtain ⟨u, huVis, z, hzNotVis, huz_adj⟩ := hwalk_cross walk hv_in hw_out
          rcases hD.2 u z huz_adj with ⟨huzD, _⟩ | ⟨hzuD, _⟩
          · by_cases huzC : (u, z) ∈ C.toFinset
            · exact hzNotVis (hvis_closed_C (u, z) (List.mem_toFinset.mp huzC)).2
            · have huzE' : (u, z) ∈ E' := Finset.mem_sdiff.mpr ⟨huzD, huzC⟩
              have hpos_u : 0 < outDeg E' u :=
                Finset.card_pos.mpr ⟨(u, z), Finset.mem_filter.mpr ⟨huzE', rfl⟩⟩
              have hzero_u := hno_branch u huVis
              omega
          · by_cases hzuC : (z, u) ∈ C.toFinset
            · exact hzNotVis (hvis_closed_C (z, u) (List.mem_toFinset.mp hzuC)).1
            · have hzuE' : (z, u) ∈ E' := Finset.mem_sdiff.mpr ⟨hzuD, hzuC⟩
              have hpos_in_u : 0 < inDeg E' u :=
                Finset.card_pos.mpr ⟨(z, u), Finset.mem_filter.mpr ⟨hzuE', rfl⟩⟩
              have hzero_u := hno_branch u huVis
              rw [hbal' u] at hzero_u
              omega
        -- Then `E' = ∅`, contradicting `C.toFinset ≠ D`!
        have hE'emp : E' = ∅ := by
          ext a
          simp only [Finset.notMem_empty, iff_false]
          intro haE'
          have hpos_a : 0 < outDeg E' a.1 :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haE', rfl⟩⟩
          have hzero_a := hno_branch a.1 (hall_vis.symm ▸ Finset.mem_univ a.1)
          omega
        have hDsubC : D ⊆ C.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hE'emp
        have hCsubD : C.toFinset ⊆ D := fun a ha => hC.2.2.1 a (List.mem_toFinset.mp ha)
        exact hfull (Finset.Subset.antisymm hCsubD hDsubC)
      obtain ⟨v₀, hv₀Vis, hv₀Pos⟩ := hex_branch
      rcases Finset.mem_image.mp hv₀Vis with ⟨a_vis, ha_visF, ha_fst⟩
      obtain ⟨idx, hidx, ha_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha_visF)
      have hidx_fst : (C[idx]'hidx).1 = v₀ := by rw [ha_eq, ha_fst]
      obtain ⟨_, hCr_trail, hCr_ends⟩ := rotate_closedTrail hC hidx
      let Cr := C.drop idx ++ C.take idx
      have hCr_toFin : Cr.toFinset = C.toFinset := (rotate_closedTrail hC hidx).1
      obtain ⟨C', hC'_trail, hC'_ends⟩ := exists_closedTrail_from hbal' hv₀Pos
      -- Splice `C_new := C' ++ Cr`!
      let C_new := C' ++ Cr
      have hlen' : 0 < C'.length := hC'_trail.1
      have hlen_r : 0 < Cr.length := hCr_trail.1
      have hlen_new : 0 < C_new.length := by simp [C_new, hlen']
      have hnodup_new : C_new.Nodup := by
        rw [List.nodup_append]
        refine ⟨hC'_trail.2.1, hCr_trail.2.1, fun x hx y hy hEq => ?_⟩
        subst hEq
        have hxE' : x ∈ E' := hC'_trail.2.2.1 x hx
        have hxCr : x ∈ C.toFinset := hCr_toFin ▸ List.mem_toFinset.mpr hy
        exact (Finset.mem_sdiff.mp hxE').2 hxCr
      have hsub_new : ∀ a ∈ C_new, a ∈ D := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact (Finset.mem_sdiff.mp (hC'_trail.2.2.1 a h1)).1
        · exact hCr_trail.2.2.1 a h2
      have hcyc_new : ∀ (i : ℕ) (hi : i < C_new.length),
          (C_new[i]'hi).2 =
          (C_new[(i + 1) % C_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1 := by
        intro i hi
        have htot_len : C_new.length = C'.length + Cr.length := List.length_append
        have hC'0 := (hC'_ends hlen').1
        have hC'last := (hC'_ends hlen').2
        have hCr0 := (hCr_ends hlen_r).1.trans hidx_fst
        have hCrlast := (hCr_ends hlen_r).2.trans hidx_fst
        by_cases h1 : i + 1 < C'.length
        · have hi_lt : i < C'.length := Nat.lt_of_succ_lt h1
          have hmod_new : (i + 1) % C_new.length = i + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hmod_C' : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt h1
          have hc := hC'_trail.2.2.2 i hi_lt
          simp only [C_new, hmod_new, List.getElem_append_left hi_lt, List.getElem_append_left h1]
          simpa [hmod_C'] using hc
        · by_cases h2 : i + 1 = C'.length
          · -- Junction from end of `C'` to start of `Cr`!
            have hi_eq : i = C'.length - 1 := by omega
            subst hi_eq
            have hi_lt : C'.length - 1 < C'.length := Nat.sub_lt hlen' Nat.one_pos
            have hmod_new : (C'.length - 1 + 1) % C_new.length = C'.length := by
              rw [h2]; exact Nat.mod_eq_of_lt (by omega)
            simp only [C_new, hmod_new, List.getElem_append_left hi_lt,
              List.getElem_append_right (le_refl C'.length), Nat.sub_self]
            exact hC'last.trans hCr0.symm
          · -- Inside `Cr`
            have hge : C'.length ≤ i := by omega
            by_cases h3 : i + 1 < C_new.length
            · have hj1 : i - C'.length + 1 < Cr.length := by omega
              have hj0 : i - C'.length < Cr.length := Nat.lt_of_succ_lt hj1
              have hmod_new : (i + 1) % C_new.length = i + 1 := Nat.mod_eq_of_lt h3
              have hge1 : C'.length ≤ i + 1 := by omega
              have hsub1 : (i + 1) - C'.length = i - C'.length + 1 := by omega
              have hc := hCr_trail.2.2.2 (i - C'.length) hj0
              have hmod_Cr : (i - C'.length + 1) % Cr.length = (i + 1) - C'.length := by
                rw [Nat.mod_eq_of_lt hj1, hsub1]
              have hget_l : (C_new[i]'hi) = Cr[i - C'.length]'hj0 :=
                List.getElem_append_right hge
              have hget_r : (C_new[(i + 1) % C_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
                  Cr[(i + 1) - C'.length]'(hsub1.symm ▸ hj1) := by
                have hg := getElem_congr_idx C_new hmod_new (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) h3
                exact hg.trans (List.getElem_append_right hge1)
              have hg_cr := getElem_congr_idx Cr hmod_Cr (Nat.mod_lt _ hlen_r) (hsub1.symm ▸ hj1)
              rw [hget_l, hget_r]
              exact hc.trans (congrArg Prod.fst hg_cr)
            · -- Wraparound from end of `Cr` to start of `C'`!
              have hi_last : i + 1 = C_new.length := by omega
              have hmod_new : (i + 1) % C_new.length = 0 := by rw [hi_last, Nat.mod_self]
              have hj_eq : i - C'.length = Cr.length - 1 := by omega
              simp only [C_new, hmod_new, List.getElem_append_right hge,
                List.getElem_append_left hlen']
              have hlast_eq : (Cr[i - C'.length]'(by omega)).2 =
                  (Cr[Cr.length - 1]'(Nat.sub_lt hlen_r Nat.one_pos)).2 := by
                congr 2
              rw [hlast_eq]
              exact hCrlast.trans hC'0.symm
      have hCr_len_eq : Cr.length = C.length := by
        dsimp only [Cr]; rw [List.length_append, List.length_drop, List.length_take]; omega
      have hnew_le_D : C_new.length ≤ D.card := by
        rw [← List.toFinset_card_of_nodup hnodup_new]
        exact Finset.card_le_card (fun a ha => hsub_new a (List.mem_toFinset.mp ha))
      have hrem_new : D.card - C_new.length ≤ k := by
        have : C_new.length = C'.length + C.length := by
          dsimp only [C_new]; rw [List.length_append, hCr_len_eq]
        omega
      exact ih C_new ⟨hlen_new, hnodup_new, hsub_new, hcyc_new⟩ hrem_new
  let x₀ : V := Classical.arbitrary V
  obtain ⟨C₀, hC₀, _⟩ := exists_closedTrail_from hbal (hpos x₀)
  exact grow D.card C₀ hC₀ (Nat.sub_le _ _)

/-- **Parity-Flipped `±2` Orientation Theorem**: every connected, even-order, even-degree `r`-regular
simple graph (`r ≥ 2`) admits BOTH an Eulerian orientation `D` (`imbalance D v = 0`) AND a
parity-flipped orientation `D'` with `imbalance D' v = 2 ∨ imbalance D' v = -2` for all `v : V`. -/
lemma exists_eulerian_and_pm_two_orientations (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hevenV : Even (Fintype.card V))
    {r : ℕ} (hr_pos : 0 < r) (hr_even : Even r) (hreg : G.IsRegularOfDegree r) :
    ∃ D D' : Finset (V × V),
      IsOrientation G D ∧
      IsOrientation G D' ∧
      (∀ v : V, outDeg D v = r / 2 ∧ inDeg D v = r / 2) ∧
      (∀ v : V, imbalance D' v = 2 ∨ imbalance D' v = -2) := by
  classical
  have hNE : Nonempty V := hconn.nonempty
  obtain ⟨D, hD, hD_abs⟩ := exists_balanced_orientation G
  have hD_half : ∀ v : V, outDeg D v = r / 2 ∧ inDeg D v = r / 2 := by
    intro v
    have hsum : outDeg D v + inDeg D v = r := (outDeg_add_inDeg hD v).trans (hreg v)
    have habs := hD_abs v
    rcases hr_even with ⟨k, rfl⟩
    dsimp only [imbalance] at habs
    have h1 : -1 ≤ (outDeg D v : ℤ) - (inDeg D v : ℤ) ∧
        (outDeg D v : ℤ) - (inDeg D v : ℤ) ≤ 1 := abs_le.mp habs
    omega
  have hD_bal : ∀ v : V, outDeg D v = inDeg D v :=
    fun v => (hD_half v).1.trans (hD_half v).2.symm
  have hr_ge2 : 2 ≤ r := by rcases hr_even with ⟨k, rfl⟩; omega
  have hD_pos : ∀ v : V, 0 < outDeg D v := by
    intro v; rw [(hD_half v).1]; omega
  obtain ⟨C, hC_trail, hC_toFin⟩ := exists_directed_euler_circuit G hconn hD hD_bal hD_pos
  rcases hC_trail with ⟨hL_pos, hC_nodup, hC_sub, hC_cyc⟩
  let L := C.length
  -- First departure index `pos v : Fin L` of each vertex `v : V`
  have hdep_ne : ∀ v : V, ((Finset.univ : Finset (Fin L)).filter (fun i => (C[i.1]'i.2).1 = v)).Nonempty := by
    intro v
    obtain ⟨a, ha_f⟩ := Finset.card_pos.mp (hD_pos v)
    rcases Finset.mem_filter.mp ha_f with ⟨haD, ha_fst⟩
    have haC : a ∈ C := List.mem_toFinset.mp (hC_toFin.symm ▸ haD)
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp haC
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ ha_fst⟩⟩
  let pos : V → Fin L := fun v =>
    ((Finset.univ : Finset (Fin L)).filter (fun i => (C[i.1]'i.2).1 = v)).min' (hdep_ne v)
  have hpos_fst : ∀ v : V, (C[(pos v).1]'(pos v).2).1 = v := fun v =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hdep_ne v))).2
  have hpos_le : ∀ (v : V) (i : Fin L), (C[i.1]'i.2).1 = v → pos v ≤ i := fun v i hi =>
    Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hpos_inj : Function.Injective pos := fun v₁ v₂ hEq => by
    rw [← hpos_fst v₁, ← hpos_fst v₂, hEq]
  -- Boolean parity flip predicate: `rev i` is true iff `# {v : V | (pos v).1 ≤ i.1}` is odd
  let countLE : ℕ → ℕ := fun m => (Finset.univ.filter (fun v : V => (pos v).1 ≤ m)).card
  let rev : Fin L → Bool := fun i => (countLE i.1) % 2 == 1
  let sgn : Fin L → ℤ := fun i => if rev i then -1 else 1
  let arc' : Fin L → V × V := fun i =>
    let a := C[i.1]'i.2
    if rev i then (a.2, a.1) else a
  have harc'_sym : ∀ i : Fin L, s((arc' i).1, (arc' i).2) = s((C[i.1]'i.2).1, (C[i.1]'i.2).2) := by
    intro i; dsimp only [arc']; split_ifs <;> [exact Sym2.eq_swap; rfl]
  have harc'_inj : Function.Injective arc' := by
    intro i₁ i₂ hEq
    have hs : s((C[i₁.1]'i₁.2).1, (C[i₁.1]'i₁.2).2) = s((C[i₂.1]'i₂.2).1, (C[i₂.1]'i₂.2).2) := by
      rw [← harc'_sym i₁, ← harc'_sym i₂, hEq]
    have ha₁D : C[i₁.1]'i₁.2 ∈ D := hC_sub _ (List.getElem_mem i₁.2)
    have ha₂D : C[i₂.1]'i₂.2 ∈ D := hC_sub _ (List.getElem_mem i₂.2)
    have haEq : C[i₁.1]'i₁.2 = C[i₂.1]'i₂.2 :=
      orientation_arc_eq_of_sym2 hD ha₁D ha₂D hs
    exact Fin.ext ((List.Nodup.getElem_inj_iff hC_nodup).mp haEq)
  let D' : Finset (V × V) := Finset.univ.map ⟨arc', harc'_inj⟩
  have hD'_or : IsOrientation G D' := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
      change G.Adj (arc' i).1 (arc' i).2
      have haD : C[i.1]'i.2 ∈ D := hC_sub _ (List.getElem_mem i.2)
      have hadj := hD.1 _ haD
      dsimp only [arc']
      split_ifs
      · exact hadj.symm
      · exact hadj
    · intro u v hadj
      have hexD : (u, v) ∈ D ∨ (v, u) ∈ D := by
        rcases hD.2 u v hadj with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      have hex_i : ∃ i : Fin L, s((C[i.1]'i.2).1, (C[i.1]'i.2).2) = s(u, v) := by
        rcases hexD with h | h
        · obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hC_toFin.symm ▸ h))
          exact ⟨⟨k, hk⟩, by rw [hEq]⟩
        · obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hC_toFin.symm ▸ h))
          exact ⟨⟨k, hk⟩, by rw [hEq, Sym2.eq_swap]⟩
      obtain ⟨i₀, hi₀_sym⟩ := hex_i
      have hi₀_uniq : ∀ i : Fin L, s((arc' i).1, (arc' i).2) = s(u, v) → i = i₀ := by
        intro i hi_sym
        rw [harc'_sym] at hi_sym
        have hs := hi_sym.trans hi₀_sym.symm
        have haD := hC_sub _ (List.getElem_mem i.2)
        have ha₀D := hC_sub _ (List.getElem_mem i₀.2)
        have haEq : C[i.1]'i.2 = C[i₀.1]'i₀.2 :=
          orientation_arc_eq_of_sym2 hD haD ha₀D hs
        exact Fin.ext ((List.Nodup.getElem_inj_iff hC_nodup).mp haEq)
      have hne_uv : u ≠ v := G.ne_of_adj hadj
      have hi₀_arc' : arc' i₀ = (u, v) ∨ arc' i₀ = (v, u) := by
        have hs : s((arc' i₀).1, (arc' i₀).2) = s(u, v) := (harc'_sym i₀).trans hi₀_sym
        rcases a1 : arc' i₀ with ⟨x, y⟩
        rw [a1] at hs
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi₀_arc' with huv | hvu
      · left
        refine ⟨Finset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, huv⟩, ?_⟩
        intro hm
        rcases Finset.mem_map.mp hm with ⟨i, _, hiEq⟩
        change arc' i = (v, u) at hiEq
        have his : s((arc' i).1, (arc' i).2) = s(u, v) := by rw [hiEq, Sym2.eq_swap]
        have hii₀ := hi₀_uniq i his
        subst hii₀
        exact hne_uv (congrArg Prod.fst (huv.symm.trans hiEq))
      · right
        refine ⟨Finset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, hvu⟩, ?_⟩
        intro hm
        rcases Finset.mem_map.mp hm with ⟨i, _, hiEq⟩
        change arc' i = (u, v) at hiEq
        have his : s((arc' i).1, (arc' i).2) = s(u, v) := by rw [hiEq]
        have hii₀ := hi₀_uniq i his
        subst hii₀
        exact hne_uv (congrArg Prod.fst (hiEq.symm.trans hvu))
  refine ⟨D, D', hD, hD'_or, hD_half, ?_⟩
  intro w
  have hout_sum : (outDeg D' w : ℤ) = ∑ i : Fin L, if (arc' i).1 = w then 1 else 0 := by
    dsimp only [outDeg, D']
    rw [Finset.filter_map, Finset.card_map, Finset.card_filter]
    push_cast; rfl
  have hin_sum : (inDeg D' w : ℤ) = ∑ i : Fin L, if (arc' i).2 = w then 1 else 0 := by
    dsimp only [inDeg, D']
    rw [Finset.filter_map, Finset.card_map, Finset.card_filter]
    push_cast; rfl
  have hterm_eq : ∀ i : Fin L,
      ((if (arc' i).1 = w then (1 : ℤ) else 0) - (if (arc' i).2 = w then 1 else 0)) =
      sgn i * (if (C[i.1]'i.2).1 = w then 1 else 0) -
      sgn i * (if (C[i.1]'i.2).2 = w then 1 else 0) := by
    intro i
    dsimp only [arc', sgn]
    by_cases hr : rev i = true
    · simp only [hr, ↓reduceIte]
      split_ifs <;> ring
    · have hr' : rev i = false := Bool.eq_false_iff.mpr hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> ring
  have hL0 : 0 < L := hL_pos
  let prev : Fin L ≃ Fin L :=
    { toFun := fun j => ⟨(j.1 + L - 1) % L, Nat.mod_lt _ hL0⟩
      invFun := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hL0⟩
      left_inv := fun ⟨j, hj⟩ => by
        apply Fin.ext; dsimp only
        by_cases hj0 : j = 0
        · subst hj0
          rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hL0 Nat.one_pos),
            Nat.sub_add_cancel hL0, Nat.mod_self]
        · have hjm1 : j - 1 < L := by omega
          have heq1 : j + L - 1 = (j - 1) + L := by omega
          have heq2 : j - 1 + 1 = j := by omega
          rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hjm1, heq2, Nat.mod_eq_of_lt hj]
      right_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext; dsimp only
        by_cases hlast : i + 1 = L
        · have hm : (i + 1) % L = 0 := by rw [hlast, Nat.mod_self]
          rw [hm, zero_add]
          have hs : L - 1 = i := by omega
          rw [hs, Nat.mod_eq_of_lt hi]
        · have hip1 : i + 1 < L := by omega
          have ha : i + 1 + L - 1 = i + L := by omega
          rw [Nat.mod_eq_of_lt hip1, ha, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hprev_snd : ∀ j : Fin L, (C[(prev j).1]'(prev j).2).2 = (C[j.1]'j.2).1 := by
    intro j
    have hc := hC_cyc (prev j).1 (prev j).2
    have hinv : prev.symm (prev j) = j := prev.symm_apply_apply j
    have hval : ((prev j).1 + 1) % C.length = j.1 := congrArg Fin.val hinv
    have hget := getElem_congr_idx C hval (Nat.mod_lt _ hL_pos) j.2
    exact hc.trans (congrArg Prod.fst hget)
  have hreidx : ∑ i : Fin L, sgn i * (if (C[i.1]'i.2).2 = w then (1 : ℤ) else 0) =
      ∑ j : Fin L, sgn (prev j) * (if (C[j.1]'j.2).1 = w then 1 else 0) := by
    refine Fintype.sum_equiv prev.symm _ _ fun i => ?_
    have hp : prev (prev.symm i) = i := prev.apply_symm_apply i
    have hsnd := hprev_snd (prev.symm i)
    rw [hp] at hsnd ⊢
    rw [hsnd]
  have himb_sum : imbalance D' w =
      ∑ j : Fin L, (sgn j - sgn (prev j)) * (if (C[j.1]'j.2).1 = w then 1 else 0) := by
    dsimp only [imbalance]
    rw [hout_sum, hin_sum, ← Finset.sum_sub_distrib]
    simp_rw [hterm_eq]
    rw [Finset.sum_sub_distrib, hreidx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hvanish : ∀ j : Fin L, j ≠ pos w →
      (sgn j - sgn (prev j)) * (if (C[j.1]'j.2).1 = w then 1 else 0) = 0 := by
    intro j hj_ne
    by_cases hjw : (C[j.1]'j.2).1 = w
    · have hle : pos w ≤ j := hpos_le w j hjw
      have hlt : (pos w).1 < j.1 := lt_of_le_of_ne hle (fun h => hj_ne (Fin.ext h.symm))
      have hj_pos : 0 < j.1 := Nat.zero_lt_of_lt hlt
      have hj_lt : j.1 < L := j.2
      have hprev_val : (prev j).1 = j.1 - 1 := by
        change (j.1 + L - 1) % L = j.1 - 1
        have heq1 : j.1 + L - 1 = (j.1 - 1) + L := by omega
        rw [heq1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hno_pos : ∀ v : V, (pos v).1 ≠ j.1 := by
        intro v hvEq
        have hfin : pos v = j := Fin.ext hvEq
        have hvw : v = w := by rw [← hpos_fst v, hfin, hjw]
        subst hvw
        exact hj_ne hfin.symm
      have hcnt_eq : countLE j.1 = countLE (prev j).1 := by
        dsimp only [countLE]
        rw [hprev_val]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne_v := hno_pos v
        omega
      have hrev_eq : rev j = rev (prev j) := by
        dsimp only [rev]; rw [hcnt_eq]
      have hsgn_eq : sgn j = sgn (prev j) := by
        dsimp only [sgn]; rw [hrev_eq]
      rw [hsgn_eq, sub_self, zero_mul]
    · simp [hjw]
  rw [himb_sum, Finset.sum_eq_single (pos w) (fun j _ hj => hvanish j hj)
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [hpos_fst w, ↓reduceIte, mul_one]
  let j₀ := pos w
  by_cases hj₀_zero : j₀.1 = 0
  · have hcnt0 : countLE j₀.1 = 1 := by
      rw [hj₀_zero]
      dsimp only [countLE]
      rw [Finset.card_eq_one]
      refine ⟨w, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      · intro v hv
        have hv0 : (pos v).1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hv).2
        exact hpos_inj (Fin.ext (hv0.trans hj₀_zero.symm))
    have hprev0 : (prev j₀).1 = L - 1 := by
      change (j₀.1 + L - 1) % L = L - 1
      rw [hj₀_zero, zero_add]
      exact Nat.mod_eq_of_lt (Nat.sub_lt hL0 Nat.one_pos)
    have hcnt_all : countLE (prev j₀).1 = Fintype.card V := by
      rw [hprev0]
      dsimp only [countLE]
      have heq_u : Finset.univ.filter (fun v : V => (pos v).1 ≤ L - 1) = Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_sub_one_of_lt (pos v).2
      rw [heq_u, Finset.card_univ]
    have hrev0 : rev j₀ = true := by dsimp only [rev]; rw [hcnt0]; rfl
    have hrev_prev : rev (prev j₀) = false := by
      dsimp only [rev]; rw [hcnt_all]
      rcases hevenV with ⟨m, hm⟩
      have hmod_ev : Fintype.card V % 2 = 0 := by omega
      rw [hmod_ev]; rfl
    right
    dsimp only [sgn]
    rw [hrev0, hrev_prev]
    norm_num
  · have hj₀_lt : j₀.1 < L := j₀.2
    have hprev_val : (prev j₀).1 = j₀.1 - 1 := by
      change (j₀.1 + L - 1) % L = j₀.1 - 1
      have heq1 : j₀.1 + L - 1 = (j₀.1 - 1) + L := by omega
      rw [heq1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hcnt_succ : countLE j₀.1 = countLE (prev j₀).1 + 1 := by
      dsimp only [countLE]
      rw [hprev_val]
      have heq_ins : Finset.univ.filter (fun v : V => (pos v).1 ≤ j₀.1) =
          insert w (Finset.univ.filter (fun v : V => (pos v).1 ≤ j₀.1 - 1)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          by_cases hEq : (pos v).1 = j₀.1
          · exact Or.inl (hpos_inj (Fin.ext hEq))
          · exact Or.inr (by omega)
        · rintro (rfl | hle)
          · exact le_rfl
          · omega
      have hnotMem : w ∉ Finset.univ.filter (fun v : V => (pos v).1 ≤ j₀.1 - 1) := by
        intro hm
        have hle := (Finset.mem_filter.mp hm).2
        change j₀.1 ≤ j₀.1 - 1 at hle
        omega
      rw [heq_ins, Finset.card_insert_of_notMem hnotMem]
    by_cases hpar : countLE (prev j₀).1 % 2 = 1
    · have hpar0 : countLE j₀.1 % 2 = 0 := by rw [hcnt_succ]; omega
      have hr1 : rev (prev j₀) = true := by dsimp only [rev]; simp [hpar]
      have hr2 : rev j₀ = false := by dsimp only [rev]; simp [hpar0]
      left
      dsimp only [sgn]; rw [hr1, hr2]; norm_num
    · have hpar_prev : countLE (prev j₀).1 % 2 = 0 := by omega
      have hpar1 : countLE j₀.1 % 2 = 1 := by rw [hcnt_succ]; omega
      have hr1 : rev (prev j₀) = false := by dsimp only [rev]; simp [hpar_prev]
      have hr2 : rev j₀ = true := by dsimp only [rev]; simp [hpar1]
      right
      dsimp only [sgn]; rw [hr1, hr2]; norm_num

end DirectedEulerAndParityFlip

section OddMultiplicityRegularArcs

/-- **Positive Regime for Uniform Regular Blowups (Odd Multiplicity)**: if `G` is a connected,
even-order, `r`-regular finite simple graph (`r ≥ 1`), `t ≥ 1` is odd, and `r ≤ t * Nat.gcd r 2`,
then `uniformBlowup G t` admits a proper edge coloring from every block-list assignment of size at
least `r * t`. -/
theorem odd_multiplicity_regular_hasBlockListEdgeColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hevenV : Even (Fintype.card V))
    {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t) (ht_odd : Odd t)
    (hreg : G.IsRegularOfDegree r) (hthresh : r ≤ t * Nat.gcd r 2) :
    HasBlockListEdgeColoring G (fun _ => t) (r * t) := by
  classical
  rcases Nat.even_or_odd r with hr_even | hr_odd
  · -- Case 1: `Even r`, so `Nat.gcd r 2 = 2` and `r ≤ 2 * t` (hence `r / 2 ≤ t`)
    have hgcd : Nat.gcd r 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp hr_even)
    rw [hgcd] at hthresh
    have htwo_half : 2 * (r / 2) = r := by rcases hr_even with ⟨k, rfl⟩; omega
    obtain ⟨D, D', hD, hD', hD_half, hD'_pm2⟩ :=
      exists_eulerian_and_pm_two_orientations G hconn hevenV hr_pos hr_even hreg
    -- Signed direction indicators `σD, σD' : V → V → ℤ` in `{-1, 0, 1}`
    let σ : Finset (V × V) → V → V → ℤ := fun A u v =>
      if (u, v) ∈ A then 1 else if (v, u) ∈ A then -1 else 0
    have hσ_anti : ∀ (A : Finset (V × V)) {u v : V}, IsOrientation G A → G.Adj u v →
        σ A u v + σ A v u = 0 ∧ (σ A u v = 1 ∨ σ A u v = -1) := by
      intro A u v hA hadj
      rcases hA.2 u v hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [σ, h1, h2]
      · simp [σ, h1, h2]
    have hσ_sum : ∀ (A : Finset (V × V)) (hA : IsOrientation G A) (v : V),
        ∑ u ∈ G.neighborFinset v, σ A v u = imbalance A v := by
      intro A hA v
      let outS := (G.neighborFinset v).filter (fun u => (v, u) ∈ A)
      let inS := (G.neighborFinset v).filter (fun u => (u, v) ∈ A)
      have hpart : G.neighborFinset v = outS ∪ inS := by
        ext u
        simp only [outS, inS, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hadj
          rcases hA.2 v u hadj with ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl ⟨hadj, h⟩
          · exact Or.inr ⟨hadj, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint outS inS := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        rcases hA.2 v u (hA.1 _ hm1) with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn hm2
        · exact hn hm1
      have hout_c : outS.card = outDeg A v := by
        symm
        refine Finset.card_bij (fun (a : V × V) _ => a.2)
          (fun a ha => by
            rcases Finset.mem_filter.mp ha with ⟨haA, rfl⟩
            exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hA.1 _ haA), haA⟩)
          (fun a₁ ha₁ a₂ ha₂ hEq => Prod.ext
            ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm) hEq)
          (fun u hu => ⟨(v, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
      have hin_c : inS.card = inDeg A v := by
        symm
        refine Finset.card_bij (fun (a : V × V) _ => a.1)
          (fun a ha => by
            rcases Finset.mem_filter.mp ha with ⟨haA, rfl⟩
            exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hA.1 _ haA).symm, haA⟩)
          (fun a₁ ha₁ a₂ ha₂ hEq => Prod.ext hEq
            ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm))
          (fun u hu => ⟨(u, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
      rw [hpart, Finset.sum_union hdisj]
      have hs1 : ∑ u ∈ outS, σ A v u = (outS.card : ℤ) := by
        calc ∑ u ∈ outS, σ A v u = ∑ _u ∈ outS, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hm := (Finset.mem_filter.mp hu).2
              simp [σ, hm]
          _ = (outS.card : ℤ) := by simp
      have hs2 : ∑ u ∈ inS, σ A v u = - (inS.card : ℤ) := by
        calc ∑ u ∈ inS, σ A v u = ∑ _u ∈ inS, (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hm := (Finset.mem_filter.mp hu).2
              have hnot : (v, u) ∉ A := by
                rcases hA.2 v u (hA.1 _ hm).symm with ⟨_, hn⟩ | ⟨_, hn⟩
                · exact (hn hm).elim
                · exact hn
              simp [σ, hnot, hm]
          _ = - (inS.card : ℤ) := by simp
      rw [hs1, hs2, hout_c, hin_c]
      rfl
    -- Use an opaque natural witness `rh` with `2 * rh = r` so `push_cast` never introduces `/ 2`!
    obtain ⟨rh, hrh2⟩ : ∃ rh : ℕ, r = 2 * rh := by
      rcases hr_even with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    have hrh_eq : r / 2 = rh := by omega
    have hrh_le_t : rh ≤ t := by omega
    let corr : ℤ := if Even rh then 1 else 0
    let w2 : V → V → ℤ := fun u v =>
      if G.Adj u v then (t : ℤ) ^ 2 + σ D' u v * (t : ℤ) * (rh : ℤ) + corr * σ D u v
      else 0
    have hw2_nonneg_even : ∀ u v : V, 0 ≤ w2 u v ∧ 2 ∣ w2 u v := by
      intro u v
      by_cases hadj : G.Adj u v
      · dsimp only [w2]
        simp only [hadj, ↓reduceIte]
        have hs' := (hσ_anti D' hD' hadj).2
        have hs := (hσ_anti D hD hadj).2
        rcases ht_odd with ⟨kt, hkt⟩
        rcases Nat.even_or_odd rh with hrh_even | hrh_odd
        · have hcorr : corr = 1 := by simp only [corr, hrh_even, ↓reduceIte]
          rcases hrh_even with ⟨kh, hkh⟩
          have hstrict : rh + 1 ≤ t := by omega
          have ht_ge : (rh : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast hstrict
          have ht_pos_z : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_pos
          have hkh_le : kh ≤ kt := by omega
          rw [hcorr]
          rcases hs' with h1 | h1 <;> rcases hs with h2 | h2
          · rw [h1, h2]
            refine ⟨by nlinarith, ⟨(2 * kt ^ 2 + 2 * kt + 2 * kt * kh + kh + 1 : ℕ), ?_⟩⟩
            push_cast [hkt, hkh]; ring
          · rw [h1, h2]
            refine ⟨by nlinarith, ⟨(2 * kt ^ 2 + 2 * kt + 2 * kt * kh + kh : ℕ), ?_⟩⟩
            push_cast [hkt, hkh]; ring
          · rw [h1, h2]
            have hdiff : (t : ℤ) ^ 2 - (t : ℤ) * (rh : ℤ) + 1 =
                (t : ℤ) * ((t : ℤ) - (rh : ℤ) - 1) + (t : ℤ) + 1 := by ring
            refine ⟨by nlinarith, ⟨(2 * kt + 1) * (kt - kh) + kt + 1, ?_⟩⟩
            push_cast [Nat.cast_sub hkh_le, hkt, hkh]; ring
          · rw [h1, h2]
            have hdiff : (t : ℤ) ^ 2 - (t : ℤ) * (rh : ℤ) - 1 =
                (t : ℤ) * ((t : ℤ) - (rh : ℤ) - 1) + ((t : ℤ) - 1) := by ring
            refine ⟨by nlinarith, ⟨(2 * kt + 1) * (kt - kh) + kt, ?_⟩⟩
            push_cast [Nat.cast_sub hkh_le, hkt, hkh]; ring
        · have hnot_ev : ¬ Even rh := Nat.not_even_iff_odd.mpr hrh_odd
          have hcorr : corr = 0 := by simp only [corr, hnot_ev, ↓reduceIte]
          rcases hrh_odd with ⟨kh, hkh⟩
          have hrh_le_z : (rh : ℤ) ≤ (t : ℤ) := by exact_mod_cast hrh_le_t
          have ht_pos_z : (0 : ℤ) ≤ (t : ℤ) := by positivity
          have hkh_le : kh ≤ kt := by omega
          rw [hcorr]
          rcases hs' with h1 | h1
          · rw [h1]
            refine ⟨by nlinarith, ⟨(2 * kt + 1) * (kt + kh + 1), ?_⟩⟩
            push_cast [hkt, hkh]; ring
          · rw [h1]
            refine ⟨by nlinarith, ⟨(2 * kt + 1) * (kt - kh), ?_⟩⟩
            push_cast [Nat.cast_sub hkh_le, hkt, hkh]; ring
      · simp [w2, hadj]
    let m : V → V → ℕ := fun u v => ((w2 u v) / 2).toNat
    have hm_cast : ∀ u v : V, ((m u v : ℕ) : ℤ) * 2 = w2 u v := by
      intro u v
      rcases hw2_nonneg_even u v with ⟨hnn, ⟨q, hq⟩⟩
      have hq_nn : 0 ≤ q := by omega
      dsimp only [m]
      rw [hq, Int.mul_ediv_cancel_left q (by decide : (2 : ℤ) ≠ 0), Int.toNat_of_nonneg hq_nn]
      ring
    have hm_zero : ∀ u v : V, ¬ G.Adj u v → m u v = 0 := by
      intro u v h
      dsimp only [m, w2]
      simp [h]
    have hm_pair : ∀ u v : V, G.Adj u v → m u v + m v u = t * t := by
      intro u v hadj
      apply Int.ofNat.inj
      change ((m u v + m v u : ℕ) : ℤ) = ((t * t : ℕ) : ℤ)
      have h1 := hm_cast u v
      have h2 := hm_cast v u
      have ha' := (hσ_anti D' hD' hadj).1
      have ha := (hσ_anti D hD hadj).1
      have hw_sum : w2 u v + w2 v u = 2 * (t : ℤ) ^ 2 := by
        dsimp only [w2]
        simp only [hadj, hadj.symm, ↓reduceIte]
        linear_combination ((t : ℤ) * (rh : ℤ)) * ha' + corr * ha
      push_cast
      linarith
    let kL : V → ℕ := fun v => if imbalance D' v = 2 then (t + 1) / 2 else (t - 1) / 2
    have hout_eq_all : ∀ v : V, ∑ u : V, m v u = r * t * kL v := by
      intro v
      apply Int.ofNat.inj
      change ((∑ u : V, m v u : ℕ) : ℤ) = ((r * t * kL v : ℕ) : ℤ)
      have hsum_z : ((∑ u : V, m v u : ℕ) : ℤ) * 2 = ∑ u ∈ G.neighborFinset v, w2 v u := by
        have hsupp : ∑ u : V, m v u = ∑ u ∈ G.neighborFinset v, m v u := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          rw [SimpleGraph.mem_neighborFinset] at hu
          exact hm_zero v u hu
        rw [hsupp, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => hm_cast v u
      have hsum_eval : ∑ u ∈ G.neighborFinset v, w2 v u =
          (r : ℤ) * (t : ℤ) ^ 2 + imbalance D' v * (t : ℤ) * (rh : ℤ) := by
        have heq_f : ∑ u ∈ G.neighborFinset v, w2 v u =
            ∑ u ∈ G.neighborFinset v,
              ((t : ℤ) ^ 2 + σ D' v u * (t : ℤ) * (rh : ℤ) + corr * σ D v u) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
          simp [w2, hadj]
        rw [heq_f, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hc_deg : (G.neighborFinset v).card = r := by
          rw [G.card_neighborFinset_eq_degree v, hreg v]
        have hs_const : ∑ _u ∈ G.neighborFinset v, (t : ℤ) ^ 2 = (r : ℤ) * (t : ℤ) ^ 2 := by
          simp [hc_deg]
        have hs_D' : ∑ u ∈ G.neighborFinset v, σ D' v u * (t : ℤ) * (rh : ℤ) =
            imbalance D' v * (t : ℤ) * (rh : ℤ) := by
          have : ∑ u ∈ G.neighborFinset v, σ D' v u * (t : ℤ) * (rh : ℤ) =
              (∑ u ∈ G.neighborFinset v, σ D' v u) * ((t : ℤ) * (rh : ℤ)) := by
            simp_rw [mul_assoc]; exact (Finset.sum_mul _ _ _).symm
          rw [this, hσ_sum D' hD' v]; ring
        have hs_D : ∑ u ∈ G.neighborFinset v, corr * σ D v u = 0 := by
          rw [← Finset.mul_sum, hσ_sum D hD v]
          dsimp only [imbalance]
          rw [(hD_half v).1, (hD_half v).2]; ring
        rw [hs_const, hs_D', hs_D, add_zero]
      have target_eq : ((r * t * kL v : ℕ) : ℤ) * 2 =
          (r : ℤ) * (t : ℤ) ^ 2 + imbalance D' v * (t : ℤ) * (rh : ℤ) := by
        rcases ht_odd with ⟨kt, hkt⟩
        dsimp only [kL]
        rcases hD'_pm2 v with h2 | hm2
        · simp only [h2, ↓reduceIte]
          have hk1 : (t + 1) / 2 = kt + 1 := by omega
          rw [hk1]
          push_cast [hkt, hrh2]; ring
        · rw [hm2]
          have hne2 : (-2 : ℤ) ≠ 2 := by decide
          simp only [hne2, ↓reduceIte]
          have hk2 : (t - 1) / 2 = kt := by omega
          rw [hk2]
          push_cast [hkt, hrh2]; ring
      linarith
    refine hasBlockListEdgeColoring_of_arcWeights G (fun _ => t) (fun _ => ht_pos) (r * t) m kL
      hm_zero hm_pair
      (fun v => by dsimp only [kL]; rcases ht_odd with ⟨kt, rfl⟩; split_ifs <;> omega)
      (fun v => le_of_eq (hout_eq_all v)) ?_
    intro v
    have htot_v : ∑ u : V, m v u + ∑ u : V, m u v = r * (t * t) := by
      rw [← Finset.sum_add_distrib]
      have hsupp : ∑ u : V, (m v u + m u v) = ∑ u ∈ G.neighborFinset v, (m v u + m u v) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        rw [SimpleGraph.mem_neighborFinset] at hu
        have hu' : ¬ G.Adj u v := fun h => hu h.symm
        rw [hm_zero v u hu, hm_zero u v hu']
        rfl
      rw [hsupp]
      have heq_f : ∑ u ∈ G.neighborFinset v, (m v u + m u v) =
          ∑ _u ∈ G.neighborFinset v, (t * t) :=
        Finset.sum_congr rfl fun u hu => hm_pair v u ((SimpleGraph.mem_neighborFinset G v u).mp hu)
      have hc_deg : (G.neighborFinset v).card = r := by
        rw [G.card_neighborFinset_eq_degree v, hreg v]
      rw [heq_f]; simp [hc_deg]
    have hout_v := hout_eq_all v
    have hkl_le : kL v ≤ t := by
      dsimp only [kL]; rcases ht_odd with ⟨kt, rfl⟩; split_ifs <;> omega
    have hmul_split : r * t * kL v + r * t * (t - kL v) = r * (t * t) := by
      calc r * t * kL v + r * t * (t - kL v)
          = r * t * (kL v + (t - kL v)) := (Nat.mul_add _ _ _).symm
        _ = r * t * t := by rw [Nat.add_sub_of_le hkl_le]
        _ = r * (t * t) := Nat.mul_assoc r t t
    omega
  · -- Case 2: `Odd r`, so `Nat.gcd r 2 = 1` and `r ≤ t`!
    have hgcd : Nat.gcd r 2 = 1 := by
      rcases hr_odd with ⟨kr, rfl⟩
      rw [Nat.gcd_rec]; simp
    rw [hgcd, mul_one] at hthresh
    obtain ⟨D, hD, hD_abs⟩ := exists_balanced_orientation G
    have hD_pm1 : ∀ v : V, imbalance D v = 1 ∨ imbalance D v = -1 := by
      intro v
      have hsum : outDeg D v + inDeg D v = r := (outDeg_add_inDeg hD v).trans (hreg v)
      have habs := abs_le.mp (hD_abs v)
      rcases hr_odd with ⟨kr, rfl⟩
      dsimp only [imbalance] at habs ⊢
      omega
    -- Construct explicit `a_fwd, b_rev : ℕ` without `/ 2`!
    obtain ⟨a_fwd, b_rev, hab_sum, hab_diff⟩ :
        ∃ a_fwd b_rev : ℕ, a_fwd + b_rev = t * t ∧ b_rev + t * r = a_fwd := by
      rcases ht_odd with ⟨kt, hkt⟩
      rcases hr_odd with ⟨kr, hkr⟩
      have hkr_le : kr ≤ kt := by omega
      refine ⟨(2 * kt + 1) * (kt + kr + 1), (2 * kt + 1) * (kt - kr), ?_, ?_⟩
      · zify [hkr_le]; push_cast [hkt]; ring
      · zify [hkr_le]; push_cast [hkt, hkr]; ring
    let m : V → V → ℕ := fun u v =>
      if (u, v) ∈ D then a_fwd else if (v, u) ∈ D then b_rev else 0
    have hm_zero : ∀ u v : V, ¬ G.Adj u v → m u v = 0 := by
      intro u v h
      have h1 : (u, v) ∉ D := fun hm => h (hD.1 _ hm)
      have h2 : (v, u) ∉ D := fun hm => h (hD.1 _ hm).symm
      simp [m, h1, h2]
    have hm_pair : ∀ u v : V, G.Adj u v → m u v + m v u = t * t := by
      intro u v hadj
      rcases hD.2 u v hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [m, h1, h2, ↓reduceIte]; exact hab_sum
      · simp only [m, h1, h2, ↓reduceIte]; rw [add_comm]; exact hab_sum
    let kL : V → ℕ := fun v => if imbalance D v = 1 then (t + 1) / 2 else (t - 1) / 2
    have hout_eq_all : ∀ v : V, ∑ u : V, m v u = r * t * kL v := by
      intro v
      have hout_m : ∑ u : V, m v u = outDeg D v * a_fwd + inDeg D v * b_rev := by
        let outS : Finset V := Finset.univ.filter (fun u => (v, u) ∈ D)
        let inS : Finset V := Finset.univ.filter (fun u => (u, v) ∈ D)
        have hdisj : Disjoint outS inS := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          have hm1 := (Finset.mem_filter.mp h1).2
          have hm2 := (Finset.mem_filter.mp h2).2
          rcases hD.2 v u (hD.1 _ hm1) with ⟨_, hn⟩ | ⟨_, hn⟩
          · exact hn hm2
          · exact hn hm1
        have hsupp : ∑ u : V, m v u = ∑ u ∈ outS ∪ inS, m v u := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          simp only [outS, inS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or] at hu
          simp [m, hu.1, hu.2]
        have hc_out : outS.card = outDeg D v := by
          symm
          refine Finset.card_bij (fun (a : V × V) _ => a.2)
            (fun a ha => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 ▸ (Finset.mem_filter.mp ha).1⟩)
            (fun a₁ ha₁ a₂ ha₂ hEq => Prod.ext
              ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm) hEq)
            (fun u hu => ⟨(v, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
        have hc_in : inS.card = inDeg D v := by
          symm
          refine Finset.card_bij (fun (a : V × V) _ => a.1)
            (fun a ha => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 ▸ (Finset.mem_filter.mp ha).1⟩)
            (fun a₁ ha₁ a₂ ha₂ hEq => Prod.ext hEq
              ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm))
            (fun u hu => ⟨(u, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
        rw [hsupp, Finset.sum_union hdisj]
        have hs1 : ∑ u ∈ outS, m v u = outDeg D v * a_fwd := by
          calc ∑ u ∈ outS, m v u = ∑ _u ∈ outS, a_fwd :=
                Finset.sum_congr rfl fun u hu => by simp [m, (Finset.mem_filter.mp hu).2]
            _ = outDeg D v * a_fwd := by simp [hc_out]
        have hs2 : ∑ u ∈ inS, m v u = inDeg D v * b_rev := by
          calc ∑ u ∈ inS, m v u = ∑ _u ∈ inS, b_rev := by
                refine Finset.sum_congr rfl fun u hu => ?_
                have hm := (Finset.mem_filter.mp hu).2
                have hnot : (v, u) ∉ D := fun h =>
                  Finset.disjoint_right.mp hdisj hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
                simp [m, hnot, hm]
            _ = inDeg D v * b_rev := by simp [hc_in]
        rw [hs1, hs2]
      rw [hout_m]
      have hdeg_sum : outDeg D v + inDeg D v = r := (outDeg_add_inDeg hD v).trans (hreg v)
      rcases ht_odd with ⟨kt, hkt⟩
      rcases hr_odd with ⟨kr, hkr⟩
      dsimp only [kL]
      rcases hD_pm1 v with h1 | hm1
      · simp only [h1, ↓reduceIte]
        dsimp only [imbalance] at h1
        have ho : outDeg D v = kr + 1 := by omega
        have hi : inDeg D v = kr := by omega
        have hk1 : (t + 1) / 2 = kt + 1 := by omega
        rw [ho, hi, hk1]
        have h2b : 2 * b_rev + t * r = t * t := by omega
        zify at h2b hab_diff ⊢
        push_cast [hkt, hkr] at h2b hab_diff ⊢
        nlinarith
      · have hne1 : imbalance D v ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        dsimp only [imbalance] at hm1
        have ho : outDeg D v = kr := by omega
        have hi : inDeg D v = kr + 1 := by omega
        have hk2 : (t - 1) / 2 = kt := by omega
        rw [ho, hi, hk2]
        have h2b : 2 * b_rev + t * r = t * t := by omega
        zify at h2b hab_diff ⊢
        push_cast [hkt, hkr] at h2b hab_diff ⊢
        nlinarith
    refine hasBlockListEdgeColoring_of_arcWeights G (fun _ => t) (fun _ => ht_pos) (r * t) m kL
      hm_zero hm_pair
      (fun v => by dsimp only [kL]; rcases ht_odd with ⟨kt, rfl⟩; split_ifs <;> omega)
      (fun v => le_of_eq (hout_eq_all v)) ?_
    intro v
    have htot_v : ∑ u : V, m v u + ∑ u : V, m u v = r * (t * t) := by
      rw [← Finset.sum_add_distrib]
      have hsupp : ∑ u : V, (m v u + m u v) = ∑ u ∈ G.neighborFinset v, (m v u + m u v) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        rw [SimpleGraph.mem_neighborFinset] at hu
        have hu' : ¬ G.Adj u v := fun h => hu h.symm
        rw [hm_zero v u hu, hm_zero u v hu']
        rfl
      rw [hsupp]
      have heq_f : ∑ u ∈ G.neighborFinset v, (m v u + m u v) =
          ∑ _u ∈ G.neighborFinset v, (t * t) :=
        Finset.sum_congr rfl fun u hu => hm_pair v u ((SimpleGraph.mem_neighborFinset G v u).mp hu)
      have hc_deg : (G.neighborFinset v).card = r := by
        rw [G.card_neighborFinset_eq_degree v, hreg v]
      rw [heq_f]; simp [hc_deg]
    have hout_v := hout_eq_all v
    have hkl_le : kL v ≤ t := by
      dsimp only [kL]; rcases ht_odd with ⟨kt, rfl⟩; split_ifs <;> omega
    have hmul_split : r * t * kL v + r * t * (t - kL v) = r * (t * t) := by
      calc r * t * kL v + r * t * (t - kL v)
          = r * t * (kL v + (t - kL v)) := (Nat.mul_add _ _ _).symm
        _ = r * t * t := by rw [Nat.add_sub_of_le hkl_le]
        _ = r * (t * t) := Nat.mul_assoc r t t
    omega

end OddMultiplicityRegularArcs

end TruthMines.Results.TotalColoringIndependentBlowups
