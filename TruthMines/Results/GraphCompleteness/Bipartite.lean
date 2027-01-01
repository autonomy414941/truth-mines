module

public import TruthMines.Results.GraphCompleteness.Local
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rigidity at local fractional cost two

In a finite graph, choose a palette of cost sufficiently close to two.
A single colour then hits every edge. Compactness of the product of
two-point spaces gives a two-colouring of the entire graph.
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum Finset
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

variable {G : Graph}

private theorem few_misses {m a b : ℕ} (p : 0 < b) (h : b ≤ a)
    (close : (a : ℝ) / b < 2 + 1 / (m + 1 : ℝ)) : m * (a - 2*b) < a := by
  by_cases e : 2*b ≤ a
  · have bp : (0 : ℝ) < b := Nat.cast_pos.mpr p
    have d := (div_lt_iff₀ bp).mp close
    rw [add_mul, ← sub_lt_iff_lt_add', div_mul_eq_mul_div, one_mul,
        lt_div_iff₀ (by positivity)] at d
    have s : 2 * (b : ℝ) ≤ a := by exact_mod_cast e
    have r : (m : ℝ) * ((a : ℝ) - 2*b) < a := by nlinarith
    rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_sub e, Nat.cast_mul, Nat.cast_ofNat]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge e), mul_zero]
    exact p.trans_le h

theorem finite_two (g : G.Small) (h : frac G ≤ 2) : G.Maps (.clique 2) := by
  rcases isEmpty_or_nonempty G.V with eg | ⟨v⟩
  · exact ⟨isEmptyElim, fun x => isEmptyElim x⟩
  have : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  let m := Fintype.card (G.V × G.V)
  obtain ⟨_, ⟨P, rfl⟩, close⟩ := exists_lt_of_csInf_lt (costs_nonempty g)
    (h.trans_lt (lt_add_of_pos_right (2 : ℝ) (by positivity : 0 < 1 / (m+1 : ℝ))))
  have size := (P.many (Classical.choice v)).trans (card_le_card (P.sub _))
  let bad (e : G.V × G.V) :=
    if G.D.Adj e.1 e.2 then P.S \ (P.p e.1 ∪ P.p e.2) else ∅
  have few : #(univ.biUnion bad) < #P.S := calc
    _ ≤ ∑ e, #(bad e) := card_biUnion_le
    _ ≤ ∑ _ : G.V × G.V, (#P.S - 2*P.b) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ _
      change #(if G.D.Adj x y then P.S \ (P.p x ∪ P.p y) else ∅) ≤ _
      split
      next a =>
        rw [card_sdiff_of_subset (union_subset (P.sub x) (P.sub y)),
          card_union_of_disjoint (P.sep a), two_mul]
        exact Nat.sub_le_sub_left (add_le_add (P.many x) (P.many y)) _
      next => simp
    _ = m * (#P.S - 2*P.b) := by simp [m]
    _ < _ := few_misses P.pos size close
  obtain ⟨i, hi, good⟩ := exists_mem_notMem_of_card_lt_card few
  let c (x : G.V) := if i ∈ P.p x then (1 : Fin 2) else 0
  refine ⟨c, fun x y e => ?_⟩
  have hit : i ∈ P.p x ∪ P.p y := by
    by_contra miss
    apply good
    apply mem_biUnion.mpr
    exact ⟨(x,y), mem_univ _, by simpa [bad, e] using mem_sdiff.mpr ⟨hi, miss⟩⟩
  change c x ≠ c y
  rcases mem_union.mp hit with left | right
  · have no := disjoint_left.mp (P.sep e) left
    simp [c, left, no]
  · have no := disjoint_left.mp (P.sep e).symm right
    simp [c, right, no]

theorem local_two (g : G.Eligible) (h : localCost G ≤ 2) : G.Maps (.clique 2) := by
  let good (e : G.V × G.V) : Set (G.V → Fin 2) :=
    {c | G.D.Adj e.1 e.2 → c e.1 ≠ c e.2}
  have closed (e : G.V × G.V) : IsClosed (good e) := by
    let s : Set (Fin 2 × Fin 2) := {u | G.D.Adj e.1 e.2 → u.1 ≠ u.2}
    have hc : Continuous (fun c : G.V → Fin 2 => (c e.1, c e.2)) :=
      (continuous_apply e.1).prodMk (continuous_apply e.2)
    exact (isClosed_discrete s).preimage hc
  have ok (E : Finset (G.V × G.V)) : (⋂ e ∈ E, good e).Nonempty := by
    let s := E.image Prod.fst ∪ E.image Prod.snd
    let A := Graph.induced G (s : Set G.V)
    have a : A.Small := inferInstanceAs (Finite s)
    obtain ⟨f, hf⟩ := finite_two a ((le_localCost g a (Graph.induced_maps _ _)).trans h)
    let c (x : G.V) : Fin 2 := if hx : x ∈ s then f ⟨x, hx⟩ else 0
    refine ⟨c, Set.mem_iInter₂.mpr ?_⟩
    rintro ⟨x,y⟩ e
    have hx : x ∈ s := mem_union_left _ (mem_image.mpr ⟨(x,y), e, rfl⟩)
    have hy : y ∈ s := mem_union_right _ (mem_image.mpr ⟨(x,y), e, rfl⟩)
    change G.D.Adj x y → c x ≠ c y
    intro adj
    simp [c, hx, hy]
    exact hf (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) adj
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty closed ok
  exact ⟨c, fun x y e => (Set.mem_iInter.mp hc (x,y)) e⟩

end TruthMines.Results.GraphCompleteness
