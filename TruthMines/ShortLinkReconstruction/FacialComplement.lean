module

public import TruthMines.ShortLinkReconstruction.ClosedTriangleDual
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# The complement of a facial dual circuit is connected
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

/-- A path connecting two retained nodes cannot use a deleted node that
has at most one neighbour. -/
theorem connected_induce_remove_leaves {X : Type*} (G : SimpleGraph X) (hG : G.Connected)
    (R : Set X) (hR : R.Nonempty)
    (hleaf : ∀ ⦃x a b⦄, x ∉ R → G.Adj x a → G.Adj x b → a = b) :
    (G.induce R).Connected := by
  classical
  refine { preconnected := ?_, nonempty := hR.to_subtype }
  intro a b
  obtain ⟨p, hp⟩ := hG.exists_isPath a.val b.val
  have hS (x : X) (hx : x ∈ p.support) : x ∈ R := by
    let i := p.support.idxOf x
    have hI : i < p.support.length := List.idxOf_lt_length_iff.mpr hx
    rw [p.length_support] at hI
    have hX : p.getVert i = x := p.getVert_support_idxOf hx
    by_cases h0 : i = 0
    · rw [h0, p.getVert_zero] at hX
      exact hX ▸ a.property
    by_cases hn : i = p.length
    · rw [hn, p.getVert_length] at hX
      exact hX ▸ b.property
    by_contra hNot
    have ep := p.adj_getVert_succ (show i - 1 < p.length by omega)
    have en := p.adj_getVert_succ (show i < p.length by omega)
    rw [show i - 1 + 1 = i by omega, hX] at ep
    rw [hX] at en
    have hEq := hleaf hNot ep.symm en
    have hIx := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) hEq
    omega
  exact ⟨p.induce R hS⟩

/-- The simple primal graph made of the spokes issuing from one vertex. -/
def spokeGraph {X : Type*} (v : X) : SimpleGraph X where
  Adj x y := (x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.2 e.1) (fun e => e.2 e.1)⟩

theorem spoke_forest {X : Type*} (v : X) : (spokeGraph v).IsAcyclic := by
  intro x p hp
  have hl := hp.three_le_length
  have hLeaf {a b : X} (h : (spokeGraph v).Adj a b) (hna : a ≠ v) : b = v :=
    h.elim (fun e => (hna e.1).elim) And.left
  have first := p.adj_getVert_succ (show 0 < p.length by omega)
  have hFirst : (spokeGraph v).Adj x (p.getVert 1) := by
    simpa only [p.getVert_zero, Nat.zero_add] using first
  by_cases h : p.getVert 1 = v
  · have hnx : x ≠ v := hFirst.ne.trans_eq h
    have last := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
    rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at last
    have htail := hLeaf last.symm hnx
    have hn := hp.getVert_injOn' (show 1 ≤ p.length - 1 by omega)
      (show p.length - 1 ≤ p.length - 1 by omega) (h.trans htail.symm)
    omega
  · have hTwo := p.adj_getVert_succ (show 1 < p.length by omega)
    have ha := hLeaf hFirst.symm h
    have hb := hLeaf hTwo h
    have hz : p.getVert 0 = p.getVert 2 := p.getVert_zero.trans (ha.trans hb.symm)
    have hf := hp.getVert_injOn' (show 0 ≤ p.length - 1 by omega)
      (show 2 ≤ p.length - 1 by omega) hz
    omega

variable {X : Type*} [DecidableEq X]

private theorem spoke_dual_iff {F : Finset (Finset X)} (v : X) (a b : ↑F) :
    (dualOutside F (spokeGraph v)).Adj a b ↔ (triangleDual F).Adj a b ∧ v ∉ a.val ∩ b.val := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro hv
    obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp h.1.2
    rw [hR, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h.2 ⟨v, y, Or.inl ⟨rfl, hxy.symm⟩, hR⟩
    · exact h.2 ⟨x, v, Or.inr ⟨rfl, hxy⟩, hR⟩
  · intro h
    refine ⟨h.1, ?_⟩
    rintro ⟨x, y, ha, hR⟩
    apply h.2
    rw [hR, Finset.mem_insert, Finset.mem_singleton]
    exact ha.elim (fun e => Or.inl e.1.symm) (fun e => Or.inr e.1.symm)

/-- On deleting the primal spokes, each dual node containing the center
becomes a leaf. Deleting those leaves preserves connectivity. Thus a
facial dual cycle has connected complementary dual. -/
theorem facial_dual_complement_connected [Fintype X] {F : Finset (Finset X)}
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (hconn : (triangleDual F).Connected) (v : X) :
    ((triangleDual F).induce {a : ↑F | v ∉ a.val}).Connected := by
  classical
  let G := triangleDual F
  let H := dualOutside F (spokeGraph v)
  let R : Set ↑F := {a | v ∉ a.val}
  have hH : H.Connected := dualOutside_connected F htri htwo (spokeGraph v) (spoke_forest v) hconn
  have hTwo {a b : ↑F} (h : H.Adj a b) (ha : v ∈ a.val) :
      a.val ∩ b.val = a.val.erase v := by
    have hh := (spoke_dual_iff v a b).mp h
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hh.2 (e ▸ hx), (Finset.mem_inter.mp hx).1⟩
    · rw [Finset.card_erase_of_mem ha, htri _ a.property, show (a.val ∩ b.val).card = 2 from hh.1.2]
  have hleaf ⦃a b c : ↑F⦄ (ha : a ∉ R) (hab : H.Adj a b) (hac : H.Adj a c) : b = c := by
    have hv : v ∈ a.val := not_not.mp ha
    have hb := (spoke_dual_iff v a b).mp hab
    have hc := (spoke_dual_iff v a c).mp hac
    obtain ⟨t, _, hUniq⟩ := triangle_dual_ridge_neighbour htri htwo a (a.val.erase v)
      (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hv, htri _ a.property])
    exact (hUniq b ⟨hb.1, hTwo hab hv⟩).trans (hUniq c ⟨hc.1, hTwo hac hv⟩).symm
  have hR : R.Nonempty := by
    obtain ⟨a⟩ := hconn.nonempty
    by_cases ha : v ∈ a.val
    · obtain ⟨b, ⟨hab, hEq⟩, _⟩ := triangle_dual_ridge_neighbour htri htwo a (a.val.erase v)
        (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem ha, htri _ a.property])
      refine ⟨b, ?_⟩
      intro hb
      have hs : a.val ⊆ b.val := by
        intro x hx
        by_cases e : x = v
        · exact e.symm ▸ hb
        · have hr : x ∈ a.val.erase v := Finset.mem_erase.mpr ⟨e, hx⟩
          exact (Finset.mem_inter.mp (hEq.symm ▸ hr)).2
      exact hab.ne (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by
        rw [htri _ a.property, htri _ b.property])))
    · exact ⟨a, ha⟩
  have hInd := connected_induce_remove_leaves H hH R hR hleaf
  have hLe : H.induce R ≤ G.induce R := fun _ _ h => h.1
  exact hInd.mono hLe

#print axioms connected_induce_remove_leaves
#print axioms facial_dual_complement_connected

end TruthMines.ShortLinkReconstruction
