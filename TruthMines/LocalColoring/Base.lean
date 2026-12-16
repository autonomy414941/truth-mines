module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Growth in a vertex-critical set

All distances are in the ambient graph. A critical set for failure of
an (a+1)-coloring meets every layer through radius r about any of its
vertices in at least two points. It also has minimum degree at least a+1.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.LocalColoring

variable {V : Type*} {G : SimpleGraph V} {W T : Finset V} {a r j : ℕ}

/-- An (a+1)-coloring on a vertex set, with arbitrary values elsewhere. -/
def Paint (G : SimpleGraph V) (W : Finset V) (a : ℕ) : Prop :=
  ∃ b : V → Fin (a+1), ∀ ⦃u v⦄, G.Adj u v → u ∈ W → v ∈ W → b u ≠ b v

structure Critical (G : SimpleGraph V) (W : Finset V) (a : ℕ) : Prop where
  fail : ¬ Paint G W a
  smaller : ∀ T, T ⊂ W → Paint G T a

theorem critical_subset (hw : ¬ Paint G W a) : ∃ T ⊆ W, Critical G T a := by
  let L := W.powerset.filter fun T ↦ ¬ Paint G T a
  have hn : L.Nonempty := ⟨W, by simp [L, hw]⟩
  obtain ⟨T, ht, hmin⟩ := L.exists_min_image card hn
  obtain ⟨htw, hf⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp htw
  refine ⟨T, hs, hf, ?_⟩
  intro U hu
  by_contra hb
  exact (card_lt_card hu).not_ge (hmin U
    (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans hs), hb⟩))

lemma Critical.nonempty (h : Critical G W a) : W.Nonempty := by
  by_contra hh
  exact h.fail ⟨fun _ ↦ 0, fun u _ _ hu ↦ (hh ⟨u, hu⟩).elim⟩

lemma Critical.degree (h : Critical G W a) {x : V} (hx : x ∈ W) :
    a + 1 ≤ (W.filter (G.Adj x)).card := by
  obtain ⟨b, hb⟩ := h.smaller _ (erase_ssubset hx)
  let N := W.filter (G.Adj x)
  have hall : (univ : Finset (Fin (a+1))) ⊆ N.image b := by
    intro i _
    by_contra hn
    have hi (y : V) (hy : y ∈ W) (he : G.Adj x y) : b y ≠ i :=
      fun hyi ↦ hn (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, he⟩, hyi⟩)
    apply h.fail
    refine ⟨fun y ↦ if y = x then i else b y, ?_⟩
    intro y z e hy hz
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact (e.ne (h₁.trans h₂.symm)).elim
    · exact (hi z hz (h₁ ▸ e)).symm
    · exact hi y hy (h₂ ▸ e.symm)
    · exact hb e (mem_erase.mpr ⟨h₁, hy⟩) (mem_erase.mpr ⟨h₂, hz⟩)
  simpa using (card_le_card hall).trans card_image_le

variable [Fintype V] {x y z : V}

/-- Closed ball, using infinite distance for other components. -/
def ball (G : SimpleGraph V) (x : V) (j : ℕ) : Finset V :=
  univ.filter fun y ↦ G.edist x y ≤ j

theorem mem_ball : y ∈ ball G x j ↔ G.edist x y ≤ j := by simp [ball]

theorem center_mem (G : SimpleGraph V) (x : V) (j : ℕ) : x ∈ ball G x j := by
  simp [mem_ball, edist_self]

theorem ball_mono (G : SimpleGraph V) (x : V) (h : j ≤ r) : ball G x j ⊆ ball G x r :=
  fun _ hy ↦ mem_ball.mpr ((mem_ball.mp hy).trans (ENat.natCast_le_natCast.mpr h))

theorem step (e : G.Adj y z) (hy : y ∈ ball G x j) : z ∈ ball G x (j+1) := by
  apply mem_ball.mpr
  rw [ENat.natCast_add, Nat.cast_one, ← edist_eq_one_iff_adj.mpr e]
  exact (SimpleGraph.edist_triangle (v := y)).trans (add_le_add (mem_ball.mp hy) le_rfl)

/-- We need proper colors on the edges with an endpoint strictly inside
the prescribed radius. Edges within the last layer are immaterial. -/
def Local (G : SimpleGraph V) (a r : ℕ) : Prop :=
  ∀ x j, j < r → ∃ f : V → Fin (a+1),
    ∀ ⦃y z⦄, G.Adj y z → y ∈ ball G x j → f y ≠ f z

omit [Fintype V] in
private lemma shift_on_small {L : Finset V} (hs : L.card ≤ 1) (f b : V → Fin (a+1)) :
    ∃ t, ∀ v ∈ L, f v + t = b v := by
  by_cases hn : L.Nonempty
  · obtain ⟨x, hx⟩ := hn
    refine ⟨b x - f x, fun v hv ↦ ?_⟩
    rw [card_le_one.mp hs v hv x hx, add_sub_cancel]
  · exact ⟨0, fun v hv ↦ (hn ⟨v, hv⟩).elim⟩

/-- A layer of size at most one would let us paste together two colorings. -/
theorem Critical.layer (h : Critical G W a) (hl : Local G a r)
    (hx : x ∈ W) (hj : j < r) :
    2 ≤ ((W ∩ ball G x (j+1)) \ (W ∩ ball G x j)).card := by
  by_contra! hsmall
  obtain ⟨b, hb⟩ := h.smaller (W \ ball G x j) ((ssubset_iff_of_subset sdiff_subset).mpr
    ⟨x, hx, fun hn ↦ (mem_sdiff.mp hn).2 (center_mem G x j)⟩)
  obtain ⟨f, hf⟩ := hl x j hj
  obtain ⟨t, ht⟩ := shift_on_small (Nat.le_of_lt_succ hsmall) f b
  let g (v : V) := if v ∈ ball G x j then f v + t else b v
  have eq (v : V) (hv : v ∈ W) (hv' : v ∈ ball G x (j+1)) : g v = f v + t := by
    unfold g
    split
    · rfl
    · rename_i hn
      exact (ht v (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv, hv'⟩,
        fun hvj ↦ hn (mem_inter.mp hvj).2⟩)).symm
  have inner {u v : V} (e : G.Adj u v) (hu : u ∈ ball G x j) (hv : v ∈ W) : g u ≠ g v := by
    rw [eq v hv (step e hu)]
    simp [g, hu, hf e hu]
  apply h.fail
  refine ⟨g, ?_⟩
  intro y z e hy hz
  by_cases hy' : y ∈ ball G x j
  · exact inner e hy' hz
  by_cases hz' : z ∈ ball G x j
  · exact (inner e.symm hz' hy).symm
  simpa [g, hy', hz'] using hb e (mem_sdiff.mpr ⟨hy, hy'⟩) (mem_sdiff.mpr ⟨hz, hz'⟩)

theorem Critical.linear (h : Critical G W a) (hl : Local G a r)
    (hx : x ∈ W) (hj : j ≤ r) : 2*j+1 ≤ (W ∩ ball G x j).card := by
  induction j with
  | zero => exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, center_mem _ _ _⟩⟩
  | succ j ih =>
    have h₀ := h.layer hl hx hj
    have h₁ := ih (by omega)
    rw [← card_sdiff_add_card_eq_card (inter_subset_inter_left (s := W)
      (ball_mono G x (show j ≤ j+1 by omega)))]
    exact le_trans (by omega : 2*(j+1)+1 ≤ 2 + (2*j+1)) (Nat.add_le_add h₀ h₁)

/-- A closed neighborhood fits in three consecutive layers. -/
theorem Critical.three (h : Critical G W a) (hl : Local G a r)
    (hx : x ∈ W) (hj : j+3 ≤ r) :
    a + 2 ≤ ((W ∩ ball G x (j+3)) \ (W ∩ ball G x j)).card := by
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (h.layer hl hx (show j+1 < r by omega)))
  obtain ⟨hy₁, hy₂⟩ := mem_sdiff.mp hy
  obtain ⟨hw, hb⟩ := mem_inter.mp hy₁
  have hn : y ∉ ball G x (j+1) := fun he ↦ hy₂ (mem_inter.mpr ⟨hw, he⟩)
  let N := W.filter (G.Adj y)
  have he : y ∉ N := fun he ↦ (mem_filter.mp he).2.ne rfl
  have hs : insert y N ⊆ (W ∩ ball G x (j+3)) \ (W ∩ ball G x j) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw, ball_mono _ _ (by omega : j+2 ≤ j+3) hb⟩,
        fun h' ↦ hn (ball_mono _ _ (by omega : j ≤ j+1) (mem_inter.mp h').2)⟩
    obtain ⟨hw', e⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw', step e hb⟩,
      fun h' ↦ hn (step e.symm (mem_inter.mp h').2)⟩
  apply le_trans _ (card_le_card hs)
  rw [card_insert_of_notMem he]
  exact Nat.succ_le_succ (h.degree hw)

theorem Critical.packing (h : Critical G W a) (hl : Local G a r)
    (hx : x ∈ W) (hj : j ≤ r) {q : ℕ} (hq : 3*q ≤ j+2) :
    (a+2)*q ≤ (W ∩ ball G x j).card := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ]
    by_cases hq' : q = 0
    · let N := W.filter (G.Adj x)
      have he : x ∉ N := fun he ↦ (mem_filter.mp he).2.ne rfl
      have hs : insert x N ⊆ W ∩ ball G x j := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨hx, center_mem _ _ _⟩
        obtain ⟨hw, e⟩ := mem_filter.mp hy
        exact mem_inter.mpr ⟨hw, ball_mono _ _ (show 0+1 ≤ j by omega)
          (step e (center_mem _ _ _))⟩
      apply le_trans _ (card_le_card hs)
      rw [card_insert_of_notMem he, hq', mul_zero, zero_add]
      exact Nat.succ_le_succ (h.degree hx)
    obtain ⟨i, rfl⟩ : ∃ i, j = i+3 := ⟨j-3, by omega⟩
    rw [← card_sdiff_add_card_eq_card (inter_subset_inter_left (s := W)
      (ball_mono G x (by omega : i ≤ i+3))), add_comm]
    exact Nat.add_le_add (h.three hl hx hj) (ih (by omega) (by omega))

end TruthMines.LocalColoring
