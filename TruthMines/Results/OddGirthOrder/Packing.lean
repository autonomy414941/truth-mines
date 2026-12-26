module

public import TruthMines.Results.OddGirthOrder.Passage
public import TruthMines.Results.OddGirthOrder.Exit

/-!
# Simultaneous changes

Take a maximal separated collection of centers. A run in the changed
deletion set either reaches a new layer vertex, or eventually lies in
the original deletion set. In either case we find a forbidden passage.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {S T : Finset V}
    {b : V → Bool} {g : ℕ → V}

structure Packing (G : SimpleGraph V) (S : Finset V) (b : V → Bool) (m : ℕ) where
  sites : Finset V
  patch : ∀ i : sites, Patch G S b m i.val
  far : ∀ i j : sites, G.dist i.val j.val ≤ 465*m → i = j
  cover : ∀ y, Center G S m y → ∃ i : sites, G.dist i.val y ≤ 465*m

theorem Small.packing (H : Small G S b m) : Nonempty (Packing G S b m) := by
  let Good (C : Finset V) := (∀ x ∈ C, Center G S m x) ∧
    ∀ x ∈ C, ∀ y ∈ C, G.dist x y ≤ 465*m → x = y
  let L := univ.filter Good
  have hn : L.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Good]⟩⟩
  obtain ⟨C, hC, hmax⟩ := L.exists_max_image card hn
  obtain ⟨hc, hf⟩ := (mem_filter.mp hC).2
  refine ⟨⟨C, fun i ↦ (H.patch (hc i.val i.property)).some,
    fun i j h ↦ Subtype.ext (hf _ i.property _ j.property h), ?_⟩⟩
  intro y hy
  by_contra! h
  have hfar (x : V) (hx : x ∈ C) : 465*m < G.dist x y := h ⟨x, hx⟩
  have hny : y ∉ C := fun hmem ↦ by simpa using hfar y hmem
  have hi : Good (insert y C) := by
    constructor
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hy
      · exact hc _ hz
    · intro z hz w hw hd
      rcases mem_insert.mp hz with rfl | hzC <;> rcases mem_insert.mp hw with rfl | hwC
      · rfl
      · rw [dist_comm] at hd
        exact ((hfar _ hwC).not_ge hd).elim
      · exact ((hfar _ hzC).not_ge hd).elim
      · exact hf z hzC w hwC hd
  have := hmax (insert y C) (mem_filter.mpr ⟨mem_univ _, hi⟩)
  rw [card_insert_of_notMem hny] at this
  omega

namespace Packing

variable (P : Packing G S b m) (H : Small G S b m)

/-- The only possible members of the new deletion set are old vertices
outside every changed ball and vertices removed at one of the layers. -/
def Changed (P : Packing G S b m) (T : Finset V) : Prop :=
  ∀ y ∈ T, (y ∈ S ∧ ∀ i : P.sites, y ∉ disk G i.val (P.patch i).radius) ∨
    ∃ i : P.sites, y ∈ (P.patch i).removed

include P H in
lemma exchange : ∃ T, Bipartizing G T ∧ P.Changed T := by
  apply H.opt.simultaneous (fun i : P.sites ↦ disk G i.val (P.patch i).radius)
    (fun i ↦ (P.patch i).removed) (fun i ↦ (P.patch i).change)
  intro i j x y hx hy he
  apply P.far
  have h₁ := (mem_disk.mp hx).trans_lt (P.patch i).hi
  have h₂ := (mem_disk.mp hy).trans_lt (P.patch j).hi
  have h₃ : G.dist x y ≤ 1 := by
    rcases he with rfl | e
    · simp
    · exact (dist_eq_one_iff_adj.mpr e).le
  have h₄ := H.conn.dist_triangle (u := i.val) (v := x) (w := y)
  have h₅ := H.conn.dist_triangle (u := i.val) (v := y) (w := j.val)
  rw [dist_comm (u := j.val)] at h₂
  omega

include H in
private lemma avoid_new (hg : Run G T (1000*m) g) (ht : P.Changed T) {n : ℕ}
    (hn : 2000*m ≤ n) (i : P.sites) (hi : g n ∈ (P.patch i).removed) : False := by
  have hm := H.scale
  have hh := (P.patch i).hi
  have hc := (P.patch i).cost
  have hf := (P.patch i).few
  obtain ⟨s, z, hlen, hin, hsize⟩ :=
    exit_window hg hm H.conn hn hi (P.patch i).near (by omega)
  have he : (S ∩ disk G i.val (2*(137*m))).card ≤ 2*(137*m)+5*m := by
    rw [← (P.patch i).center]
    exact H.sparse (P.patch i).run (by omega) (by omega)
  refine (P.patch i).no_passage H hg (t := 137*m) (by omega) (P.patch i).lo le_rfl
    (by omega) he (P.patch i).removed (lens G m (P.patch i).ref)
    (.inl ⟨by omega, rfl⟩) (by omega) (by omega) hlen ?_ ?_
  · exact fun F hF ↦ hsize F (by omega)
  intro l hl hl'
  have h₃ := mem_disk.mp (hin l hl hl')
  refine ⟨mem_disk.mpr (by omega), ?_⟩
  rcases ht _ (hg.mem l) with ⟨h, hx⟩ | ⟨j, hj⟩
  · exact .inl ⟨h, hx i⟩
  · have h₄ := mem_disk.mp ((P.patch j).near hj)
    rw [dist_comm] at h₄
    have hij := P.far i j ((H.conn.dist_triangle (v := g l)).trans (by omega))
    subst j
    exact .inr hj

include H in
lemma no_run (hg : Run G T (1000*m) g) (ht : P.Changed T) : False := by
  have hold (n : ℕ) (hn : 2000*m ≤ n) :
      g n ∈ S ∧ ∀ i : P.sites, g n ∉ disk G i.val (P.patch i).radius := by
    rcases ht _ (hg.mem n) with h | ⟨i, hi⟩
    · exact h
    · exact (P.avoid_new H hg ht hn i hi).elim
  have hc : Center G S m (g (4000*m)) := by
    have hs := hg.shift (2000*m)
    refine ⟨fun l ↦ g (2000*m+l), ⟨fun l ↦ (hold _ (by omega)).1, hs.step, hs.inj⟩, ?_⟩
    exact congrArg g (by omega : 2000*m+2000*m = 4000*m)
  obtain ⟨i, hi⟩ := P.cover _ hc
  have hm := H.scale
  have he : (S ∩ disk G i.val (2*(427*m))).card ≤ 2*(427*m)+21*m := by
    rw [← (P.patch i).center]
    exact H.sparse_outer (P.patch i).run (by omega) (by omega)
  refine (P.patch i).no_passage H hg (t := 427*m) (s := 3806*m) (z := 4194*m)
    (by omega) le_rfl (P.patch i).lo (by omega) he ∅ univ (.inr rfl)
    (by simp; omega) (by simp; omega) (by omega) ?_ ?_
  · intro F hF hall
    have := hg.card_le (a := 3806*m) (z := 4194*m) (by omega) (U := F)
      (fun l hl hl' ↦ (hall l hl hl').resolve_right (notMem_empty _))
    omega
  · intro l hl hl'
    have h₁ := hg.dist_of_interval (i := 4000*m) (j := l) (r := 194*m) (by omega) (by omega)
    have ho := hold l (by omega)
    exact ⟨mem_disk.mpr ((H.conn.dist_triangle (v := g (4000*m))).trans (by omega)),
      .inl ⟨ho.1, ho.2 i⟩⟩

end Packing

theorem Small.colorable (H : Small G S b m) : G.Colorable 3 := by
  by_contra hc
  obtain ⟨P⟩ := H.packing
  obtain ⟨T, ht, h⟩ := P.exchange H
  obtain ⟨g, hg⟩ := exists_run H.conn H.long hc ht
  exact P.no_run H hg h

end TruthMines.Results.OddGirthOrder
