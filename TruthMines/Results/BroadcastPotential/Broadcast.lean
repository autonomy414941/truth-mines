module

public import TruthMines.Results.BroadcastPotential.Cost

/-!
# One player per non-root vertex

One representative of each source stays on the base graph. Make every
other player the sole occupant of a new leaf at that source. The projection
of an arbitrary path can drop leaf steps, and the lift of any base profile
uses each leaf edge exactly once. These one-sided comparisons suffice to
transfer potential minimality.
-/

@[expose] public section

namespace TruthMines.Results.BroadcastPotential

open TruthMines.Core.GameTheory ShapleyNetworkGame SimpleGraph Finset
open scoped Classical

noncomputable section

abbrev W (m a : ℕ) := Option (Players m a)

variable {m a : ℕ}

def home : W m a → V m
  | none => 0
  | some i => i.1

def center (a : ℕ) (x : V m) : W m a :=
  if h : x = 0 then none else some ⟨x, ⟨0, mass_pos a h⟩⟩

@[simp] lemma center_zero (m a : ℕ) : center a (0 : V m) = none := by simp [center]

@[simp] lemma home_center (a : ℕ) (x : V m) : home (center a x) = x := by
  by_cases hx : x = 0
  · simp [hx, home]
  simp [center, hx, home]

lemma center_inj (m a : ℕ) : Function.Injective (center (m := m) a) :=
  Function.LeftInverse.injective (home_center a)

def embed (a : ℕ) : Edge m → Sym2 (W m a) := Sym2.map (center a)

lemma embed_inj (m a : ℕ) : Function.Injective (embed (m := m) a) :=
  Sym2.map.injective (center_inj m a)

@[simp] lemma home_embed (a : ℕ) (e : Edge m) : Sym2.map home (embed a e) = e := by
  induction e using Sym2.ind with
  | _ x y => simp [embed]

def stem (i : Players m a) : Sym2 (W m a) := s(some i, center a i.1)

def leaves (m a : ℕ) : Finset (Players m a) := univ.filter fun i => some i ≠ center a i.1

lemma leaf_mem {i : Players m a} : i ∈ leaves m a ↔ some i ≠ center a i.1 := by
  simp [leaves]

lemma leaf_ne {i : Players m a} (hi : i ∈ leaves m a) (x : V m) : some i ≠ center a x := by
  intro h
  have he : i.1 = x := (congrArg home h).trans (home_center a x)
  exact leaf_mem.mp hi (by rw [he]; exact h)

lemma stem_unique {i : Players m a} (hi : i ∈ leaves m a) {j : Players m a}
    (h : stem i = stem j) : i = j := by
  rcases Sym2.eq_iff.mp h with hh | hh
  · exact Option.some.inj hh.1
  exact False.elim (leaf_ne hi _ hh.1)

lemma stem_ne {i : Players m a} (hi : i ∈ leaves m a) (e : Edge m) :
    stem i ≠ embed a e := by
  intro h
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.eq_iff.mp h with hh | hh <;> exact leaf_ne hi _ hh.1

def baseEdges (m a : ℕ) : Finset (Edge m) := (game m a).graph.edgeFinset

lemma base_mem {x y : V m} : s(x,y) ∈ baseEdges m a ↔ x ≠ y := by
  rw [baseEdges, mem_edgeFinset]
  exact top_adj x y

def network (m a : ℕ) : SimpleGraph (W m a) :=
  fromEdgeSet (↑((baseEdges m a).image (embed a) ∪ (leaves m a).image stem))

lemma edge_union (m a : ℕ) :
    (network m a).edgeFinset = (baseEdges m a).image (embed a) ∪ (leaves m a).image stem := by
  ext e
  rw [mem_edgeFinset, network, edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases mem_union.mp h with hb | hl
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
    induction f using Sym2.ind with
    | _ x y =>
      exact fun he => base_mem.mp hf (center_inj m a (Sym2.mk_isDiag_iff.mp he))
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    exact fun he => leaf_mem.mp hi (Sym2.mk_isDiag_iff.mp he)

lemma edges_disjoint (m a : ℕ) :
    Disjoint ((baseEdges m a).image (embed a)) ((leaves m a).image stem) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨f, _, rfl⟩ := mem_image.mp he
  obtain ⟨i, hi, hh⟩ := mem_image.mp hf
  exact stem_ne hi f hh

lemma stem_adj {i : Players m a} (hi : i ∈ leaves m a) : (network m a).Adj (some i) (center a i.1) :=
  (fromEdgeSet_adj _).mpr ⟨mem_union_right _ (mem_image_of_mem stem hi), leaf_mem.mp hi⟩

def inclusion (m a : ℕ) : (⊤ : SimpleGraph (V m)) →g network m a where
  toFun := center a
  map_rel' {x y} h := (fromEdgeSet_adj _).mpr
    ⟨mem_union_left _ (mem_image_of_mem (embed a)
      (base_mem.mpr ((top_adj x y).mp h))), (center_inj m a).ne ((top_adj x y).mp h)⟩

lemma lift_path {i : Players m a} (p : (⊤ : SimpleGraph (V m)).Path i.1 0) :
    ∃ q : (network m a).Path (some i) none,
      ∀ e ∈ q.1.edges, (i ∈ leaves m a ∧ e = stem i) ∨ ∃ f ∈ p.1.edges, embed a f = e := by
  let w := (p.1.map (inclusion m a)).copy (show inclusion m a i.1 = center a i.1 from rfl)
    (show inclusion m a 0 = none from center_zero m a)
  have he : ∀ e ∈ w.edges, ∃ f ∈ p.1.edges, embed a f = e := by
    intro e h
    rw [show w.edges = p.1.edges.map (embed a) by
      unfold w
      rw [Walk.edges_copy, Walk.edges_map]; rfl] at h
    exact List.mem_map.mp h
  by_cases hi : i ∈ leaves m a
  · refine ⟨(Walk.cons (stem_adj hi) w).toPath, fun e hm => ?_⟩
    have hu := Walk.edges_toPath_subset_edges _ hm
    rw [Walk.edges_cons, List.mem_cons] at hu
    exact hu.imp (fun h => ⟨hi, h⟩) (he e)
  · have hh : some i = center a i.1 := by simpa [leaves] using hi
    refine ⟨(w.copy hh.symm rfl).toPath, fun e hm => Or.inr (he e ?_)⟩
    have hu := Walk.edges_toPath_subset_edges _ hm
    rwa [Walk.edges_copy] at hu

lemma compress_walk {x y : W m a} (w : (network m a).Walk x y) :
    ∃ p : (⊤ : SimpleGraph (V m)).Walk (home x) (home y),
      ∀ e ∈ p.edges, embed a e ∈ w.edges := by
  induction w with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons u v z h w ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases huv : home u = home v
    · refine ⟨p.copy huv.symm rfl, fun e he => ?_⟩
      rw [Walk.edges_copy] at he
      rw [Walk.edges_cons]
      exact List.mem_cons_of_mem _ (hp e he)
    have hh : embed a s(home u,home v) = s(u,v) := by
      have hw : s(u,v) ∈ (network m a).edgeFinset := mem_edgeFinset.mpr h
      rw [edge_union] at hw
      rcases mem_union.mp hw with hb | hl
      · obtain ⟨f, _, hf⟩ := mem_image.mp hb
        have h₀ := congrArg (Sym2.map home) hf
        rw [home_embed, Sym2.map_mk] at h₀
        rw [← h₀, hf]
      · obtain ⟨i, _, hi⟩ := mem_image.mp hl
        have h₀ := congrArg (Sym2.map home) hi
        simp only [stem, Sym2.map_mk, home_center, Sym2.eq_iff] at h₀
        rcases h₀ with h₀ | h₀
        · exact False.elim (huv (h₀.1.symm.trans h₀.2))
        exact False.elim (huv (h₀.2.symm.trans h₀.1))
    refine ⟨Walk.cons ((top_adj _ _).mpr huv) p, fun e he => ?_⟩
    rw [Walk.edges_cons, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · exact Or.inl hh
    exact Or.inr (hp e he)

lemma forced_stem {i : Players m a} (hi : i ∈ leaves m a)
    (p : (network m a).Path (some i) none) : stem i ∈ p.1.edges := by
  have hh := Walk.mem_support_iff_exists_mem_edges.mp p.1.start_mem_support
  obtain ⟨e, he, hm⟩ := hh.resolve_left (by simp)
  have hg := mem_edgeFinset.mpr (p.1.edges_subset_edgeSet he)
  rw [edge_union] at hg
  rcases mem_union.mp hg with hb | hl
  · obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    induction f using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hm with hx | hy
      · exact False.elim (leaf_ne hi _ hx)
      exact False.elim (leaf_ne hi _ hy)
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hl
    rcases Sym2.mem_iff.mp hm with heq | heq
    · have heq' := Option.some.inj heq; subst j; exact he
    exact False.elim (leaf_ne hi _ heq)

end
end TruthMines.Results.BroadcastPotential
