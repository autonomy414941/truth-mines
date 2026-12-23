module

public import Mathlib.SetTheory.Cardinal.Finite
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Strands

/-!
# Switching of contours

Let `D` be a finite set of faces of the triangular lattice, and let `s` be a set of faces, given by
a function with values in `ZMod 2`. `contours D s` is the set of the contours whose edges touch `D`
and which have an odd number of edges exactly in the faces of `s`. These sets are finite, and they
are permuted by the addition of contours modulo `2`.

* `exists_mem_strand_ne`: a strand of such a contour which contains a source contains another one;
* `card_switch`: let `K` be the strand of the face `x`. The contours with the sources `s` for which
  the faces `a` and `v` are joined in the dual graph outside `K`, and which have a property that
  depends only on `K`, are as many as those with the two additional sources `a` and `v`. The
  bijection adds a path from `a` to `v` which depends only on `K`.

The bijection is the main step of Smirnov's proof of Cardy's formula in the form of
M. Khristoforov and S. Smirnov, *Percolation and O(1) loop model*, arXiv:2111.15612.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open Face

variable {D : Finset Face} {η η' : ZMod 3 → Face → ZMod 2} {s : Face → ZMod 2}
  {a v x f g : Face} {k : ZMod 3} {K : Set Face}

/-! ## Single edges -/

theorem nbr_eq_iff : g.nbr k = f ↔ g = f.nbr k :=
  ⟨fun h ↦ by rw [← h, nbr_nbr], fun h ↦ by rw [h, nbr_nbr]⟩

/-- The contour which consists of one edge. -/
def edgeContour (k : ZMod 3) (f : Face) (l : ZMod 3) (g : Face) : ZMod 2 :=
  if l = k ∧ (g = f ∨ g = f.nbr k) then 1 else 0

theorem isContour_edgeContour (k : ZMod 3) (f : Face) : IsContour (edgeContour k f) := by
  intro l g
  unfold edgeContour
  refine if_congr (and_congr_right ?_) rfl rfl
  rintro rfl
  rw [nbr_eq_iff, nbr_eq_iff, nbr_nbr, or_comm]

theorem source_edgeContour (k : ZMod 3) (f : Face) :
    source (edgeContour k f) = Pi.single f 1 + Pi.single (f.nbr k) 1 := by
  funext g
  have h := nbr_ne f k
  rw [source, Finset.sum_eq_single k (fun l _ hl ↦ by simp [edgeContour, hl]) (by simp)]
  by_cases h₁ : g = f
  · subst h₁
    simp [edgeContour, h.symm]
  · by_cases h₂ : g = f.nbr k
    · subst h₂
      simp [edgeContour, h]
    · simp [edgeContour, h₁, h₂]

theorem edgeContour_self (k : ZMod 3) (f : Face) : edgeContour k f k f = 1 := by
  simp [edgeContour]

theorem edgeContour_of_ne {l : ZMod 3} (h : l ≠ k) (g : Face) : edgeContour k f l g = 0 := by
  simp [edgeContour, h]

theorem edgeContour_ne_zero {l : ZMod 3} (h : edgeContour k f l g ≠ 0) :
    l = k ∧ (g = f ∨ g = f.nbr k) := by
  unfold edgeContour at h
  split_ifs at h with h'
  exacts [h', absurd rfl h]

/-! ## Contours with given sources -/

/-- The edges of `η` have at least one face in `D`. -/
def Touches (D : Finset Face) (η : ZMod 3 → Face → ZMod 2) : Prop :=
  ∀ k f, η k f ≠ 0 → f ∈ D ∨ f.nbr k ∈ D

/-- The contours with edges in the neighbourhood of `D` and with sources `s`. -/
def contours (D : Finset Face) (s : Face → ZMod 2) : Set (ZMod 3 → Face → ZMod 2) :=
  {η | IsContour η ∧ Touches D η ∧ source η = s}

theorem source_add' (η η' : ZMod 3 → Face → ZMod 2) : source (η + η') = source η + source η' :=
  funext fun f ↦ source_add η η' f

theorem Touches.add (h : Touches D η) (h' : Touches D η') : Touches D (η + η') := fun k f hk ↦ by
  by_cases h₁ : η k f = 0
  · exact h' k f fun h₂ ↦ hk (by simp [h₁, h₂])
  · exact h k f h₁

theorem add_mem_contours {s' : Face → ZMod 2} (h : η ∈ contours D s) (h' : η' ∈ contours D s') :
    η + η' ∈ contours D (s + s') :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by rw [source_add', h.2.2, h'.2.2]⟩

theorem touches_edgeContour (h : f ∈ D ∨ f.nbr k ∈ D) : Touches D (edgeContour k f) := by
  intro l g hg
  obtain ⟨rfl, rfl | rfl⟩ := edgeContour_ne_zero hg
  · exact h
  · rw [nbr_nbr]
    exact h.symm

theorem edgeContour_mem (h : f ∈ D ∨ f.nbr k ∈ D) :
    edgeContour k f ∈ contours D (Pi.single f 1 + Pi.single (f.nbr k) 1) :=
  ⟨isContour_edgeContour k f, touches_edgeContour h, source_edgeContour k f⟩

theorem add_self_contour (η : ZMod 3 → Face → ZMod 2) : η + η = 0 :=
  funext fun _ ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _

theorem add_self_source (s : Face → ZMod 2) : s + s = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _

theorem Touches.finite (h : Touches D η) : {f | ∃ k, η k f ≠ 0}.Finite := by
  classical
  refine (D ∪ D.biUnion fun f ↦ Finset.univ.image f.nbr).finite_toSet.subset ?_
  rintro f ⟨k, hk⟩
  simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
  exact (h k f hk).imp_right fun h ↦ ⟨_, h, k, nbr_nbr f k⟩

theorem finite_contours (D : Finset Face) (s : Face → ZMod 2) : (contours D s).Finite := by
  classical
  let F := D ∪ D.biUnion fun f ↦ Finset.univ.image f.nbr
  refine Set.Finite.of_injOn (f := fun η (p : ZMod 3 × F) ↦ η p.1 p.2) (t := Set.univ)
    (fun _ _ ↦ trivial) (fun η hη η' hη' h ↦ ?_) Set.finite_univ
  have key {η : ZMod 3 → Face → ZMod 2} (hη : η ∈ contours D s) {f : Face} (hf : f ∉ F)
      (k : ZMod 3) : η k f = 0 := by
    by_contra hk
    refine hf ?_
    simp only [F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact (hη.2.1 k f hk).imp_right fun h ↦ ⟨_, h, k, nbr_nbr f k⟩
  funext k f
  by_cases hf : f ∈ F
  · exact congrFun h (k, ⟨f, hf⟩)
  · rw [key hη hf, key hη' hf]

/-- The faces of the strand of `x`. -/
def strand (η : ZMod 3 → Face → ZMod 2) (x : Face) : Set Face :=
  {f | (strandGraph η).Reachable x f}

theorem self_mem_strand : x ∈ strand η x := .refl x

theorem mem_strand_comm : f ∈ strand η x ↔ x ∈ strand η f := ⟨.symm, .symm⟩

theorem mem_strand_trans (h : f ∈ strand η x) (h' : g ∈ strand η f) : g ∈ strand η x := h.trans h'

theorem IsContour.nbr_mem_strand (hη : IsContour η) (h : f ∈ strand η x) (hk : η k f ≠ 0) :
    f.nbr k ∈ strand η x := hη.reachable_nbr h hk

/-- A set which contains `x` and is closed under the edges of `η` contains the strand. -/
theorem strand_subset {C : Set Face} (hx : x ∈ C)
    (h : ∀ f ∈ C, f ∈ strand η x → ∀ k, η k f ≠ 0 → f.nbr k ∈ C) : strand η x ⊆ C := by
  rintro f hf
  obtain ⟨w⟩ := SimpleGraph.Reachable.symm hf
  induction w with
  | nil => exact hx
  | @cons f g x hfg w ih =>
    obtain ⟨k, rfl, h₁, h₂⟩ := hfg
    have hg : f.nbr k ∈ strand η x := SimpleGraph.Reachable.symm ⟨w⟩
    have := h _ (ih hx h hg) hg k (by rw [h₂]; decide)
    rwa [nbr_nbr] at this

/-- The strand of `x` does not change if the edges at its faces do not change. -/
theorem strand_congr (hη : IsContour η) (hη' : IsContour η')
    (h : ∀ f ∈ strand η x, ∀ k, η' k f = η k f) : strand η' x = strand η x := by
  refine Set.Subset.antisymm (strand_subset self_mem_strand fun f hf _ k hk ↦
    hη.nbr_mem_strand hf (h f hf k ▸ hk)) ?_
  have : strand η x ⊆ strand η x ∩ strand η' x := strand_subset ⟨self_mem_strand, self_mem_strand⟩
    fun f hf hf' k hk ↦ ⟨hη.nbr_mem_strand hf.1 hk,
      hη'.nbr_mem_strand hf.2 ((h f hf.1 k).symm ▸ hk)⟩
  exact fun f hf ↦ (this hf).2

/-- A strand which contains a source contains another one. -/
theorem exists_mem_strand_ne (hη : η ∈ contours D s) (hx : s x ≠ 0) :
    ∃ y ≠ x, y ∈ strand η x ∧ s y ≠ 0 := by
  obtain ⟨y, hy, h, h'⟩ := hη.1.exists_source_ne hη.2.1.finite (x := x) (by rwa [hη.2.2])
  exact ⟨y, hy, h, by rwa [hη.2.2] at h'⟩

/-! ## The dual graph -/

/-- The dual graph of `D`. Two faces are adjacent if they have a common edge and one of them belongs
to `D`. -/
def dualGraph (D : Finset Face) : SimpleGraph Face where
  Adj f g := ∃ k, f.nbr k = g ∧ (f ∈ D ∨ g ∈ D)
  symm := ⟨by rintro f _ ⟨k, rfl, h⟩; exact ⟨k, nbr_nbr f k, h.symm⟩⟩
  loopless := ⟨by rintro f ⟨k, h, -⟩; exact nbr_ne f k h⟩

/-- The faces `f` and `g` are joined in the dual graph of `D` by a path in `S`. -/
abbrev DualJoined (D : Finset Face) (S : Set Face) (f g : Face) : Prop :=
  ConnectedIn (dualGraph D) Set.univ S f g

theorem DualJoined.of_nbr {S : Set Face} (h : f ∈ D ∨ f.nbr k ∈ D) (hf : f ∈ S)
    (hg : f.nbr k ∈ S) : DualJoined D S f (f.nbr k) :=
  ConnectedIn.of_adj (openGraph_adj.2 ⟨⟨k, rfl, h⟩, trivial⟩) hf hg

/-- Two faces of the same strand are joined in the dual graph by this strand. -/
theorem dualJoined_of_mem_strand (hη : η ∈ contours D s) (h : f ∈ strand η x) :
    DualJoined D (strand η x) x f := by
  have : strand η x ⊆ {f | f ∈ strand η x ∧ DualJoined D (strand η x) x f} :=
    strand_subset ⟨self_mem_strand, .refl self_mem_strand⟩ fun f hf hf' k hk ↦
      ⟨hη.1.nbr_mem_strand hf' hk, hf.2.trans (DualJoined.of_nbr (hη.2.1 k f hk) hf'
        (hη.1.nbr_mem_strand hf' hk))⟩
  exact (this h).2

/-- A path in the dual graph is a contour whose sources are its end points. -/
theorem DualJoined.exists_contour {S : Set Face} (h : DualJoined D S a v) :
    ∃ π ∈ contours D (Pi.single a 1 + Pi.single v 1), ∀ f ∉ S, ∀ k, π k f = 0 := by
  obtain ⟨ha, h'⟩ := connectedIn_iff.1 h
  clear h
  induction h' with
  | refl =>
    exact ⟨0, ⟨fun _ _ ↦ rfl, fun _ _ h ↦ absurd rfl h, by
      rw [add_self_source]; funext f; simp [source]⟩, fun _ _ _ ↦ rfl⟩
  | @tail b c hb hbc ih =>
    obtain ⟨π, hπ, hS⟩ := ih
    have hbS : b ∈ S := (connectedIn_iff.2 ⟨ha, hb⟩ : DualJoined D S a b).right_mem
    obtain ⟨⟨k, rfl, hk⟩, -⟩ := openGraph_adj.1 hbc.1
    refine ⟨π + edgeContour k b, ?_, fun f hf l ↦ ?_⟩
    · have := add_mem_contours hπ (edgeContour_mem hk)
      rwa [add_assoc, ← add_assoc (Pi.single b 1), add_self_source, zero_add] at this
    · have h₁ : edgeContour k b l f = 0 := by
        by_contra h₁
        obtain ⟨-, rfl | rfl⟩ := edgeContour_ne_zero h₁
        exacts [hf hbS, hf hbc.2]
      simp [hS f hf l, h₁]

/-! ## Switching -/

/-- **The switching bijection.** Let `K` be the strand of `x`. The contours with the sources `s` for
which `a` and `v` are joined in the dual graph outside `K`, and for which `K` has the property `Q`,
are as many as the contours with the sources `s + a + v` which satisfy the same two conditions. -/
theorem card_switch (D : Finset Face) (s : Face → ZMod 2) (x a v : Face) (Q : Set Face → Prop) :
    Nat.card {η // η ∈ contours D s ∧ DualJoined D (strand η x)ᶜ a v ∧ Q (strand η x)} =
      Nat.card {η // η ∈ contours D (s + (Pi.single a 1 + Pi.single v 1)) ∧
        DualJoined D (strand η x)ᶜ a v ∧ Q (strand η x)} := by
  classical
  have hπ (K : Set Face) : ∃ π : ZMod 3 → Face → ZMod 2, DualJoined D Kᶜ a v →
      π ∈ contours D (Pi.single a 1 + Pi.single v 1) ∧ ∀ f ∈ K, ∀ k, π k f = 0 := by
    by_cases h : DualJoined D Kᶜ a v
    · obtain ⟨π, h₁, h₂⟩ := h.exists_contour
      exact ⟨π, fun _ ↦ ⟨h₁, fun f hf ↦ h₂ f (fun h ↦ h hf)⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose π hπ using hπ
  -- The strand of `x` does not change.
  have hst {s : Face → ZMod 2} {η : ZMod 3 → Face → ZMod 2} (hη : η ∈ contours D s)
      (h : DualJoined D (strand η x)ᶜ a v) :
      strand (η + π (strand η x)) x = strand η x :=
    strand_congr hη.1 (hη.1.add (hπ _ h).1.1) fun f hf k ↦ by simp [(hπ _ h).2 f hf k]
  have hinv {s : Face → ZMod 2} {η : ZMod 3 → Face → ZMod 2} (hη : η ∈ contours D s)
      (h : DualJoined D (strand η x)ᶜ a v) :
      η + π (strand η x) + π (strand (η + π (strand η x)) x) = η := by
    rw [hst hη h, add_assoc, add_self_contour, add_zero]
  refine Nat.card_congr
    { toFun := fun η ↦ ⟨η.1 + π (strand η.1 x), add_mem_contours η.2.1 (hπ _ η.2.2.1).1, ?_⟩
      invFun := fun η ↦ ⟨η.1 + π (strand η.1 x), ?_, ?_⟩
      left_inv := fun η ↦ Subtype.ext (hinv η.2.1 η.2.2.1)
      right_inv := fun η ↦ Subtype.ext (hinv η.2.1 η.2.2.1) }
  · rw [hst η.2.1 η.2.2.1]
    exact η.2.2
  · have := add_mem_contours η.2.1 (hπ _ η.2.2.1).1
    rwa [add_assoc, add_self_source, add_zero] at this
  · rw [hst η.2.1 η.2.2.1]
    exact η.2.2

end TruthMines.Core.Probability.StatMech.TriangularLattice
