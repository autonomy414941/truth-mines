module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourCut
public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourShores

/-!
# Mark choices from requirements that cover all four-vertex shores

The three theorems of this module share one setting: `G` is a loopless cubic graph, the
edge sets `M`, `N` and the four marks `Z` have the local shape of `MarkData`, and no edge
outside `M ∪ N` joins two marks. The last condition is the hypothesis `hTT`. The
classification of four-vertex shores (`classify`), on which all three theorems rest,
assumes it.

A requirement on a pair of marks `Covers` the pair when no edge joins the two marks if
one of them meets three edges of `M`, and every path or attachment position of the
classification of four-vertex shores on that pair is the one named by the requirement.

* `MarkData.exists_avoiding`: in the setting above, let the four marks be linked in
  `M ∪ N`. A split of the marks whose two requirements are valid, cover their pairs and
  are not both single demanded incidences is realised by a marked signed assignment,
  supported exactly on `M ∪ N`, in which no four vertices of the same sign have exactly
  six boundary edges.
* `MarkData.hasMarkChoices_of_two_splits`: in the setting above, two different splits,
  each with two such requirements, give `HasMarkChoices`.
* `MarkData.hasMarkChoices_of_spokes`: in the setting above, one split with two such
  requirements, in which one mark is joined by an edge to each of the two marks of the
  opposite pair, gives `HasMarkChoices`.

The last two statements do not assume that the marks are linked. Marks that are not
linked in `M ∪ N` give the first outcome of `HasMarkChoices` directly.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {M N : Finset E} {B Z : Finset V} {f : E → ℤ} {a a' b b' : V}
  {ρ : Requirement V E}

/-- The requirement names every possible four-vertex shore on the pair `a, a'`.

* No edge joins the two marks when one of them meets three edges of `M`.
* If both marks meet three edges of `M` and a path of length three through two unmarked
  vertices, with middle edge outside `M ∪ N`, joins them, the requirement is the `two`
  naming the two end edges of that path.
* If one mark meets three edges of `M`, the other meets one, and an edge at the first
  leads to an unmarked vertex that an edge outside `M ∪ N` joins to the second, the
  requirement is the `one` naming that edge at the first mark. -/
def Requirement.Covers (G : OrientedGraph V E) (M N : Finset E) (Z : Finset V) (a a' : V)
    (ρ : Requirement V E) : Prop :=
  (∀ e, Joins G e a a' →
    (incidentEdges G a ∩ M).card ≠ 3 ∧ (incidentEdges G a' ∩ M).card ≠ 3) ∧
  (∀ u v e e' t, (incidentEdges G a ∩ M).card = 3 → (incidentEdges G a' ∩ M).card = 3 →
    u ∉ Z → v ∉ Z → Joins G e a u → Joins G e' a' v → t ∉ M ∪ N → Joins G t u v →
    ∃ w w', ρ = Requirement.two e w e' w') ∧
  (∀ x z w e t, (x = a ∧ z = a') ∨ (x = a' ∧ z = a) → (incidentEdges G x ∩ M).card = 3 →
    (incidentEdges G z ∩ M).card = 1 → w ∉ Z → Joins G e x w → t ∉ M ∪ N → Joins G t z w →
    ∃ w', ρ = Requirement.one x e w')

omit [Fintype V] in
private lemma Requirement.Covers.no_adjacent (c : ρ.Covers G M N Z a a') {x y : V} {e : E}
    (hxy : (x = a ∧ y = a') ∨ (x = a' ∧ y = a)) (h3 : (incidentEdges G x ∩ M).card = 3)
    (hj : Joins G e x y) : False := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (c.1 e hj).1 h3
  · exact (c.1 e hj.symm).2 h3

omit [Fintype V] in
private lemma Requirement.Covers.no_path (c : ρ.Covers G M N Z a a') (hsat : ρ.Sat G B f a a')
    {x y u v : V} {e e' t : E} (hxy : (x = a ∧ y = a') ∨ (x = a' ∧ y = a))
    (h3 : (incidentEdges G x ∩ M).card = 3) (h3' : (incidentEdges G y ∩ M).card = 3)
    (hu : u ∉ Z) (hv : v ∉ Z) (hj : Joins G e x u) (hj' : Joins G e' y v) (ht : t ∉ M ∪ N)
    (hjt : Joins G t u v) (hA : ¬ Agrees G B f x e) (hA' : ¬ Agrees G B f y e') : False := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨w, w', rfl⟩ := c.2.1 u v e e' t h3 h3' hu hv hj hj' ht hjt
    rcases hsat with h | h
    · exact hA h
    · exact hA' h
  · obtain ⟨w, w', rfl⟩ := c.2.1 v u e' e t h3' h3 hv hu hj' hj ht hjt.symm
    rcases hsat with h | h
    · exact hA' h
    · exact hA h

omit [Fintype V] in
private lemma Requirement.Covers.no_attach (c : ρ.Covers G M N Z a a') (hsat : ρ.Sat G B f a a')
    {x z w : V} {e t : E} (hxz : (x = a ∧ z = a') ∨ (x = a' ∧ z = a))
    (h3 : (incidentEdges G x ∩ M).card = 3) (h1 : (incidentEdges G z ∩ M).card = 1)
    (hw : w ∉ Z) (hj : Joins G e x w) (ht : t ∉ M ∪ N) (hjt : Joins G t z w)
    (hA : ¬ Agrees G B f x e) : False := by
  obtain ⟨w', rfl⟩ := c.2.2 x z w e t hxz h3 h1 hw hj ht hjt
  exact hA hsat

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Two marks of the same sign form one of the two pairs of the split. -/
private lemma same_pair (hs : Split Z a a' b b') (h₁ : a ∈ B ↔ a' ∈ B) (h₂ : b ∈ B ↔ b' ∈ B)
    (h₃ : a ∈ B ↔ b ∉ B) {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≠ y)
    (hsame : x ∈ B ↔ y ∈ B) :
    (x = a ∧ y = a') ∨ (x = a' ∧ y = a) ∨ (x = b ∧ y = b') ∨ (x = b' ∧ y = b) := by
  rw [hs.eq] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    first
    | exact absurd (hx.trans hy.symm) hxy
    | exact Or.inl ⟨hx, hy⟩
    | exact Or.inr (Or.inl ⟨hx, hy⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
    | (exfalso; rw [hx, hy] at hsame; tauto)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The split pairing the first marks of the two pairs. -/
lemma Split.cross (hs : Split Z a a' b b') : Split Z a b a' b' where
  eq := by
    rw [hs.eq]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  aa' := hs.ab
  ab := hs.aa'
  ab' := hs.ab'
  a'b := hs.a'b.symm
  a'b' := hs.bb'
  bb' := hs.a'b'

/-- **A split without four-vertex shores.** Let `G` be loopless cubic, let `M`, `N`, `Z`
have the local shape of `MarkData`, let no edge outside `M ∪ N` join two marks, and let
the four marks be linked in `M ∪ N`. A split of the marks whose two requirements are
valid, cover their pairs and are not both single demanded incidences is the sign pattern
of a marked signed assignment, supported exactly on `M ∪ N`, in which no four vertices of
the same sign have exactly six boundary edges. -/
theorem MarkData.exists_avoiding (md : MarkData G M N Z) (hc : IsLooplessCubic G)
    (hTT : ∀ e, e ∉ M ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z)) (hs : Split Z a a' b b')
    (hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v) (ρ₁ ρ₂ : Requirement V E)
    (h₁ : ρ₁.Valid G (M ∪ N) Z a a' b b') (h₂ : ρ₂.Valid G (M ∪ N) Z b b' a a')
    (hnot : ¬ (ρ₁.IsOne ∧ ρ₂.IsOne)) (c₁ : ρ₁.Covers G M N Z a a')
    (c₂ : ρ₂.Covers G M N Z b b') :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
      (a ∈ B ↔ a' ∈ B) ∧ (b ∈ B ↔ b' ∈ B) ∧ (a ∈ B ↔ b ∉ B) ∧ AvoidsFour G B := by
  obtain ⟨B, f, hm, hsupp, p₁, p₂, p₃, s₁, s₂⟩ :=
    md.exists_assignment hc.1 hs hconn ρ₁ ρ₂ h₁ h₂ hnot
  refine ⟨B, f, hm, hsupp, p₁, p₂, p₃, ?_⟩
  intro Q hQ4 hQ6 hbal
  rcases classify hc md hTT hm hsupp hQ4 hQ6 hbal with
    ⟨x, y, e, hx, hy, hxy, hsame, h3, hj⟩ |
    ⟨x, y, u, v, e, e', t, hx, hy, hxy, hsame, h3, h3', hu, hv, hj, hj', ht, hjt, hA, hA'⟩ |
    ⟨x, z, w, e, t, hx, hz, hsame, h3, h1, hw, hj, ht, hjt, hA⟩
  · rcases same_pair hs p₁ p₂ p₃ hx hy hxy hsame with h | h | h | h
    · exact c₁.no_adjacent (Or.inl h) h3 hj
    · exact c₁.no_adjacent (Or.inr h) h3 hj
    · exact c₂.no_adjacent (Or.inl h) h3 hj
    · exact c₂.no_adjacent (Or.inr h) h3 hj
  · rcases same_pair hs p₁ p₂ p₃ hx hy hxy hsame with h | h | h | h
    · exact c₁.no_path s₁ (Or.inl h) h3 h3' hu hv hj hj' ht hjt hA hA'
    · exact c₁.no_path s₁ (Or.inr h) h3 h3' hu hv hj hj' ht hjt hA hA'
    · exact c₂.no_path s₂ (Or.inl h) h3 h3' hu hv hj hj' ht hjt hA hA'
    · exact c₂.no_path s₂ (Or.inr h) h3 h3' hu hv hj hj' ht hjt hA hA'
  · have hxz : x ≠ z := by
      rintro rfl
      omega
    rcases same_pair hs p₁ p₂ p₃ hx hz hxz hsame with h | h | h | h
    · exact c₁.no_attach s₁ (Or.inl h) h3 h1 hw hj ht hjt hA
    · exact c₁.no_attach s₁ (Or.inr h) h3 h1 hw hj ht hjt hA
    · exact c₂.no_attach s₂ (Or.inl h) h3 h1 hw hj ht hjt hA
    · exact c₂.no_attach s₂ (Or.inr h) h3 h1 hw hj ht hjt hA

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The positive pairs of two different splits share exactly one mark. -/
private lemma card_common (hs : Split Z a a' b b') {B C : Finset V} (p₁ : a ∈ B ↔ a' ∈ B)
    (p₂ : b ∈ B ↔ b' ∈ B) (p₃ : a ∈ B ↔ b ∉ B) (q₁ : a ∈ C ↔ b ∈ C) (q₂ : a' ∈ C ↔ b' ∈ C)
    (q₃ : a ∈ C ↔ a' ∉ C) : (Z ∩ B ∩ C).card = 1 := by
  have hcard := hs.card_inter (B ∩ C)
  have e1 : Z ∩ B ∩ C = B ∩ C ∩ Z := by rw [Finset.inter_assoc, Finset.inter_comm]
  rw [e1]
  simp only [Finset.mem_inter] at hcard
  by_cases hB : a ∈ B <;> by_cases hC : a ∈ C
  · have h1 : a' ∈ B := p₁.mp hB
    have h2 : b ∉ B := p₃.mp hB
    have h3 : b' ∉ B := fun h => h2 (p₂.mpr h)
    have h4 : a' ∉ C := q₃.mp hC
    simp only [hB, hC, h1, h2, h3, h4, and_self, and_false, false_and, ↓reduceIte] at hcard
    omega
  · have h1 : a' ∈ B := p₁.mp hB
    have h2 : b ∉ B := p₃.mp hB
    have h3 : b' ∉ B := fun h => h2 (p₂.mpr h)
    have h4 : a' ∈ C := by
      by_contra h
      exact hC (q₃.mpr h)
    simp only [hB, hC, h1, h2, h3, h4, and_self, and_false, false_and, ↓reduceIte] at hcard
    omega
  · have h1 : a' ∉ B := fun h => hB (p₁.mpr h)
    have h2 : b ∈ B := by
      by_contra h
      exact hB (p₃.mpr h)
    have h3 : b' ∈ B := p₂.mp h2
    have h4 : b ∈ C := q₁.mp hC
    have h5 : a' ∉ C := q₃.mp hC
    have h6 : b' ∉ C := fun h => h5 (q₂.mpr h)
    simp only [hB, hC, h1, h2, h3, h4, h5, h6, and_self, and_false, and_true, ↓reduceIte]
      at hcard
    omega
  · have h1 : a' ∉ B := fun h => hB (p₁.mpr h)
    have h2 : b ∈ B := by
      by_contra h
      exact hB (p₃.mpr h)
    have h3 : b' ∈ B := p₂.mp h2
    have h4 : b ∉ C := fun h => hC (q₁.mpr h)
    have h5 : a' ∈ C := by
      by_contra h
      exact hC (q₃.mpr h)
    have h6 : b' ∈ C := q₂.mp h5
    simp only [hB, hC, h1, h2, h3, h4, h5, h6, and_self, and_false, and_true, ↓reduceIte]
      at hcard
    omega

/-- **Two splits.** Let `G` be loopless cubic, let `M`, `N`, `Z` have the local shape of
`MarkData`, and let no edge outside `M ∪ N` join two marks. If the split into the pairs
`a, a'` and `b, b'` and the split into the pairs `a, b` and `a', b'` each carry two
requirements that are valid, cover their pairs and are not both single demanded
incidences, the mark choices of the cut reduction exist. The marks need not be linked. -/
theorem MarkData.hasMarkChoices_of_two_splits (md : MarkData G M N Z)
    (hc : IsLooplessCubic G) (hTT : ∀ e, e ∉ M ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z))
    (hs : Split Z a a' b b') {ρ₁ ρ₂ σ₁ σ₂ : Requirement V E}
    (h₁ : ρ₁.Valid G (M ∪ N) Z a a' b b') (h₂ : ρ₂.Valid G (M ∪ N) Z b b' a a')
    (hρ : ¬ (ρ₁.IsOne ∧ ρ₂.IsOne)) (c₁ : ρ₁.Covers G M N Z a a')
    (c₂ : ρ₂.Covers G M N Z b b')
    (k₁ : σ₁.Valid G (M ∪ N) Z a b a' b') (k₂ : σ₂.Valid G (M ∪ N) Z a' b' a b)
    (hσ : ¬ (σ₁.IsOne ∧ σ₂.IsOne)) (d₁ : σ₁.Covers G M N Z a b)
    (d₂ : σ₂.Covers G M N Z a' b') : HasMarkChoices G := by
  by_cases hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v
  · obtain ⟨B, f, hm, hsupp, p₁, p₂, p₃, hav⟩ :=
      md.exists_avoiding hc hTT hs hconn ρ₁ ρ₂ h₁ h₂ hρ c₁ c₂
    obtain ⟨C, g, hm', hsupp', q₁, q₂, q₃, hav'⟩ :=
      md.exists_avoiding hc hTT hs.cross hconn σ₁ σ₂ k₁ k₂ hσ d₁ d₂
    refine ⟨B, Z, f, hm, Or.inr ⟨hav, Or.inr ⟨C, g, hm',
      fun e he => (hsupp' e).mpr ((hsupp e).mp he), ?_, hav'⟩⟩⟩
    exact card_common hs p₁ p₂ p₃ q₁ q₂ q₃
  · obtain ⟨B, f, hm, U, hp, hn, hzero⟩ := md.exists_separated hc.1 hs.card hconn
    exact ⟨B, Z, f, hm, Or.inl ⟨U, hp, hn, hzero⟩⟩

/-- **One split and two spokes.** Let `G` be loopless cubic, let `M`, `N`, `Z` have the
local shape of `MarkData`, and let no edge outside `M ∪ N` join two marks. If the split
into the pairs `a, a'` and `b, b'` carries two requirements that are valid, cover their
pairs and are not both single demanded incidences, and the mark `a` is joined by an edge
to each of `b` and `b'`, the mark choices of the cut reduction exist. The marks need not
be linked. -/
theorem MarkData.hasMarkChoices_of_spokes (md : MarkData G M N Z)
    (hc : IsLooplessCubic G) (hTT : ∀ e, e ∉ M ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z))
    (hs : Split Z a a' b b') {ρ₁ ρ₂ : Requirement V E}
    (h₁ : ρ₁.Valid G (M ∪ N) Z a a' b b') (h₂ : ρ₂.Valid G (M ∪ N) Z b b' a a')
    (hρ : ¬ (ρ₁.IsOne ∧ ρ₂.IsOne)) (c₁ : ρ₁.Covers G M N Z a a')
    (c₂ : ρ₂.Covers G M N Z b b') {e₁ e₂ : E} (he : e₁ ≠ e₂) (hj₁ : Joins G e₁ a b)
    (hj₂ : Joins G e₂ a b') : HasMarkChoices G := by
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  by_cases hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v
  · obtain ⟨B, f, hm, hsupp, p₁, p₂, p₃, hav⟩ :=
      md.exists_avoiding hc hTT hs hconn ρ₁ ρ₂ h₁ h₂ hρ c₁ c₂
    refine ⟨B, Z, f, hm, Or.inr ⟨hav, Or.inl ⟨a, hA, ?_⟩⟩⟩
    have hcross : ∀ {e : E} {y : V}, Joins G e a y → y ∈ Z → (a ∈ B ↔ y ∉ B) →
        e ∈ incidentEdges G a ∩ (internalEdges G Z ∩ cutEdges G (Z ∩ B)) := by
      intro e y hj hy hsign
      refine Finset.mem_inter.mpr ⟨hj.mem_incident,
        Finset.mem_inter.mpr ⟨hj.mem_internalEdges hA hy, ?_⟩⟩
      by_cases haB : a ∈ B
      · exact hj.mem_cut (Finset.mem_inter.mpr ⟨hA, haB⟩)
          (fun h => hsign.mp haB (Finset.mem_inter.mp h).2)
      · have hyB : y ∈ B := by
          by_contra h
          exact haB (hsign.mpr h)
        exact hj.symm.mem_cut (Finset.mem_inter.mpr ⟨hy, hyB⟩)
          (fun h => haB (Finset.mem_inter.mp h).2)
    have hsub : ({e₁, e₂} : Finset E) ⊆
        incidentEdges G a ∩ (internalEdges G Z ∩ cutEdges G (Z ∩ B)) := by
      intro e he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl
      · exact hcross hj₁ hB p₃
      · exact hcross hj₂ hB' (by tauto)
    exact le_trans (by rw [Finset.card_pair he]) (Finset.card_le_card hsub)
  · obtain ⟨B, f, hm, U, hp, hn, hzero⟩ := md.exists_separated hc.1 hs.card hconn
    exact ⟨B, Z, f, hm, Or.inl ⟨U, hp, hn, hzero⟩⟩

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
