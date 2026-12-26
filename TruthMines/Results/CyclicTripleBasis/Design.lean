module

public import TruthMines.Results.CyclicTripleBasis.Edges

/-! # A matching at each good mark, with no second common mark -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

/-- Each slot gives a three-term representation. Across all slots at one
good mark, every vertex appears at most once. At any other good mark at
least one vertex of this edge is unused. -/
structure Design (V S : Type) (q : ℕ) where
  good : ZMod q → Prop
  point : V → ZMod q
  edge : ZMod q → S → Fin 3 → V
  represents : ∀ s, good s → ∀ e, ∑ i, point (edge s e i) = s
  matching : ∀ s, good s → Function.Injective (fun y : S × Fin 3 => edge s y.1 y.2)
  unique : ∀ s, good s → ∀ e r, good r →
    (∀ i, ∃ f j, edge s e i = edge r f j) → s = r

namespace Block

variable {T : Type} {B : Block T} {t : T → ZMod B.q}

private lemma matching_safe {p q : Triple T} {x y : B.Inputs}
    (hs : ¬B.fails t (p, x)) (h : B.mark t p x = B.mark t q y)
    {i j : Fin 3} (he : B.edge p x i = B.edge q y j) : p = q := by
  obtain ⟨a, ha, had⟩ := through_equal t he
  rw [← h] at had
  by_contra hn
  exact hs ⟨.inl (i, a), by rw [ha]; exact hn, had⟩

private lemma no_double {p : Triple T} {x : B.Inputs}
    (hs : ¬B.fails t (p, x)) {s : ZMod B.q} (f : Triple T → B.Inputs)
    (hf : ∀ q, B.mark t q (f q) = s) (a : Fin 3 → Triple T) (b : Fin 3 → Fin 3)
    (he : ∀ i, B.edge p x i = B.edge (a i) (f (a i)) (b i))
    (i j k : Fin 3) (hij : i ≠ j) (h : a i = a j) : a i = a k := by
  by_contra hn
  have hh := he j
  rw [← h] at hh
  have hb : b i ≠ b j := by
    intro H
    rw [← H] at hh
    exact hij (B.edge_inj p x ((he i).trans hh.symm))
  obtain ⟨l, hl⟩ := B.two_through_edge t (a i) (f (a i)) _ _ hb
  obtain ⟨c, hc, hthrough⟩ := through_equal t (he k)
  rw [hf, ← raw_eq (he i), ← raw_eq hh] at hl
  rw [hf] at hthrough
  exact hs ⟨.inr (.inl ((i, j, k), a i, l, c)), by rw [hc]; exact hn, s, hl, hthrough⟩

private lemma unique_safe {p : Triple T} {x : B.Inputs}
    (hs : ¬B.fails t (p, x)) {s : ZMod B.q} (f : Triple T → B.Inputs)
    (hf : ∀ q, B.mark t q (f q) = s)
    (h : ∀ i, ∃ q j, B.edge p x i = B.edge q (f q) j) : B.mark t p x = s := by
  choose a b he using h
  have hn := no_double hs f hf a b he
  have hall : a 0 = a 1 ∧ a 0 = a 2 := by
    by_cases h₁ : a 0 = a 1
    · exact ⟨h₁, hn 0 1 2 (by decide) h₁⟩
    by_cases h₂ : a 0 = a 2
    · exact ⟨hn 0 2 1 (by decide) h₂, h₂⟩
    by_cases h₃ : a 1 = a 2
    · exact False.elim (h₁ (hn 1 2 0 (by decide) h₃).symm)
    obtain ⟨u, hu, h₀⟩ := through_equal t (he 0)
    obtain ⟨v, hv, h₁'⟩ := through_equal t (he 1)
    obtain ⟨z, hz, h₂'⟩ := through_equal t (he 2)
    rw [hf] at h₀ h₁' h₂'
    exact False.elim (hs ⟨.inr (.inr (u, v, z)), by rwa [hu, hv], by rwa [hu, hz],
      by rwa [hv, hz], s, h₀, h₁', h₂'⟩)
  apply Eq.trans _ (hf (a 0))
  apply mark_eq_of_vertices
  intro i
  have hi : a i = a 0 := by
    fin_cases i
    · rfl
    · exact hall.1.symm
    · exact hall.2.symm
  exact ⟨b i, by simpa only [hi] using he i⟩

theorem design_of_usable (B : Block T) (t : T → ZMod B.q) :
    ∃ D : Design B.Vertex (Triple T) B.q, D.good = B.usable t := by
  classical
  have H (s : ZMod B.q) (p : Triple T) :
      ∃ x, B.usable t s → B.mark t p x = s ∧ ¬B.fails t (p, x) := by
    by_cases h : B.usable t s
    · obtain ⟨x, hx⟩ := h p
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun hs => (h hs).elim⟩
  choose f hf using H
  refine ⟨⟨B.usable t, B.point t, fun s p => B.edge p (f s p), ?_, ?_, ?_⟩, rfl⟩
  · intro s hs p
    rw [edge_sum]
    exact (hf s p hs).1
  · rintro s hs ⟨p, i⟩ ⟨q, j⟩ h
    have hp := matching_safe (hf s p hs).2 ((hf s p hs).1.trans (hf s q hs).1.symm) h
    subst q
    exact Prod.ext rfl (B.edge_inj p (f s p) h)
  · intro s hs p r hr h
    exact (hf s p hs).1.symm.trans (unique_safe (hf s p hs).2 (f r)
      (fun q => (hf r q hr).1) h)

end Block

end TruthMines.Results.CyclicTripleBasis
