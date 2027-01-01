module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Definitions

/-!
# The graph spectrum in the distinguishability convention

We store the **complement** of the confusability graph. Thus edges
are distinguishable pairs. Cohomomorphisms become homomorphisms,
disjoint union becomes join, and strong product becomes OR product.
See de Boer, Buys and Zuiddam (arXiv:2404.16763), §§2 and 4.
-/

@[expose] public noncomputable section

open scoped Cardinal Classical

namespace TruthMines.Core.Combinatorics.GraphSpectrum

namespace Graph

/-- The bundled induced graph, using Mathlib's native restriction. -/
def induced (G : Graph) (S : Set G.V) : Graph :=
  ⟨S, G.D.induce S⟩

theorem induced_maps (G : Graph) (S : Set G.V) : (G.induced S).Maps G :=
  ⟨Subtype.val, fun _ _ h => h⟩

theorem Maps.refl (G : Graph) : G.Maps G := ⟨id, fun _ _ h => h⟩

theorem Maps.trans {G H K : Graph} (h : G.Maps H) (k : H.Maps K) : G.Maps K := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨g ∘ f, fun _ _ e => hg (hf e)⟩

variable {G H A B : Graph}

theorem Maps.join (f : G.Maps A) (g : H.Maps B) : (G.join H).Maps (A.join B) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  refine ⟨Sum.map f g, ?_⟩
  rintro (_|_) (_|_) h
  · exact hf h
  · trivial
  · trivial
  · exact hg h

theorem Maps.prod (f : G.Maps A) (g : H.Maps B) : (G.prod H).Maps (A.prod B) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  exact ⟨Prod.map f g, fun _ _ h => Or.imp (fun e => hf e) (fun e => hg e) h⟩

theorem small_clique (n : ℕ) : (clique n).Small := inferInstanceAs (Finite (Fin n))

theorem Small.join (g : G.Small) (h : H.Small) : (G.join H).Small := by
  unfold Small at *
  exact inferInstanceAs (Finite (G.V ⊕ H.V))

theorem Small.prod (g : G.Small) (h : H.Small) : (G.prod H).Small := by
  unfold Small at *
  exact inferInstanceAs (Finite (G.V × H.V))

theorem map_card (G : Graph) [Fintype G.V] : G.Maps (clique (Fintype.card G.V)) :=
  ⟨Fintype.equivFin G.V, fun _ _ h => (Fintype.equivFin G.V).injective.ne h.ne⟩

theorem Eligible.target (g : G.Eligible) : ∃ T : Graph, T.Small ∧ G.Maps T := by
  obtain ⟨n, p⟩ := g.2
  exact ⟨clique n, small_clique n, p⟩

theorem eligible_of_target (c : #G.V ≤ 𝔠) (a : A.Small) (f : G.Maps A) : G.Eligible := by
  have : Finite A.V := a
  let : Fintype A.V := Fintype.ofFinite A.V
  exact ⟨c, Fintype.card A.V, f.trans (map_card A)⟩

theorem Small.eligible (g : G.Small) : G.Eligible := by
  unfold Small at g
  exact eligible_of_target
    ((Cardinal.lt_aleph0_of_finite G.V).le.trans Cardinal.aleph0_le_continuum) g (Maps.refl G)

theorem Eligible.join (g : G.Eligible) (h : H.Eligible) : (G.join H).Eligible := by
  obtain ⟨A, ha, f⟩ := g.target
  obtain ⟨B, hb, k⟩ := h.target
  refine eligible_of_target ?_ (ha.join hb) (f.join k)
  change #(G.V ⊕ H.V) ≤ 𝔠
  simp only [Cardinal.mk_sum, Cardinal.lift_id]
  exact (add_le_add g.1 h.1).trans_eq Cardinal.continuum_add_self

theorem Eligible.prod (g : G.Eligible) (h : H.Eligible) : (G.prod H).Eligible := by
  obtain ⟨A, ha, f⟩ := g.target
  obtain ⟨B, hb, k⟩ := h.target
  refine eligible_of_target ?_ (ha.prod hb) (f.prod k)
  change #(G.V × H.V) ≤ 𝔠
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact (mul_le_mul' g.1 h.1).trans_eq Cardinal.continuum_mul_self

end Graph

theorem small_lex {G H : Graph} (g : G.Small) (h : H.Small) : (lex G H).Small :=
  g.prod h

theorem Spectral.finite {f : Graph → ℝ} (h : Spectral Graph.Eligible f) :
    Spectral Graph.Small f where
  nonneg g := h.nonneg g.eligible
  norm := h.norm
  mono g k := h.mono g.eligible k.eligible
  add g k := h.add g.eligible k.eligible
  mul g k := h.mul g.eligible k.eligible

end TruthMines.Core.Combinatorics.GraphSpectrum
