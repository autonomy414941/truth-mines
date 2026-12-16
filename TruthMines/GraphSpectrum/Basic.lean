module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The graph spectrum in the distinguishability convention

We store the **complement** of the confusability graph. Thus edges
are distinguishable pairs. Cohomomorphisms become homomorphisms,
disjoint union becomes join, and strong product becomes OR product.
See de Boer, Buys and Zuiddam (arXiv:2404.16763), §§2 and 4.
-/

@[expose] public noncomputable section

open scoped Cardinal Classical

namespace TruthMines.GraphSpectrum

structure Graph where
  V : Type
  D : SimpleGraph V

namespace Graph

def Maps (G H : Graph) : Prop :=
  ∃ f : G.V → H.V, ∀ ⦃x y⦄, G.D.Adj x y → H.D.Adj (f x) (f y)

theorem Maps.refl (G : Graph) : G.Maps G := ⟨id, fun _ _ h => h⟩

theorem Maps.trans {G H K : Graph} (h : G.Maps H) (k : H.Maps K) : G.Maps K := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨g ∘ f, fun _ _ e => hg (hf e)⟩

def clique (n : ℕ) : Graph := ⟨Fin n, ⊤⟩

def join (G H : Graph) : Graph where
  V := G.V ⊕ H.V
  D := {
    Adj := fun x y => match x, y with
      | .inl a, .inl b => G.D.Adj a b
      | .inr a, .inr b => H.D.Adj a b
      | _, _ => True
    symm := ⟨by
      rintro (_|_) (_|_) h
      · exact G.D.symm.symm _ _ h
      · trivial
      · trivial
      · exact H.D.symm.symm _ _ h⟩
    loopless := ⟨by
      rintro (a|b)
      · exact G.D.loopless.irrefl a
      · exact H.D.loopless.irrefl b⟩ }

def prod (G H : Graph) : Graph where
  V := G.V × H.V
  D := {
    Adj := fun x y => G.D.Adj x.1 y.1 ∨ H.D.Adj x.2 y.2
    symm := ⟨fun _ _ h => h.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
    loopless := ⟨fun _ => not_or.mpr ⟨G.D.loopless.irrefl _, H.D.loopless.irrefl _⟩⟩ }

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

def Small (G : Graph) : Prop := Finite G.V

theorem small_clique (n : ℕ) : (clique n).Small := inferInstanceAs (Finite (Fin n))

theorem Small.join (g : G.Small) (h : H.Small) : (G.join H).Small := by
  unfold Small at *
  exact inferInstanceAs (Finite (G.V ⊕ H.V))

theorem Small.prod (g : G.Small) (h : H.Small) : (G.prod H).Small := by
  unfold Small at *
  exact inferInstanceAs (Finite (G.V × H.V))

theorem map_card (G : Graph) [Fintype G.V] : G.Maps (clique (Fintype.card G.V)) :=
  ⟨Fintype.equivFin G.V, fun _ _ h => (Fintype.equivFin G.V).injective.ne h.ne⟩

/-- The cardinal bound and finite clique-cover condition in §4.2.
Mapping to any finite target suffices, as its vertices can be given distinct colours. -/
def Eligible (G : Graph) : Prop :=
  #G.V ≤ 𝔠 ∧ ∃ n, G.Maps (clique n)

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

/-- Only values on the domain `P` are used or compared. -/
structure Spectral (P : Graph → Prop) (f : Graph → ℝ) : Prop where
  nonneg : ∀ {G}, P G → 0 ≤ f G
  norm : ∀ n, f (.clique n) = n
  mono : ∀ {G H}, P G → P H → G.Maps H → f G ≤ f H
  add : ∀ {G H}, P G → P H → f (G.join H) = f G + f H
  mul : ∀ {G H}, P G → P H → f (G.prod H) = f G * f H

theorem Spectral.finite {f : Graph → ℝ} (h : Spectral Graph.Eligible f) :
    Spectral Graph.Small f where
  nonneg g := h.nonneg g.eligible
  norm := h.norm
  mono g k := h.mono g.eligible k.eligible
  add g k := h.add g.eligible k.eligible
  mul g k := h.mul g.eligible k.eligible

end TruthMines.GraphSpectrum
