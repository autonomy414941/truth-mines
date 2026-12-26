module

public import TruthMines.Core.Combinatorics.StanleyDecomposition
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

/-!
# Products and disjoint unions of exponent families

Stanley decompositions concatenate across disjoint families. Across
disjoint variable sets they multiply, adding the numbers of free
variables.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Finset Core.Combinatorics

variable {X Y : Type} {D E : Set (X → ℕ)} {F : Set (Y → ℕ)} {d e : ℕ}

def Deep (D : Set (X → ℕ)) (d : ℕ) :=
  ∃ P, Decomposes D P ∧ ∀ p ∈ P, d ≤ p.free.card

theorem Deep.lower (h : Deep D d) (he : e ≤ d) : Deep D e := by
  obtain ⟨P,hp,hl⟩ := h
  exact ⟨P,hp,fun p hm => he.trans (hl p hm)⟩

theorem Deep.join (h : Deep D d) (g : Deep E d) (hd : ∀ x ∈ D, x ∈ E → False) :
    Deep (D ∪ E) d := by
  classical
  obtain ⟨P,hp,hl⟩ := h
  obtain ⟨Q,hq,hl'⟩ := g
  refine ⟨P ∪ Q,⟨?_,?_⟩,?_⟩
  · intro p hm x hx
    exact (mem_union.mp hm).imp (fun h => hp.1 p h x hx) (fun h => hq.1 p h x hx)
  · rintro x (hx | hx)
    · obtain ⟨p,⟨hm,hc⟩,hu⟩ := hp.2 x hx
      refine ⟨p,⟨mem_union_left _ hm,hc⟩,fun q h => hu _ ⟨?_,h.2⟩⟩
      exact (mem_union.mp h.1).resolve_right fun he => hd x hx (hq.1 _ he _ h.2)
    obtain ⟨p,⟨hm,hc⟩,hu⟩ := hq.2 x hx
    refine ⟨p,⟨mem_union_right _ hm,hc⟩,fun q h => hu _ ⟨?_,h.2⟩⟩
    exact (mem_union.mp h.1).resolve_left fun he => hd x (hp.1 _ he _ h.2) hx
  intro p h
  exact (mem_union.mp h).elim (hl p) (hl' p)

theorem deep_all (X : Type) [Fintype X] : Deep (Set.univ : Set (X → ℕ)) (Fintype.card X) := by
  classical
  let s : Space X := ⟨0,univ⟩
  refine ⟨{s},⟨fun _ _ _ _ => Set.mem_univ _,fun x _ => ?_⟩,?_⟩
  · exact ⟨s,⟨mem_singleton_self _,fun i => ⟨Nat.zero_le _,fun h =>
      False.elim (h (mem_univ i))⟩⟩,fun _ h => mem_singleton.mp h.1⟩
  simp [s]

def left (z : X ⊕ Y → ℕ) (i : X) := z (.inl i)
def right (z : X ⊕ Y → ℕ) (j : Y) := z (.inr j)

def rect (D : Set (X → ℕ)) (F : Set (Y → ℕ)) :=
  {z : X ⊕ Y → ℕ | left z ∈ D ∧ right z ∈ F}

private def product (s : Space X × Space Y) : Space (X ⊕ Y) :=
  ⟨Sum.elim s.1.base s.2.base, s.1.free.disjSum s.2.free⟩

private theorem product_iff (s : Space X × Space Y) (z : X ⊕ Y → ℕ) :
    (product s).contains z ↔ s.1.contains (left z) ∧ s.2.contains (right z) := by
  constructor
  · exact fun h => ⟨fun i => by simpa [product,left] using h (.inl i),
      fun j => by simpa [product,right] using h (.inr j)⟩
  rintro ⟨h,g⟩ (i | j)
  · simpa [product,left] using h i
  simpa [product,right] using g j

theorem Deep.rect (h : Deep D d) (g : Deep F e) :
    Deep (IdealOscillation.rect D F) (d+e) := by
  classical
  obtain ⟨P,hp,hl⟩ := h
  obtain ⟨Q,hq,hm⟩ := g
  refine ⟨(P ×ˢ Q).image product,⟨?_,?_⟩,?_⟩
  · intro s hs z hz
    obtain ⟨⟨p,q⟩,hh,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    exact ⟨hp.1 _ ha _ ((product_iff _ _).mp hz).1,hq.1 _ hb _ ((product_iff _ _).mp hz).2⟩
  · rintro z ⟨ha,hb⟩
    obtain ⟨p,⟨h₁,h₂⟩,h₃⟩ := hp.2 _ ha
    obtain ⟨q,⟨g₁,g₂⟩,g₃⟩ := hq.2 _ hb
    refine ⟨product (p,q),⟨mem_image_of_mem _ (mem_product.mpr ⟨h₁,g₁⟩),
      (product_iff _ _).mpr ⟨h₂,g₂⟩⟩,?_⟩
    rintro s ⟨hs,hz⟩
    obtain ⟨⟨p',q'⟩,hh,rfl⟩ := mem_image.mp hs
    obtain ⟨f₁,f₂⟩ := mem_product.mp hh
    obtain ⟨f₃,f₄⟩ := (product_iff _ _).mp hz
    exact congrArg product (Prod.ext (h₃ _ ⟨f₁,f₃⟩) (g₃ _ ⟨f₂,f₄⟩))
  intro s hs
  obtain ⟨⟨p,q⟩,hh,rfl⟩ := mem_image.mp hs
  obtain ⟨ha,hb⟩ := mem_product.mp hh
  simpa [product] using Nat.add_le_add (hl _ ha) (hm _ hb)

end TruthMines.Results.IdealOscillation
