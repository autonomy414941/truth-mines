module

public import TruthMines.Results.AffineTriples.Doubling

/-! # A strict loss at a difference of two -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

/-- Both parities occur in the last endpoint set. -/
def Both (A : ISet) := (slice A 2 0).Nonempty ∧ (slice A 2 1).Nonempty

theorem Both.nonempty {X : ISet} (h : Both X) : X.Nonempty := by
  obtain ⟨x,hx⟩ := h.1
  exact ⟨x,(mem_slice.mp hx).1⟩

/-- Number of unavailable pairs in one directed trit block. -/
def lost (A Y B : ISet) (d : ℤ) := wt A * wt B - hits A Y B d

theorem lost_nn (A Y B : ISet) (d : ℤ) : 0 ≤ lost A Y B d :=
  sub_nonneg.mpr (cap_ends _ _ _ _)

/-- Peel one chain for each parity of the last endpoint. -/
theorem one_chain {A B : ISet} (Y : ISet) {d : ℤ} (he : d%2 = 0)
    (ha : A.Nonempty) (hb : Both B) :
    2*wt A+wt B-wt Y-2 ≤ lost A Y B d := by
  have H (q : ℤ) (h : (slice B 2 q).Nonempty) :
      hits A (slice Y 2 q) (slice B 2 q) d ≤
        wt (slice Y 2 q) + (wt A-1)*(wt (slice B 2 q)-1) := by
    exact outer_chain (slice Y 2 q) d ha h
  have h : Opp 0 1 := .inl ⟨rfl,rfl⟩
  rw [lost, both_parts A Y B h he, (parities B h).weight, (parities Y h).weight]
  linarith only [H 0 hb.1, H 1 hb.2]

private theorem pair_forced {A B Y : ISet} {d x z : ℤ} (hx : x ∈ A) (hz : z ∈ B)
    (hl : lost A Y B d < 1) : ∃ y ∈ Y, 2*x+z = 3*y+d := by
  by_contra! h
  have hc : (triples A Y B d).card ≤ ((A ×ˢ B).erase (x,z)).card := by
    apply card_le_card_of_injOn (fun p => (p.1,p.2.2))
    · rintro ⟨r,s,t⟩ g
      obtain ⟨a,b,c,e⟩ := mem_triples.mp g
      refine mem_erase.mpr ⟨?_,mem_product.mpr ⟨a,c⟩⟩
      intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact h s b e
    · rintro ⟨r,s,t⟩ g ⟨u,v,w⟩ k he
      have := (mem_triples.mp g).2.2.2
      have := (mem_triples.mp k).2.2.2
      simp only [Prod.mk.injEq] at he ⊢
      omega
  have hh : ((A ×ˢ B).erase (x,z)).card + 1 = A.card * B.card := by
    rw [← card_product,card_erase_add_one (mem_product.mpr ⟨hx,hz⟩)]
  have he : hits A Y B d + 1 ≤ wt A * wt B := by
    unfold hits wt
    exact_mod_cast (show (triples A Y B d).card+1 ≤ A.card*B.card by omega)
  unfold lost at hl
  linarith only [hl,he]

/-- Equality in the product bound and the chain bound forces the two
least endpoints to hit the least middle point. -/
theorem forced_min {A B Y : ISet} {d : ℤ} (he : d%2 = 0)
    (ha : A.Nonempty) (hb : Both B) (hy : Y.Nonempty)
    (h₁ : lost A Y B d < 1) (h₂ : lost A Y B d < 2*wt A+wt B-wt Y-1) :
    2*A.min' ha + B.min' hb.nonempty = 3*Y.min' hy+d := by
  obtain ⟨y,gy,eq⟩ := pair_forced (min'_mem _ ha) (min'_mem _ hb.nonempty) h₁
  have yl := min'_le _ y gy
  by_contra hne
  have e : triples A (Y.erase (Y.min' hy)) B d = triples A Y B d := by
    ext ⟨x,u,z⟩
    simp only [mem_triples,mem_erase]
    constructor
    · tauto
    rintro ⟨a,b,c,g⟩
    refine ⟨a,⟨?_,b⟩,c,g⟩
    have := min'_le _ x a
    have := min'_le _ z c
    omega
  have hh := one_chain (Y.erase (Y.min' hy)) he ha hb
  have hw : wt (Y.erase (Y.min' hy)) + 1 = wt Y := by
    unfold wt
    exact_mod_cast card_erase_add_one (min'_mem Y hy)
  unfold lost hits at hh h₂
  rw [e] at hh
  linarith only [h₂,hh,hw]

/-- The three simultaneous minimum identities would force the minima to
coincide. Distinct trits therefore incur a whole extra unit of loss. -/
theorem two_gap {A B C Y : ISet} {d : ℤ} (he : d%2 = 0)
    (ha : Both A) (hb : Both B) (hc : Both C) (hy : Y.Nonempty)
    (hne : A.min' ha.nonempty ≠ B.min' hb.nonempty)
    (hw : wt A + wt B + wt C = wt Y + 2) :
    1 ≤ lost A Y B d + lost B Y C d + lost C Y A d := by
  by_contra! h
  have h₀ := lost_nn A Y B d
  have h₁ := lost_nn B Y C d
  have h₂ := lost_nn C Y A d
  have u := one_chain Y he ha.nonempty hb
  have v := one_chain Y he hb.nonempty hc
  have w := one_chain Y he hc.nonempty ha
  have e₀ := forced_min he ha.nonempty hb hy (by linarith only [h,h₁,h₂])
    (by linarith only [h,v,w,hw])
  have e₁ := forced_min he hb.nonempty hc hy (by linarith only [h,h₀,h₂])
    (by linarith only [h,u,w,hw])
  have e₂ := forced_min he hc.nonempty ha hy (by linarith only [h,h₀,h₁])
    (by linarith only [h,u,v,hw])
  omega

end

end TruthMines.Results.AffineTriples
