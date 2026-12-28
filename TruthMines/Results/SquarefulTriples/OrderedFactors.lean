module

public import TruthMines.Results.SquarefulTriples.FactorPartition

/-!
# Ordering the factors

The unique diagonal point is the factorization 1 = 1 · 1.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def orderedFactors (t : ℝ) := (factorPairs t).filter fun a => a.1 < a.2

variable {a : ℕ × ℕ} {t : ℝ}

lemma mem_orderedFactors :
    a ∈ orderedFactors t ↔ Factors t a.1 a.2 ∧ a.1 < a.2 := by
  rw [orderedFactors,mem_filter,mem_factorPairs]

lemma diagonal (ht : 1 ≤ t) :
    ((factorPairs t).filter fun a => a.1 = a.2) = {(1,1)} := by
  ext ⟨m,n⟩
  rw [mem_filter,mem_factorPairs,mem_singleton]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,_,_,z,he,_,hc⟩,h⟩
    obtain rfl : z = m := by omega
    exact ⟨(Nat.coprime_self _).mp hc,h.symm.trans ((Nat.coprime_self _).mp hc)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨by decide,by decide,fun p hp hd => (hp.not_dvd_one hd).elim,1,rfl,by simpa using ht,
      by decide⟩,rfl⟩

lemma order_count (ht : 1 ≤ t) :
    2 * #(orderedFactors t) + 1 = #(factorPairs t) := by
  have he : (((factorPairs t).filter fun a => ¬a.1 < a.2).filter
      fun a => ¬a.1 = a.2) = (orderedFactors t).image Prod.swap := by
    ext ⟨m,n⟩
    rw [mem_filter,mem_filter,mem_factorPairs,mem_image]
    simp only
    constructor
    · rintro ⟨⟨h,h'⟩,hn⟩
      exact ⟨(n,m),mem_orderedFactors.mpr ⟨flip_factors.mp h,show n < m by omega⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,h,he⟩
      simp only [Prod.swap_prod_mk,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      obtain ⟨h,hh⟩ := mem_orderedFactors.mp h
      exact ⟨⟨flip_factors.mp h,not_lt_of_ge hh.le⟩,hh.ne'⟩
  have hd : (((factorPairs t).filter fun a => ¬a.1 < a.2).filter
      fun a => a.1 = a.2) = {(1,1)} := by
    rw [← diagonal ht]
    ext a
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact lt_irrefl _⟩,h.2⟩⟩
  have h₁ := card_filter_add_card_filter_not (s:=factorPairs t) (fun a => a.1 < a.2)
  have h₂ := card_filter_add_card_filter_not (s:=(factorPairs t).filter fun a => ¬a.1 < a.2)
    (fun a => a.1 = a.2)
  rw [hd,he,card_singleton,card_image_of_injective _ Prod.swap_injective] at h₂
  unfold orderedFactors at *
  omega

end SquarefulTriples.Hyperbola
