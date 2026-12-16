module

public import TruthMines.OddFuglede.Cyclic

/-!
# Spectral sets of odd cardinality in cyclic groups of order 2^a r p^n

Here p and r are distinct odd primes. More generally the discarded prime
may be any prime absent from the cardinality, and r may be two.
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {N m p r ℓ a n : ℕ}

/-- Quotient image, by reducing the standard representative. -/
def project (m : ℕ) (S : Finset (ZMod N)) : Finset (ZMod m) :=
  S.image fun x => (x.val : ZMod m)

lemma labels_project [NeZero N] (m : ℕ) (S : Finset (ZMod N)) :
    residues m (labels S) = project m S := by
  ext x
  have he (y : S) : (labels S y : ZMod m) = (y.val.val : ZMod m) := by
    unfold labels
    rw [ZMod.cast_eq_val, Int.cast_natCast]
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨y.val, y.property, (he y).symm⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨y, hy⟩, mem_univ _, he ⟨y, hy⟩⟩

lemma primeFree [Fact ℓ.Prime] {J : Type} [Fintype J] (hℓ : ℓ.Prime)
    (hm : ¬ ℓ ∣ m) (B : J → ℤ)
    (hu : Uniform (AlgebraicClosure (ZMod ℓ)) m (p^n) r B) :
    ∃ (L : Type) (_ : Fintype L) (D : L → ℤ), ∀ {I : Type} [Fintype I] (A : I → ℤ),
      Spectral (ℓ^a * m) A B → ¬ ℓ ∣ Fintype.card I →
      Complete (ℓ^a * m) A D ∧ Sep m A ∧ Sep m B ∧ Pair ℂ m A B := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero (ℓ^a) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  obtain ⟨L, _, D, hd⟩ := hu
  refine ⟨L × ZMod (ℓ^a), inferInstance, spread (ℓ^a) m D, ?_⟩
  intro I _ A h hk
  have H := h.modulo (K := AlgebraicClosure (ZMod ℓ)) hm hk
  obtain ⟨hD, _, hp⟩ := hd _ H
  exact ⟨hD.expand H.pos.ne', H.sep, H.flip.sep, hp⟩

/-- A common translation set for all spatial sets with the prescribed spectrum.
Projection removes the whole unused primary component from both sets and
preserves the complex spectral pairing. -/
theorem spectral_to_tile (hℓ : ℓ.Prime) (hp : p.Prime) (hr : r.Prime)
    (ho : 2 < p) (hc : p.Coprime r) (hm : ¬ ℓ ∣ r*p^n)
    (T : Finset (ZMod (ℓ^a * (r*p^n)))) :
    ∃ D : Finset (ZMod (ℓ^a * (r*p^n))), ∀ S, IsSpectralPair S T → ¬ ℓ ∣ S.card →
      Tiles S D ∧ (project (r*p^n) S).card = S.card ∧
        (project (r*p^n) T).card = T.card ∧ IsSpectralPair (project (r*p^n) S) (project (r*p^n) T) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero (r*p^n) := ⟨mul_ne_zero hr.ne_zero (pow_ne_zero _ hp.ne_zero)⟩
  have : NeZero (ℓ^a * (r*p^n)) := ⟨mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (NeZero.ne _)⟩
  obtain ⟨L, _, D, hD⟩ := primeFree (a := a) hℓ hm (labels T)
    (twoCoordinates (AlgebraicClosure (ZMod ℓ)) hp hr hc ho n (labels T))
  refine ⟨residues _ D, ?_⟩
  intro S h hk
  obtain ⟨hc', hs, ht, he⟩ := hD _ h.labels_spec (by simpa using hk)
  rw [← labels_project, ← labels_project (r*p^n) T, hs.count, ht.count,
    Fintype.card_coe, Fintype.card_coe]
  exact ⟨hc'.tiles, rfl, rfl, he.cyclic hs ht⟩

end TruthMines.OddFuglede
