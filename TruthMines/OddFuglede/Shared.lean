module

public import TruthMines.OddFuglede.Adjoin

/-!
# The common-complement property in the cyclic group itself
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

variable {ℓ a : ℕ}

/-- A common translation set for all spatial sets with the prescribed spectrum,
at every cardinality prime to ℓ. -/
def Shared (ℓ N : ℕ) : Prop :=
  ∀ T : Finset (ZMod N), ∃ D : Finset (ZMod N),
    ∀ S, IsSpectralPair S T → ¬ ℓ ∣ S.card → Tiles S D

lemma Tiles.complete [NeZero N] {T : Finset (ZMod N)} (hs : Sep N B)
    (ht : Tiles (residues N B) T) : Complete N B (labels T) := by
  let g (j : J) : residues N B := ⟨_, mem_image_of_mem (fun j => (B j : ZMod N)) (mem_univ j)⟩
  let f (z : residues N B × T) := z.1.val + z.2.val
  have hf : Bijective f := (bijective_iff_existsUnique f).mpr ht
  constructor
  · have hh := Fintype.card_congr (Equiv.ofBijective f hf)
    rwa [Fintype.card_prod, Fintype.card_coe (residues N B), hs.count, ZMod.card] at hh
  intro i j x y hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  have hh : f (g i, x) = f (g j, y) := by
    change (B i : ZMod N) + x.val = B j + y.val
    simp only [labels, Int.cast_add, Int.cast_sub, ZMod.intCast_zmod_cast] at hd
    linear_combination hd
  obtain ⟨he, he'⟩ := Prod.mk.inj (hf.1 hh)
  exact ⟨hs.distinct (congrArg Subtype.val he), he'⟩

lemma Shared.common [NeZero N] (h : Shared ℓ N) : Common ℓ N := by
  intro I _ A
  obtain ⟨T, ht⟩ := h (residues N A)
  refine ⟨T, inferInstance, labels T, ?_⟩
  intro J _ B H hk
  exact Tiles.complete H.flip.sep (ht _ (H.flip.cyclic H.flip.sep H.sep)
    (by rw [H.flip.sep.count]; exact hk))

lemma Common.shared [NeZero N] (h : Common ℓ N) : Shared ℓ N := by
  intro T
  obtain ⟨L, _, D, hd⟩ := h (labels T)
  refine ⟨residues _ D, ?_⟩
  intro S hs hk
  have ht : Fintype.card T ≠ 0 := by
    rw [Fintype.card_coe, ← hs.2.1]
    exact (card_pos.mpr hs.1).ne'
  have H := hs.labels_spec.pair (NeZero.ne _) ht
  exact (hd _ H.flip (by simpa using hk)).tiles

/-- Adjoining any power of p costs only the prime-to-ℓ part of the old order. -/
theorem Shared.adjoin (hℓ : ℓ.Prime) (hp : p.Prime) (ho : 2 < p)
    (hu : ℓ.Coprime p) (hc : ℓ.Coprime R) (hr : 0 < R) (hlt : R < p)
    (ih : Shared ℓ (ℓ^a * R)) (n : ℕ) : Shared ℓ (ℓ^a * (p^n*R)) := by
  have : NeZero (ℓ^a * R) := ⟨(Nat.mul_pos (pow_pos hℓ.pos _) hr).ne'⟩
  have : NeZero (ℓ^a * (p^n*R)) :=
    ⟨(Nat.mul_pos (pow_pos hℓ.pos _) (Nat.mul_pos (pow_pos hp.pos _) hr)).ne'⟩
  exact Common.shared (Common.adjoin hℓ hp ho hu hc hr hlt ih.common n)

end TruthMines.OddFuglede
