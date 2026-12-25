module

public import TruthMines.Results.IdentityFreeDimension.Basic

@[expose] public section

/-!
# Labellings of the leaves of a tree

`lab S w` is the finite set of all trees over `X × ℕ` obtained from `w : FreeMagma X` by attaching
a label from `S` to every leaf.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

variable {X : Type*} [DecidableEq X]

/-- All labellings of the leaves of `w` by elements of `S`. -/
def lab (S : Finset ℕ) : FreeMagma X → Finset (FreeMagma (X × ℕ))
  | .of a => S.image fun l => FreeMagma.of (a, l)
  | .mul x y => (lab S x ×ˢ lab S y).image fun p => FreeMagma.mul p.1 p.2

theorem mem_lab {S : Finset ℕ} {w : FreeMagma X} {t : FreeMagma (X × ℕ)} :
    t ∈ lab S w ↔ tmap Prod.fst t = w ∧ ∀ p ∈ leaves t, p.2 ∈ S := by
  induction w using FreeMagma.rec generalizing t with
  | of a =>
    simp only [lab, Finset.mem_image]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨rfl, fun p hp => ?_⟩
      have : p = (a, l) := by simpa [leaves] using hp
      rw [this]; exact hl
    · rintro ⟨h1, h2⟩
      cases t with
      | of p =>
        obtain ⟨b, l⟩ := p
        simp only [tmap] at h1
        injection h1 with hb
        exact ⟨l, h2 (b, l) (by simp [leaves]), by rw [hb]⟩
      | mul u v => simp [tmap] at h1
  | mul x y ihx ihy =>
    simp only [lab, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      obtain ⟨hu1, hu2⟩ := ihx.mp hu
      obtain ⟨hv1, hv2⟩ := ihy.mp hv
      refine ⟨by simp only [tmap, hu1, hv1], fun p hp => ?_⟩
      simp only [leaves, Multiset.mem_add] at hp
      rcases hp with hp | hp
      exacts [hu2 p hp, hv2 p hp]
    · rintro ⟨h1, h2⟩
      cases t with
      | of p => simp [tmap] at h1
      | mul u v =>
        simp only [tmap] at h1
        injection h1 with h1a h1b
        exact ⟨(u, v), ⟨ihx.mpr ⟨h1a, fun p hp => h2 p (by simp [leaves, hp])⟩,
          ihy.mpr ⟨h1b, fun p hp => h2 p (by simp [leaves, hp])⟩⟩, rfl⟩

end TruthMines.Results.IdentityFreeDimension
