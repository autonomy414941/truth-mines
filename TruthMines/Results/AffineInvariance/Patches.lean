module

public import TruthMines.Results.AffineInvariance.Boundary

/-! # Inverse images of a point by a family of affine maps -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset
open scoped Classical

variable {p K t : ℕ} [Fact p.Prime]

abbrev Family (p : ℕ) := Finset (ZMod p × ZMod p)

variable {F G : Family p}

def act (f : ZMod p × ZMod p) (x : ZMod p) := f.1 * x + f.2

def patch (F : Family p) (z : ZMod p) :=
  univ.filter fun x => ∃ f ∈ F, act f x = z

@[simp] lemma mem_patch {x z : ZMod p} : x ∈ patch F z ↔ ∃ f ∈ F, act f x = z := by
  simp [patch]

def valid (F : Family p) : Prop := ∀ f ∈ F, f.1 ≠ 0

/-- Most f in F can be written as g after the allowed map, for some g in F. -/
def retained (F : Family p) (K t : ℕ) : Prop :=
  ∀ a b : ZMod p, allowed K a b → ∃ G ⊆ F, t * (F \ G).card ≤ 4 * F.card ∧
    ∀ f ∈ G, ∃ g ∈ F, ∀ x, act g (a * x + b) = act f x

lemma patch_card (hv : valid F) (z : ZMod p) : (patch F z).card ≤ F.card := by
  refine le_trans (card_le_card ?_) (card_image_le (s := F)
    (f := fun f => (z - f.2) / f.1))
  intro x hx
  obtain ⟨f, hf, he⟩ := mem_patch.mp hx
  refine mem_image.mpr ⟨f, hf, (div_eq_iff (hv f hf)).mpr ?_⟩
  rw [← he, act, add_sub_cancel_right, mul_comm]

lemma patch_outgoing (hv : valid F) (hr : retained F K t) (z : ZMod p)
    {a b : ZMod p} (hab : allowed K a b) :
    t * (outgoing (patch F z) a b).card ≤ 4 * F.card := by
  obtain ⟨G, _, hc, hg⟩ := hr a b hab
  have he : outgoing (patch F z) a b ⊆ patch (F \ G) z := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    obtain ⟨f, hf, he⟩ := mem_patch.mp hx
    refine mem_patch.mpr ⟨f, mem_sdiff.mpr ⟨hf, ?_⟩, he⟩
    intro ht
    obtain ⟨g, hgf, hge⟩ := hg f ht
    exact hn (mem_patch.mpr ⟨g, hgf, (hge x).trans he⟩)
  exact (Nat.mul_le_mul_left _ ((card_le_card he).trans
    (patch_card (fun f hf => hv f (mem_sdiff.mp hf).1) z))).trans hc

/-- Every pair of different affine maps meets at most once. We can discard
all potential collisions at a cost of at most the square of the family size. -/
lemma distinct_values (F : Family p) :
    ∃ E : Finset (ZMod p), E.card ≤ F.card ^ 2 ∧
      ∀ x ∉ E, Set.InjOn (fun f => act f x) F := by
  let meet := fun z : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    (z.2.2 - z.1.2) / (z.1.1 - z.2.1)
  refine ⟨(F ×ˢ F).image meet, card_image_le.trans (by rw [card_product, sq]), ?_⟩
  intro x hx f hf g hg he
  dsimp only [act] at he
  by_cases hs : f.1 = g.1
  · rw [hs] at he
    exact Prod.ext hs (add_left_cancel he)
  · exfalso
    refine hx (mem_image.mpr ⟨(f,g), mem_product.mpr ⟨hf,hg⟩, ?_⟩)
    exact (div_eq_iff (sub_ne_zero.mpr hs)).mpr (by linear_combination -he)

lemma patch_sum (F : Family p) (A : Finset (ZMod p)) :
    ∑ z, (patch F z \ A).card =
      ∑ x ∈ univ \ A, (F.image fun f => act f x).card := by
  have he (z : ZMod p) : patch F z \ A =
      (univ \ A).filter fun x => z ∈ F.image (fun f => act f x) := by
    ext x
    simp [and_comm]
  simp_rw [he, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  congr 1
  ext z
  simp

/-- As long as at most half the field is covered, some patch contributes
at least one quarter of the family size in new points. -/
lemma patch_step (F : Family p) (hF : 4 * F.card ^ 2 ≤ p) (A : Finset (ZMod p))
    (hA : 2 * A.card ≤ p) : ∃ z, F.card ≤ 4 * (patch F z \ A).card := by
  obtain ⟨E, hE, hi⟩ := distinct_values F
  have hc : p ≤ 4 * (univ \ (A ∪ E)).card := by
    rw [card_univ_sdiff, ZMod.card]
    have := card_union_le A E
    omega
  have ht : (univ \ (A ∪ E)).card * F.card ≤ ∑ z, (patch F z \ A).card := by
    rw [patch_sum]
    calc
      _ = ∑ x ∈ univ \ (A ∪ E), (F.image fun f => act f x).card := by
        rw [← Nat.nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx => ?_
        exact (card_image_of_injOn (hi x (fun he =>
          (mem_sdiff.mp hx).2 (mem_union_right _ he)))).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun _ hx => mem_sdiff.mpr ⟨mem_univ _, fun ha =>
          (mem_sdiff.mp hx).2 (mem_union_left _ ha)⟩) (fun _ _ _ => Nat.zero_le _)
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (ZMod p)).Nonempty)
    (fun z _ => h z)
  rw [← mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul] at hs
  nlinarith [Nat.mul_le_mul_right F.card hc]

end TruthMines.Results.AffineInvariance
