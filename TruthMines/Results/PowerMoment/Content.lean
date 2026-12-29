module

public import TruthMines.Results.PowerMoment.Primitive

/-! # Removing the content of a positive triple -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

def content (x : Triple) := univ.gcd x

def reduce (g : ℕ) (x : Triple) : Triple := fun i => x i / g

variable {B g : ℕ} {x : Triple}

lemma content_dvd (x : Triple) (i : J) : content x ∣ x i :=
  Finset.gcd_dvd (mem_univ i)

lemma Box.bounds (hx : Box B x) : content x ∈ Icc 1 B := by
  have hd := content_dvd x 0
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (hx 0).1,
    (Nat.le_of_dvd (hx 0).1 hd).trans (hx 0).2⟩

lemma undo (hg : content x = g) (i) : g * reduce g x i = x i :=
  Nat.mul_div_cancel' (hg ▸ content_dvd x i)

lemma undo_sum (ℓ : ℕ) (hg : content x = g) : g^ℓ * sumPow ℓ (reduce g x) = sumPow ℓ x := by
  rw [sumPow,sumPow,mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_pow,undo hg]

lemma reduced (hx : Box B x) (hg : content x = g) :
    Box (B/g) (reduce g x) ∧ Primitive (reduce g x) := by
  have hp := (mem_Icc.mp hx.bounds).1
  rw [hg] at hp
  constructor
  · intro i
    exact ⟨Nat.div_pos (Nat.le_of_dvd (hx i).1 (hg ▸ content_dvd x i)) hp,
      Nat.div_le_div_right (hx i).2⟩
  intro d h
  have hh : g*d ∣ content x := by
    refine Finset.dvd_gcd fun i _ => ?_
    exact (undo hg i) ▸ Nat.mul_dvd_mul_left g (h i)
  rw [hg] at hh
  have hd : d ∣ 1 := (Nat.mul_dvd_mul_iff_left hp).mp (by rwa [mul_one])
  exact Nat.eq_one_of_dvd_one hd

lemma energy_reduced (ℓ : ℕ) {s : Finset Triple} (hp : 0 < g) (h : ∀ x ∈ s, content x = g) :
    energy (sumPow ℓ) s ≤ energy (sumPow ℓ) (s.image (reduce g)) := by
  have hi : Set.InjOn (reduce g) (↑s) := by
    intro x hx y hy he
    funext i
    rw [← undo (h x hx) i,← undo (h y hy) i,he]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (Prod.map (reduce g) (reduce g))
  · intro z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,?_⟩
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp ℓ)
      (((undo_sum ℓ (h _ hx)).trans he).trans (undo_sum ℓ (h _ hy)).symm)
  · intro p hp q hq he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hq).1
    exact Prod.ext (hi hx hu (congrArg Prod.fst he)) (hi hy hv (congrArg Prod.snd he))

end PowerMoment
