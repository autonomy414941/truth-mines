module

public import TruthMines.Results.SevenQuadratics.Statement
public import Mathlib.NumberTheory.Divisors

/-! Elementary fiber bounds, including the cost of zero divisors. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

section Fibers

variable {α β : Type} {s : Finset α} {t : Finset β} {m : ℕ}

/-- Count by fibers, with the fiber itself left abstract for further decompositions. -/
lemma count (f : α → β) (hf : ∀ a ∈ s, f a ∈ t)
    (bound : ∀ b ∈ t, ∀ u ⊆ s, (∀ a ∈ u, f a = b) → #u ≤ m) :
    #s ≤ m * #t := by
  apply card_le_mul_card_image_of_maps_to hf
  exact fun b hb ↦ bound b hb _ (filter_subset _ _) fun a ha ↦ (mem_filter.mp ha).2

lemma count_all [Fintype β] (f : α → β)
    (bound : ∀ b, ∀ u ⊆ s, (∀ a ∈ u, f a = b) → #u ≤ m) :
    #s ≤ m * Fintype.card β := by
  simpa only [card_univ] using
    count f (fun a _ ↦ mem_univ (f a)) (fun b _ ↦ bound b) (s := s)

lemma sum_count {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (w : α → M) (g : β → M)
    (bound : ∀ b ∈ t, ∀ u ⊆ s, (∀ a ∈ u, f a = b) → ∑ a ∈ u, w a ≤ g b) :
    ∑ a ∈ s, w a ≤ ∑ b ∈ t, g b := by
  rw [← sum_fiberwise_of_maps_to hf w]
  exact sum_le_sum fun b hb ↦ bound b hb _ (filter_subset _ _) fun a ha ↦ (mem_filter.mp ha).2

lemma sum_count_all {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [Fintype β] (f : α → β) (w : α → M) (g : β → M)
    (bound : ∀ b, ∀ u ⊆ s, (∀ a ∈ u, f a = b) → ∑ a ∈ u, w a ≤ g b) :
    ∑ a ∈ s, w a ≤ ∑ b, g b :=
  sum_count f (fun _ _ ↦ mem_univ _) w g (fun b _ ↦ bound b)

lemma count_inj (f : α → β) (hf : ∀ a ∈ s, f a ∈ t)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) : #s ≤ #t :=
  card_le_card_of_injOn f (fun _ h ↦ hf _ h) (fun _ h _ h' ↦ hinj _ h _ h')

end Fibers

variable {q : ℕ} [NeZero q]

def cost (r : ZMod q) : ℕ := r.val.gcd q

lemma cost_pos (r : ZMod q) : 0 < cost r :=
  Nat.gcd_pos_of_pos_right _ (NeZero.pos _)

omit [NeZero q] in
lemma cost_mul (r : ZMod q) : r * r⁻¹ = (cost r : ZMod q) :=
  ZMod.mul_inv_eq_gcd r

lemma count_nat_mul {s : Finset (ZMod q)} {m : ℕ} (hm : 0 < m)
    (h : ∀ x ∈ s, ∀ y ∈ s, (m : ZMod q) * x = (m : ZMod q) * y) : #s ≤ m := by
  rw [← card_range m]
  apply count_inj (fun x : ZMod q ↦ m * x.val / q)
  · intro x _
    rw [mem_range, Nat.div_lt_iff_lt_mul (NeZero.pos _)]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt hm
  intro x hx y hy he
  have hr : m * x.val % q = m * y.val % q := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h x hx y hy]
  apply ZMod.val_injective q
  exact Nat.eq_of_mul_eq_mul_left hm (by
    calc
      m * x.val = _ := (Nat.mod_add_div (m * x.val) q).symm
      _ = m * y.val := by rw [he, hr, Nat.mod_add_div])

lemma count_int_mul {s : Finset (ZMod q)} {m : ℤ} (hm : m ≠ 0)
    (h : ∀ x ∈ s, ∀ y ∈ s, (m : ZMod q) * x = (m : ZMod q) * y) :
    #s ≤ m.natAbs := by
  apply count_nat_mul (Int.natAbs_pos.mpr hm)
  intro x hx y hy
  have hh := h x hx y hy
  rcases le_total 0 m with hm'|hm'
  · have he : (m.natAbs : ZMod q) = (m : ZMod q) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm']
    rwa [he]
  · have he : (m.natAbs : ZMod q) = (-m : ZMod q) := by
      rw [← Int.cast_neg]
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hm']
    rwa [he, neg_mul, neg_mul, neg_inj]

lemma count_mul {s : Finset (ZMod q)} (r : ZMod q)
    (h : ∀ x ∈ s, ∀ y ∈ s, r * x = r * y) : #s ≤ cost r := by
  apply count_nat_mul (cost_pos r)
  intro x hx y hy
  rw [← cost_mul, mul_comm r, mul_assoc, mul_assoc, h x hx y hy]

/-- Summing the multiplicity over all coefficients costs a divisor factor. -/
lemma sum_cost (q : ℕ) [NeZero q] : ∑ r : ZMod q, cost r ≤ q * #q.divisors := by
  have he : q * #q.divisors = ∑ _ ∈ q.divisors, q := by simp [mul_comm]
  rw [he]
  apply sum_count cost (fun r _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne q⟩)
  intro d hd u _ hu
  have hdq := (Nat.mem_divisors.mp hd).1
  have hc : #u ≤ q / d := by
    rw [← card_range (q / d)]
    apply count_inj (fun r : ZMod q ↦ r.val / d)
    · intro r hr
      have hh : d ∣ r.val := (hu r hr) ▸ Nat.gcd_dvd_left r.val q
      rw [mem_range]
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
      rw [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hh]
      exact r.val_lt
    intro x hx y hy hxy
    have hh : d ∣ x.val := (hu x hx) ▸ Nat.gcd_dvd_left x.val q
    have hf : d ∣ y.val := (hu y hy) ▸ Nat.gcd_dvd_left y.val q
    apply ZMod.val_injective q
    rw [← Nat.mul_div_cancel' hh, hxy, Nat.mul_div_cancel' hf]
  calc
    _ = ∑ _ ∈ u, d := sum_congr rfl hu
    _ = #u * d := by simp
    _ ≤ q / d * d := Nat.mul_le_mul_right _ hc
    _ = q := Nat.div_mul_cancel hdq

end TruthMines.Results.SevenQuadratics
