import TruthMines.CubicSurfaces.Rich

/-! # Selecting a large class without concentration on curves -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {α β : Type} {s : Finset α} {t : Finset β} {π : α → Plane}

/-- If most points have many admissible classes and distinct points
rarely share a class, thinning can preserve nonconcentration on every
prime curve up to a prescribed degree. -/
theorem select_class (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {C P Q L d k a : ℕ} (ht : #t ≤ P*Q) (hs : ∀ x ∈ s, P ≤ 2 * #{y ∈ t | r x y})
    (hl : 4*Q ≤ L) (hq : 0 < Q) (hp : 0 < P)
    (hd : ∀ x ∈ s, #{y ∈ t | r x y} ≤ P)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → #{y ∈ t | r x y ∧ r z y} ≤ C)
    (hinj : Set.InjOn π s) (h : 2*(L*a)^2*(2*d+1)^2 ≤ #s) (hn : 0 < #s)
    (hk : k * P ≤ #s) (ha : Sparse π d s k)
    (hsave : 32 * Q * (C+1) * a^2 < P*k) :
    ∃ y ∈ t, #s ≤ L * #{x ∈ s | r x y} ∧ Sparse π d (s.filter fun x => r x y) a := by
  by_contra hb
  have hw (y) (hy : y ∈ large s t r L) :
      (#{x ∈ s | r x y})^2 ≤
        a^2 * ∑ u ∈ rich π d s (L*a), (#{x ∈ u | r x y})^2 := by
    obtain ⟨hy', hy''⟩ := mem_filter.mp hy
    exact rich_witness r hy (fun hh => hb ⟨y,hy',hy'',hh⟩)
  let E (y : β) := ∑ u ∈ rich π d s (L*a), (#{x ∈ u | r x y})^2
  have he : ∑ y ∈ large s t r L, (#{x ∈ s | r x y})^2 ≤ a^2 * ∑ y ∈ t, E y := by
    refine (sum_le_sum hw).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hsave (pow_pos hn 2)))
  calc
    _ = k * (P * (#s)^2) := by ring
    _ ≤ k * (16 * Q * (a^2 * ∑ y ∈ t, E y)) := Nat.mul_le_mul_left _
      ((large_energy r ht hs hl hq hp).trans (Nat.mul_le_mul_left _ he))
    _ = 16 * Q * a^2 * (k * ∑ y ∈ t, E y) := by ring
    _ ≤ 16 * Q * a^2 * (2*(C+1)*(#s)^2) :=
      Nat.mul_le_mul_left _ (rich_energy r hd hc hinj h hn hk ha)
    _ = _ := by ring

end CubicSurfaces
