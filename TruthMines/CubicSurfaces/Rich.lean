import TruthMines.CubicSurfaces.Classes
import TruthMines.CubicSurfaces.Scarcity

/-! # Energy restricted to curves carrying many points -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {α β : Type} {s : Finset α} {t : Finset β} {π : α → Plane} {d k l : ℕ}

def rich (π : α → Plane) (d : ℕ) (s : Finset α) (l : ℕ) :=
  (traces π d s).filter fun u => #s ≤ #u * l

lemma rich_mass (inj : Set.InjOn π s) (h : 2*l^2*(2*d+1)^2 ≤ #s)
    (hs : 0 < #s) : ∑ u ∈ rich π d s l, #u ≤ 2*#s := by
  refine packing _ _ hs h (fun u hu => (trace_mem (mem_filter.mp hu).1).1)
    (fun u hu => (mem_filter.mp hu).2) (fun u hu v hv =>
      trace_overlap inj (mem_filter.mp hu).1 (mem_filter.mp hv).1)

lemma rich_energy (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {C P : ℕ} (hd : ∀ x ∈ s, #{y ∈ t | r x y} ≤ P)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → #{y ∈ t | r x y ∧ r z y} ≤ C)
    (hinj : Set.InjOn π s) (h : 2*l^2*(2*d+1)^2 ≤ #s) (hs : 0 < #s)
    (hk : k * P ≤ #s) (ha : Sparse π d s k) :
    k * (∑ y ∈ t, ∑ u ∈ rich π d s l, (#{x ∈ u | r x y})^2) ≤ 2*(C+1)*(#s)^2 := by
  rw [sum_comm]
  calc
    _ ≤ (C+1)*#s * ∑ u ∈ rich π d s l, #u := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro u hu
      have hm := (mem_filter.mp hu).1
      refine (Nat.mul_le_mul_left _ (collisions r hd hc u (trace_mem hm).1)).trans ?_
      calc
        _ = k*P*#u + k*#u*(C*#u) := by ring
        _ ≤ #s * #u + #s * (C*#u) := Nat.add_le_add (Nat.mul_le_mul_right _ hk)
          (Nat.mul_le_mul_right _ (trace_size ha hm))
        _ = _ := by ring
    _ ≤ (C+1)*#s * (2*#s) := Nat.mul_le_mul_left _ (rich_mass hinj h hs)
    _ = _ := by ring

lemma rich_witness (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {a : ℕ} {y : β} (hy : y ∈ large s t r l)
    (hb : ¬ Sparse π d (s.filter fun x => r x y) a) :
    (#{x ∈ s | r x y})^2 ≤
      a^2 * ∑ u ∈ rich π d s (l*a), (#{x ∈ u | r x y})^2 := by
  unfold Sparse at hb
  push Not at hb
  obtain ⟨p,hp,hpd,hbad⟩ := hb
  have he : locus π (s.filter fun x => r x y) p = (locus π s p).filter fun x => r x y := by
    ext x
    simp [locus, and_assoc, and_comm]
  rw [he] at hbad
  have hm : locus π s p ∈ rich π d s (l*a) := by
    apply mem_filter.mpr
    refine ⟨locus_mem _ _ hp hpd, (mem_filter.mp hy).2.trans ?_⟩
    refine (Nat.mul_le_mul_left l hbad.le).trans ?_
    rw [← mul_assoc, mul_comm (l*a)]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  refine (Nat.pow_le_pow_left hbad.le 2).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  exact single_le_sum (f := fun u => (#{x ∈ u | r x y})^2) (fun _ _ => Nat.zero_le _) hm

end CubicSurfaces
