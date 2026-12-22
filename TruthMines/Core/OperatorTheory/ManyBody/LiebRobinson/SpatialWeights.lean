module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.BoundaryDuhamel

/-!
# Spatial weight estimates for the finite-volume recurrence

The sum over terms can be compared directly with the pair-strength kernel.
Only the first factor needs a site on the interaction boundary.
-/

@[expose] public section

open Set
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- If an interaction term contributes at the current time and crosses X,
one of its sites lies on the interaction boundary of X. -/
theorem Interaction.surface_touches_boundary (Φ : Interaction d a b) {X Z : Finset ι}
    (hZ : Z ∈ surface X) {r : ℝ} (hr : r ∈ Icc a b) (hn : 0 < ‖Φ.term Z r‖) :
    (Z ∩ Φ.boundary X).Nonempty := by
  have hz := (Finset.mem_filter.mp hZ).2
  have hz' : Z ∩ X ≠ ∅ := fun h => hz.2 (Finset.disjoint_iff_inter_eq_empty.mpr h)
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz'
  obtain ⟨hxZ, hxX⟩ := Finset.mem_inter.mp hx
  have hn' : Φ.term Z r ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact lt_irrefl _ hn
  exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, Φ.mem_boundary_of_surface hZ hxX hxZ hr hn'⟩⟩

/-- The interaction boundary is a subset of the region. -/
theorem Interaction.boundary_subset (Φ : Interaction d a b) (X : Finset ι) :
    Φ.boundary X ⊆ X := by
  classical
  exact fun _ h => (Finset.mem_filter.mp h).1

/-- Bound the weighted sum of a site observable over a family of interaction
terms. Each term with positive weight must meet E. -/
private theorem site_sum_le_pair_sum (Φ : Interaction d a b) (r : ℝ)
    (E : Finset ι) (I : Finset (Finset ι)) (v : ι → ℝ) (hv : ∀ z, 0 ≤ v z)
    (hTouch : ∀ Z ∈ I, 0 < ‖Φ.term Z r‖ → (Z ∩ E).Nonempty) :
    (∑ Z ∈ I, ‖Φ.term Z r‖ * ∑ z ∈ Z, v z) ≤
      ∑ x ∈ E, ∑ z, Φ.pairStrength x z r * v z := by
  classical
  let S := (Finset.univ : Finset ι).powerset
  let m := fun (Z : Finset ι) (x z : ι) =>
    if x ∈ Z ∧ z ∈ Z then ‖Φ.term Z r‖ else (0 : ℝ)
  have hm (Z : Finset ι) (x z : ι) : 0 ≤ m Z x z := by
    unfold m
    split <;> positivity
  have hlocal (Z : Finset ι) (hZ : Z ∈ I) :
      ‖Φ.term Z r‖ * (∑ z ∈ Z, v z) ≤ ∑ x ∈ E, ∑ z, m Z x z * v z := by
    by_cases hzero : ‖Φ.term Z r‖ = 0
    · rw [hzero, zero_mul]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
        mul_nonneg (hm Z x z) (hv z)
    · have hpos : 0 < ‖Φ.term Z r‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => hzero h.symm)
      obtain ⟨x, hx⟩ := hTouch Z hZ hpos
      obtain ⟨hxZ, hxE⟩ := Finset.mem_inter.mp hx
      have hfilter : (Finset.univ : Finset ι).filter (fun z => z ∈ Z) = Z := by
        ext z
        simp
      have heq : ‖Φ.term Z r‖ * (∑ z ∈ Z, v z) = ∑ z, m Z x z * v z := by
        calc
          _ = ∑ z ∈ Z, ‖Φ.term Z r‖ * v z := by rw [Finset.mul_sum]
          _ = ∑ z, if z ∈ Z then ‖Φ.term Z r‖ * v z else 0 := by
            rw [← Finset.sum_filter, hfilter]
          _ = _ := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z ∈ Z <;> simp [m, hxZ, hz]
      rw [heq]
      exact Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun z _ =>
        mul_nonneg (hm Z y z) (hv z)) hxE
  calc
    _ ≤ ∑ Z ∈ I, ∑ x ∈ E, ∑ z, m Z x z * v z := Finset.sum_le_sum hlocal
    _ ≤ ∑ Z ∈ S, ∑ x ∈ E, ∑ z, m Z x z * v z := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z _ => ?_) fun Z _ _ => ?_
      · exact Finset.mem_powerset.mpr (Finset.subset_univ Z)
      · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
          mul_nonneg (hm Z x z) (hv z)
    _ = ∑ x ∈ E, ∑ Z ∈ S, ∑ z, m Z x z * v z := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc
        _ = ∑ z, ∑ Z ∈ S, m Z x z * v z := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_mul]
          rfl

omit [Fintype ι] in
theorem overlapIndicator_le_site_sum (Z Y : Finset ι) :
    overlapIndicator Z Y ≤ ∑ z ∈ Z, (if z ∈ Y then 1 else 0 : ℝ) := by
  by_cases h : Disjoint Z Y
  · rw [overlapIndicator, ite_eq_left h]
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  · have hn : Z ∩ Y ≠ ∅ := fun he => h (Finset.disjoint_iff_inter_eq_empty.mpr he)
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨hzZ, hzY⟩ := Finset.mem_inter.mp hz
    have hb := Finset.single_le_sum (s := Z)
      (f := fun z => (if z ∈ Y then 1 else 0 : ℝ))
      (fun _ _ => by split <;> positivity) hzZ
    simpa [overlapIndicator, h, hzY] using hb

/-- Terminal overlap is dominated by one weighted pair incidence. -/
theorem Interaction.weighted_overlap_le (Φ : Interaction d a b) (r : ℝ)
    (I : Finset (Finset ι)) (E Y : Finset ι) (K : ι → ι → ℝ) (p : ℝ)
    (hPair : ∀ x z, Φ.pairStrength x z r ≤ p * K x z)
    (hTouch : ∀ Z ∈ I, 0 < ‖Φ.term Z r‖ → (Z ∩ E).Nonempty) :
    (∑ Z ∈ I, ‖Φ.term Z r‖ * overlapIndicator Z Y) ≤ p * pairWeight K E Y := by
  let v : ι → ℝ := fun z => if z ∈ Y then 1 else 0
  have hv (z : ι) : 0 ≤ v z := by dsimp [v]; split <;> positivity
  calc
    _ ≤ ∑ Z ∈ I, ‖Φ.term Z r‖ * ∑ z ∈ Z, v z := by
      exact Finset.sum_le_sum fun Z _ =>
        mul_le_mul_of_nonneg_left (overlapIndicator_le_site_sum Z Y) (norm_nonneg _)
    _ ≤ ∑ x ∈ E, ∑ z, Φ.pairStrength x z r * v z :=
      site_sum_le_pair_sum Φ r E I v hv hTouch
    _ ≤ ∑ x ∈ E, ∑ z, (p * K x z) * v z := by
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (hPair x z) (hv z)
    _ = _ := by
      unfold pairWeight
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      have hY : (Finset.univ : Finset ι).filter (fun z => z ∈ Y) = Y := by
        ext z
        simp
      conv_rhs => rw [← hY, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by
        by_cases hz : z ∈ Y <;> simp [v, hz]

/-- The weighted continuation step costs at most the convolution constant. -/
theorem Interaction.weighted_continuation_le (Φ : Interaction d a b) (r : ℝ)
    (I : Finset (Finset ι)) (E Y : Finset ι) (K : ι → ι → ℝ) (p C : ℝ)
    (hK : ∀ x z, 0 ≤ K x z) (hp : 0 ≤ p)
    (hConv : ∀ x y, ∑ z, K x z * K z y ≤ C * K x y)
    (hPair : ∀ x z, Φ.pairStrength x z r ≤ p * K x z)
    (hTouch : ∀ Z ∈ I, 0 < ‖Φ.term Z r‖ → (Z ∩ E).Nonempty) :
    (∑ Z ∈ I, ‖Φ.term Z r‖ * pairWeight K Z Y) ≤ p * C * pairWeight K E Y := by
  let v : ι → ℝ := fun z => ∑ y ∈ Y, K z y
  have hv (z : ι) : 0 ≤ v z := Finset.sum_nonneg fun y _ => hK z y
  calc
    _ ≤ ∑ x ∈ E, ∑ z, Φ.pairStrength x z r * v z :=
      site_sum_le_pair_sum Φ r E I v hv hTouch
    _ ≤ ∑ x ∈ E, ∑ z, (p * K x z) * v z := by
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (hPair x z) (hv z)
    _ ≤ _ := by
      unfold pairWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ = ∑ z, ∑ y ∈ Y, p * (K x z * K z y) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [v, Finset.mul_sum, mul_assoc]
        _ = ∑ y ∈ Y, ∑ z, p * (K x z * K z y) := Finset.sum_comm
        _ ≤ ∑ y ∈ Y, (p * C) * K x y := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hConv x y) hp
        _ = _ := by rw [Finset.mul_sum]

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
