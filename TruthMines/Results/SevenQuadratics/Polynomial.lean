module

public import TruthMines.Results.SevenQuadratics.Rectangles

/-!
For a fixed polynomial, multiplying the integrand by the residual phase
costs at most a fixed power of 1 + J. The coefficients of the discrete
expansion can vary with the sample, but its rectangles do not.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

inductive DegreeTwo : (Pts ℤ → ℤ) → Prop
  | zero : DegreeTwo (fun _ ↦ 0)
  | term (c : ℤ) {u v} (hu : Coordinate u) (hv : Coordinate v) :
      DegreeTwo (fun p ↦ c * u p * v p)
  | add {P R} (hP : DegreeTwo P) (hR : DegreeTwo R) : DegreeTwo (fun p ↦ P p + R p)

lemma DegreeTwo.sum {ι : Type} (s : Finset ι) (F : ι → Pts ℤ → ℤ) (h : ∀ i, DegreeTwo (F i)) :
    DegreeTwo (fun p ↦ ∑ i ∈ s, F i p) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using DegreeTwo.zero
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i).add ih

lemma DegreeTwo.linear (c : ℤ) {u} (hu : Coordinate u) : DegreeTwo (fun p ↦ c * u p) := by
  simpa only [mul_one] using term c hu coordinate_one

lemma DegreeTwo.times_row (a : V ℤ) {u} (hu : Coordinate u) :
    DegreeTwo (fun p ↦ u p * row a p.1) := by
  have he (p : Pts ℤ) : u p * row a p.1 = ∑ i, a i * u p * p.1 i := by
    simp only [row,Int.cast_id,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [he]
  exact DegreeTwo.sum univ (fun i p ↦ a i * u p * p.1 i)
    fun i ↦ term (a i) hu (coordinate_x i)

lemma degree_eval (Q : Form) : DegreeTwo (fun p : Pts ℤ ↦ Q.eval p) := by
  have hm := DegreeTwo.sum univ (fun i p ↦ p.1 i * row (Q.m i) p.1)
    (fun i ↦ DegreeTwo.times_row (Q.m i) (coordinate_x i))
  have hl : DegreeTwo (fun p ↦ row Q.lin p.1) := by
    simpa only [one_mul] using DegreeTwo.times_row Q.lin coordinate_one
  exact (((hm.add hl).add (DegreeTwo.times_row Q.a coordinate_y)).add
    (DegreeTwo.times_row Q.b coordinate_z)).add
      (((((DegreeTwo.term Q.yy coordinate_y coordinate_y).add
        (DegreeTwo.term Q.yz coordinate_y coordinate_z)).add
        (DegreeTwo.term Q.zz coordinate_z coordinate_z)).add
        (DegreeTwo.linear Q.y coordinate_y)).add (DegreeTwo.linear Q.z coordinate_z))

lemma DegreeTwo.size {P : Pts ℤ → ℤ} (h : DegreeTwo P) :
    ∃ C : ℕ, ∀ {X : ℕ} {p}, p ∈ box (interval X) → |P p| ≤ (C:ℤ)*X*X := by
  induction h with
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | term c hu hv =>
    refine ⟨c.natAbs,?_⟩
    intro X p hp
    rw [abs_mul, abs_mul, Int.natCast_natAbs]
    gcongr
    · exact abs_interval (hu.mem hp)
    · exact abs_interval (hv.mem hp)
  | add _ _ hP hR =>
    obtain ⟨C,hC⟩ := hP
    obtain ⟨D,hD⟩ := hR
    refine ⟨C+D,?_⟩
    intro X p hp
    rw [Nat.cast_add,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC hp) (hD hp))

def Transfer (P : Pts ℤ → ℤ) (C : ℝ) (d : ℕ) : Prop :=
  ∀ {X J : ℕ} {α : Type} {S : Finset α} {χ : α → AddChar ℤ ℂ}
    {W : α → Pts ℤ → ℂ} {B : ℝ}, 0 < X →
    (∀ k ∈ S, Slow (χ k) X J) → RectBound S X W B →
    RectBound S X (fun k p ↦ W k p * χ k (P p)) (C * ((J:ℝ)+1)^d * B)

lemma DegreeTwo.transfer {P : Pts ℤ → ℤ} (h : DegreeTwo P) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, Transfer P C d := by
  induction h with
  | zero =>
    refine ⟨1,one_pos,0,?_⟩
    intro X J α S χ W B _ _ h
    simpa only [pow_zero,mul_one,one_mul,AddChar.map_zero_eq_one] using h
  | term c hu hv =>
    refine ⟨1+diffCost c,add_pos_of_pos_of_nonneg one_pos (diffCost_nonneg _),2,?_⟩
    intro X J α S χ W B hX hc h
    exact h.mixed_phase hX hu hv c hc
  | @add P R _ _ hP hR =>
    obtain ⟨C,hC,d,hP⟩ := hP
    obtain ⟨D,hD,e,hR⟩ := hR
    refine ⟨C*D,mul_pos hC hD,d+e,?_⟩
    intro X J α S χ W B hX hc h
    have he : C*D*((J:ℝ)+1)^(d+e)*B = D*((J:ℝ)+1)^e*(C*((J:ℝ)+1)^d*B) := by
      rw [pow_add]; ring
    simp_rw [he,AddChar.map_add_eq_mul,← mul_assoc (W _ _)]
    exact hR hX hc (hP hX hc h)

end TruthMines.Results.SevenQuadratics
