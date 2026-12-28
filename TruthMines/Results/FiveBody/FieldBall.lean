module

public import TruthMines.Results.FiveBody.NewtonOccupation

/-!
# Uniform local bounds for the first-order Newton system
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Metric

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

def vectorField (m : ι → ℝ) (z : FullPhase ι) : FullPhase ι := (z.2,force m z.1)

omit [Fintype ι] in
lemma Separated.free (h : Separated d z.1) (hd : 0 < d) : Function.Injective z.1 := by
  intro i j he
  by_contra hn
  have he' := h i j hn
  rw [he,sub_self,norm_zero] at he'
  exact hd.not_ge he'

lemma Separated.ball (h : Separated d z.1) (hd : 0 < d) {x : FullPhase ι}
    (hx : x ∈ closedBall z (d/16)) : Separated (d/2) x.1 := by
  intro i j hij
  have he : ‖x.1-z.1‖ ≤ d/16 := (norm_prod_le_iff.mp (mem_closedBall_iff_norm.mp hx)).1
  have hh := norm_le_norm_sub_add (z.1 j-z.1 i) (x.1 j-x.1 i)
  rw [norm_sub_rev (z.1 j-z.1 i)] at hh
  linarith only [hd,h i j hij,he,hh,separation_change z.1 x.1 i j]

lemma vector_bound (hm : ∀ i, 0 < m i) (hd : 0 < d)
    (hs : Separated d z.1) (hv : ‖z.2‖ ≤ V) {x : FullPhase ι}
    (hx : x ∈ closedBall z (d/16)) :
    ‖vectorField m x‖ ≤ V + d/16 + (∑ i, m i)/(d/2)^2 := by
  have h₀ := (norm_nonneg _).trans hv
  have h₁ : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply norm_prod_le_iff.mpr
  constructor
  · have he : ‖x.2-z.2‖ ≤ d/16 := (norm_prod_le_iff.mp (mem_closedBall_iff_norm.mp hx)).2
    exact (show ‖x.2‖ ≤ V+d/16 by linarith [norm_le_norm_sub_add x.2 z.2]).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (force_bound hm (half_pos hd) (hs.ball hd hx)).trans
      (le_add_of_nonneg_left (by positivity))

lemma vector_variation (hm : ∀ i, 0 < m i) (hd : 0 < d)
    (hs : Separated d z.1) {x y : FullPhase ι}
    (hx : x ∈ closedBall z (d/16)) (hy : y ∈ closedBall z (d/16)) :
    dist (vectorField m x) (vectorField m y) ≤
      (1 + (∑ i, m i) * (44/(d/2)^3))*dist x y := by
  have h₁ : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  have he := dist_triangle x z y
  rw [dist_comm z y] at he
  have hh : dist x y ≤ d/2/4 := by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  rw [dist_eq_norm] at hh
  rw [dist_eq_norm,dist_eq_norm x y]
  obtain ⟨hl,hr⟩ := norm_prod_le_iff.mp (le_refl ‖x-y‖)
  apply norm_prod_le_iff.mpr
  constructor
  · exact hr.trans (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity)))
  · have hu := force_variation hm (half_pos hd) (hs.ball hd hy)
      (w := x.1) (hl.trans hh)
    exact hu.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hl
      (norm_nonneg _) (by positivity))

end TruthMines.FiveBody
