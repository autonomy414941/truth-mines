module

public import TruthMines.Results.Quantization.Perpendicular
public import TruthMines.Results.Quantization.Centroid
public import TruthMines.Results.Quantization.Stability

/-!
# Every smoothed maximizer has positive semidefinite face matrix
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nonempty ι] {r : ℝ} {c : ι → E}

theorem Best.quadratic (hc : Best r c) (hd : Fintype.card ι < Module.finrank ℝ E)
    (a : ι → ℝ) :
    0 ≤ ∑ i, a i * (diag r c i * a i + ∑ j ∈ others i, edge r c i j * a j) := by
  obtain ⟨e, he, ho⟩ := spare c hd
  have H := hc.second (fun i => a i • e)
  simp_rw [vertical_term r c he ho a, sum_neg_distrib, neg_nonpos] at H
  exact H

theorem Best.one (hc : Best r c) (hd : Fintype.card ι < Module.finrank ℝ E)
    (i : ι) : 0 ≤ diag r c i := by
  have H := hc.quadratic hd (fun k => if k = i then 1 else 0)
  rw [sum_eq_single i] at H
  · simpa [mul_ite] using H
  · intro j _ hj
    simp [hj]
  · simp

theorem Best.pair (hc : Best r c) (hd : Fintype.card ι < Module.finrank ℝ E)
    {i j : ι} (h : i ≠ j) (a b : ℝ) :
    0 ≤ a * (diag r c i * a + edge r c i j * b) +
      b * (diag r c j * b + edge r c i j * a) := by
  let v : ι → ℝ := fun k => if k = i then a else if k = j then b else 0
  have hi : v i = a := by simp [v]
  have hj : v j = b := by simp [v, h.symm]
  have ha : ∑ k ∈ others i, edge r c i k * v k = edge r c i j * b := by
    rw [sum_eq_single j, hj]
    · intro k hk hk'
      simp [v, mem_others.mp hk, hk']
    · exact fun hn => False.elim (hn (mem_others.mpr h.symm))
  have hb : ∑ k ∈ others j, edge r c j k * v k = edge r c i j * a := by
    rw [sum_eq_single i, hi, edge_symm r c j i]
    · intro k hk hk'
      simp [v, mem_others.mp hk, hk']
    · exact fun hn => False.elim (hn (mem_others.mpr h))
  have H := hc.quadratic hd v
  rw [← add_sum_erase _ _ (mem_univ i), ha, hi, sum_eq_single j, hj, hb] at H
  · exact H
  · intro k hk hk'
    simp [v, (mem_erase.mp hk).1, hk']
  · simp [h.symm]

theorem Best.stable (hc : Best r c) (hd : Fintype.card ι < Module.finrank ℝ E) :
    Stable r c := by
  refine ⟨hc.excess_eq, hc.one hd, fun i j h => ?_⟩
  have hi := hc.one hd i
  have hj := hc.one hd j
  have he := hc.pair hd h 1 (-1)
  have hw := edge_pos r c i j
  have hp : 0 < diag r c i + diag r c j := by linarith
  apply le_of_mul_le_mul_left _ hp
  have h1 := hc.pair hd h (edge r c i j) (-(diag r c i))
  have h2 := hc.pair hd h (-(diag r c j)) (edge r c i j)
  linarith

end TruthMines.Results.Quantization
