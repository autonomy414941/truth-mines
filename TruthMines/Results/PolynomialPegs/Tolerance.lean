module

public import TruthMines.Results.PolynomialPegs.Weights

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
variable {ι : Type} [Fintype ι]

open Set Filter Topology Finset

theorem single_error {v e : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hs : ∑ i, v i = 0)
    (hu : ∀ i, v i ≤ e i) (i : ι) : |v i| ≤ ∑ j, e j := by
  have ha := single_le_sum (f := e) (fun j _ => he j) (mem_univ i)
  have hb := single_le_sum (f := fun j => e j - v j)
    (fun j _ => sub_nonneg.mpr (hu j)) (mem_univ i)
  rw [sum_sub_distrib,hs] at hb
  exact abs_le.mpr ⟨by linarith [he i], (hu i).trans ha⟩

namespace Weights
variable (B : Weights ι)

structure Tolerance (δ : ℝ) where
  η : ℝ
  ρ : ℝ
  pos : 0 < η
  small : ∀ i, (∑ j, |B.w j|) * η < |B.w i| * δ
  low : 0 < ρ
  high : ρ < 1
  tight : 1 < ρ^2 * (1+η)

variable {δ : ℝ}
theorem tolerance (hd : 0 < δ) : Nonempty (B.Tolerance δ) := by
  have h : ∀ᶠ η in 𝓝 (0:ℝ), ∀ i, (∑ j, |B.w j|) * η < |B.w i| * δ := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun x : ℝ => (∑ j, |B.w j|) * x) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by
      simp only [mul_zero]; exact mul_pos (abs_pos.mpr (B.full i)) hd))
  obtain ⟨η,hη,hh⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  have hc : Continuous (fun ρ : ℝ => ρ^2 * (1+η)) := by fun_prop
  have ht := (hc.continuousWithinAt (x := 1) (s := Iio 1)).eventually
    (lt_mem_nhds (show 1 < (1:ℝ)^2 * (1+η) by linarith))
  obtain ⟨r,h1,h2,h3⟩ := (ht.and ((show ∀ᶠ z in 𝓝[<] (1:ℝ), z < 1 from
    self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)))).exists
  exact ⟨⟨η,r,hη,hh,h3,h2,h1⟩⟩

theorem close_of_balance (τ : B.Tolerance δ) {y : ι → ℝ} (hy : B.value y = 0)
    (he : (∀ i, B.w i * (y i - 1) ≤ |B.w i| * τ.η) ∨
      (∀ i, -(B.w i * (y i - 1)) ≤ |B.w i| * τ.η)) : ∀ i, |y i - 1| ≤ δ := by
  have hz : ∑ i, B.w i * (y i - 1) = 0 := by
    unfold value at hy
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hy,B.total,sub_zero]
  have hpos (j : ι) := mul_nonneg (abs_nonneg (B.w j)) τ.pos.le
  intro i
  have hle : |B.w i * (y i - 1)| ≤ ∑ j, |B.w j| * τ.η := by
    rcases he with h|h
    · exact single_error hpos hz h i
    · rw [← abs_neg]
      exact single_error (v := fun j => -(B.w j * (y j - 1))) hpos
        (by rw [sum_neg_distrib,hz,neg_zero]) h i
  rw [abs_mul, ← sum_mul] at hle
  exact (le_of_mul_le_mul_left (hle.trans (τ.small i).le) (abs_pos.mpr (B.full i)))

end Weights

end TruthMines.PolynomialPegs
