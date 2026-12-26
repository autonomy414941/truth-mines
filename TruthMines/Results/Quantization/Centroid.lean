module

public import TruthMines.Results.Quantization.Variation

/-!
# Centroid identities for a smoothed maximizer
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

local notation "γ" => stdGaussian E

variable [Nonempty ι] {r : ℝ} {c : ι → E}

theorem Best.centroid (hc : Best r c) (i : ι) (u : E) :
    (∫ x, (⟪u,x⟫ - r*⟪c i,u⟫) * win (score r c x) i ∂γ) = 0 := by
  let h : ι → E := fun k => if k = i then u else 0
  have H := hc.first h
  rw [changeValue, sum_eq_single i] at H
  · simpa only [slopeTerm, speed, h, moved_zero, ite_true, zero_mul, sub_zero] using H
  · intro j _ hj
    simp [slopeTerm, speed, h, hj]
  · simp

theorem Best.excess_eq (hc : Best r c) (i j : ι) :
    excess r c i j = r * prob r c i * ‖c i-c j‖^2 / 2 := by
  let k := r*‖c i-c j‖^2/2
  have hi := ((win_weight i).comp (continuous_score r c)).integ (μ := γ)
  have he (x : E) : ⟪c i-c j,x⟫ - r*⟪c i,c i-c j⟫ =
      score r c x i - score r c x j - k := by
    unfold score k
    rw [inner_sub_left, inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq]
    ring
  have H := hc.centroid i (c i-c j)
  simp_rw [he, sub_mul (score r c _ i - _) k] at H
  rw [integral_sub (excess_int r c i j) (hi.const_mul k), integral_const_mul] at H
  change excess r c i j - k * prob r c i = 0 at H
  rw [sub_eq_zero.mp H]
  unfold k
  ring

theorem Best.weighted_center (hc : Best r c) (hr : 0 < r) :
    ∑ i, prob r c i • c i = 0 := by
  have he (u : E) : r * ⟪∑ i, prob r c i • c i,u⟫ = 0 := by
    let W := fun i x => win (score r c x) i
    have hi (i : ι) : Integrable (W i) γ :=
      ((win_weight i).comp (continuous_score r c)).integ
    have hj (i : ι) : Integrable (fun x => ⟪u,x⟫ * W i x) γ :=
      (IsGaussian.integrable_dual _ (innerSL ℝ u)).mul_bdd
        ((win_weight i).comp (continuous_score r c)).cont.aestronglyMeasurable
        (ae_of_all _ fun _ => (win_weight ..).norm_le _)
    have h (i : ι) :
        r * (prob r c i * ⟪c i,u⟫) = ∫ x, ⟪u,x⟫ * W i x ∂γ := by
      have hh := hc.centroid i u
      simp_rw [sub_mul] at hh
      rw [integral_sub (hj i) ((hi i).const_mul _), integral_const_mul] at hh
      rw [sub_eq_zero.mp hh]
      change _ = _ * prob r c i
      ring
    rw [sum_inner, mul_sum]
    simp_rw [real_inner_smul_left, h]
    rw [← integral_finsetSum _ (fun i _ => hj i)]
    simp only [← mul_sum, W, win_sum, mul_one]
    exact integral_strongDual_stdGaussian (innerSL ℝ u)
  have hz := (mul_eq_zero.mp (he (∑ i, prob r c i • c i))).resolve_left hr.ne'
  exact inner_self_eq_zero.mp hz

end TruthMines.Results.Quantization
