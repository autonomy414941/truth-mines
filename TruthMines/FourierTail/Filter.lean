module

public import TruthMines.FourierTail.Growth

/-!
# Characteristic functions after dilation and smoothing
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset


variable {d : ℕ} {a b D r B : ℝ} {M : Budget a b}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Budget.Spherical.filtered (H : M.Spherical μ ν D) (ha : 0 < a) (hb : a ≤ b)
    (hB : 0 < B) (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay b ξ) (hr : 0 < r) :
    Filtered (μ.map ((2/(1*r)) • ·)) (ν.map ((2/(1*r)) • ·))
      (factor d b B * (D * M.value r⁻¹ * 2^b)^2) := by
  rw [one_mul]
  have hb' := (ha.trans_le hb).le
  apply weighted_of_radial _ hb' hB hK
  refine radial_of_majorant hb' (fun ξ => ?_)
  have hv := H.bound ((2/r) • ((2*π) • ξ))
  simp only [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/r),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)] at hv
  have he : (∫ g, residual (μ.map ((2/r) • ·)) (ν.map ((2/r) • ·)) (turn g ξ)^2
      ∂orthHaar d) ≤ (D * M.value (2/r * (2*π*‖ξ‖)))^2 := by
    simpa only [FourierTransport.residual,error,charFun_map_smul] using hv
  refine (mul_le_mul_of_nonneg_left he (decay_nn b ξ)).trans ?_
  have hD := H.nn
  have hs : 0 ≤ M.value (2/r * (2*π*‖ξ‖)) := by
    rcases (norm_nonneg ξ).eq_or_lt with h|h
    · simp [← h,M.zero]
    exact (M.pos (by positivity)).le
  rw [← decay_exact]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hD hs)
    (mul_le_mul_of_nonneg_left (M.scaled ha hr (norm_nonneg ξ)) hD) 2) (decay_nn b ξ)).trans_eq ?_
  ring

end TruthMines.FourierTail
