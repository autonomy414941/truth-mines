module

public import TruthMines.CramerWold.Oscillation
public import TruthMines.Zolotarev.Power

/-!
# Projected Zolotarev tests control the characteristic function
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

open TruthMines.CramerWold (wave unitDir unitDir_norm unitDir_scale norming)

variable {d p : ℕ} {D : ℝ} {μ ν : Measure (Space d)}

/-- A common upper bound for the one-dimensional Zolotarev distances.
The tests need no normalization at the origin. -/
structure Projected (μ ν : Measure (Space d)) (p : ℕ) (D : ℝ) : Prop where
  nn : 0 ≤ D
  test : ∀ e : Space d, ‖e‖ = 1 → ∀ g : ℝ → ℝ, ∀ L : ℝ, Smooth g p L →
    |gap μ ν (fun x => g ⟪x,e⟫)| ≤ L * D

lemma wave_derivative (L : ℂ →L[ℝ] ℝ) (r : ℝ) (p : ℕ) :
    iteratedDeriv p (fun t => L (wave r t)) =
      fun t => L (wave r t * ((r:ℂ)*Complex.I)^p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ,ih]
    ext t
    have hc : HasDerivAt (fun s : ℝ => wave r s)
        (wave r t * ((r:ℂ)*Complex.I)) t := by
      simpa [wave] using (((hasDerivAt_id' t).const_mul r).ofReal_comp.mul_const Complex.I).cexp
    have he := L.hasFDerivAt.comp_hasDerivAt t (hc.mul_const (((r:ℂ)*Complex.I)^p))
    rw [pow_succ',← mul_assoc]
    exact he.deriv

lemma wave_smooth {L : ℂ →L[ℝ] ℝ} (hL : ∀ z, |L z| ≤ ‖z‖) {r : ℝ} (hr : 0 ≤ r)
    (p : ℕ) : Smooth (fun t => L (wave r t)) p (r^p) := by
  refine ⟨?_,fun x => ?_⟩
  · change ContDiff ℝ ∞ fun t => L (Complex.exp (Complex.ofRealCLM (r*t) * Complex.I))
    fun_prop
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,wave_derivative,Real.norm_eq_abs]
  refine (hL _).trans_eq ?_
  rw [norm_mul,show ‖wave r x‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  simp [norm_pow,abs_of_nonneg hr]

lemma wave_mean (μ : Measure (Space d)) [IsProbabilityMeasure μ] (L : ℂ →L[ℝ] ℝ)
    {ξ : Space d} (he : ξ ≠ 0) :
    (∫ x, L (wave ‖ξ‖ ⟪x,unitDir ξ⟫) ∂μ) = L (charFun μ ξ) := by
  have hi : Integrable (fun x : Space d => wave ‖ξ‖ ⟪x,unitDir ξ⟫) μ :=
    Integrable.of_bound (by unfold wave; fun_prop) 1
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [L.integral_comp_comm hi,charFun_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [wave,← real_inner_smul_right,unitDir_scale he]

lemma Projected.uniform [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Projected μ ν p D) : Uniform μ ν p D := by
  refine ⟨h.nn,fun ξ => ?_⟩
  by_cases he : ξ = 0
  · have := h.nn
    rw [he,error,charFun_zero,charFun_zero,probReal_univ,probReal_univ,sub_self,norm_zero]
    positivity
  obtain ⟨L,hL,hv⟩ := norming (charFun μ ξ - charFun ν ξ)
  have ht := h.test (unitDir ξ) (unitDir_norm he) _ _ (wave_smooth hL (norm_nonneg ξ) p)
  rw [gap,wave_mean μ L he,wave_mean ν L he,← map_sub,hv,abs_norm] at ht
  rw [Real.rpow_natCast,mul_comm]
  exact ht

end TruthMines.Zolotarev
