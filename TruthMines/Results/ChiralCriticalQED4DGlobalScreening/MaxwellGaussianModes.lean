/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaugeLinearDecomposition
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.GaussianModes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact positive Maxwell Gaussian on the mean-zero link space

The specified action is the squared norm of a genuine finite linear
map, with its four harmonic directions removed by the actual
zero-mode mean. The nonconstant modes have strictly positive
eigenvalues, for every positive gauge-fixing parameter.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev LinkEuclidean (L : Fin 4 → ℕ) := EuclideanSpace ℝ (Link4D L)
abbrev MaxwellEnergyIndex (L : Fin 4 → ℕ) := (Site4D L × Fin 4 × Fin 4) ⊕ Site4D L

/-- Linear map whose norm squared is the original Maxwell action plus
the original gauge-fixing action. -/
def maxwellSquareLinear (ξ : ℝ) :
    LinkEuclidean L →ₗ[ℝ] EuclideanSpace ℝ (MaxwellEnergyIndex L) where
  toFun A := WithLp.toLp 2 (fun p ↦ Sum.elim
    (fun q : Site4D L × Fin 4 × Fin 4 ↦ (1 / 2 : ℝ) *
      fieldStrength (WithLp.ofLp A) q.2.1 q.2.2 q.1)
    (fun x : Site4D L ↦ Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp A) x) p)
  map_add' A B := by
    apply WithLp.ofLp_injective 2
    funext p
    cases p with
    | inl q =>
      change (1 / 2 : ℝ) * fieldStrength (WithLp.ofLp A + WithLp.ofLp B) q.2.1 q.2.2 q.1 =
        (1 / 2 : ℝ) * fieldStrength (WithLp.ofLp A) q.2.1 q.2.2 q.1 +
        (1 / 2 : ℝ) * fieldStrength (WithLp.ofLp B) q.2.1 q.2.2 q.1
      rw [fieldStrength_add]
      ring
    | inr x =>
      change Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp A + WithLp.ofLp B) x =
        Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp A) x +
        Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp B) x
      rw [gaugeDivergence_add]
      ring
  map_smul' r A := by
    apply WithLp.ofLp_injective 2
    funext p
    cases p with
    | inl q =>
      change (1 / 2 : ℝ) * fieldStrength (r • WithLp.ofLp A) q.2.1 q.2.2 q.1 =
        r * ((1 / 2 : ℝ) * fieldStrength (WithLp.ofLp A) q.2.1 q.2.2 q.1)
      rw [fieldStrength_smul]
      ring
    | inr x =>
      have h := congrFun ((gaugeDivergenceLinear L).map_smul r (WithLp.ofLp A)) x
      change gaugeDivergence (r • WithLp.ofLp A) x = r * gaugeDivergence (WithLp.ofLp A) x at h
      change Real.sqrt (ξ / 2) * gaugeDivergence (r • WithLp.ofLp A) x =
        r * (Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp A) x)
      rw [h]
      ring

theorem maxwellSquareLinear_norm_sq (ξ : ℝ) (hξ : 0 ≤ ξ) (A : LinkEuclidean L) :
    ‖maxwellSquareLinear ξ A‖ ^ 2 =
      maxwellAction (WithLp.ofLp A) + gaugeFixingAction ξ (WithLp.ofLp A) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  change (∑ q : Site4D L × Fin 4 × Fin 4,
      ((1 / 2 : ℝ) * fieldStrength (WithLp.ofLp A) q.2.1 q.2.2 q.1) ^ 2) +
    (∑ x : Site4D L, (Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp A) x) ^ 2) = _
  have hs : Real.sqrt (ξ / 2) ^ 2 = ξ / 2 := Real.sq_sqrt (div_nonneg hξ (by norm_num))
  simp only [mul_pow, hs, Fintype.sum_prod_type,
    ← Finset.mul_sum, maxwellAction, gaugeFixingAction]
  ring

/-- The Euclidean mean-zero link subspace. -/
def meanZeroLinkEuclidean (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Submodule ℝ (LinkEuclidean L) :=
  ((harmonicMean L).comp (WithLp.linearEquiv 2 ℝ (NoncompactGaugeConfig L)).toLinearMap).ker

theorem maxwellSquareLinear_zero_harmonic (ξ : ℝ) (hξ : 0 < ξ) (A : LinkEuclidean L)
    (hA : maxwellSquareLinear ξ A = 0) :
    WithLp.ofLp A = harmonicEmbedding L (harmonicMean L (WithLp.ofLp A)) := by
  have hF (μ ν : Fin 4) (x : Site4D L) : fieldStrength (WithLp.ofLp A) μ ν x = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hA) (Sum.inl (x, μ, ν))
    change (1 / 2 : ℝ) * fieldStrength (WithLp.ofLp A) μ ν x = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hD (x : Site4D L) : gaugeDivergence (WithLp.ofLp A) x = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hA) (Sum.inr x)
    change Real.sqrt (ξ / 2) * gaugeDivergence (WithLp.ofLp A) x = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc := harmonic_of_fieldStrength_divergence_zero (WithLp.ofLp A) hF hD
  let a : Fin 4 → ℝ := fun μ ↦ WithLp.ofLp A (0, μ)
  have he : WithLp.ofLp A = harmonicEmbedding L a := by
    ext p
    exact hc p.2 p.1 0
  have hm := congrArg (harmonicMean L) he
  rw [harmonicMean_embedding] at hm
  rwa [← hm] at he

/-- Restriction of the Maxwell energy map to the actual mean-zero
Euclidean link space. -/
def meanZeroMaxwellMap (ξ : ℝ) :
    meanZeroLinkEuclidean L →L[ℝ] EuclideanSpace ℝ (MaxwellEnergyIndex L) :=
  ((maxwellSquareLinear ξ).comp (meanZeroLinkEuclidean L).subtype).toContinuousLinearMap

theorem meanZeroMaxwellMap_injective (ξ : ℝ) (hξ : 0 < ξ) :
    Function.Injective (meanZeroMaxwellMap (L := L) ξ) := by
  let d := (maxwellSquareLinear ξ).comp (meanZeroLinkEuclidean L).subtype
  change Function.Injective d
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro A hA
  have hz : maxwellSquareLinear ξ (A : LinkEuclidean L) = 0 := LinearMap.mem_ker.mp hA
  have he := maxwellSquareLinear_zero_harmonic ξ hξ (A : LinkEuclidean L) hz
  have hm : harmonicMean L (WithLp.ofLp (A : LinkEuclidean L)) = 0 := A.property
  rw [hm, map_zero] at he
  apply Subtype.ext
  exact (WithLp.ofLp_injective 2) he

/-- Every nonconstant Maxwell Gaussian mode has strictly positive
quadratic coefficient: no infrared or spectral assumption is used. -/
theorem meanZeroMaxwell_positive_modes (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ (a : Fin (Module.finrank ℝ (meanZeroLinkEuclidean L)) → ℝ)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ (meanZeroLinkEuclidean L))) ℝ
        (meanZeroLinkEuclidean L)),
      (∀ i, 0 < a i) ∧
      ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i * (y i) ^ 2 := by
  let d := meanZeroMaxwellMap (L := L) ξ
  obtain ⟨a, b, ha, hs, hnorm⟩ := exists_nonnegative_norm_sq_modes d
  refine ⟨a, b, ?_, ?_⟩
  · intro i
    apply lt_of_le_of_ne (ha i)
    intro hzero
    have hh : ‖d (b i)‖ ^ 2 = ⟪b i, d.adjoint (d (b i))⟫ :=
      d.apply_norm_sq_eq_inner_adjoint_right _
    rw [hs i, ← hzero, zero_smul, inner_zero_right] at hh
    have hdeq : d (b i) = d 0 := by
      rw [map_zero]
      exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hh)
    have hbi := meanZeroMaxwellMap_injective ξ hξ hdeq
    exact (b.orthonormal.ne_zero i) hbi
  · intro y
    rw [← maxwellSquareLinear_norm_sq ξ hξ.le]
    exact hnorm y

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
