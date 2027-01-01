module

public import TruthMines.Results.MixedSlicing.Reconstruct

/-!
# Bounding a projected test by the scalar first distance
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma normalize_scalar (u : ℝ → ℝ) (hL : 0 ≤ L)
    (hu : ∀ s t, |u s - u t| ≤ L * |s-t|) :
    ∃ p : Scalar, ∀ s, u s = L * p.f s + u 0 := by
  rcases hL.eq_or_lt with hL|hL
  · subst L
    refine ⟨default,fun s => ?_⟩
    simpa [sub_eq_zero] using hu s 0
  let p : Scalar := {
    f := fun s => (u s - u 0)/L
    zero := by simp
    lip := fun s t => by
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hL,div_le_iff₀ hL,mul_comm]
      exact hu s t }
  refine ⟨p,fun s => ?_⟩
  dsimp only [p]
  field_simp
  ring

lemma scalar_gap (hμ : First μ) (hν : First ν) (he : ‖e‖ = 1) (u : ℝ → ℝ)
    (hL : 0 ≤ L) (hu : ∀ s t, |u s - u t| ≤ L * |s-t|) :
    |(∫ x, u ⟪x,e⟫ ∂μ) - ∫ x, u ⟪x,e⟫ ∂ν| ≤ L * line μ ν e := by
  obtain ⟨p,hp⟩ := normalize_scalar u hL hu
  have ha (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] (hρ : First ρ) :
      (∫ x, u ⟪x,e⟫ ∂ρ) = L * (∫ x, p.f ⟪x,e⟫ ∂ρ) + u 0 := by
    have hi : Integrable (fun x => p.f ⟪x,e⟫) ρ :=
      Integrable.mono' hρ (by fun_prop) (ae_of_all _ fun x => (p.probe he).bound x)
    simp_rw [hp ⟪_,e⟫]
    rw [integral_add (hi.const_mul L) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
  rw [ha μ hμ,ha ν hν,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (scalar_le hμ hν he p) hL

def difference (μ ν : Measure (Space d)) (a : ℝ) (F G : 𝓢(Space d,ℂ)) (e : Space d) :=
  observed (dilation μ a) F G e - observed (dilation ν a) F G e

lemma difference_le (hμ : First μ) (hν : First ν) (he : ‖e‖ = 1)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hl : LipschitzTest (beam F G e) L) :
    |difference μ ν a F G e| ≤ L * a * line μ ν e := by
  rw [difference,observed_dilation μ a F G he,observed_dilation ν a F G he]
  refine scalar_gap hμ hν he (fun s => (beam F G e (a*s)).re) (mul_nonneg hL ha)
    (fun s t => ?_)
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((hl _ _).trans_eq ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ha,mul_assoc]

lemma realized_first (μ : Measure (Disk d)) [IsProbabilityMeasure μ] : First (realize μ) := by
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  exact compact_int (by fun_prop)

end TruthMines.MixedSlicing
