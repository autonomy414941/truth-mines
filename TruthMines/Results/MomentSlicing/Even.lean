module

public import TruthMines.Results.WeakSlicing.Dual

/-!
# Translated tests in even codimension

The local averaging law is realized using an auxiliary odd-dimensional space.
A linear isometry then identifies the enlarged fiber with the given one.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

open Finset
open scoped InnerProductSpace

variable {d n : ℕ}

private lemma subspace (m : ℕ) (hm : m < d) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = m := by
  induction m with
  | zero => exact ⟨⊥,finrank_bot ..⟩
  | succ m ih =>
    obtain ⟨V,hV⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := V.exists_of_finrank_lt (by
      simpa [Space,hV] using (show m < d by omega))
    have he : v ∉ V := by simpa using hv 1 one_ne_zero
    exact ⟨V ⊔ ℝ ∙ v, by rw [Submodule.finrank_sup_span_singleton he,hV]⟩

lemma auxiliary (h : 2*n+1 < d) : Nonempty (Slab d n) := by
  obtain ⟨V,hV⟩ := subspace (2*n+1) h
  obtain ⟨e,he,hu⟩ := retained_unit V (hV.trans_lt h)
  exact ⟨V,hV,e,he,hu⟩

variable (A : Slab d n) (B : Slab d n 2)

def identification : A.Wide ≃ₗᵢ[ℝ] B.V :=
  ((stdOrthonormalBasis ℝ A.Wide).reindex
    (finCongr (A.wide_rank.trans (by rw [B.hv]; omega)))).repr.trans
      (stdOrthonormalBasis ℝ B.V).repr.symm

lemma volumes : unitVolume A.Wide = unitVolume B.V := by
  let T := identification A B
  have he := T.measurePreserving.measure_preimage
    (measurableSet_ball (x := (0:B.V)) (ε := 1)).nullMeasurableSet
  rw [T.preimage_ball,map_zero] at he
  exact congrArg ENNReal.toReal he

lemma radial_change (F : ℝ → ℝ) (s : ℝ) :
    (∫ z : A.Wide, F (s + ‖z‖^2)) = ∫ z : B.V, F (s + ‖z‖^2) := by
  let T := identification A B
  have he := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun z => F (s + ‖z‖^2))
  simpa only [LinearIsometryEquiv.norm_map] using he

variable [NeZero d] {K R : ℝ}

lemma formula (i : ℕ) (K : ℝ) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R))
    (x : Disk d) :
    radialFactor B.V (n+1) (scale i) * A.smooth (scale i) f (K • x.val) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        B.shifted K R f (k * step (n+1) (scale i)) x := by
  have he : radialFactor A.Wide (n+1) (scale i) = radialFactor B.V (n+1) (scale i) := by
    rw [radialFactor,radialFactor,volumes A B]
  rw [← he,A.smooth_sum i (by positivity) hf,radialSum]
  refine sum_congr rfl fun k _ => ?_
  rw [B.shifted_orbit hf K (mul_nonneg (Nat.cast_nonneg k) (step_nn _ _)), radial_change A B]

variable (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma recover (i : ℕ) (K : ℝ) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R)) :
    radialFactor B.V (n+1) (scale i) * delta μ ν (dilate K (A.smooth (scale i) f)) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        B.response μ ν K R f (k * step (n+1) (scale i)) := by
  have he (ρ : Measure (Disk d)) [IsProbabilityMeasure ρ] :
      radialFactor B.V (n+1) (scale i) * (∫ x, A.smooth (scale i) f (K • x.val) ∂ρ) =
        ∑ k ∈ range (n+1+1), signBin (n+1) k *
          ∫ x, B.shifted K R f (k * step (n+1) (scale i)) x ∂ρ := by
    rw [← integral_const_mul]
    simp_rw [formula A B i K hR hf]
    rw [integral_finsetSum _ (fun k _ => compact_int (by fun_prop))]
    simp_rw [integral_const_mul]
  simp only [delta_apply, dilate, ContinuousMap.coe_mk]
  rw [mul_sub,he μ,he ν,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [← mul_sub]; rfl

end TruthMines.MomentSlicing
