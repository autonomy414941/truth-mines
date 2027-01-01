module

public import TruthMines.Results.Zolotarev.Tail

/-!
# Summing the spectral and spatial estimates
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier

variable {d p k : ℕ} {W : Profile} {μ ν : Measure (Space d)}
    {u D F : ℝ}

lemma spectrum (C : Cut W u (p.factorial*D) F k) :
    (∑ i ∈ range k, D * (F * W.atLevel i)^(-u)) ≤ F / p.factorial := by
  have hf := C.pos
  have ee (i : ℕ) : D * (F * W.atLevel i)^(-u) =
      (D / F^u) * W.atLevel i ^ (-u) := by
    rw [Real.mul_rpow hf.le (W.level_pos i).le,Real.rpow_neg hf.le]
    ring
  simp_rw [ee]
  rw [← mul_sum,← Profile.partialSum,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity)
    (by positivity)]
  have he := C.budget
  rw [Real.rpow_add hf,Real.rpow_one] at he
  linarith

lemma first_spectrum (C : Cut W u (p.factorial*D) F k) (hk : 0 < k) (hD : 0 ≤ D) :
    D * F^(-u) ≤ F / p.factorial := by
  have he := C.pos
  have hh := single_le_sum (f := fun i => D * (F * W.atLevel i)^(-u))
    (fun i _ => mul_nonneg hD (Real.rpow_nonneg (mul_pos he (W.level_pos i)).le _))
    (mem_range.mpr hk)
  simpa using hh.trans (spectrum C)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma physical (hμ : Budget W p μ) (hν : Budget W p ν) (hp : 0 < p) (hF : 0 < F)
    (k : ℕ) :
    (∑ i ∈ range k, radius i^p * (F * W.atLevel i) / p.factorial *
      (massBeyond μ (radius i) + massBeyond ν (radius i))) ≤ 8 * (F / p.factorial) := by
  let A (P : Measure (Space d)) (i : ℕ) :=
    radius i^p * W.atLevel i * massBeyond P (radius i)
  calc
    _ = (∑ i ∈ range k, (A μ i + A ν i)) * (F / p.factorial) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by unfold A; ring
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact mul_le_mul_of_nonneg_right ((add_le_add (hμ.sum hp k)
        (hν.sum hp k)).trans_eq (by norm_num)) (by positivity)

lemma prices (hμ : Budget W p μ) (hν : Budget W p ν) (hp : 0 < p)
    (C : Cut W u (p.factorial * D) F k) :
    (∑ i ∈ range k, (radius i^p * (F * W.atLevel i) / p.factorial *
      (massBeyond μ (radius i) + massBeyond ν (radius i)) +
        D * (F * W.atLevel i)^(-u))) ≤ 9 * (F / p.factorial) := by
  rw [sum_add_distrib]
  exact (add_le_add (physical hμ hν hp C.pos k) (spectrum C)).trans_eq (by ring)

end TruthMines.Zolotarev
