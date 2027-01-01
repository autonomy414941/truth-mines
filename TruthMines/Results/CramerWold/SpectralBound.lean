module

public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.CramerWold.Balance
public import TruthMines.Results.CramerWold.Moments

/-!
# The optimal compact-support exponent under finite or weak moments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} (μ ν : Measure (Space d))

variable {μ ν}

lemma gap_bound (hμ : First μ) (hν : First ν) (p : Probe d) :
    |gap μ ν p.f| ≤ (∫ x, ‖x‖ ∂μ) + ∫ x, ‖x‖ ∂ν := by
  have he {ρ : Measure (Space d)} (hr : First ρ) :
      |∫ x, p.f x ∂ρ| ≤ ∫ x, ‖x‖ ∂ρ := by
    refine (abs_integral_le_integral_abs ..).trans ?_
    have hi : Integrable p.f ρ := Integrable.mono' hr (by fun_prop) (ae_of_all _ p.bound)
    exact integral_mono hi.abs hr fun x => by simpa [Real.norm_eq_abs] using p.bound x
  exact (abs_sub ..).trans (add_le_add (he hμ) (he hν))

lemma gap_le (hμ : First μ) (hν : First ν) (p : Probe d) : |gap μ ν p.f| ≤ transport μ ν :=
  le_ciSup (show BddAbove (range fun p : Probe d => |gap μ ν p.f|) from
    ⟨_,forall_mem_range.mpr (gap_bound hμ hν)⟩) p

variable [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D B q : ℝ}

theorem spectral_moment (hB : 0 < B) (hq : 1 < q)
    (hi : Integrable (fun x : Space d => ‖x‖^q) μ)
    (hj : Integrable (fun x : Space d => ‖x‖^q) ν)
    (ha : ∫ x, ‖x‖^q ∂μ ≤ B^q) (hb : ∫ x, ‖x‖^q ∂ν ≤ B^q) (hs : Spectral μ ν D) :
    transport μ ν ≤ 83016 * B^(1-exponent d) * (lossFactor q * D)^exponent d := by
  have hμ := (Tails.of_moment (by linarith : 0 < q) hi ha).first hq
  have hν := (Tails.of_moment (by linarith : 0 < q) hj hb).first hq
  have hg := loss_ge hq
  have hd := hs.nn
  refine ciSup_le fun p => balance_scaled hB (mul_nonneg (by linarith) hd) fun u hu => ?_
  refine (dyadic_bound p hB hμ hν hs (dilation_pos hq) (moment_total hB hq hi ha)
    (moment_total hB hq hj hb) (frequency_total hq) hu).trans ?_
  rw [← mul_assoc 9]
  gcongr <;> linarith

theorem spectral_weak (hB : 0 < B) (hq : 1 < q)
    (hμ : Tails μ q (B^q)) (hν : Tails ν q (B^q)) (hs : Spectral μ ν D) :
    transport μ ν ≤ 83016 * lossFactor q * B^(1-exponent d) * D^exponent d := by
  have hg := loss_ge hq
  have hp : 0 < lossFactor q := by linarith
  have hd := hs.nn
  have he : 83016 * lossFactor q * B^(1-exponent d) * D^exponent d =
      83016 * (lossFactor q * B)^(1-exponent d) * (lossFactor q * D)^exponent d := by
    rw [Real.mul_rpow hp.le hB.le,Real.mul_rpow hp.le hd,
      Real.rpow_sub hp,Real.rpow_one]
    have := Real.rpow_pos_of_pos hp (exponent d)
    field_simp
  rw [he]
  refine ciSup_le fun p => balance_scaled (mul_pos hp hB) (mul_nonneg hp.le hd) fun u hu => ?_
  refine (dyadic_bound p hB (hμ.first hq) (hν.first hq) hs (dilation_pos hq)
    (weak_total hB hq hμ) (weak_total hB hq hν) (frequency_total hq) hu).trans ?_
  rw [← mul_assoc 9,← mul_assoc 9 (lossFactor q) D]
  gcongr <;> linarith

end TruthMines.CramerWold
