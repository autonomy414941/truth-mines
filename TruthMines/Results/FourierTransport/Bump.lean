module

public import TruthMines.Results.CramerWold.Kernel

/-!
# A smooth unit noise distribution on the closed ball
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

def bell (d : ℕ) : ContDiffBump (0:Space d) := ⟨1/2,1,by norm_num,by norm_num⟩

def noise (d : ℕ) : Measure (Disk d) :=
  Measure.comap Subtype.val
    (volume.withDensity (fun x => ENNReal.ofReal ((bell d).normed volume x)))

variable {d : ℕ}

lemma noise_integral (f : Space d → ℝ) :
    (∫ z, f z.val ∂noise d) = ∫ z, (bell d).normed volume z * f z := by
  have hm : Measurable (fun x => ENNReal.ofReal ((bell d).normed volume x)) :=
    (bell d).continuous_normed.measurable.ennreal_ofReal
  rw [noise, integral_subtype_comap measurableSet_closedBall f,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => (bell d).normed volume z * f z)
      (s := closedBall 0 1) (by
        intro z hz
        have h : (bell d).rOut ≤ dist z 0 := (not_le.mp (mt mem_closedBall.mpr hz)).le
        simp [ContDiffBump.normed,(bell d).zero_of_le_dist h])]
  rw [restrict_withDensity measurableSet_closedBall,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ContDiffBump.nonneg_normed ..),smul_eq_mul]

instance noise_prob : IsProbabilityMeasure (noise d) := by
  have h := noise_integral (fun _ : Space d => 1)
  simp only [integral_const,smul_eq_mul,mul_one,ContDiffBump.integral_normed] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

end TruthMines.FourierTransport
