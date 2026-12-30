module

public import TruthMines.Results.MixedSlicing.Dependence
public import TruthMines.Results.MixedSlicing.Plan

/-!
# The critical mixed sliced transport inequalities with one common coupling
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
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

/-- For every pair of probabilities on the closed unit ball, a single probability
coupling realizes all the mixed-norm critical estimates for 1 < r < 2. -/
theorem endpoint (d : ℕ) [NeZero d] (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure (Disk d))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
        γ.fst = μ ∧ γ.snd = ν ∧
        ∀ r : ℝ, 1 < r → r < 2 →
          (∫ z, dist z.1 z.2 ^ (2 + ((d : ℝ)-2)/r) ∂γ) ≤
            C * (1/(r-1) + 1/√(2-r)) * mixed (realize μ) (realize ν) r := by
  obtain ⟨K,Q⟩ := one_scale d hd.le
  let A := 3 * CriticalFourierDisk.surcharge d
  let C := A * (K+1) * (6 * (1 + √(allowance d)))
  have hK := Q.nn
  have ha : 0 < A := mul_pos (by norm_num) (surcharge_pos _)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro μ ν _ _
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨γ,hγ,hl,hr,he⟩ := MixedSlicing.plan hd' Q μ ν
  refine ⟨γ,hγ,hl,hr,fun r h₁ h₂ => ?_⟩
  let S := mixed (realize μ) (realize ν) r
  have hn : 0 ≤ S := mixed_nn (realized_first μ) (realized_first ν) r
  have hc : Tendsto (fun D : ℝ => C * dependence r * D) (𝓝[>] S) (𝓝 (C * dependence r * S)) :=
    (by fun_prop : Continuous (fun D : ℝ => C * dependence r * D)).continuousWithinAt
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hu : S < D := hD
  have ht := hn.trans_lt hu
  have h := power_eligible (realized_first μ) (realized_first ν) hd h₁ h₂ hK ht hu.le
  refine (he _ _ h).trans ?_
  have hi := factor_pos hd h₁
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (show K ≤ K+1 by linarith)
    (mul_le_mul_of_nonneg_right (factor_le hd h₁ h₂) ht.le)
    (mul_nonneg hi.le ht.le) (by linarith)) ha.le).trans_eq ?_
  unfold C
  ring

end TruthMines.MixedSlicing
