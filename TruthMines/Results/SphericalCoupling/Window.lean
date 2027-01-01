module

public import TruthMines.Results.SphericalCoupling.Chart

/-!
# Evaluation on a hemisphere and a linear functional on chart tests
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

namespace Chart

variable (J : Chart E d)

open TruthMines.SphericalSlicing

/-- Only chart radii up to five are used by the reconstruction. Keeping
this cutoff for arbitrary inputs makes evaluation integrable on all tests. -/
def read (f : Test d) (x : E) :=
  if 0 < height J x ∧ ‖ratio J x‖ ≤ 5 then f (ratio J x) else 0

lemma read_eq {f : Test d} (hf : vanishes f 5) (x : E) :
    read J f x = if 0 < height J x then f (ratio J x) else 0 := by
  by_cases h : ‖ratio J x‖ ≤ 5
  · simp [read,h]
  · simp [read,h,hf _ (not_le.mp h)]

lemma weight_range (A : Averages d) (N : ℕ) (x : E) :
    read J (bump A N) x ∈ Icc (0:ℝ) 1 := by
  unfold read
  split
  · exact bump_bounds ..
  · exact ⟨le_rfl,zero_le_one⟩

lemma read_positive {x : E} (hx : dist x (pole J) ≤ 1/16)
    (A : Averages d) (N : ℕ) : 1/4 ≤ read J (bump A N) x := by
  have he : dist x (pole J)^2 = (height J x - 1)^2 + ‖lateral J x‖^2 := by
    rw [← J.dist_map,dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,
      WithLp.sub_fst, WithLp.sub_snd, pole, flat, J.apply_symm_apply]
    simp [Real.norm_eq_abs,height,lateral]
  have hs : dist x (pole J)^2 ≤ (1/16:ℝ)^2 :=
    pow_le_pow_left₀ dist_nonneg hx _
  have h : 1/2 < height J x := by nlinarith [sq_nonneg ‖lateral J x‖]
  have hr : ‖ratio J x‖ ≤ 1/8 := by
    rw [ratio, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀
      (by linarith : 0 < height J x)]
    have hl : ‖lateral J x‖ ≤ 1/16 := by nlinarith [sq_nonneg (height J x - 1)]
    linarith
  rw [read, ite_eq_left (And.intro (by linarith) (by linarith))]
  exact bump_core A N hr

variable [MeasurableSpace E] [BorelSpace E]

lemma ratio_measurable : Measurable (ratio J) :=
  (height_cont J).measurable.inv.smul (lateral_cont J).measurable

lemma read_measurable (f : Test d) : Measurable (read J f) :=
  Measurable.ite ((measurableSet_lt measurable_const (height_cont J).measurable).inter
    (measurableSet_le (ratio_measurable J).norm measurable_const))
      (f.continuous.measurable.comp (ratio_measurable J)) measurable_const

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma read_int (f : Test d) : Integrable (fun x : S => read J f x) μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space d) 5).exists_bound_of_continuousOn
    f.continuous.continuousOn
  apply int_bounded ((read_measurable J f).comp measurable_subtype_coe) (K := max C 0)
  intro x
  change |read J f x| ≤ _
  rw [read]
  split
  · rename_i h
    rw [← Real.norm_eq_abs]
    exact (hC _ (by simpa only [mem_closedBall,dist_zero_right] using h.2)).trans (le_max_left ..)
  · rw [abs_zero]
    exact le_max_right ..

def difference : Test d →ₗ[ℝ] ℝ where
  toFun f := gap μ ν (fun x : S => read J f x)
  map_add' f g := by
    rw [← gap_add (read_int J μ f) (read_int J ν f) (read_int J μ g) (read_int J ν g)]
    apply gap_congr
    intro x
    unfold read
    split <;> simp
  map_smul' c f := by
    change gap μ ν _ = c * gap μ ν _
    rw [← gap_smul]
    apply gap_congr
    intro x
    unfold read
    split <;> simp

lemma difference_apply (f : Test d) :
    difference J μ ν f = gap μ ν (fun x : S => read J f x) := rfl

end Chart

end TruthMines.SphericalCoupling
