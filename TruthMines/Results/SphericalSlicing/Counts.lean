module

public import TruthMines.Results.SphericalSlicing.Spin
public import TruthMines.Results.SphericalSlicing.Orbit

/-!
# Mean count discrepancy on a uniform frame

We first spin each frame within its plane. At fixed relative angle,
rotation averaging turns the discontinuous statistic into a test
controlled by the circle transport cost.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

open scoped TruthMines.PhaseOverlap.Frame

local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def count (u : ℂ) (p : E × E) :=
  |gap μ ν (fun x => (if u = 0 then 1 else hemi (lift p u) x) * hemi p.1 x)|

lemma count_measurable : Measurable (Function.uncurry (count μ ν)) := by
  let F : (ℂ × (E × E)) → (S) → ℝ :=
    fun z x => (if z.1 = 0 then 1 else hemi (lift z.2 z.1) x) * hemi z.2.1 x
  have hm : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry hemi lift
    apply Measurable.mul
    · exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
        measurable_const (by fun_prop)
    · fun_prop
  change Measurable (fun z => |gap μ ν (F z)|)
  simp_rw [← Real.norm_eq_abs]
  exact (measurable_gap μ ν hm).norm

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma count_bound (u : ℂ) (p : E × E) : |count μ ν u p| ≤ 2 := by
  rw [count, abs_abs, ← mul_one (2:ℝ)]
  apply gap_bound
  intro x
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hemi_bound ..)
  split_ifs
  · simp
  · exact hemi_bound ..

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma count_spin (u w : ℂ) (p : E × E) :
    count μ ν u (spin p w) = |gap μ ν (fun x => arc u w (slice p x))| := by
  rw [count]
  congr 1
  apply gap_congr
  intro x
  have hh : hemi (spin p w).1 x = Real.sign ⟪slice p x,w⟫ := by
    simpa [spin, lift] using hemi_spin p w 1 x
  rw [hh, hemi_spin]
  rfl

lemma spin_law {n : ℕ} (hd : Module.finrank ℝ E = n+2) {w : ℂ} (hw : w ≠ 0) :
    (law E).map (fun p => spin p w) = law E := by
  have hm : Measurable (fun p : E × E => spin p w) :=
    spin_measurable.comp measurable_prodMk_right
  conv_lhs => rw [law, Measure.map_map hm measurable_gram]
  refine equivariant_law hd (hm.comp measurable_gram) ?_ ?_
  · intro u p
    rw [Function.comp_apply, gram_act, spin_act]
    rfl
  · exact (ae_good hd).mono fun _ hp => spin_good hp hw

theorem count_average {n : ℕ} (hd : Module.finrank ℝ E = n+2)
    {u : ℂ} (hu : u = 0 ∨ ‖u‖ = 1) :
    (∫ p, count μ ν u p ∂law E) ≤ arcCost * sliced μ ν := by
  have hm : Measurable (count μ ν u) := (count_measurable μ ν).comp measurable_prodMk_left
  have hj : Integrable (fun z : (E × E) × ℂ => count μ ν u (spin z.1 z.2))
      ((law E).prod (stdGaussian ℂ)) :=
    int_bounded (hm.comp spin_measurable) (fun _ => count_bound μ ν _ _)
  calc
    _ = ∫ w, ∫ p, count μ ν u (spin p w) ∂law E ∂stdGaussian ℂ := by
      have he : (∫ p, count μ ν u p ∂law E) = ∫ _ : ℂ, ∫ p, count μ ν u p ∂law E ∂stdGaussian ℂ := by simp
      rw [he]
      apply integral_congr_ae
      filter_upwards [gaussian_ne_zero (show 0 < Module.finrank ℝ ℂ by
        rw [Complex.finrank_real_complex]; decide)] with w hw
      have hw' : Measurable (fun p : E × E => spin p w) :=
        spin_measurable.comp measurable_prodMk_right
      rw [← integral_map hw'.aemeasurable hm.aestronglyMeasurable, spin_law hd hw]
    _ ≤ _ := by
      rw [integral_integral_swap (f := fun w p => count μ ν u (spin p w)) hj.swap, sliced, ← integral_const_mul]
      apply integral_mono hj.integral_prod_left ((integrable_sliceDist μ ν).const_mul _)
      intro p
      simp only [count_spin]
      exact arc_transport μ ν (measurable_slice p) (slice_range p) hu

end TruthMines.SphericalSlicing
