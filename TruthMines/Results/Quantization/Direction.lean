module

public import TruthMines.Results.Quantization.Flux
public import TruthMines.Results.Quantization.Correction

/-!
# Derivatives of a two-score slice
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def arg (y : ι → ℝ) (i j : ι) (v w u : ℝ) := u+y i+v-(y j+w)

def rightFlux (y : ι → ℝ) (i j : ι) (v w u : ℝ) :=
  arg y i j v w u * factor y i j v w u

def leftFlux (y : ι → ℝ) (i j : ι) (v w u : ℝ) :=
  -rightFlux y i j v w u + bell (arg y i j v w u) * rim (rest i j) y (u+y i+v)

theorem right_bound (y : ι → ℝ) (i j : ι) (v w u : ℝ) :
    ‖rightFlux y i j v w u‖ ≤ 1 := by
  unfold rightFlux factor arg
  rw [← mul_assoc, norm_mul, Real.norm_eq_abs]
  exact unit_mul (bell_mul_le _) (norm_nonneg _)
    ((wall_weight _ continuous_const continuous_id).norm_le _)

theorem left_bound (y : ι → ℝ) (i j : ι) (v w u : ℝ) :
    ‖leftFlux y i j v w u‖ ≤ 1 + ((rest i j).card : ℝ) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact right_bound ..
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bell_weight.norm_le _)).trans (rim_bound ..)

variable {X : Type*} [TopologicalSpace X]

@[fun_prop] theorem continuous_rightFlux (i j : ι) {y : X → ι → ℝ} {v w u : X → ℝ}
    (hy : Continuous y) (hv : Continuous v) (hw : Continuous w) (hu : Continuous u) :
    Continuous (fun x => rightFlux (y x) i j (v x) (w x) (u x)) := by
  unfold rightFlux arg
  fun_prop

@[fun_prop] theorem continuous_leftFlux (i j : ι) {y : X → ι → ℝ} {v w u : X → ℝ}
    (hy : Continuous y) (hv : Continuous v) (hw : Continuous w) (hu : Continuous u) :
    Continuous (fun x => leftFlux (y x) i j (v x) (w x) (u x)) := by
  unfold leftFlux arg rim
  fun_prop

theorem factor_deriv (y : ι → ℝ) (i j : ι) {v w u : ℝ → ℝ} {a b d z : ℝ}
    (hv : HasDerivAt v a z) (hw : HasDerivAt w b z) (hu : HasDerivAt u d z) :
    HasDerivAt (fun x => factor y i j (v x) (w x) (u x))
      ((d+a)*leftFlux y i j (v z) (w z) (u z) + b*rightFlux y i j (v z) (w z) (u z)) z := by
  have ht := (hu.add_const (y i)).fun_add hv
  have hd := (bell_deriv _).comp z (ht.fun_sub (hw.const_add (y j)))
  have he := (rim_deriv (rest i j) y _).comp z ht
  refine (hd.fun_mul he).congr_deriv ?_
  simp only [Function.comp_apply, leftFlux, rightFlux, factor, arg]
  ring

theorem flux_diff (y : ι → ℝ) (i j : ι) (v w : ℝ) :
    (∫ u, leftFlux y i j v w u ∂normal) - (∫ u, rightFlux y i j v w u ∂normal) =
    (w-v-(y i-y j)) * joint y i j v w := by
  have h := ibp (factor_weight y i j v w) (g := leftFlux y i j v w)
    (continuous_leftFlux i j continuous_const continuous_const continuous_const continuous_id)
    (left_bound y i j v w) (fun u => by
      simpa using! factor_deriv y i j (hasDerivAt_const u v) (hasDerivAt_const u w)
        (hasDerivAt_id' u))
  have hi : Integrable (rightFlux y i j v w) normal :=
    (integrable_const (1:ℝ)).mono'
      (continuous_rightFlux i j continuous_const continuous_const continuous_const
        continuous_id).aestronglyMeasurable (ae_of_all _ (right_bound y i j v w))
  have hj : Integrable (fun u => u * factor y i j v w u) normal :=
    IsGaussian.integrable_fun_id.mul_bdd (factor_weight ..).cont.aestronglyMeasurable
      (ae_of_all _ (factor_weight ..).norm_le)
  rw [h, ← integral_sub hj hi, joint, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun u => by dsimp only [rightFlux, arg]; ring)

def flux (y : ι → ℝ) (i j : ι) (v w a b : ℝ) :=
  a * (∫ u, leftFlux y i j v w u ∂normal) + b * (∫ u, rightFlux y i j v w u ∂normal)

theorem joint_deriv (y : ι → ℝ) (i j : ι) {v w : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ z, HasDerivAt v a z) (hw : ∀ z, HasDerivAt w b z) (z : ℝ) :
    HasDerivAt (fun x => joint y i j (v x) (w x)) (flux y i j (v z) (w z) a b) z := by
  let L := fun r u => leftFlux y i j (v r) (w r) u
  let R := fun r u => rightFlux y i j (v r) (w r) u
  have hl (r : ℝ) : Continuous (L r) := by unfold L; fun_prop
  have hr (r : ℝ) : Continuous (R r) := by unfold R; fun_prop
  have hi : Integrable (L z) normal := (integrable_const (1+((rest i j).card:ℝ))).mono'
    (hl z).aestronglyMeasurable (ae_of_all _ (fun _ => left_bound ..))
  have hj : Integrable (R z) normal := (integrable_const (1:ℝ)).mono'
    (hr z).aestronglyMeasurable (ae_of_all _ (fun _ => right_bound ..))
  unfold flux
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul a) (hj.const_mul b)]
  apply bounded_deriv (f := fun r => factor y i j (v r) (w r))
    (g := fun r u => a * L r u + b * R r u)
    (M := ‖a‖ * (1+((rest i j).card:ℝ)) + ‖b‖ * 1)
    (fun _ => (factor_weight ..).integ)
    (fun r => ((continuous_const.mul (hl r)).add (continuous_const.mul (hr r))).measurable)
  · intro r u
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (left_bound ..) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (right_bound ..) (norm_nonneg _))
  · intro r u
    simpa only [zero_add, L, R] using! factor_deriv y i j (hv r) (hw r) (hasDerivAt_const r u)

theorem mean_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖∫ x, f x ∂μ‖ ≤ M := by
  by_cases hi : Integrable f μ
  · have h := integral_mono hi.norm (integrable_const M) hb
    exact (norm_integral_le_integral_norm f).trans (by simpa using h)
  · rw [integral_undef hi, norm_zero]
    obtain ⟨x⟩ : Nonempty Ω := Measure.nonempty_of_neZero μ
    exact (norm_nonneg _).trans (hb x)

theorem flux_bound (y : ι → ℝ) (i j : ι) (v w a b : ℝ) :
    ‖flux y i j v w a b‖ ≤ ‖a‖ * (1+((rest i j).card:ℝ)) + ‖b‖ * 1 := by
  unfold flux
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_bound (fun _ => left_bound ..)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (mean_bound (fun _ => right_bound ..)) (norm_nonneg _))

@[fun_prop] theorem continuous_flux [FirstCountableTopology X] (i j : ι) (a b : ℝ)
    {y : X → ι → ℝ} {v w : X → ℝ} (hy : Continuous y) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => flux (y x) i j (v x) (w x) a b) := by
  have hl := continuous_of_dominated (F := fun x => leftFlux (y x) i j (v x) (w x))
    (μ := normal) (fun _ => (continuous_leftFlux i j continuous_const continuous_const
      continuous_const continuous_id).aestronglyMeasurable) (fun x => ae_of_all _ fun u =>
      left_bound (y x) i j (v x) (w x) u) (integrable_const _)
    (ae_of_all _ fun _ => continuous_leftFlux i j hy hv hw continuous_const)
  have hr := continuous_of_dominated (F := fun x => rightFlux (y x) i j (v x) (w x))
    (μ := normal) (fun _ => (continuous_rightFlux i j continuous_const continuous_const
      continuous_const continuous_id).aestronglyMeasurable) (fun x => ae_of_all _ fun u =>
      right_bound (y x) i j (v x) (w x) u) (integrable_const _)
    (ae_of_all _ fun _ => continuous_rightFlux i j hy hv hw continuous_const)
  exact (continuous_const.mul hl).add (continuous_const.mul hr)

end TruthMines.Results.Quantization
