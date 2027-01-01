module

public import TruthMines.Results.SphericalCoupling.Window

/-!
# The cutoff has uniformly positive average at the critical root
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

namespace Chart

variable (J : Chart E d)

open TruthMines.SphericalSlicing
open scoped InnerProductSpace

lemma read_smul (f : Test d) {t : ℝ} (ht : 0 < t) (x : E) :
    read J f (t • x) = read J f x := by
  have he : height J (t • x) = t * height J x := by
    rw [height,map_smul,WithLp.smul_fst]
    rfl
  have hr : ratio J (t • x) = ratio J x := by
    rw [ratio, he, lateral, map_smul,WithLp.smul_snd,mul_inv_rev,smul_smul,mul_assoc,
      inv_mul_cancel₀ ht.ne',mul_one]
    rfl
  simp only [read,he,hr,mul_pos_iff_of_pos_left ht]

def rotate (g : O) : Chart E d := g.trans J

lemma read_rotate (g : O) (f : Test d) (x : E) :
    read (rotate J g) f x = read J f (g x) := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma right : (rotations E).IsMulRightInvariant := by
  constructor
  intro g
  apply Eq.symm
  let K : TopologicalSpace.PositiveCompacts (O) := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  apply (Measure.haarMeasure_eq_iff K _).mpr
  change ((rotations E).map (· * g)) univ = 1
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

def mass (A : Averages d) (N : ℕ) :=
  ∫ g : O, read J (bump A N) (g (pole J)) ∂rotations E

omit [MeasurableSpace E] [BorelSpace E] in
lemma mass_identity (A : Averages d) (N : ℕ) {x : E} (hx : ‖x‖ = 1) :
    (∫ g : O, read J (bump A N) (g x) ∂rotations E) = mass J A N := by
  let _ : (rotations E).IsMulRightInvariant := right
  let u := (ℝ ∙ (pole J - x))ᗮ.reflection
  have hu : u (pole J) = x := Submodule.reflection_sub ((pole_unit J).trans hx.symm)
  rw [← hu]
  exact integral_mul_right_eq_self (μ := rotations E)
    (fun g : O => read J (bump A N) (g (pole J))) u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma weight_bound (A : Averages d) (N : ℕ) (x : E) :
    |read J (bump A N) x| ≤ 1 := by
  have h := weight_range J A N x
  exact (abs_of_nonneg h.1).trans_le h.2

private lemma cap_lower (A : Averages d) (N : ℕ) (g : O) :
    1/4 * ((1/32:ℝ)^(Module.finrank ℝ E) * unitVolume E) ≤
      ∫ x in ball (0:E) 1, read J (bump A N) (g x) := by
  let a := (31/32:ℝ) • g.symm (pole J)
  have he : ‖a‖ = 31/32 := by norm_num [a,norm_smul,pole_unit]
  have hd : dist a (g.symm (pole J)) = 1/32 := by
    rw [dist_eq_norm, show a - g.symm (pole J) = (-1/32:ℝ) • g.symm (pole J) by
      unfold a; module, norm_smul]
    norm_num [pole_unit]
  have sub : ball a (1/32) ⊆ ball (0:E) 1 := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hx
    linarith [norm_le_norm_sub_add x a]
  have hi (y : E) (r : ℝ) :
      IntegrableOn (fun x => read J (bump A N) (g x)) (ball y r) volume := by
    have : IsFiniteMeasure (volume.restrict (ball y r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact int_bounded ((read_measurable J _).comp g.continuous.measurable)
      (fun x => weight_bound J A N (g x))
  calc
    _ = ∫ _x in ball a (1/32), (1/4:ℝ) := by
      rw [setIntegral_const, smul_eq_mul, ball_real E a (by norm_num : (0:ℝ) < 1/32), mul_comm]
    _ ≤ ∫ x in ball a (1/32), read J (bump A N) (g x) := by
      refine setIntegral_mono_on (ball_int continuous_const _ _) (hi _ _) measurableSet_ball
        fun x hx => read_positive J ?_ A N
      rw [mem_ball] at hx
      have e := g.dist_map x (g.symm (pole J))
      rw [g.apply_symm_apply] at e
      linarith [dist_triangle x a (g.symm (pole J))]
    _ ≤ _ := setIntegral_mono_set (hi _ _)
      (ae_of_all _ fun _ => (weight_range J A N _).1) (ae_of_all _ fun _ => @sub _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma mass_nn (A : Averages d) (N : ℕ) : 0 ≤ mass J A N :=
  integral_nonneg fun _ => (weight_range J A N _).1

omit [MeasurableSpace E] [BorelSpace E] in
private lemma mass_le (A : Averages d) (N : ℕ) (x : E) :
    (∫ g : O, read J (bump A N) (g x) ∂rotations E) ≤ mass J A N := by
  by_cases hx : x = 0
  · have he : height J 0 = 0 := by simp [height]
    simpa [hx,read,he] using mass_nn J A N
  have hp := norm_pos_iff.mpr hx
  have hh := mass_identity J A N (NormedSpace.norm_normalize hx)
  simp only [NormedSpace.normalize, map_smul,read_smul J _ (inv_pos.mpr hp)] at hh
  exact hh.le

lemma mass_lower (A : Averages d) (N : ℕ) :
    1/4 * (1/32:ℝ)^(Module.finrank ℝ E) ≤ mass J A N := by
  let F (g : O) (x : E) := read J (bump A N) (g x)
  have : IsFiniteMeasure (volume.restrict (ball (0:E) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : Integrable (Function.uncurry F)
      ((rotations E).prod (volume.restrict (ball 0 1))) :=
    int_bounded ((read_measurable J _).comp continuous_action.measurable)
      (K := 1) (fun _ => weight_bound J A N _)
  apply le_of_mul_le_mul_right _ (unitVolume_pos E)
  calc
    _ = ∫ _g : O, 1/4 * ((1/32:ℝ)^(Module.finrank ℝ E) * unitVolume E) ∂rotations E := by
      rw [mul_assoc,integral_const,probReal_univ,one_smul]
    _ ≤ ∫ g : O, ∫ x in ball (0:E) 1, F g x ∂volume ∂rotations E :=
      integral_mono (integrable_const _) hi.integral_prod_left (cap_lower J A N)
    _ = ∫ x in ball (0:E) 1, ∫ g : O, F g x ∂rotations E := integral_integral_swap hi
    _ ≤ ∫ _x in ball (0:E) 1, mass J A N :=
      integral_mono hi.integral_prod_right (integrable_const _) (mass_le J A N)
    _ = mass J A N * unitVolume E := by
      rw [setIntegral_const,smul_eq_mul,mul_comm,unitVolume]

end Chart

end TruthMines.SphericalCoupling
