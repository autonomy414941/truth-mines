module

public import TruthMines.Results.SphericalCoupling.Frames

/-!
# Dual feasibility and integration against a chart cutoff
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

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable (A : Averages d) (N : ℕ) {m : ℕ} (P : Gauge)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma diameter (x y : S) : dist x y ≤ 2 := by
  change dist (x:E) (y:E) ≤ 2
  rw [dist_eq_norm]
  simpa [one_add_one_eq_two] using norm_sub_le (x:E) (y:E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma local_pair (u v : C(S,ℝ)) (m : ℕ) (b : S) (hb : ∀ x, v x ≤ v b)
    (h : ∀ x y : S, u x + v y ≤ P.cost (dist x y)) :
    ∃ F : Envelope d m P, ∀ x : S,
      (u x + v b - Averages.errorTerm P N) * read J (bump A N) x ≤
        read J (recovery A F N) x ∧
      (v x - v b - Averages.errorTerm P N) * read J (bump A N) x ≤
        -read J (recovery A F N) x := by
  let L : C(Disk d,S) := ⟨fun z => point J z, (point_cont J).comp continuous_subtype_val⟩
  let F : Envelope d m P := {
    u := ⟨fun z => u (L z) + v b, by fun_prop⟩
    v := ⟨fun z => v b - v (L z), by fun_prop⟩
    feasible := fun x y => by
      have he := (h (L x) (L y)).trans (P.mono dist_nonneg (point_short J x.val y.val))
      simp only [ContinuousMap.coe_mk]
      change _ ≤ P.cost (dist x.val y.val)
      linarith
    top := fun z => (h (L z) b).trans (P.mono dist_nonneg (diameter ..))
    bot := fun z => sub_nonneg.mpr (hb (L z)) }
  refine ⟨F,fun x => ?_⟩
  unfold read
  split
  · rename_i h'
    by_cases hw : ‖ratio J x‖ ≤ 1
    · let y : Disk d := ⟨ratio J x, by simpa only [mem_closedBall,dist_zero_right]⟩
      have he := sandwich A F N y
      have hl : L y = x := point_ratio J x h'.1
      have hu : F.u y = u x + v b := congrArg (fun z => u z + v b) hl
      have hv : F.v y = v b - v x := congrArg (fun z => v b - v z) hl
      rw [hu,hv] at he
      refine ⟨he.1,?_⟩
      change _ * bump A N y.val ≤ -(recovery A F N y.val)
      linarith only [he.2]
    · simp [bump_vanishes A N _ (not_le.mp hw),recovery_vanishes A F N _ (not_le.mp hw)]
  · simp

def value (u : C(S,ℝ)) := ∫ x, u x * read J (bump A N) x ∂μ

lemma weight_int (u : C(S,ℝ)) :
    Integrable (fun x : S => u x * read J (bump A N) x) μ :=
  (compact_int u.continuous).mul_bdd
    ((read_measurable J _).comp measurable_subtype_coe).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact weight_bound ..)

private lemma joint_weight (u : C(S,ℝ)) :
    Integrable (fun z : (O) × (S) => u z.2 * read J (bump A N) (z.1 z.2))
      ((rotations E).prod μ) := by
  have hm : Continuous (fun z : (O) × (S) => z.1 z.2) := continuous_action.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))
  exact ((compact_int u.continuous (μ := μ)).comp_snd (rotations E)).mul_bdd
    ((read_measurable J _).comp hm.measurable).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact weight_bound ..)

lemma value_int (u : C(S,ℝ)) : Integrable (fun g : O => value (rotate J g) μ A N u) (rotations E) :=
  (joint_weight J μ A N u).integral_prod_left

lemma value_mean (u : C(S,ℝ)) :
    (∫ g : O, value (rotate J g) μ A N u ∂rotations E) =
      (∫ x, u x ∂μ) * mass J A N := by
  unfold value
  rw [integral_integral_swap (joint_weight J μ A N u), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [read_rotate,integral_const_mul,
    mass_identity J A N (show ‖(x:E)‖ = 1 by simp)]

end Chart

end TruthMines.SphericalCoupling
