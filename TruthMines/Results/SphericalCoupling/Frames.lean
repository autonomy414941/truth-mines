module

public import TruthMines.Results.SphericalCoupling.Cap

/-!
# Great-circle data seen from a chart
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

variable (e : Space d)

def frame (k : Orth d) : E × E :=
  (pole J, J.symm (WithLp.toLp 2 ((0:ℝ),turn k e)))

lemma good (he : ‖e‖ = 1) (k : Orth d) : Good (frame J e k) := by
  refine ⟨pole_unit J,?_,?_⟩
  · have h : ‖(frame J e k).2‖^2 = 1 := by
      simp [frame,he]
    nlinarith [norm_nonneg (frame J e k).2]
  · simp [frame,pole,flat,WithLp.prod_inner_apply]

lemma frame_cont : Continuous (frame J e) := by
  apply continuous_const.prodMk
  exact J.symm.continuous.comp ((WithLp.prod_continuous_toLp ..).comp
    (continuous_const.prodMk (turn_cont continuous_id continuous_const)))

lemma frame_rotate (g : O) (k : Orth d) :
    frame (rotate J g) e k = act g⁻¹ (frame J e k) := rfl

lemma real_part (k : Orth d) (x : E) :
    (raw (frame J e k) x).re = height J x := by
  rw [raw_re,frame,pole,flat, ← J.inner_map_eq_flip,WithLp.prod_inner_apply]
  simp [height]

lemma imaginary_part (k : Orth d) (x : E) :
    (raw (frame J e k) x).im = ⟪lateral J x, turn k e⟫ := by
  rw [raw_im,frame,← J.inner_map_eq_flip,WithLp.prod_inner_apply]
  simp [lateral]

def scalar (k : Orth d) (y : Space d) := ⟪y,turn k e⟫

lemma ratio_identity (k : Orth d) (x : E) :
    (raw (frame J e k) x).im / (raw (frame J e k) x).re = scalar e k (ratio J x) := by
  rw [real_part,imaginary_part,scalar,ratio,real_inner_smul_left,div_eq_inv_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def score := ∫ k, sliceDist μ ν (frame J e k) ∂orthHaar d

lemma score_int : Integrable (fun k => sliceDist μ ν (frame J e k)) (orthHaar d) := by
  refine int_bounded ((measurable_sliceDist μ ν).comp (frame_cont J e).measurable)
    (K := 2) fun k => ?_
  rw [abs_of_nonneg (sliceDist_nonneg ..)]
  exact sliceDist_bound ..

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma score_nn : 0 ≤ score J e μ ν := integral_nonneg fun _ => sliceDist_nonneg ..

private lemma joint_score :
    Integrable (fun z : (O) × Orth d => sliceDist μ ν (frame (rotate J z.1) e z.2))
      ((rotations E).prod (orthHaar d)) := by
  have hm := action_measurable.comp
    (measurable_fst.prodMk ((frame_cont J e).measurable.comp measurable_snd))
  refine int_bounded ((measurable_sliceDist μ ν).comp hm) (K := 2) fun _ => ?_
  rw [abs_of_nonneg (sliceDist_nonneg ..)]
  exact sliceDist_bound ..

lemma rotated_score_int :
    Integrable (fun g : O => score (rotate J g) e μ ν) (rotations E) :=
  (joint_score J e μ ν).integral_prod_left

lemma score_average {n : ℕ} (h : Module.finrank ℝ E = n+2) (he : ‖e‖ = 1) :
    (∫ g : O, score (rotate J g) e μ ν ∂rotations E) = SphericalSlicing.sliced μ ν := by
  unfold score
  rw [integral_integral_swap (joint_score J e μ ν)]
  have eq (k : Orth d) :
      (∫ g : O, sliceDist μ ν (frame (rotate J g) e k) ∂rotations E) =
        SphericalSlicing.sliced μ ν := by
    have hm : Measurable fun u : O => act u⁻¹ (frame J e k) :=
      action_measurable.comp measurable_prodMk_right
    simp only [frame_rotate]
    rw [← integral_map hm.aemeasurable (measurable_sliceDist μ ν).aestronglyMeasurable,
      law_orbit h (good J e he k)]
    rfl
  simp only [eq,integral_const,probReal_univ,one_smul]

end Chart

end TruthMines.SphericalCoupling
