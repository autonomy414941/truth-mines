module

public import TruthMines.Results.SlicingSharpness.Statement
public import TruthMines.Results.SlicingSharpness.Noise
public import TruthMines.Core.Probability.ProbabilityMixtures

/-!
# Transverse smoothing with a compactly supported law
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Probability.ProbabilityMixtures

variable {d : ℕ} {P Q : Measure (Space d)} {A B : ℝ}

lemma Inside.int [IsFiniteMeasure P] (h : Inside P B) {f : Space d → ℝ}
    (hf : Continuous f) : Integrable f P := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space d) B).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h] with x hx using hC x (by simpa using hx)

lemma Inside.first [IsFiniteMeasure P] (h : Inside P B) : First P := h.int continuous_norm

lemma ae_half {p : Space d → Prop} (hp : ∀ᵐ x ∂P, p x) (hq : ∀ᵐ x ∂Q, p x) :
    ∀ᵐ x ∂half P Q, p x :=
  Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hp,hq⟩) _

variable [NeZero d]

def coord (x : Space d) := ⟪e0 d,x⟫

@[fun_prop] lemma coord_cont : Continuous (coord (d := d)) := by unfold coord; fun_prop

lemma coord_add (x y : Space d) : coord (x+y) = coord x + coord y := inner_add_right ..

lemma coord_lip (x y : Space d) : |coord x - coord y| ≤ dist x y := by
  rw [dist_eq_norm,coord,coord,← inner_sub_right]
  simpa only [norm_e0, one_mul] using abs_real_inner_le_norm (e0 d) (x-y)

@[simp] lemma coord_zero : coord (0:Space d) = 0 := by simp [coord]

def axis (d : ℕ) [NeZero d] (r : ℝ) : Space d := r • e0 d

@[simp] lemma coord_axis (r : ℝ) : coord (axis d r) = r := by
  simp [coord,axis,real_inner_smul_right,norm_e0]

lemma norm_axis (r : ℝ) : ‖axis d r‖ = |r| := by
  simp [axis,norm_smul,norm_e0]

def lateral (R : ℝ) (x : Space d) := R • (x - axis d (coord x))

@[fun_prop] lemma lateral_cont (R : ℝ) : Continuous (lateral (d := d) R) := by
  unfold lateral axis
  fun_prop

@[simp] lemma coord_lateral (R : ℝ) (x : Space d) : coord (lateral R x) = 0 := by
  unfold lateral
  have he (v : Space d) : coord (R • v) = R * coord v := real_inner_smul_right ..
  have hd (u v : Space d) : coord (u-v) = coord u - coord v := inner_sub_right ..
  simp [he,hd]

lemma norm_lateral (R : ℝ) {x : Space d} (hx : ‖x‖ ≤ 1) : ‖lateral R x‖ ≤ 2*|R| := by
  rw [lateral,norm_smul,Real.norm_eq_abs,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hc := coord_lip x 0
  rw [coord_zero,sub_zero,dist_zero_right] at hc
  refine (norm_sub_le ..).trans ?_
  rw [norm_axis]
  linarith

def cloud (R a : ℝ) (P : Measure (Space d)) :=
  ((noise d).prod P).map (fun z => z.2 + axis d a + lateral R z.1)

instance cloud_prob (R a : ℝ) (P : Measure (Space d)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (cloud R a P) :=
  ⟨by rw [cloud,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

lemma ae_cloud [IsProbabilityMeasure P] {R a : ℝ} {p : Space d → Prop}
    (hm : MeasurableSet {x | p x})
    (h : ∀ᵐ x ∂P, ∀ z, ‖z‖ ≤ 1 → p (x + axis d a + lateral R z)) :
    ∀ᵐ x ∂cloud R a P, p x := by
  rw [cloud,ae_map_iff (by fun_prop) hm]
  apply (Measure.ae_prod_iff_ae_ae (by exact hm.preimage (by fun_prop))).mpr
  filter_upwards [noise_norm d] with z hz
  filter_upwards [h] with x hx using hx z hz

lemma Inside.cloud [IsProbabilityMeasure P] (h : Inside P B) (R a : ℝ) :
    Inside (cloud R a P) (B + |a| + 2*|R|) := by
  apply ae_cloud (measurableSet_le (by fun_prop) (by fun_prop))
  filter_upwards [h] with x hx z hz
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add hx (norm_axis a).le)) (norm_lateral R hz))

lemma cloud_integral [IsProbabilityMeasure P] (h : Inside P B) (R a : ℝ)
    {f : Space d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂cloud R a P) =
      ∫ z, ∫ x, f (x + axis d a + lateral R z) ∂P ∂noise d := by
  rw [cloud,integral_map (by fun_prop) hf.aestronglyMeasurable]
  apply integral_prod
  exact ((h.cloud R a).int hf).comp_aemeasurable (by fun_prop)

end TruthMines.SlicingSharpness
