module
public import TruthMines.Results.WilsonThinSlope.Statement

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Metric

lemma dimX : Module.finrank ℝ X = 4 := by
  simp [X, Axis, finrank_euclideanSpace]

lemma areaX : volume.real (ball (0 : X) 1) = π^2 / 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) dimX]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ π^2 / 2)]

/-- Annuli use one closed endpoint so that cutting one in two is exact. -/
def ann (a b : ℝ) : Set X := {k | ‖k‖ ∈ Ioc a b}

lemma ann_meas (a b : ℝ) : MeasurableSet (ann a b) :=
  measurable_norm measurableSet_Ioc

lemma radial_ann {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ k in ann a b, 1 / ‖k‖^4 = 2 * π^2 * Real.log (b / a) := by
  have ho : Ioi (0 : ℝ) ∩ Ioc a b = Ioc a b :=
    inter_eq_self_of_subset_right fun _ h => ha.trans h.1
  have h := integral_fun_norm_addHaar (volume : Measure X)
    ((Ioc a b).indicator (fun t => 1 / t^4))
  have he : (fun y : ℝ => y ^ (4 - 1 : ℕ) • (Ioc a b).indicator (fun t => 1 / t^4) y) =
      (Ioc a b).indicator (fun y => y⁻¹) := by
    funext y
    by_cases hy : y ∈ Ioc a b
    · have h0 : y ≠ 0 := (ha.trans hy.1).ne'
      simp only [indicator_of_mem hy, smul_eq_mul]
      norm_num
      field_simp
    · simp [hy]
  rw [dimX, areaX, he, setIntegral_indicator measurableSet_Ioc, ho,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)] at h
  rw [← integral_indicator (ann_meas a b)]
  have hf : (ann a b).indicator (fun k => 1 / ‖k‖^4) =
      fun k => (Ioc a b).indicator (fun t => 1 / t^4) ‖k‖ := by
    funext k
    rfl
  rw [hf, h, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Angular fraction in the flux plane. -/
def frac (k : X) : ℝ := (k 0 ^ 2 + k 1 ^ 2) / ‖k‖^2

def flip : X ≃ₗᵢ[ℝ] X := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
  ((Equiv.swap (0 : Axis) 2).trans (Equiv.swap 1 3))

lemma norm_sq_four (k : X) :
    ‖k‖^2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

lemma frac_flip (k : X) (hk : k ≠ 0) : frac k + frac (flip k) = 1 := by
  rw [frac, frac, LinearIsometryEquiv.norm_map, ← add_div]
  have h0 : flip k 0 = k 2 := rfl
  have h1 : flip k 1 = k 3 := rfl
  rw [h0,h1, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)), norm_sq_four]
  ring

def hom (u v : ℝ) (k : X) : ℝ := (u + v * frac k) / ‖k‖^4

lemma hom_cont (u v : ℝ) {k : X} (hk : k ≠ 0) : ContinuousAt (hom u v) k := by
  have hn := norm_ne_zero_iff.mpr hk
  unfold hom frac
  fun_prop (disch := positivity)

lemma hom_ann_int (u v : ℝ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (hom u v) (ann a b) := by
  have hc : IsCompact {k : X | ‖k‖ ∈ Icc a b} := by
    exact (isCompact_closedBall (0 : X) b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun k hk => by
        simpa [mem_closedBall] using hk.2
  refine (ContinuousOn.integrableOn_compact hc ?_).mono_set ?_
  · intro k hk
    exact (hom_cont u v (norm_pos_iff.mp (ha.trans_le hk.1))).continuousWithinAt
  · exact fun k hk => ⟨hk.1.le,hk.2⟩

lemma hom_ann (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ k in ann a b, hom u v k = (u + v / 2) * (2 * π^2 * Real.log (b / a)) := by
  have hp : flip ⁻¹' ann a b = ann a b := by ext k; simp [ann]
  have hm := flip.measurePreserving.setIntegral_preimage_emb
    flip.toHomeomorph.measurableEmbedding (hom u v) (ann a b)
  rw [hp] at hm
  have hi : IntegrableOn (fun k => hom u v (flip k)) (ann a b) := by
    rw [← hp]
    exact (flip.measurePreserving.integrableOn_comp_preimage
      flip.toHomeomorph.measurableEmbedding).mpr (hom_ann_int u v ha)
  have hsum :
      2 * (∫ k in ann a b, hom u v k) =
        (2*u+v) * (∫ k in ann a b, 1 / ‖k‖^4) := by
    rw [two_mul]
    conv_lhs => rhs; rw [← hm]
    rw [← integral_add (hom_ann_int u v ha) hi, ← integral_const_mul]
    apply setIntegral_congr_fun (ann_meas a b)
    intro k hk
    have he := frac_flip k (norm_pos_iff.mp (ha.trans hk.1))
    simp only [hom]
    rw [LinearIsometryEquiv.norm_map, ← add_div, ← mul_div_assoc]
    congr 1
    rw [show frac (flip k) = 1 - frac k by linarith]
    ring
  rw [radial_ann ha hab] at hsum
  linarith only [hsum]
end

end TruthMines.Results.WilsonThinSlope
