module

public import TruthMines.PhaseOverlap.BisectorIntegral
public import TruthMines.PhaseOverlap.Tests
public import Mathlib.Analysis.Normed.Module.Normalize
public import TruthMines.ReciprocalIsotropy.Gaussian

/-!
# Resolving the two directions along their angle bisectors
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

open ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def corr (p : S × S) := ⟪(p.1 : E), (p.2 : E)⟫

lemma corr_bound (p : S × S) : |corr p| ≤ 1 := by
  simpa only [corr, unit_norm, mul_one] using abs_real_inner_le_norm (p.1 : E) (p.2 : E)

def sine (p : S × S) := √(1 - corr p ^ 2)

def bisectors (p : S × S) (h : E) : ℝ × ℝ :=
  (⟪NormedSpace.normalize ((p.1 : E)+(p.2 : E)),h⟫,
    ⟪NormedSpace.normalize ((p.1 : E)-(p.2 : E)),h⟫)

private lemma bisect_sq (x h : E) :
    ‖x‖^2 * ⟪NormedSpace.normalize x,h⟫^2 = ⟪x,h⟫^2 := by
  rw [← mul_pow, ← real_inner_smul_left, NormedSpace.norm_smul_normalize]

private lemma cross_norm (p : S × S) (u v : ℝ) :
    ‖v • (p.1 : E) - u • (p.2 : E)‖^2 = u^2 - 2 * corr p * u*v + v^2 := by
  simp only [norm_sub_sq_real, norm_smul, unit_norm, mul_one, Real.norm_eq_abs, sq_abs,
    corr, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma split (p : S × S) (h : E) :
    let a := ⟪(p.1 : E),h⟫
    let b := ⟪(p.2 : E),h⟫
    let x := (bisectors p h).1
    let y := (bisectors p h).2
    corr p * (x^2 + y^2) + (x^2 - y^2) = 2*a*b ∧
    ‖b • (p.1 : E) - a • (p.2 : E)‖ = sine p * √(x^2 + y^2) := by
  have ha := bisect_sq ((p.1 : E)+(p.2 : E)) h
  have hb := bisect_sq ((p.1 : E)-(p.2 : E)) h
  rw [norm_add_sq_real, unit_norm, unit_norm, inner_add_left] at ha
  rw [norm_sub_sq_real, unit_norm, unit_norm, inner_sub_left] at hb
  have hu : 0 ≤ 1 - corr p ^ 2 := by nlinarith [sq_abs (corr p), corr_bound p, abs_nonneg (corr p)]
  dsimp only [bisectors]
  constructor
  · unfold corr
    linear_combination ha / 2 - hb / 2
  rw [sine, ← Real.sqrt_mul hu, ← Real.sqrt_sq (norm_nonneg _), cross_norm]
  congr 1
  unfold corr
  linear_combination -(1-⟪(p.1 : E),(p.2 : E)⟫) / 2 * ha -
    (1+⟪(p.1 : E),(p.2 : E)⟫) / 2 * hb

lemma distance_product (p : S × S) {h : E}
    (hu : ⟪(p.1 : E),h⟫ ≠ 0) (hv : ⟪(p.2 : E),h⟫ ≠ 0) :
    |⟪(p.1 : E),h⟫ * ⟪(p.2 : E),h⟫| * dist (chart h p.1) (chart h p.2) =
      sine p * √((bisectors p h).1^2 + (bisectors p h).2^2) := by
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← norm_smul, chart, chart, smul_sub, smul_smul,
    smul_smul, mul_inv_cancel_right₀ hv]
  rw [mul_comm ⟪(p.1 : E),h⟫ ⟪(p.2 : E),h⟫, mul_inv_cancel_right₀ hu]
  exact (split p h).2

lemma kernel_quad (p : S × S) {h : E} (hs : 0 < sine p)
    (hu : ⟪(p.1 : E),h⟫ ≠ 0) (hv : ⟪(p.2 : E),h⟫ ≠ 0) :
    chartKernel h p = ENNReal.ofReal ((√(2*π))⁻¹ / (2 * sine p)) *
      ENNReal.ofReal (quad (corr p) (bisectors p h)) := by
  have hr : 0 < √((bisectors p h).1^2 + (bisectors p h).2^2) := by
    refine sqrt_pos_of_pos (lt_of_le_of_ne (by positivity) ?_)
    intro hz
    have hx : (bisectors p h).1 = 0 := by nlinarith [sq_nonneg (bisectors p h).2]
    have hy : (bisectors p h).2 = 0 := by nlinarith [sq_nonneg (bisectors p h).1]
    have he := (split p h).1
    simp [hx, hy, hu, hv] at he
  have he := distance_product p hu hv
  have hd : 0 < dist (chart h p.1) (chart h p.2) :=
    pos_of_mul_pos_right (he.trans_gt (mul_pos hs hr)) (abs_nonneg _)
  rw [chartKernel, kernel, normalHeight, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [quad, (split p h).1, mul_assoc (2:ℝ), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  field_simp
  nlinarith [he]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_bisectors (p : S × S) (hs : 0 < sine p) :
    (stdGaussian E).map (bisectors p) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hc : 0 < 1 - corr p ^ 2 := sqrt_pos.mp hs
  have h₁ : (p.1 : E) + (p.2 : E) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have ht := norm_add_sq_real (p.1 : E) (p.2 : E)
    rw [unit_norm, unit_norm] at ht
    unfold corr at hc
    intro he
    rw [he] at ht
    nlinarith
  have h₂ : (p.1 : E) - (p.2 : E) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have ht := norm_sub_sq_real (p.1 : E) (p.2 : E)
    rw [unit_norm, unit_norm] at ht
    unfold corr at hc
    intro he
    rw [he] at ht
    nlinarith
  have ho : ⟪NormedSpace.normalize ((p.1 : E)+(p.2 : E)),
      NormedSpace.normalize ((p.1 : E)-(p.2 : E))⟫ = 0 := by
    simp only [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right,
      inner_sub_right, inner_add_left, real_inner_self_eq_norm_sq, unit_norm,
      real_inner_comm (p.2 : E) (p.1 : E)]
    ring
  have hi := ReciprocalIsotropy.inner_indep ho
  unfold bisectors
  rw [hi.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), ReciprocalIsotropy.map_inner,
    ReciprocalIsotropy.map_inner, NormedSpace.norm_normalize h₁,
    NormedSpace.norm_normalize h₂, one_pow, Real.toNNReal_one]

end TruthMines.PhaseOverlap
