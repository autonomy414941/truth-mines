module

public import TruthMines.Results.NewtonResistance.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supporting planes control both the radial drop and the slope.
No boundedness of the gradients at the edge is assumed. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

/-- The negative differential evaluated at the current radius vector. -/
def dropAt (u : ℂ → ℝ) (x : ℂ) : ℝ := -fderiv ℝ u x x

theorem down_direction (D : ℂ →L[ℝ] ℝ) (hp : 0 < ‖D‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ D e = -‖D‖ := by
  let a := (InnerProductSpace.toDual ℝ ℂ).symm D
  have ha : ‖a‖ = ‖D‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
  have he : D a = ‖D‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, ha]
  refine ⟨-(‖D‖⁻¹ • a), ?_, ?_⟩
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), ha, inv_mul_cancel₀ hp.ne']
  · rw [map_neg, map_smul, smul_eq_mul, he]
    field_simp

theorem drop_le (u : ℂ → ℝ) (x : ℂ) : dropAt u x ≤ speed u x * ‖x‖ := by
  have h := (fderiv ℝ u x).le_opNorm x
  rw [Real.norm_eq_abs] at h
  exact (neg_le_abs _).trans h

variable {M : ℝ} {u : ℂ → ℝ} {x y : ℂ}

theorem Admissible.support (hu : Admissible M u) (hx : x ∈ disk) (hp : 0 < speed u x)
    (hy : y ∈ disk) : u y ≤ u x + dropAt u x + fderiv ℝ u x y := by
  have hd : DifferentiableAt ℝ u x := by
    by_contra hn
    simp [speed, fderiv_zero_of_not_differentiableAt hn] at hp
  have ht : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x)
  have he := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)).tendsto_slope_zero
  have h : u y - u x ≤ fderiv ℝ u x (y - x) := by
    apply ge_of_tendsto (he.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
    change 0 < t at ht0
    change t < 1 at ht1
    have hc := hu.1.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [smul_eq_mul, smul_eq_mul, sub_smul, one_smul,
      show x - t • x + t • y = x + t • (y - x) by rw [smul_sub]; abel] at hc
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht0]
    linarith
  rw [map_sub] at h
  unfold dropAt
  linarith

theorem Admissible.support_bound (hu : Admissible M u) (hx : x ∈ disk)
    (hp : 0 < speed u x) : speed u x - u x ≤ dropAt u x := by
  obtain ⟨e, he, he'⟩ := down_direction (fderiv ℝ u x) hp
  have hlim : Tendsto (fun r : ℝ => r * speed u x) (𝓝[<] 1) (𝓝 (speed u x)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio 1)
      (tendsto_id (x := (𝓝 (1 : ℝ))))).mul_const (speed u x)
  have h : speed u x ≤ u x + dropAt u x := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr1 hr0
    change 0 < r at hr0
    have hy : r • e ∈ disk := by
      rw [mem_disk, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one]
      exact hr1
    have hb := (hu.2 _ hy).1.trans (hu.support hx hp hy)
    rw [map_smul, he', smul_eq_mul] at hb
    unfold speed
    linarith
  linarith

end TruthMines.Results.NewtonResistance
