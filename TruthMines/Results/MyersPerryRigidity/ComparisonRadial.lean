module
public import TruthMines.Results.MyersPerryRigidity.ComparisonCompact
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radial difference estimate on a fixed exterior shell. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

variable {g g₀ : MetricField} {U U₀ : Set E} {x X : E} {R ε δ : ℝ}

theorem restrict {η : ℝ} (he : η ≤ ε) (hc : Close g g₀ R η) : Close g g₀ R ε := by
  intro y hy i j
  have h := hc y hy i j
  exact ⟨h.1.trans_le he,fun hu k => (h.2.1 hu k).trans_le he,
    fun hu k l => (h.2.2 hu k l).trans_le he⟩

def ray (x : E) (s : ℝ) : E := s • Ref.n x

theorem ray_r (hx : 0 < r x) {s : ℝ} (hs : 0 < s) : r (ray x s) = s := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) hs.le).mp ?_
  change r (ray x s)^2 = s^2
  rw [Ref.r_sq]
  simp only [ray, Pi.smul_apply,smul_eq_mul]
  linear_combination s^2 * Ref.unit hx

theorem ray_n (hx : 0 < r x) {s : ℝ} (hs : 0 < s) : Ref.n (ray x s) = Ref.n x := by
  ext i
  by_cases hi : i = 0
  · simp [hi]
  · rw [Ref.n,ite_eq_right hi,ray_r hx hs]
    change s * Ref.n x i / s = Ref.n x i
    field_simp

theorem ray_end (hx : 0 < r x) (ht : x 0 = 0) : ray x (r x) = x := by
  ext i
  by_cases hi : i = 0
  · simp [hi,ht,ray]
  · exact (Ref.component hx i hi).symm

theorem ray_mem (hx : x ∈ slice R) {s : ℝ} (hs : s ∈ Icc 1 (r x)) :
    ray x s ∈ slice R := by
  have hr := ray_r (zero_lt_one.trans_le hx.2.1) (zero_lt_one.trans_le hs.1)
  exact ⟨show ray x s 0 = 0 by simp [ray],by
    change r (ray x s) ∈ Icc 1 R
    rw [hr]
    exact ⟨hs.1,hs.2.trans hx.2.2⟩⟩

theorem ray_derivative (h : StationaryVacuum g U) {f : Data → ℝ} (hf : ContDiffOn ℝ ∞ f good)
    (hx : 0 < r x) (X : E) {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (fun t => f (state g (ray x t) X)) (rate f (ray x s) X (full g (ray x s))) s := by
  have hr : 1 ≤ r (ray x s) := by rwa [ray_r hx (zero_lt_one.trans_le hs)]
  have hd : HasDerivAt (ray x) (Ref.n x) s := by
    have h' := (hasDerivAt_id' s).smul_const (Ref.n x)
    rw [one_smul] at h'
    exact h'
  rw [rate_eq h hf hr,ray_n hx (zero_lt_one.trans_le hs)]
  exact (open_value h hf hr X).hasFDerivAt.comp_hasDerivAt _ hd

/-- A single ε works up to the horizon. On [1,2] the mean value
theorem is applied to the difference at a fixed Cartesian vector.
Beyond radius two no second derivative comparison is used. -/
theorem factored_error (h₀ : StationaryVacuum g₀ U₀) {f : Data → ℝ}
    (hf : ContDiffOn ℝ ∞ f good) (R : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, StationaryVacuum g U → Close g g₀ R ε →
      ∀ x ∈ slice R, 1 < r x → ∀ X : E, ‖X‖ ≤ 1 →
      f (state g (ray x 1) X) = f (state g₀ (ray x 1) X) →
        |f (state g x X) - f (state g₀ x X)| < (r x-1)*δ := by
  obtain ⟨a,ha,hA⟩ := uniform_rate h₀ hf R hδ
  obtain ⟨b,hb,hB⟩ := uniform_value h₀ hf R hδ
  refine ⟨min a b,lt_min ha hb,fun g U h hc x hx hr X hX he => ?_⟩
  rcases le_or_gt (r x) 2 with hi | hi
  · let φ := fun t => f (state g (ray x t) X) - f (state g₀ (ray x t) X)
    let ψ := fun t => rate f (ray x t) X (full g (ray x t)) -
      rate f (ray x t) X (full g₀ (ray x t))
    have hp := zero_lt_one.trans hr
    have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt φ (ψ t) t :=
      (ray_derivative h hf hp X ht).fun_sub (ray_derivative h₀ hf hp X ht)
    obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope φ ψ hr
      (fun s hs => (hd _ hs.1).continuousAt.continuousWithinAt) (fun s hs => hd _ hs.1.le)
    have hu : r (ray x t) ≤ 2 := by rw [ray_r hp (zero_lt_one.trans ht.1)]; exact ht.2.le.trans hi
    have hl : |ψ t| < δ :=
      hA g U h (restrict (min_le_left _ _) hc) _ (ray_mem hx (Ioo_subset_Icc_self ht)) hu X hX
    have hz : φ 1 = 0 := sub_eq_zero.mpr he
    rw [heq,hz,sub_zero,abs_div,abs_of_pos (sub_pos.mpr hr)] at hl
    rw [mul_comm]
    have hbnd := (div_lt_iff₀ (sub_pos.mpr hr)).mp hl
    unfold φ at hbnd
    rw [ray_end hp hx.1] at hbnd
    exact hbnd
  · exact (hB g U h (restrict (min_le_right _ _) hc) x hx X hX).trans_le
      (le_mul_of_one_le_left hδ.le (by linarith))

theorem norm_boundary (h : StationaryVacuum g U) (hx : r x = 1) : F g x = 0 := by
  have hn := h.null x hx
  rw [funext (Ref.D_r (show 0 < r x by rw [hx]; norm_num))] at hn
  exact hn

theorem ref_boundary (a b : ℝ) : horizonFlat (reference a b) := by
  intro x X hx ht
  change (∑ i, ∑ j, X i * X j * Ref.radialSecond a b x i j) = 0
  rw [Ref.factor_hessian a b (show 0 < r x by rw [hx]; norm_num) ht,hx,sub_self,zero_mul]

end Comparison

end TruthMines.Results.MyersPerryRigidity
