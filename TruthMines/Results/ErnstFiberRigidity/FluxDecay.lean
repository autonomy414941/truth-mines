module

public import TruthMines.Results.ErnstFiberRigidity.FlatSystem
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.PolarFlatness
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real Asymptotics
open scoped ContDiff Topology
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Flat-center input to the existing cylinder uniqueness theorem

Convert the already proved all-order radial estimate into vanishing Taylor
coefficients, then use the established mixed radial/angular derivative
bounds and weighted cylinder theorem. This avoids a second proof of the
log-polar Carleman estimate. -/

private lemma flat_ray_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, f =O[𝓝 (0 : ℝ)] fun r => r ^ n) :
    StationaryKillingPrehorizonExclusion.IsFlat1D f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := iteratedDeriv n f 0
    have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := n) (hf.of_le (by simp))
    simp only [sub_zero] at ht
    have hpoly : (fun r => taylorWithinEval f n univ 0 r) =
        fun r => ((n.factorial : ℝ)⁻¹ * r ^ n) • q := by
      funext r
      rw [taylor_within_apply, Finset.sum_range_succ]
      simp only [iteratedDerivWithin_univ, sub_zero]
      have hs : (∑ k ∈ Finset.range n,
          ((k.factorial : ℝ)⁻¹ * r ^ k) • iteratedDeriv k f 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [ih k (Finset.mem_range.mp hk), smul_zero]
      rw [hs, zero_add]
    have hsmall := (h (n+1)).trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self n))
    have hpolysmall : (fun r => ((n.factorial : ℝ)⁻¹ * r ^ n) • q) =o[𝓝 0]
        fun r : ℝ => r ^ n := by
      rw [← hpoly]
      refine (hsmall.sub ht).congr_left ?_
      intro r
      simp
    change q = 0
    by_contra hq
    have hfac : 0 < (n.factorial : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
    let a : ℝ := (n.factorial : ℝ)⁻¹ * ‖q‖
    have ha : 0 < a := mul_pos hfac (norm_pos_iff.mpr hq)
    have hh := hpolysmall.bound (show 0 < a/2 by positivity)
    have he : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 ∧
        ‖((n.factorial : ℝ)⁻¹ * r ^ n) • q‖ ≤ (a/2) * ‖r ^ n‖ := by
      filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with r hr hb
      exact ⟨by simpa using hr, hb⟩
    obtain ⟨r, hr, hb⟩ := he.exists
    have hpos : 0 < ‖r ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ hr)
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hfac.le, mul_right_comm] at hb
    change a * ‖r ^ n‖ ≤ (a/2) * ‖r ^ n‖ at hb
    have hc := le_of_mul_le_mul_right hb hpos
    linarith

private lemma ray_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ ∞ F) (hflat : Flat F) (v : Plane) :
    StationaryKillingPrehorizonExclusion.IsFlat1D (fun r : ℝ => F (r • v)) := by
  apply flat_ray_jet (hF.comp (contDiff_id.smul contDiff_const))
  intro n
  obtain ⟨C,hC,hh⟩ := hflat n
  have he : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r • v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  refine isBigO_iff.mpr ⟨C*‖v‖^n,?_⟩
  filter_upwards [he.eventually hh] with r hr
  rw [norm_smul, mul_pow] at hr
  rw [norm_pow]
  exact hr.trans_eq (by ring)

/-- All-order radial estimates supply the established flat-cylinder input. -/
theorem disk_circle_flat {D : Disk} {x : Base} (h : D.Smooth)
    (hu : Flat (slice D.u x)) (hz : Flat (slice D.z x))
    {T : ℝ} (hT : exp T ≤ 1) :
    StationaryKillingPrehorizonExclusion.HorizontalDisk.Cylinder.Flat
      (D.cylinder x) rot (2*π) T :=
  StationaryKillingPrehorizonExclusion.disk_cylinder_flat h
    (fun θ => ray_jet (Disk.smooth_slice h.u x) hu (D.direction x θ))
    (fun θ => ray_jet (Disk.smooth_slice h.z x) hz (D.direction x θ)) hT

end TruthMines.Results.ErnstFiberRigidity
end
