module
public import TruthMines.Results.MyersPerryRigidity.TransportMultiplier
public import TruthMines.Results.MyersPerryRigidity.RegularWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Uniform transport potential for both weights. The singular side
requires no bounds on derivatives of a reciprocal at the horizon. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier
open TruthMines.Core.Geometry.Lorentzian Filter Topology

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {L : VecField5} {R a s : Scalar}

namespace Transport

/-- The denominator s is the affine coordinate in the null case,
and the constant one in the regular case. -/
def remainder (m : Sym2Field5) (L : VecField5) (R a s : Scalar) : Scalar := fun y =>
  s y * div (driftFlux m L R a) y / nativeMetricDensity5 m y - drift L R a y * along L s y

theorem cd_along (h : Patch m U) (hl : ContDiffOn ℝ ∞ L U) (hr : ContDiffOn ℝ ∞ R U) :
    ContDiffOn ℝ ∞ (along L R) U :=
  ContDiffOn.sum fun j _ => (smoothComponent5 hl j).mul (cd_deriv h hr j)

theorem cd_remainder (h : Patch m U) (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (ha : ContDiffOn ℝ ∞ a U) (hs : ContDiffOn ℝ ∞ s U) :
    ContDiffOn ℝ ∞ (remainder m L R a s) U := by
  have hv : ContDiffOn ℝ ∞ (div (driftFlux m L R a)) U :=
    ContDiffOn.sum fun i _ => cd_deriv h (cd_driftFlux h hl hr ha i) i
  exact ((hs.mul hv).div (nativeMetricDensity_smooth5 h.hg h.hd)
    (fun y hy => (nativeMetricDensity_pos5 (h.hd y hy)).ne')).sub
      ((ha.mul (cd_along h hl hr)).mul (cd_along h hl hs))

private theorem quot (h : Patch m U) (hx : x ∈ U) (h₀ : s x ≠ 0)
    {v : Scalar} (hs : ContDiffOn ℝ ∞ s U) (hv : ContDiffOn ℝ ∞ v U) (l : ℝ) (i : I) :
    s x ^ 2 * pderiv5 i (fun z => (l*v z)/s z) x =
      l*(s x * pderiv5 i v x - v x * pderiv5 i s x) := by
  have hd := diff h hx hs
  let f := fun y => l*v y/s y
  have hf : DifferentiableAt ℝ f x := by
    have hm : ContDiffAt ℝ ∞ f x :=
      (contDiffAt_const.mul (hv.contDiffAt (h.ho.mem_nhds hx))).div
        (hs.contDiffAt (h.ho.mem_nhds hx)) h₀
    exact hm.differentiableAt (by simp)
  have he : pderiv5 i (fun y => s y * f y) x = pderiv5 i (fun y => l*v y) x := by
    apply Coordinate.partialAlong_congr_nhds
    filter_upwards [hd.continuousAt.eventually_ne h₀] with y hy
    exact mul_div_cancel₀ _ hy
  rw [pd_prod hd hf, pd_scale h hx hv] at he
  change s x ^ 2 * pderiv5 i f x = _
  have hf' : s x * f x = l*v x := mul_div_cancel₀ _ h₀
  linear_combination s x * he - pderiv5 i s x * hf'

theorem potential_eq (h : Patch m U) (hx : x ∈ U) (h₀ : s x ≠ 0)
    (hl : ContDiffOn ℝ ∞ L U) (hr : ContDiffOn ℝ ∞ R U)
    (ha : ContDiffOn ℝ ∞ a U) (hs : ContDiffOn ℝ ∞ s U) (l : ℝ) :
    s x ^ 2 * transportPotential m L R (fun y => l*a y/s y) x =
      l^2 * drift L R a x ^ 2 - l*remainder m L R a s x := by
  have hf : driftFlux m L R (fun y => l*a y/s y) =
      fun y i => l*driftFlux m L R a y i / s y := by
    ext y i
    unfold driftFlux drift
    ring
  have he : s x ^ 2 * div (driftFlux m L R (fun y => l*a y/s y)) x =
      l*(s x * div (driftFlux m L R a) x -
        nativeMetricDensity5 m x * drift L R a x * along L s x) := by
    rw [hf]
    unfold div along
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [quot h hx h₀ hs (cd_driftFlux h hl hr ha i)]
    unfold driftFlux
    ring
  have hk : s x ^ 2 * drift L R (fun y => l*a y/s y) x ^ 2 =
      l^2 * drift L R a x ^ 2 := by
    unfold drift
    field_simp
  have hd := nativeMetricDensity_pos5 (h.hd x hx)
  unfold transportPotential remainder
  rw [mul_sub,hk,← mul_div_assoc,he]
  field_simp

/-- All constants are taken on the closed set, even if s vanishes
there. The lower bound only uses points with nonzero denominator. -/
theorem compact_potential (h : Patch m U) {K : Set Vec5} (hk : IsCompact K)
    (hne : K.Nonempty) (hi : K ⊆ U) (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (ha : ContDiffOn ℝ ∞ a U) (hs : ContDiffOn ℝ ∞ s U)
    (hd : ∀ y ∈ K, 0 < drift L R a y) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K, s x ≠ 0 →
      c*(n:ℝ)^2 ≤ s x ^ 2 * transportPotential m L R (fun y => (n:ℝ)*a y/s y) x := by
  let A := fun y => drift L R a y ^ 2
  have hA : ContDiffOn ℝ ∞ A U := (ha.mul (cd_along h hl hr)).pow 2
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hne (hA.continuousOn.mono hi)
  have hpos : 0 < A z := pow_pos (hd z hz) _
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((cd_remainder h hl hr ha hs).continuousOn.mono hi)
  obtain ⟨n₀,hn⟩ := exists_nat_gt (2*B/A z)
  refine ⟨A z/2,half_pos hpos,n₀,fun n hne x hx h₀ => ?_⟩
  have hu : 2*B/A z ≤ n := hn.le.trans (by exact_mod_cast hne)
  have hb := (div_le_iff₀ hpos).mp hu
  have hr' : remainder m L R a s x ≤ B :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB x hx)
  rw [potential_eq h (hi hx) h₀ hl hr ha hs]
  change A z/2*(n:ℝ)^2 ≤ (n:ℝ)^2 * A x - _
  have hn' : (0:ℝ) ≤ n := by positivity
  linarith only [mul_le_mul_of_nonneg_left (show A z ≤ A x from hmin hx) (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hb hn',mul_le_mul_of_nonneg_left hr' hn']

theorem horizon (h : Patch m U) {K : Set Vec5} (hk : IsCompact K)
    (hne : K.Nonempty) (hi : K ⊆ U) (hl : ContDiffOn ℝ ∞ L U)
    (hs : ContDiffOn ℝ ∞ s U) (hd : ∀ y ∈ K, along L s y = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K, 0 < s x →
      c*(n:ℝ)^2 ≤ s x ^ 2 * transportPotential m L s (Horizon.sigma s n) x := by
  obtain ⟨c,hc,n₀,H⟩ := compact_potential h hk hne hi hl hs
    (contDiffOn_const (c := (1:ℝ))) hs (fun y hy => by simp [drift,hd y hy])
  refine ⟨c,hc,n₀,fun n hn x hx hs' => ?_⟩
  rw [show Horizon.sigma s n = fun y => (n:ℝ)*1/s y by ext; simp [Horizon.sigma]]
  exact H n hn x hx hs'.ne'

theorem regular (h : Patch m U) {K : Set Vec5} (hk : IsCompact K)
    (hne : K.Nonempty) (hi : K ⊆ U) (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (hd : ∀ y ∈ K, 0 < along L R y)
    {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K,
      c*(n:ℝ)^2 ≤ transportPotential m L R (Regular.sigma R β n) x := by
  obtain ⟨c,hc,n₀,H⟩ := compact_potential h hk hne hi hl hr (Regular.cd_sigma hr β 1)
    (contDiffOn_const (c := (1:ℝ))) (fun y hy => mul_pos
      (by unfold Regular.sigma Regular.bump; positivity) (hd y hy))
  refine ⟨c,hc,n₀,fun n hn x hx => ?_⟩
  rw [show Regular.sigma R β n = fun y => (n:ℝ)*Regular.sigma R β 1 y/1 by
    ext; simp [Regular.sigma,mul_assoc]]
  simpa only [one_pow,one_mul] using H n hn x hx one_ne_zero

end Transport

end Multiplier

end TruthMines.Results.MyersPerryRigidity
