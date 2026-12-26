module

public import TruthMines.Results.PositiveTwists.Box
public import TruthMines.Results.PositiveTwists.Interpolate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Displacements with a uniform cutoff and the exact small-prime convention -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

variable {ℓ : Nat.Primes} {R : ℝ} {p : Nat.Primes} {a a' : ℂ × ℂ}

theorem step_bound (p : Nat.Primes) : stepSize p ≤ 40 * pweight p (7/20) := by
  simpa only [stepSize, show (3/8:ℝ)-1/40 = 7/20 by norm_num,
    show ((1/40:ℝ)⁻¹) = 40 by norm_num] using lp_pw p (by norm_num : (0:ℝ)<1/40) (3/8)

/-- The omitted primes are omitted only from the linear correlation.
Their full Euler factors still enter the nonlinear remainder. -/
structure Cutoff (b : ℕ) (ℓ : Nat.Primes) (R : ℝ) where
  primes : Finset Nat.Primes
  large : 7 ≤ b
  pos : 1 ≤ R
  special : ℓ ∈ primes
  small : ∀ p ∉ primes, stepSize p * R ≤ min (width b) (1/10)

theorem cutoff_exists (hb : 7 ≤ b) (ℓ : Nat.Primes) (hr : 1 ≤ R) : Nonempty (Cutoff b ℓ R) := by
  have hp : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  have ht : Tendsto (fun p => pweight p (7/20)) cofinite (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/20)).comp
      (tendsto_natCast_atTop_atTop.comp hp)
  have hu : Tendsto (fun p => 40 * pweight p (7/20) * R) cofinite (𝓝 0) := by
    simpa using (ht.const_mul 40).mul_const R
  have he := eventually_cofinite.mp (hu.eventually_le_const
    (lt_min (width_pos hb) (by norm_num : (0:ℝ)<1/10)))
  refine ⟨insert ℓ he.toFinset, hb, hr, Finset.mem_insert_self _ _, ?_⟩
  intro p hu
  have hm := mt (fun h => Finset.mem_insert_of_mem h) hu
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_not] at hm
  exact (mul_le_mul_of_nonneg_right (step_bound p) (zero_le_one.trans hr)).trans hm

variable (S : Cutoff b ℓ R)

def Cutoff.scale (S : Cutoff b ℓ R) (p : Nat.Primes) := if p ∈ S.primes then 0 else stepSize p

theorem Cutoff.nonneg (p : Nat.Primes) : 0 ≤ S.scale p := by
  unfold scale
  split
  · exact le_rfl
  · exact (step_pos p).le

theorem Cutoff.upper (p : Nat.Primes) : S.scale p ≤ stepSize p := by
  unfold scale
  split
  · exact (step_pos p).le
  · exact le_rfl

theorem Cutoff.reserve (p : Nat.Primes) : S.scale p * R ≤ min (width b) (1/10) := by
  unfold scale
  split
  · rw [zero_mul]
    exact le_min (width_pos S.large).le (by norm_num)
  · exact S.small _ ‹_›

theorem Cutoff.proj (p : Nat.Primes) {z : ℂ} (hz : ‖z‖ ≤ R) :
    S.scale p * z.re ∈ Icc (-width b) (width b) := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg (S.nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hz) (S.nonneg _)).trans
    ((S.reserve _).trans (min_le_left _ _))

def Cutoff.knobs (S : Cutoff b ℓ R) (p : Nat.Primes) (t : Free b) (a : ℂ × ℂ) : Box b :=
  if ha : ‖a‖ ≤ R then
    ((⟨_, S.proj p ((coordinate_one _).trans ha)⟩, ⟨_, S.proj p ((coordinate_two _).trans ha)⟩), t)
  else ((⟨0, abs_le.mp (by rw [abs_zero]; exact (width_pos S.large).le)⟩,
    ⟨0, abs_le.mp (by rw [abs_zero]; exact (width_pos S.large).le)⟩), t)

@[simp] theorem Cutoff.first (p : Nat.Primes) (t : Free b) (ha : ‖a‖ ≤ R) :
    x (S.knobs p t a) = S.scale p * a.1.re := by simp [knobs, ha, x]

@[simp] theorem Cutoff.second (p : Nat.Primes) (t : Free b) (ha : ‖a‖ ≤ R) :
    y (S.knobs p t a) = S.scale p * a.2.re := by simp [knobs, ha, y]

@[simp] theorem Cutoff.middle (p : Nat.Primes) (t : Free b) (a : ℂ × ℂ) :
    mid (S.knobs p t a) = t.val := by unfold knobs; split <;> rfl

theorem Cutoff.disp (p : Nat.Primes) (t u : Free b) (ha : ‖a‖ ≤ R) (ha' : ‖a'‖ ≤ R) :
    |x (S.knobs p t a) - x (S.knobs p u a')| ≤ S.scale p * ‖a-a'‖ ∧
    |y (S.knobs p t a) - y (S.knobs p u a')| ≤ S.scale p * ‖a-a'‖ := by
  rw [S.first p t ha, S.first p u ha', S.second p t ha, S.second p u ha', ← mul_sub,
    ← mul_sub, abs_mul, abs_mul (S.scale p), abs_of_nonneg (S.nonneg _),
    ← Complex.sub_re, ← Complex.sub_re]
  exact ⟨mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (coordinate_one (a-a')))
    (S.nonneg _), mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (coordinate_two (a-a'))) (S.nonneg _)⟩

theorem Cutoff.motion (p : Nat.Primes) (t u : Free b) (ha : ‖a‖ ≤ R) (ha' : ‖a'‖ ≤ R) :
    dist (S.knobs p t a) (S.knobs p u a') ≤ stepSize p * ‖a-a'‖ + dist t u := by
  have h := S.disp p t u ha ha'
  have hh := (max_le h.1 h.2).trans (mul_le_mul_of_nonneg_right (S.upper _) (norm_nonneg _))
  change max (max |x (S.knobs p t a) - x (S.knobs p u a')|
    |y (S.knobs p t a) - y (S.knobs p u a')|)
    |mid (S.knobs p t a) - mid (S.knobs p u a')| ≤ _
  rw [S.middle, S.middle]
  exact max_le (hh.trans (le_add_of_nonneg_right dist_nonneg))
    (le_add_of_nonneg_left (mul_nonneg (step_pos _).le (norm_nonneg _)))

end Local

end TruthMines.Results.PositiveTwists
