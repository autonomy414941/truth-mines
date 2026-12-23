/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Derivatives of all orders with a sign

Tools for smooth functions on `[0,1)` whose derivatives at the left endpoint are all nonnegative.
Functions are only assumed smooth in a neighbourhood of each point of the interval; equations are
only assumed to the right of the origin.
-/

open Set Filter Topology
open scoped Nat

namespace WaveProfile

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_deriv {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv u) x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ u) x := hu.fderiv_right (by simp)
  have h2 : deriv u = fun y => fderiv ℝ u y 1 := by
    ext y; simp
  rw [h2]
  exact h1.clm_apply contDiffAt_const

theorem contDiffAt_iteratedDeriv {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x) (k : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv k u) x := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiffAt_deriv ih

theorem iteratedDeriv_iteratedDeriv (u : ℝ → E) (j k : ℕ) :
    iteratedDeriv j (iteratedDeriv k u) = iteratedDeriv (j + k) u := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

end Smooth


/-- Two smooth functions that agree to the right of a point have the same derivatives there. -/
theorem iteratedDeriv_eq_of_eventuallyEq_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x) (hv : ContDiffAt ℝ (⊤ : ℕ∞) v x)
    (h : ∀ᶠ y in 𝓝[>] x, u y = v y) (k : ℕ) : iteratedDeriv k u x = iteratedDeriv k v x := by
  obtain ⟨z, hz, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hEq : EqOn u v (Ioo x z) := fun y hy => hsub hy
  have hk := hEq.iteratedDeriv_of_isOpen isOpen_Ioo k
  have hu' := (contDiffAt_iteratedDeriv hu k).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi x))
  have hv' := (contDiffAt_iteratedDeriv hv k).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi x))
  refine tendsto_nhds_unique (hu'.congr' ?_) hv'
  filter_upwards [Ioo_mem_nhdsGT hz] with y hy using hk hy

/-- One Taylor step to the right: with factorial derivative bounds, nonnegative derivatives at `y`
give nonnegative derivatives at `y + t` for `t ≤ r / 4`. -/
theorem iteratedDeriv_nonneg_step {A : ℝ → ℝ} {b r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hA : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) A x)
    (hbd : ∀ k, ∀ x ∈ Icc (0 : ℝ) b, |iteratedDeriv k A x| ≤ k ! * (L / r ^ k))
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (hyt : y + t ≤ b) (htr : t ≤ r / 4)
    (h0 : ∀ k, 0 ≤ iteratedDeriv k A y) (k : ℕ) : 0 ≤ iteratedDeriv k A (y + t) := by
  set B : ℝ → ℝ := iteratedDeriv k A with hB
  have hsub : Icc y (y + t) ⊆ Icc 0 b := fun x hx => ⟨hy.trans hx.1, hx.2.trans hyt⟩
  have hud : UniqueDiffOn ℝ (Icc y (y + t)) := uniqueDiffOn_Icc (by linarith)
  have hBs : ∀ x ∈ Icc y (y + t), ContDiffAt ℝ (⊤ : ℕ∞) B x := fun x hx =>
    contDiffAt_iteratedDeriv (hA x (hsub hx)) k
  have hw : ∀ n, ∀ x ∈ Icc y (y + t), iteratedDerivWithin n B (Icc y (y + t)) x
      = iteratedDeriv (n + k) A x := by
    intro n x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv hud
      ((hBs x hx).of_le (by exact_mod_cast le_top)) hx, hB, iteratedDeriv_iteratedDeriv]
  have hyI : y ∈ Icc y (y + t) := ⟨le_rfl, by linarith⟩
  have htI : y + t ∈ Icc y (y + t) := ⟨by linarith, le_rfl⟩
  -- quantitative lower bound
  have key : ∀ n : ℕ, -(L / r ^ k * (k + 1)! * 2 ^ k * (1 / 2 : ℝ) ^ n) ≤ B (y + t) := by
    intro n
    have hT := taylor_mean_remainder_bound (f := B) (a := y) (b := y + t)
      (C := (n + 1 + k)! * (L / r ^ (n + 1 + k))) (x := y + t) (n := n) (by linarith)
      (fun x hx => ((hBs x hx).of_le (by exact_mod_cast le_top)).contDiffWithinAt) htI
      (fun x hx => by
        rw [hw _ x hx, Real.norm_eq_abs]
        exact hbd _ x (hsub hx))
    have hpos : 0 ≤ taylorWithinEval B n (Icc y (y + t)) y (y + t) := by
      rw [taylor_within_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [hw j y hyI, smul_eq_mul]
      have := h0 (j + k)
      have h1 : 0 ≤ y + t - y := by linarith
      positivity
    rw [Real.norm_eq_abs, abs_le] at hT
    have h2 : -((n + 1 + k)! * (L / r ^ (n + 1 + k)) * (y + t - y) ^ (n + 1) / n !) ≤ B (y + t) := by
      linarith [hT.1]
    refine le_trans (neg_le_neg ?_) h2
    -- factorial estimate
    have h3 : ((n + 1 + k)! : ℝ) ≤ 2 ^ (n + (k + 1)) * n ! * (k + 1)! := by
      have e := Nat.add_choose_mul_factorial_mul_factorial n (k + 1)
      have e' : n + 1 + k = n + (k + 1) := by ring
      rw [e', ← e]
      push_cast
      have := Nat.choose_le_two_pow (n + (k + 1)) (k + 1)
      have h' : ((n + (k + 1)).choose (k + 1) : ℝ) ≤ 2 ^ (n + (k + 1)) := by exact_mod_cast this
      gcongr
    have hq : (t / r) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) := by
      have : t / r ≤ 1 / 4 := by
        rw [div_le_iff₀ hr]; linarith
      gcongr
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc (n + 1 + k)! * (L / r ^ (n + 1 + k)) * (y + t - y) ^ (n + 1) / n !
        = (n + 1 + k)! / n ! * (L / r ^ k) * (t / r) ^ (n + 1) := by
          rw [add_sub_cancel_left, pow_add r (n + 1) k, div_pow]
          field_simp
      _ ≤ (2 ^ (n + (k + 1)) * n ! * (k + 1)!) / n ! * (L / r ^ k) * (1 / 4 : ℝ) ^ (n + 1) := by
          have : 0 ≤ L / r ^ k := by positivity
          gcongr
      _ = L / r ^ k * (k + 1)! * 2 ^ k * (1 / 2 : ℝ) ^ n * (1 / 2) := by
          have e5 : (2 : ℝ) ^ (n + (k + 1)) * (1 / 4 : ℝ) ^ (n + 1)
              = 2 ^ k * ((1 / 2 : ℝ) ^ n * (1 / 2)) := by
            rw [show n + (k + 1) = k + (n + 1) by ring, pow_add, mul_assoc, ← mul_pow, ← pow_succ]
            norm_num
          have e6 : (2 : ℝ) ^ (n + (k + 1)) * n ! * (k + 1)! / n !
              = 2 ^ (n + (k + 1)) * (k + 1)! := by
            field_simp
          rw [e6]
          linear_combination ((k + 1)! * (L / r ^ k)) * e5
      _ ≤ L / r ^ k * (k + 1)! * 2 ^ k * (1 / 2 : ℝ) ^ n := by
          have : 0 ≤ L / r ^ k * (k + 1)! * 2 ^ k * (1 / 2 : ℝ) ^ n := by positivity
          linarith
  have hlim : Tendsto (fun n : ℕ => -(L / r ^ k * (k + 1)! * 2 ^ k * (1 / 2 : ℝ) ^ n)) atTop
      (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (L / r ^ k * (k + 1)! * 2 ^ k)
    simpa using this.neg
  exact le_of_tendsto' hlim key

/-- Propagation of nonnegative derivatives along `[0,b]`. -/
theorem iteratedDeriv_nonneg_of_bounds {A : ℝ → ℝ} {b r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hA : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) A x)
    (hbd : ∀ k, ∀ x ∈ Icc (0 : ℝ) b, |iteratedDeriv k A x| ≤ k ! * (L / r ^ k))
    (h0 : ∀ k, 0 ≤ iteratedDeriv k A 0) :
    ∀ x ∈ Icc (0 : ℝ) b, ∀ k, 0 ≤ iteratedDeriv k A x := by
  set s : Set ℝ := {y | ∀ k, 0 ≤ iteratedDeriv k A y} with hs
  suffices Icc 0 b ⊆ s from fun x hx => this hx
  apply IsClosed.Icc_subset_of_forall_exists_gt
  · have : s ∩ Icc 0 b = ⋂ k, (Icc 0 b ∩ (iteratedDeriv k A) ⁻¹' Ici 0) := by
      ext y
      simp only [hs, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici]
      exact ⟨fun h k => ⟨h.2, h.1 k⟩, fun h => ⟨fun k => (h k).2, (h 0).1⟩⟩
    rw [this]
    refine isClosed_iInter fun k => ?_
    refine ContinuousOn.preimage_isClosed_of_isClosed (fun x hx => ?_) isClosed_Icc isClosed_Ici
    exact (contDiffAt_iteratedDeriv (hA x hx) k).continuousAt.continuousWithinAt
  · exact h0
  · rintro y ⟨hys, hy⟩ z hz
    set t := min (r / 4) (min (b - y) (z - y)) with ht
    have htpos : 0 < t := lt_min (by positivity) (lt_min (sub_pos.mpr hy.2) (sub_pos.mpr hz))
    have h1 : t ≤ r / 4 := min_le_left _ _
    have h2 : t ≤ b - y := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : t ≤ z - y := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨y + t, iteratedDeriv_nonneg_step hr hL hA hbd hy.1 htpos (by linarith) h1 hys,
      by linarith, by linarith⟩

/-- The derivatives of `h` at the origin up to order `n` are nonnegative. -/
def JetNonneg (n : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ k ≤ n, 0 ≤ iteratedDeriv k h 0

theorem JetNonneg.mono {n k : ℕ} {h : ℝ → ℝ} (hh : JetNonneg n h) (hk : k ≤ n) :
    JetNonneg k h := fun j hj => hh j (hj.trans hk)

theorem JetNonneg.mul {n : ℕ} {h₁ h₂ : ℝ → ℝ} (h₁a : ContDiffAt ℝ (⊤ : ℕ∞) h₁ 0)
    (h₂a : ContDiffAt ℝ (⊤ : ℕ∞) h₂ 0)
    (h₁n : JetNonneg n h₁) (h₂n : JetNonneg n h₂) : JetNonneg n (fun x => h₁ x * h₂ x) := by
  intro k hk
  have := iteratedDeriv_mul (n := k) (h₁a.of_le (by exact_mod_cast le_top))
    (h₂a.of_le (by exact_mod_cast le_top))
  have h' : (fun x => h₁ x * h₂ x) = h₁ * h₂ := rfl
  rw [h', this]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₁n i (hi'.trans hk)))
    (h₂n (k - i) ((Nat.sub_le _ _).trans hk))

theorem JetNonneg.pow {n : ℕ} {h : ℝ → ℝ} (ha : ContDiffAt ℝ (⊤ : ℕ∞) h 0) (hn : JetNonneg n h) (j : ℕ) :
    JetNonneg n (fun x => h x ^ j) := by
  induction j with
  | zero =>
    intro k _
    simp only [pow_zero]
    rw [iteratedDeriv_const]
    split_ifs <;> norm_num
  | succ j ih =>
    simp only [pow_succ]
    exact JetNonneg.mul (ha.pow j) ha ih hn

/-- Taylor coefficients of `x * h x` at the origin. -/
theorem iteratedDeriv_id_mul_zero {h : ℝ → ℝ} (ha : ContDiffAt ℝ (⊤ : ℕ∞) h 0) (k : ℕ) :
    iteratedDeriv k (fun x => x * h x) 0 = k * iteratedDeriv (k - 1) h 0 := by
  have := iteratedDeriv_mul (n := k) (f := fun x : ℝ => x) (g := h) (x := 0)
    contDiffAt_id (ha.of_le (by exact_mod_cast le_top))
  have h' : (fun x => x * h x) = (fun x : ℝ => x) * h := rfl
  rw [h', this]
  rcases k with _ | k
  · simp
  · rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro b _ hb
      simp [iteratedDeriv_fun_id_zero, hb]
    · intro hb
      simp at hb

end WaveProfile
