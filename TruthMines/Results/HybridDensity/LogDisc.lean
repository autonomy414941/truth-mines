module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Small powers from zero-free discs

Interpolation on a fixed annulus for a logarithm normalized at the centre.
The power used for interpolation can be fixed before choosing the modulus
and the height. Only the outer circle requires a growth estimate.
-/

@[expose] public section

namespace TruthMines.Results.HybridDensity

open Complex Metric Set Topology Filter
open TruthMines.Core.NumberTheory.Analytic DirichletCharacter

private theorem annulus_bound {g : ℂ → ℂ} {c : ℂ} {a b r R A B : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hr : r < b) (hb : b < R)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hin : ∀ z : ℂ, ‖z - c‖ ≤ a → ‖g z‖ ≤ A)
    (hout : ∀ z : ℂ, ‖z - c‖ ≤ b → ‖g z‖ ≤ B)
    {z : ℂ} (hz : ‖z - c‖ ≤ r) (m : ℕ) :
    ‖g z‖ ≤ A * (r / a) ^ m + B * (r / b) ^ m := by
  have hr0 := ha.trans_le har
  have hb0 := hr0.trans hr
  rcases le_total ‖z - c‖ a with h | h
  · apply (hin _ h).trans
    exact (le_mul_of_one_le_right hA (one_le_pow₀ ((one_le_div ha).mpr har))).trans
      (le_add_of_nonneg_right (by positivity))
  let S := {w : ℂ | a ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ b}
  have hc : Continuous (fun w : ℂ => ‖w - c‖) := by fun_prop
  have hS : IsClosed S := (isClosed_le (continuous_const (y := a)) hc).inter
    (isClosed_le hc (continuous_const (y := b)))
  have hbs : Bornology.IsBounded S := (isBounded_closedBall (x := c) (r := b)).subset
    fun _ hw => mem_closedBall_iff_norm.mpr hw.2
  let H := fun w : ℂ => g w / (w - c) ^ m
  have hH : DifferentiableOn ℂ H S := by
    apply DifferentiableOn.div (hg.mono fun w hw => mem_ball_iff_norm.mpr (hw.2.trans_lt hb))
      (by fun_prop)
    exact fun w hw => pow_ne_zero m (norm_pos_iff.mp (ha.trans_le hw.1))
  have hbd (w : ℂ) (hw : w ∈ frontier S) : ‖H w‖ ≤ A / a ^ m + B / b ^ m := by
    have hwS : w ∈ S := hS.frontier_subset hw
    have hedge : ‖w - c‖ = a ∨ ‖w - c‖ = b := by
      by_contra! h
      have hopen : IsOpen {u : ℂ | a < ‖u - c‖ ∧ ‖u - c‖ < b} :=
        (isOpen_lt (continuous_const (y := a)) hc).inter (isOpen_lt hc (continuous_const (y := b)))
      exact hw.2 (mem_interior.mpr ⟨_, fun u hu => ⟨hu.1.le, hu.2.le⟩, hopen,
        hwS.1.lt_of_ne h.1.symm, hwS.2.lt_of_ne h.2⟩)
    simp only [H, norm_div, norm_pow]
    rcases hedge with hw | hw
    · rw [hw]
      exact (div_le_div_of_nonneg_right (hin _ hw.le) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [hw]
      exact (div_le_div_of_nonneg_right (hout _ hw.le) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  have hdc : DiffContOnCl ℂ H S :=
    ⟨hH, by rw [hS.closure_eq]; exact hH.continuousOn⟩
  have hbound := norm_le_of_forall_mem_frontier_norm_le hbs hdc hbd
    (z := z) (subset_closure (show z ∈ S from ⟨h, hz.trans hr.le⟩))
  simp only [H, norm_div, norm_pow] at hbound
  calc
    _ ≤ (A / a ^ m + B / b ^ m) * ‖z - c‖ ^ m :=
      (div_le_iff₀ (pow_pos (ha.trans_le h) m)).mp hbound
    _ ≤ (A / a ^ m + B / b ^ m) * r ^ m := by gcongr
    _ = _ := by rw [div_pow, div_pow]; ring

private theorem normalizedLog {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ w ∈ ball c R, f w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧ g c = 0 ∧
      ∀ w ∈ ball c R, f w = f c * exp (g w) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hg0, hg⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨g, fun w hw => (hg w hw).differentiableAt.differentiableWithinAt, hg0, ?_⟩
  intro w hw
  have haux (u : ℂ) (hu : u ∈ ball c R) : HasDerivAt (fun v => f v * exp (-g v)) 0 u := by
    convert (hf.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.mul (hg u hu).neg.cexp using 1
    rw [logDeriv_apply]
    field_simp [hne u hu]
    ring
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun u hu => (haux u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (haux u hu).deriv) hw (mem_ball_self hR)
  simp only [hg0, neg_zero, exp_zero, mul_one] at he
  rw [← he, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

private theorem logBound {f g : ℂ → ℂ} {c : ℂ} {a R M : ℝ}
    (ha : 0 < a) (haR : a < R) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball c R)) (hg0 : g c = 0)
    (he : ∀ w ∈ ball c R, f w = f c * exp (g w)) (hc : f c ≠ 0)
    (h : ∀ w ∈ ball c R, ‖f w‖ ≤ ‖f c‖ * Real.exp M)
    (w : ℂ) (hw : ‖w - c‖ ≤ a) :
    ‖g w‖ ≤ 2 * M * a / (R - a) := by
  have hmap : MapsTo (fun u => c + u) (ball 0 R) (ball c R) := by
    intro u hu
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp hu
  have hre (u : ℂ) (hu : u ∈ ball c R) : (g u).re ≤ M := by
    have hu' := h u hu
    rw [he u hu, norm_mul, norm_exp] at hu'
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left hu' (norm_pos_iff.mpr hc))
  have hb := borelCaratheodory_zero (f := fun u => g (c + u)) hM
    (hg.comp (by fun_prop) hmap) (fun u hu => hre _ (hmap hu)) (ha.trans haR)
    (mem_ball_zero_iff.mpr (hw.trans_lt haR)) (by simpa using hg0)
  simp only [add_sub_cancel] at hb
  refine hb.trans ?_
  gcongr

/-- Two growth bounds relative to the value at the centre imply an arbitrarily
small power bound in both directions on every fixed smaller disc. -/
theorem subpower_comparison {r A ε : ℝ} (hr : 1 ≤ r) (hr' : r < 3 / 2)
    (hA : 1 < A) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : ℂ → ℂ) (c : ℂ) (Z : ℝ), 1 < Z →
      DifferentiableOn ℂ f (ball c (3 / 2)) →
      (∀ w ∈ ball c (3 / 2), f w ≠ 0) →
      (∀ w ∈ ball c (1 / 2), ‖f w‖ ≤ ‖f c‖ * A) →
      (∀ w ∈ ball c (3 / 2), ‖f w‖ ≤ ‖f c‖ * Z) →
      ∀ z : ℂ, ‖z - c‖ ≤ r →
        ‖f z‖ ≤ ‖f c‖ * (D * Z ^ ε) ∧ ‖f c‖ ≤ ‖f z‖ * (D * Z ^ ε) := by
  obtain ⟨b, hrb, hb⟩ := exists_between hr'
  have hb0 : 0 < b := by linarith
  have hdiff : 0 < 3 / 2 - b := sub_pos.mpr hb
  let C := 2 * b / (3 / 2 - b)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) ((div_lt_one hb0).mpr hrb)
  let A' := 2 * Real.log A * (1 / 4) / (1 / 2 - 1 / 4)
  have hA' : 0 < A' := by
    have := Real.log_pos hA
    unfold A'
    positivity
  refine ⟨Real.exp (A' * (r / (1 / 4)) ^ m), Real.exp_pos _, ?_⟩
  intro f c Z hZ hf hne hin hout z hz
  have hZ' := Real.log_pos hZ
  have hsmall := ball_subset_ball (x := c) (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num)
  have hc := hne c (mem_ball_self (by norm_num))
  obtain ⟨g, hg, hg0, he⟩ := normalizedLog (by norm_num) hf hne
  have hgi := logBound (a := 1 / 4) (by norm_num) (by norm_num : (1:ℝ)/4 < 1/2)
    (Real.log_pos hA) (hg.mono hsmall) hg0 (f := f) (fun w hw => he w (hsmall hw)) hc
    (by rwa [Real.exp_log (by linarith : 0 < A)])
  have hgo := logBound hb0 hb (Real.log_pos hZ) hg hg0 he hc
    (by rwa [Real.exp_log (by linarith : 0 < Z)])
  have hgz := annulus_bound (by norm_num) (by linarith) hrb hb hg hA'.le
    (by positivity) hgi hgo hz m

  have hgz' : ‖g z‖ ≤ A' * (r / (1/4)) ^ m + Real.log Z * ε := by
    refine hgz.trans (add_le_add le_rfl ?_)
    calc
      _ = Real.log Z * ((r / b) ^ m * C) := by unfold C; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hC).mp hm).le hZ'.le
  rw [he z (mem_ball_iff_norm.mpr (hz.trans_lt hr')), norm_mul, norm_exp,
    Real.rpow_def_of_pos (by linarith : 0 < Z), ← Real.exp_add]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((re_le_norm _).trans hgz')) (norm_nonneg _)
  · rw [mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_right (norm_nonneg _)
    rw [Real.one_le_exp_iff]
    linarith [(abs_le.mp (abs_re_le_norm (g z))).1]

/-- Two growth bounds relative to the value at the centre imply an arbitrarily
small power of the outer growth bound on every fixed smaller disc. -/
theorem subpower_of_disc {r A ε : ℝ} (hr : 1 ≤ r) (hr' : r < 3 / 2)
    (hA : 1 < A) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : ℂ → ℂ) (c : ℂ) (Z : ℝ), 1 < Z →
      DifferentiableOn ℂ f (ball c (3 / 2)) →
      (∀ w ∈ ball c (3 / 2), f w ≠ 0) →
      (∀ w ∈ ball c (1 / 2), ‖f w‖ ≤ ‖f c‖ * A) →
      (∀ w ∈ ball c (3 / 2), ‖f w‖ ≤ ‖f c‖ * Z) →
      ∀ z : ℂ, ‖z - c‖ ≤ r → ‖f z‖ ≤ ‖f c‖ * (D * Z ^ ε) := by
  obtain ⟨D,hD,H⟩ := subpower_comparison hr hr' hA hε
  exact ⟨D,hD, fun f c Z hZ hf hn hi ho z hz => (H f c Z hZ hf hn hi ho z hz).1⟩

end TruthMines.Results.HybridDensity
