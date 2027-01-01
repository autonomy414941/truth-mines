module

public import TruthMines.Results.Zolotarev.Jets
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Uniform derivative bounds for scalar cutoffs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

/-- Scalar transition function obtained by taking successive moving averages. -/
def moving (P : ℝ) (u : ℝ → ℝ) (x : ℝ) := P * ∫ t in x..x + P⁻¹, u t

variable {P : ℝ} {u : ℝ → ℝ}

lemma moving_smooth (P : ℝ) (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (moving P u) ∧
      deriv (moving P u) = fun x => P * ((fun t => u (t+P⁻¹)) - u) x := by
  let v (x : ℝ) := ∫ t in (0:ℝ)..x, u t
  have hd (x : ℝ) : HasDerivAt v (u x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
      (h.continuous.stronglyMeasurableAtFilter _ _) h.continuous.continuousAt
  have he : moving P u = fun x => P * (v (x+P⁻¹) - v x) := by
    funext x
    unfold moving v
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (h.continuous.intervalIntegrable 0 x) (h.continuous.intervalIntegrable _ (x+P⁻¹))]
    ring
  have hv : ContDiff ℝ ∞ v := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt,by rwa [show deriv v = u from funext fun x => (hd x).deriv]⟩
  rw [he]
  refine ⟨by fun_prop,funext fun x => ?_⟩
  simpa [Function.comp_def] using (((hd (x+P⁻¹)).comp x ((hasDerivAt_id' x).add_const P⁻¹)).sub
    (hd x)).const_mul P |>.deriv

lemma moving_const (hP : 0 < P) (x a : ℝ) (h : ∀ t ∈ Set.Icc x (x+P⁻¹), u t = a) :
    moving P u x = a := by
  have hx : x ≤ x + P⁻¹ := by simp [hP.le]
  unfold moving
  rw [intervalIntegral.integral_congr (g := fun _ => a) (by rwa [uIcc_of_le hx]),
    intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left]
  field_simp

lemma moving_unit (hP : 0 < P) (hb : ∀ t, |u t| ≤ 1) (x : ℝ) :
    |moving P u x| ≤ 1 := by
  have hx : x ≤ x + P⁻¹ := by simp [hP.le]
  rw [moving,abs_mul,abs_of_pos hP,← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le hx
    (g := fun _ => 1) (ae_of_all _ fun t _ => by simpa using hb t) intervalIntegrable_const) hP.le).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,mul_one,mul_inv_cancel₀ hP.ne']

lemma scalar_window_aux (hP : 1 ≤ P) (n : ℕ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧
      (∀ j ≤ n, ∀ x, |iteratedDeriv j u x| ≤ (2*P)^j) ∧
      (∀ x, 0 ≤ x → x + n*P⁻¹ ≤ 2 → u x = 1) ∧
      (∀ x, 3 ≤ x → u x = 0) := by
  have hp : 0 < P := zero_lt_one.trans_le hP
  induction n with
  | zero =>
    let b : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
    refine ⟨b,b.contDiff,?_,?_,?_⟩
    · intro j hj x
      simp only [Nat.le_zero.mp hj,iteratedDeriv_zero,pow_zero,abs_of_nonneg b.nonneg]
      exact b.le_one
    · intro x hx ht
      apply b.one_of_mem_closedBall
      simpa [b,abs_of_nonneg hx] using ht
    · intro x hx
      apply b.zero_of_le_dist
      simpa [b,abs_of_nonneg (by linarith : 0 ≤ x)] using hx
  | succ n ih =>
    obtain ⟨u,hu,hb,h₁,h₀⟩ := ih
    obtain ⟨hv,he⟩ := moving_smooth P hu
    refine ⟨moving P u,hv,?_,?_,?_⟩
    · rintro (_|j) hj x
      · simpa using moving_unit hp (fun t => by simpa using hb 0 (Nat.zero_le _) t) x
      have ha : ContDiff ℝ (j:WithTop ℕ∞) (fun t => u (t+P⁻¹)) :=
        (hu.comp (contDiff_id.add contDiff_const)).of_le (by simp)
      have hd : ContDiff ℝ (j:WithTop ℕ∞) u := hu.of_le (by simp)
      rw [iteratedDeriv_succ',he,iteratedDeriv_const_mul (f := ((fun t => u (t+P⁻¹)) - u)) P (ha.sub hd).contDiffAt,
        iteratedDeriv_sub ha.contDiffAt hd.contDiffAt,iteratedDeriv_comp_add_const,abs_mul,
        abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (hb j (by omega) _) (hb j (by omega) _))) hp.le).trans_eq ?_
      ring
    · intro x hx ht
      apply moving_const hp
      intro t ht'
      apply h₁ t (hx.trans ht'.1)
      push_cast at ht
      linarith [ht'.2]
    · intro x hx
      exact moving_const hp _ _ fun t ht => h₀ t (hx.trans ht.1)

end TruthMines.Zolotarev
