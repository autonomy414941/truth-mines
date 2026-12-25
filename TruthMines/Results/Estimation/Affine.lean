module

public import TruthMines.Results.Estimation.BoundedLines
public import TruthMines.Results.Estimation.Multiplication
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Affineness from an affine squared gradient

A nonnegative affine function is constant. Thus every directional
derivative is bounded. Eventual vanishing of the higher derivatives
then shows that the original function is affine along every line. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

theorem line_derivative (f : Smooth V) (x v : Space V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f.val (x + s • v)) ((D v f).val (x + t • v)) t := by
  have hh := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at hh
  exact (smoothDiff f _).hasFDerivAt.comp_hasDerivAt t hh

private theorem straight (f : Smooth V) (v : Space V)
    (hb : ∃ c : ℝ, ∀ x, |(D v f).val x| ≤ c) (hk : ∃ k : ℕ, (D v ^ k) f = 0) :
    f.val v = f.val 0 + (D v f).val 0 := by
  obtain ⟨k, hk⟩ := hk
  let g (n : ℕ) (s : ℝ) := ((D v ^ (n + 1)) f).val (0 + s • v)
  have hg (n : ℕ) (s : ℝ) : HasDerivAt (g n) (g (n + 1) s) s := by
    unfold g
    rw [pow_succ' (D v) (n + 1), End.mul_apply]
    exact line_derivative _ _ _ _
  have hn : ∀ s, g k s = g k 0 := by simp [g, pow_succ', hk]
  obtain ⟨c, hc⟩ := hb
  have h0 (s : ℝ) : |g 0 s| ≤ c := by simpa [g] using hc (s • v)
  have he := bounded_derivatives g hg h0 k hn
  have hh (t : ℝ) : HasDerivAt (g 0) 0 t := by rw [← he t]; exact hg _ _
  have ha (t : ℝ) : (D v f).val (0 + t • v) = (D v f).val 0 := by
    simpa [g] using is_const_of_deriv_eq_zero
      (fun a => (hh a).differentiableAt) (fun a => (hh a).deriv) t 0
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => f.val (0 + s • v)) ((D v f).val 0) t :=
    ha t ▸ line_derivative f 0 v t
  simpa using line_formula hl 1

variable [DecidableEq V]

private theorem gradient_constant {f : Smooth V} (h : IsAffine (gamma f f)) :
    ∃ c : ℝ, ∀ x, (gamma f f).val x = c := by
  obtain ⟨u, c, hu⟩ := h
  have hz : u = 0 := by
    by_contra hn
    have hp : 0 < ⟪u, u⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
    have hh := gamma_nonneg f (((-c - 1) / ⟪u, u⟫) • u)
    rw [hu, real_inner_smul_right, div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  exact ⟨c, by intro x; simp [hu, hz]⟩

theorem affine_of_gradient (f : Smooth V) (hk : ∀ v, ∃ k : ℕ, (D v ^ k) f = 0)
    (h : IsAffine (gamma f f)) : IsAffine f := by
  obtain ⟨c, hc⟩ := gradient_constant h
  have hb (v : Space V) : ∃ d : ℝ, ∀ x, |(D v f).val x| ≤ d := by
    refine ⟨(∑ i, v i ^ 2) * c + 1, ?_⟩
    intro x
    have hg : (∑ i, (D (unitVec i) f).val x ^ 2) = c := by
      simpa [gamma, eval_sum, pow_two] using hc x
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => v i)
      (fun i => (D (unitVec i) f).val x)
    rw [hg, ← expand_D] at hh
    nlinarith [sq_abs ((D v f).val x)]
  let u : Space V := WithLp.toLp 2 (fun i => (D (unitVec i) f).val 0)
  refine ⟨u, f.val 0, ?_⟩
  intro v
  rw [straight f v (hb v) (hk v), expand_D, PiLp.inner_apply, add_comm]
  simp [u]

end TruthMines.Results.Estimation
