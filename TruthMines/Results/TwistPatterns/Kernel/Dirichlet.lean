-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/KernelChars.lean. Reproved with a single pole-free logarithmic derivative from Core.
module

public import TruthMines.Results.TwistPatterns.Characters
public import TruthMines.Results.TwistPatterns.Kernel.Cauchy
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.LogDerivBound

@[expose] public section
noncomputable section

open Complex Filter Set Topology Metric LSeries ArithmeticFunction DirichletCharacter
open scoped ComplexConjugate LSeries.notation

namespace TruthMines.Results.TwistPatterns.Reflection

open TruthMines.Results.HybridDensity TruthMines.Core.NumberTheory.Analytic
open scoped Classical

/-- Removing the pole before subtracting the higher prime powers handles
the diagonal and off-diagonal kernels with the very same formula. -/
def Hdir (i j : Twist) (u : ℂ) : ℂ :=
  -logDeriv (poleFreeLFunction (psiC i j)) u - PpG (fun n => psiC i j n) u

lemma Hdir_eq [DecidableEq Twist] (i j : Twist) (u : ℂ) (hu : 1 < u.re) :
    Hdir i j u = (∑' p : Nat.Primes, charsP.val i p * conj (charsP.val j p) *
      (Real.log p : ℂ) * (p : ℂ) ^ (-u)) - if i = j then 1 / (u - 1) else 0 := by
  have h := lseries_twist_eq (psiC i j) hu
  have h2 := split_gen (a := fun n => psiC i j n) (fun p k => by simp only [Nat.cast_pow, map_pow])
    (fun p => psiC_norm i j p) hu
  rw [h2, psiC_eq_one] at h
  have e : ∀ p : Nat.Primes, psiC i j (p : ℕ) = charsP.val i p * conj (charsP.val j p) :=
    fun p => psiC_apply i j p
  simp_rw [e] at h
  unfold Hdir
  by_cases he : i = j <;> simp only [he, ite_true, ite_false, one_mul, zero_mul] at * <;>
    linear_combination -h

lemma Hdir_diff (i j : Twist) : DifferentiableOn ℂ (Hdir i j) {u | 1 / 2 < u.re} := by
  have h := (differentiable_poleFreeLFunction (psiC i j)).differentiableOn (s := {s | 1 / 2 < s.re})
  exact ((h.deriv (isOpen_lt continuous_const continuous_re)).div h fun s hs =>
    poleFreeLFunction_ne_zero _ hs).neg.sub (PpG_diff (a := fun n => psiC i j n)
      (fun p => psiC_norm i j p))

lemma Hdir_bound {y : ℝ} (hy : 1 / 2 < y) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ i j (w : ℂ), y ≤ w.re →
    ‖Hdir i j w‖ ≤ A * Real.log (charsP.q i * charsP.q j * (2 + |w.im|)) + B := by
  let A := 60 / (y - 1 / 2) ^ 2
  let V := ∑' n, ‖term (fun n => (Λ n : ℂ)) 2 n‖
  let U := ∑' x, ppB 2 y x
  have hA : 0 ≤ A := by unfold A; positivity
  have hV : 0 ≤ V := tsum_nonneg fun _ => norm_nonneg _
  have hU : 0 ≤ U := tsum_nonneg (ppB_nonneg 2 _)
  refine ⟨A, A + V + 1 + U, hA, by linarith, ?_⟩
  intro i j w hw
  have hqq : (1 : ℝ) ≤ charsP.q i * charsP.q j :=
    one_le_mul_of_one_le_of_one_le (charsP.q_ge i) (charsP.q_ge j)
  have hlog := Real.log_nonneg (show 1 ≤ charsP.q i * charsP.q j * (2 + |w.im|) from
    one_le_mul_of_one_le_of_one_le hqq (by linarith [abs_nonneg w.im]))
  rw [show ∀ a : ℝ, a + (A + V + 1 + U) = (a + (A + V + 1)) + U from fun _ => by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (PpG_norm (a := fun n => psiC i j n)
    (fun p => psiC_norm i j p) hy hw))
  rw [norm_neg]
  rcases le_total w.re 2 with h2 | h2
  · have h := norm_logDeriv_poleFreeLFunction_le (psiC i j)
      (show 0 < y - 1 / 2 by linarith) (by linarith : 1 / 2 + (y - 1 / 2) ≤ w.re) h2
    rw [Nat.cast_mul, show ((i.q : ℝ) * j.q) = charsP.q i * charsP.q j from rfl, ← div_mul_eq_mul_div, show |w.im| + 2 = 2 + |w.im| by ring,
      add_assoc, ← Real.log_mul (by linarith : 0 < charsP.q i * charsP.q j).ne'
        (by positivity : 0 < 2 + |w.im|).ne'] at h
    unfold A
    linarith
  · have h := LS_le_two (a := fun n => psiC i j n) (psiC_norm i j) h2
    rw [lseries_twist_eq (psiC i j) (by linarith : 1 < w.re)] at h
    have h1 : 1 ≤ ‖w - 1‖ := by
      refine le_trans ?_ (abs_re_le_norm (w - 1))
      rw [sub_re, one_re]
      exact le_trans (by linarith) (le_abs_self _)
    have hP : ‖(if psiC i j = 1 then (1 : ℂ) else 0) * (1 / (w - 1))‖ ≤ 1 := by
      split_ifs
      · rw [one_mul, norm_div, norm_one, div_le_one (by linarith)]
        exact h1
      · simp
    have he := (norm_sub_le _ _).trans (add_le_add h hP)
    rw [add_sub_cancel_right, norm_neg] at he
    linarith [mul_nonneg hA hlog]

theorem kernel_dir [DecidableEq Twist] {σ₀ : ℝ} (hσ : 1 / 2 < σ₀) :
    ∃ CH, 0 ≤ CH ∧ Nonempty (Kernel charsP σ₀ CH) := by
  set ρ := (σ₀ - 1 / 2) / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hσ₁ : 1 / 2 < σ₀ - ρ := by rw [hρdef]; linarith
  obtain ⟨A, B, hA, hB, hd⟩ := Hdir_bound hσ₁
  refine ⟨_, cl_nonneg hρ hA hB, ⟨{
    H := Hdir
    sum_eq := Hdir_eq
    holo := Hdir_diff
    H_bar := fun i j u hu => H_bar_of charsP Hdir Hdir_eq Hdir_diff i j hu
    bound := fun i j u hu => cauchy_log hρ hσ₁ (Hdir_diff i j) hA hB
      (one_le_mul_of_one_le_of_one_le (charsP.q_ge i) (charsP.q_ge j)) (hd i j)
      (by linarith) }⟩⟩

end TruthMines.Results.TwistPatterns.Reflection
