module

public import TruthMines.OddTrace.Field
public import Mathlib.Analysis.Real.Sqrt

/-!
# The two real places

Over the distinguished embedding the diagonal has two positive
entries and one negative entry. At the conjugate place all three
entries are negative. The norm-five multiplier is totally positive.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

def realPlace (r : ℝ) (hr : r^2 = 5) : E ℚ →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨r,by simp [Algebra.smul_def,← sq,hr]⟩

theorem realPlace_apply {r : ℝ} (hr : r^2 = 5) (x : E ℚ) :
    realPlace r hr x = (x.re : ℝ) + x.im * r := by
  change x.re • (1 : ℝ) + x.im • r = _
  simp [Algebra.smul_def]

def diagonal (N : ℕ) : Fin 3 → E ℚ :=
  ![⟨0,c N ℚ⟩,⟨1/2,1/2⟩,-((N : ℚ) • beta N ℚ)]

theorem as_diagonal (N : ℕ) (v : Three ℚ) :
    ternary N v = ∑ i, diagonal N i * (v i)^2 := by
  simp [ternary,diagonal,Fin.sum_univ_three,sub_eq_add_neg]

theorem beta_positive {N : ℕ} (h : 0 < N) {r : ℝ} (hr : r^2 = 5) :
    0 < realPlace r hr (beta N ℚ) := by
  have hl : (0 : ℝ) < L N := by exact_mod_cast L_pos h
  have hd : (0 : ℝ) < Δ N := by exact_mod_cast Δ_pos h
  have he : (L N : ℝ)^2 - (((H N : ℝ) - K N)*r)^2 = 4 * (Δ N : ℝ) := by
    rw [mul_pow,hr,other_norm,L]
    push_cast
    ring
  have hg : (0 : ℝ) < L N + ((H N : ℝ) - K N)*r := by
    by_contra! e
    have ht : (L N : ℝ) ≤ -(((H N : ℝ) - K N)*r) := by linarith only [e]
    have hb := pow_le_pow_left₀ hl.le ht 2
    rw [neg_sq] at hb
    linarith only [he,hd,hb]
  rw [realPlace_apply,beta]
  simp only
  push_cast
  field_simp
  linarith only [hg]

theorem multiplier_real {r : ℝ} (hr : r^2 = 5) :
    0 < realPlace r hr (multiplier ℚ) := by
  rw [realPlace_apply,multiplier]
  simp only
  push_cast
  nlinarith [sq_nonneg (r-1)]

theorem coeffs {N : ℕ} (h : 0 < N) {r : ℝ} (hr : r^2 = 5) :
    realPlace r hr (diagonal N 0) = c N ℝ * r ∧
    realPlace r hr (diagonal N 1) = (1+r)/2 ∧
    realPlace r hr (diagonal N 2) < 0 := by
  constructor
  · simp [realPlace_apply,diagonal,c]
  constructor
  · simp [realPlace_apply,diagonal]
    ring
  · change realPlace r hr (-((N : ℚ) • beta N ℚ)) < 0
    rw [map_neg,Algebra.smul_def,map_mul,AlgHom.commutes]
    simpa using neg_lt_zero.mpr (mul_pos (show (0 : ℝ) < N by exact_mod_cast h)
      (beta_positive h hr))

def signatures (N : ℕ) : Prop :=
  ∃ (v w : E ℚ →ₐ[ℚ] ℝ), v ≠ w ∧
    0 < v (diagonal N 0) ∧ 0 < v (diagonal N 1) ∧ v (diagonal N 2) < 0 ∧
      (∀ i, w (diagonal N i) < 0) ∧ 0 < v (multiplier ℚ) ∧ 0 < w (multiplier ℚ)

theorem signatures_of_pos {N : ℕ} (h : 0 < N) : signatures N := by
  let r := Real.sqrt 5
  have hr : r^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 1 < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg 5]
  have hr' : (-r)^2 = 5 := by rw [neg_sq,hr]
  obtain ⟨e,f,g⟩ := coeffs h hr
  obtain ⟨e',f',g'⟩ := coeffs h hr'
  have hc : 0 < c N ℝ := by
    have hl : (0 : ℝ) < L N := by exact_mod_cast L_pos h
    have hk : (0 : ℝ) < K N := by exact_mod_cast K_pos h
    unfold c
    positivity
  refine ⟨realPlace r hr,realPlace (-r) hr',?_,?_,?_,g,?_,multiplier_real hr,multiplier_real hr'⟩
  · intro eq
    rw [eq,e'] at e
    nlinarith
  · rw [e]; positivity
  · rw [f]; linarith
  · intro i
    fin_cases i
    · change realPlace (-r) hr' (diagonal N 0) < 0
      rw [e']; exact mul_neg_of_pos_of_neg hc (by linarith)
    · change realPlace (-r) hr' (diagonal N 1) < 0
      rw [f']; linarith
    · exact g'

end

end TruthMines.OddTrace
