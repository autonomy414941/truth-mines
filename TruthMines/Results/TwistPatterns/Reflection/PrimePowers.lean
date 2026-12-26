-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/UBound.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.PowerDifferences

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma CU_nonneg : 0 ≤ A.CU := by
  unfold CU Wsum Vsum
  have := A.P.CL_ge
  have h1 : 0 ≤ ∑' p, A.w p := tsum_nonneg A.w_nonneg
  have h2 : 0 ≤ ∑' k, A.v k := tsum_nonneg A.v_nonneg
  positivity

lemma U_bound {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.U T i z‖ ≤ A.CU := by
  have h := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT i hz)
  unfold U CU Wsum Vsum
  exact h.2.2

lemma U_sub_bound {T T' : Nat.Primes → ℝ} (hT : A.Admissible T) (hT' : A.Admissible T') {lam : ℝ}
    (hl : ∀ p, |T p - T' p| ≤ lam * A.τ p) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.U T i z - A.U T' i z‖ ≤ lam * A.CU := by
  have h1 := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT i hz)
  have h2 := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT' i hz)
  have h3 := summable_tsum_tsum_le (f := fun p k => A.Uterm T i z p k - A.Uterm T' i z p k)
    A.w_summable A.v_summable (fun p k => by
      have := A.Uterm_sub_bound hT hT' hl i hz p k
      rw [show lam * (4 * (1 + A.P.CL) * A.w p * A.v k) = lam * (4 * (1 + A.P.CL)) * A.w p * A.v k
        by ring] at this
      exact this)
  unfold U
  rw [← h1.2.1.tsum_sub h2.2.1]
  simp_rw [← (h1.1 _).tsum_sub (h2.1 _)]
  refine h3.2.2.trans (le_of_eq ?_)
  unfold CU Wsum Vsum
  ring

lemma Uterm_differentiable (T : Nat.Primes → ℝ) (i : ι) (p : Nat.Primes) (k : ℕ) :
    Differentiable ℂ (fun z => A.Uterm T i z p k) := by
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  unfold Uterm
  intro z
  apply DifferentiableAt.div_const
  apply DifferentiableAt.mul (differentiableAt_const _)
  apply DifferentiableAt.const_cpow (by fun_prop) (Or.inl hp)

lemma U_differentiableOn {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) :
    DifferentiableOn ℂ (A.U T i) {z | A.lo < z.re} := by
  have hO : IsOpen {z : ℂ | A.lo < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hin : ∀ p, DifferentiableOn ℂ (fun z => ∑' k, A.Uterm T i z p k) {z | A.lo < z.re} := by
    intro p
    exact differentiableOn_tsum_of_summable_norm (A.v_summable.mul_left (4 * (1 + A.P.CL) * A.w p))
      (fun k => (A.Uterm_differentiable T i p k).differentiableOn) hO
      (fun k z hz => A.Uterm_bound hT i (le_of_lt hz) p k)
  have hb : ∀ p z, z ∈ {z : ℂ | A.lo < z.re} →
      ‖∑' k, A.Uterm T i z p k‖ ≤ 4 * (1 + A.P.CL) * A.w p * A.Vsum := by
    intro p z hz
    have hs : Summable (fun k => ‖A.Uterm T i z p k‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (A.Uterm_bound hT i (le_of_lt hz) p)
        (A.v_summable.mul_left _)
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    unfold Vsum
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (A.Uterm_bound hT i (le_of_lt hz) p) hs (A.v_summable.mul_left _)
  exact differentiableOn_tsum_of_summable_norm
    ((A.w_summable.mul_left (4 * (1 + A.P.CL))).mul_right A.Vsum) hin hO hb

def Lz (i : ι) (y : ℝ) : ℝ := Real.log (A.X.q i * (2 + |y|))

lemma Lz_nonneg (i : ι) (y : ℝ) : 0 ≤ A.Lz i y := by
  have := A.X.q_ge i
  have := abs_nonneg y
  exact Real.log_nonneg (by nlinarith)

lemma Lz_le (i : ι) (y : ℝ) : A.Lz i y ≤ A.Γ.ℓ i y := A.Γ.ℓ_log i y

lemma re_sub_ge {z : ℂ} (hz : A.lo ≤ z.re) (t : ℝ) :
    3 / 4 - A.P.θ ≤ (1 + z - pt A.P.θ t).re := by
  have := A.P.θ_lt
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, pt_re]
  unfold lo at hz
  linarith

lemma re_add_ge {z : ℂ} (hz : A.lo ≤ z.re) (t : ℝ) :
    3 / 4 - A.P.θ ≤ (1 + z + pt A.P.θ t).re := by
  have := A.P.θ_lt
  have := A.P.θ_pos
  simp only [Complex.add_re, Complex.one_re, pt_re]
  unfold lo at hz
  linarith

lemma half_lt_of_ge {u : ℂ} (hu : 3 / 4 - A.P.θ ≤ u.re) : 1 / 2 < u.re := by
  have := A.P.θ_lt
  linarith

lemma H_sub_le (i ν : ι) {z : ℂ} (hz : A.lo ≤ z.re) (t : ℝ) :
    ‖A.K.H i ν (1 + z - pt A.P.θ t)‖ + ‖deriv (A.K.H i ν) (1 + z - pt A.P.θ t)‖ ≤
      A.CH * (A.Lz i z.im + A.Γ.ℓ ν t) := by
  refine (A.K.bound i ν _ (A.re_sub_ge hz t)).trans ?_
  apply mul_le_mul_of_nonneg_left _ A.CH_nonneg
  have him : (1 + z - pt A.P.θ t).im = z.im - t := by simp
  rw [him]
  refine (log_mul_two_add_le (A.X.q_ge i) (A.X.q_ge ν) z.im t).trans ?_
  have := A.Γ.ℓ_log ν t
  unfold Lz
  linarith

lemma H_add_le (i ν : ι) {z : ℂ} (hz : A.lo ≤ z.re) (t : ℝ) :
    ‖A.K.H i ν (1 + z + pt A.P.θ t)‖ + ‖deriv (A.K.H i ν) (1 + z + pt A.P.θ t)‖ ≤
      A.CH * (A.Lz i z.im + A.Γ.ℓ ν t) := by
  refine (A.K.bound i ν _ (A.re_add_ge hz t)).trans ?_
  apply mul_le_mul_of_nonneg_left _ A.CH_nonneg
  have him : (1 + z + pt A.P.θ t).im = z.im + t := by simp
  rw [him]
  refine (log_mul_two_add_add_le (A.X.q_ge i) (A.X.q_ge ν) z.im t).trans ?_
  have := A.Γ.ℓ_log ν t
  unfold Lz
  linarith

lemma EL_le (ν : ι) (t L : ℝ) (hL : 0 ≤ L) :
    A.Γ.E ν t * (L + A.Γ.ℓ ν t) ≤ (L + 1) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have h1 := A.Γ.ℓ_one ν t
  have h0 := A.Γ.E_nonneg ν t
  have h2 := A.Γ.Eℓ_le_sq ν t
  have h3 := A.Γ.E_le_sq ν t
  nlinarith [mul_le_mul_of_nonneg_left h3 hL]

lemma EℓL_le (ν : ι) (t L : ℝ) (hL : 0 ≤ L) :
    A.Γ.E ν t * A.Γ.ℓ ν t * (L + A.Γ.ℓ ν t) ≤ (L + 1) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have h1 := A.Γ.ℓ_one ν t
  have h0 := A.Γ.E_nonneg ν t
  have h2 := A.Γ.Eℓ_le_sq ν t
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]


end Data
end TruthMines.Results.TwistPatterns.Reflection
