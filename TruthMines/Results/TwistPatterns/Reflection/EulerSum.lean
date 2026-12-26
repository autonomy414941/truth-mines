-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Identity.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Jump

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

lemma summable_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => Real.log p * (p : ℝ) ^ (-σ)) := by
  set ε := (σ - 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hs : Summable (fun p : Nat.Primes => 1 / ε * (p : ℝ) ^ (ε - σ)) :=
    (Nat.Primes.summable_rpow.mpr (by rw [hε]; linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
  · exact mul_nonneg (Real.log_nonneg (by linarith [Data.prime_two_le p]))
      (Real.rpow_nonneg (Data.prime_pos p).le _)
  · have hp := Data.prime_pos p
    have h1 := Real.log_le_rpow_div hp.le hε0
    calc Real.log p * (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ ε / ε * (p : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)
      _ = 1 / ε * (p : ℝ) ^ (ε - σ) := by
          rw [sub_eq_add_neg, Real.rpow_add hp]; ring

lemma prime_ne_zero (p : Nat.Primes) : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero

lemma ofReal_log_div_sqrt (p : Nat.Primes) :
    ((Real.log p / Real.sqrt p : ℝ) : ℂ) = (Real.log p : ℂ) * (p : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hp := Data.prime_pos p
  rw [Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le, Complex.cpow_neg,
    Complex.ofReal_natCast, div_eq_mul_inv]
  push_cast
  ring_nf

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def apk (i ν : ι) (u : ℂ) (p : Nat.Primes) : ℂ :=
  A.X.val i p * conj (A.X.val ν p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)

lemma apk_norm (i ν : ι) (u : ℂ) (p : Nat.Primes) :
    ‖A.apk i ν u p‖ ≤ Real.log p * (p : ℝ) ^ (-u.re) := by
  unfold apk
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_prime_cpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [prime_two_le p])), Complex.neg_re]
  have h1 := A.X.val_norm i p
  have h2 := A.X.val_norm ν p
  have h3 : 0 ≤ Real.log p * (p : ℝ) ^ (-u.re) :=
    mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p]))
      (Real.rpow_nonneg (prime_pos p).le _)
  calc ‖A.X.val i p‖ * ‖A.X.val ν p‖ * Real.log p * (p : ℝ) ^ (-u.re)
      = ‖A.X.val i p‖ * ‖A.X.val ν p‖ * (Real.log p * (p : ℝ) ^ (-u.re)) := by ring
    _ ≤ 1 * 1 * (Real.log p * (p : ℝ) ^ (-u.re)) := by gcongr
    _ = _ := by ring

lemma apk_summable (i ν : ι) {u : ℂ} (hu : 1 < u.re) : Summable (A.apk i ν u) :=
  Summable.of_norm_bounded (summable_log_rpow hu) (A.apk_norm i ν u)

lemma apk_tsum (i ν : ι) {u : ℂ} (hu : 1 < u.re) :
    ∑' p, A.apk i ν u p = A.K.H i ν u + if i = ν then 1 / (u - 1) else 0 := by
  rw [A.K.sum_eq i ν u hu]
  unfold apk
  ring

lemma logLocal_succ (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    A.logLocal T i (1 / 2 + z) p (k + 1) = A.Uterm T i z p k := by
  unfold logLocal Uterm
  push_cast
  ring_nf

lemma logLocal_zero {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) (s : ℂ) (p : Nat.Primes) :
    A.logLocal T i s p 0 = (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-s)) := by
  unfold logLocal
  rw [A.S.s_low p 1 (T p) le_rfl (by norm_num) (hT p).2]
  push_cast
  ring_nf

lemma first_norm {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) (s : ℂ) (p : Nat.Primes) :
    ‖(T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-s))‖ ≤
      Real.log p * (p : ℝ) ^ (-(s.re + 1 / 2 - A.P.θ)) := by
  have hp := prime_pos p
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prime_cpow, Complex.neg_re]
  have h1 := (hT p).1
  have h2 := A.X.val_norm i p
  have h3 : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg hp.le _
  have h4 := A.τ_nonneg p
  calc |T p| * (‖A.X.val i p‖ * (p : ℝ) ^ (-s.re)) ≤ A.τ p * (1 * (p : ℝ) ^ (-s.re)) := by
        gcongr
    _ = _ := by
        unfold τ
        rw [one_mul, mul_assoc, ← Real.rpow_add hp]
        ring_nf

lemma first_summable {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {s : ℂ}
    (hs : 1 / 2 + A.P.θ < s.re) :
    Summable (fun p : Nat.Primes => (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-s))) :=
  Summable.of_norm_bounded (summable_log_rpow (by linarith)) (A.first_norm hT i s)

lemma logF_split {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {z : ℂ}
    (hz : A.P.θ < z.re) :
    A.LogF T i (1 / 2 + z) =
      ∑' p, (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) + A.U T i z := by
  have hlo : A.lo ≤ z.re := by
    have := A.rc_pos
    rw [A.lo_eq]; linarith [A.P.θ_pos]
  have h := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT i hlo)
  have hk : ∀ p, ∑' k, A.logLocal T i (1 / 2 + z) p k =
      (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) + ∑' k, A.Uterm T i z p k := by
    intro p
    have hs : Summable (A.logLocal T i (1 / 2 + z) p) := by
      rw [← summable_nat_add_iff 1]
      simp_rw [A.logLocal_succ]
      exact h.1 p
    rw [hs.tsum_eq_zero_add, A.logLocal_zero hT]
    simp_rw [A.logLocal_succ]
  unfold LogF U
  simp_rw [hk]
  rw [Summable.tsum_add (A.first_summable hT i (by simp; linarith)) h.2.1]

theorem logF_summable {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {s : ℂ}
    (hs : 1 / 2 + A.P.θ < s.re) :
    Summable (fun x : Nat.Primes × ℕ => ‖A.logLocal T i s x.1 x.2‖) := by
  set z := s - 1 / 2 with hzdef
  have hsz : s = 1 / 2 + z := by rw [hzdef]; ring
  have hz : A.P.θ < z.re := by rw [hzdef]; simp; linarith
  have hlo : A.lo ≤ z.re := by
    have := A.rc_pos
    rw [A.lo_eq]; linarith [A.P.θ_pos]
  rw [hsz]
  have hb : ∀ p k, ‖A.logLocal T i (1 / 2 + z) p (k + 1)‖ ≤ 4 * (1 + A.P.CL) * A.w p * A.v k := by
    intro p k; rw [A.logLocal_succ]; exact A.Uterm_bound hT i hlo p k
  have hin : ∀ p, Summable (fun k => ‖A.logLocal T i (1 / 2 + z) p k‖) := by
    intro p
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (hb p) (A.v_summable.mul_left _)
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hin, ?_⟩
  have hW := summable_log_rpow (σ := (1 / 2 + z).re + 1 / 2 - A.P.θ) (by simp; linarith)
  refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun k => norm_nonneg _) (fun p => ?_)
    (hW.add ((A.w_summable.mul_left (4 * (1 + A.P.CL))).mul_right A.Vsum))
  rw [(hin p).tsum_eq_zero_add, A.logLocal_zero hT]
  refine add_le_add (A.first_norm hT i _ p) ?_
  unfold Vsum
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (hb p) ((summable_nat_add_iff 1).mpr (hin p))
    (A.v_summable.mul_left _)

end Data

end TruthMines.Results.TwistPatterns.Reflection
