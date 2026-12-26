-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Main.lean. Thresholds uniform in the prescribed divisor.
module

public import TruthMines.Results.TwistPatterns.Reflection.EulerIdentity
public import TruthMines.Results.TwistPatterns.Reflection.Growth

@[expose] public section
noncomputable section

open Complex
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

def aP (P : Params) : ℝ := 3 / 8 - P.θ / 2

def CUP (P : Params) : ℝ :=
  4 * (1 + P.CL) * (∑' p : Nat.Primes, (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * aP P))) *
    ∑' k : ℕ, ((k : ℝ) + 3) ^ P.CL * ((2 : ℝ) ^ (-aP P)) ^ k

def rcP (P : Params) : ℝ := (1 / 4 - P.θ) / 4

def lstar (P : Params) : ℝ :=
  max (2 * CUP P / (P.r * rcP P)) (8 * Real.log 2 / P.θ)

def etastar (P : Params) (CH : ℝ) : ℝ :=
  min (min (P.r * rcP P / 12 / (2 * (CH + 1) / Real.pi))
    (1 / 2 / (4 / Real.pi * (CUP P + 2 * CH + 1)))) (Real.pi * P.ts / 16)

lemma CUP_nonneg (P : Params) : 0 ≤ CUP P := by
  unfold CUP
  have := P.CL_ge
  refine mul_nonneg (mul_nonneg (by linarith) (tsum_nonneg fun p => ?_)) (tsum_nonneg fun k => ?_)
  · have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt p.2).le)
    positivity
  · positivity

lemma rcP_pos (P : Params) : 0 < rcP P := by unfold rcP; linarith [P.θ_lt]

lemma etastar_pos (P : Params) {CH : ℝ} (hCH : 0 ≤ CH) : 0 < etastar P CH := by
  have := rcP_pos P
  have := P.r_pos
  have := P.ts_pos
  have := CUP_nonneg P
  have := Real.pi_pos
  unfold etastar
  refine lt_min (lt_min ?_ ?_) ?_ <;> positivity

lemma small_of {ι : Type*} [DecidableEq ι] (A : Data ι)
    (hℓ : ∀ i t, lstar A.P ≤ A.Γ.ℓ i t) (hη : A.Γ.η ≤ etastar A.P A.CH) : A.Small := by
  have eCU : A.CU = CUP A.P := rfl
  have erc : A.rc = rcP A.P := rfl
  have hη0 := A.Γ.η_nonneg
  have hCH := A.CH_nonneg
  have hpi := Real.pi_pos
  have hrc := rcP_pos A.P
  have hr := A.P.r_pos
  have hCU := CUP_nonneg A.P
  have h1 : A.Γ.η ≤ A.P.r * rcP A.P / 12 / (2 * (A.CH + 1) / Real.pi) :=
    hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : A.Γ.η ≤ 1 / 2 / (4 / Real.pi * (CUP A.P + 2 * A.CH + 1)) :=
    hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : A.Γ.η ≤ Real.pi * A.P.ts / 16 := hη.trans (min_le_right _ _)
  refine ⟨fun i t => ?_, fun i t => ?_, ?_, ?_, h3⟩
  · have ec1 : A.c1 = CUP A.P := rfl
    rw [ec1, erc]; exact (le_max_left _ _).trans (hℓ i t)
  · exact (le_max_right _ _).trans (hℓ i t)
  · unfold Data.cη
    rw [erc]
    rw [le_div_iff₀ (by positivity), mul_comm] at h1
    have : 2 * A.CH / Real.pi * A.Γ.η ≤ 2 * (A.CH + 1) / Real.pi * A.Γ.η := by
      gcongr; linarith
    linarith
  · rw [eCU]
    rw [le_div_iff₀ (by positivity), mul_comm] at h2
    have h4 : 0 ≤ 4 / Real.pi * A.Γ.η := by positivity
    have e : 4 / Real.pi * (CUP A.P + 2 * A.CH + 1) * A.Γ.η =
        4 / Real.pi * A.Γ.η * (CUP A.P + 2 * A.CH) + 4 / Real.pi * A.Γ.η := by ring
    linarith

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma Lfac_eq (T : Nat.Primes → ℝ) (i : ι) (s : ℂ) (p : Nat.Primes) :
    Lfac A.S p (T p) (A.X.val i p * (p : ℂ) ^ (-s)) = cexp (∑' k, A.logLocal T i s p k) := by
  unfold Lfac logLocal
  congr 1
  congr 1
  funext k
  have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
  rw [e, cpow_nat_mul, mul_pow]
  ring

lemma euler_hasProd {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {s : ℂ}
    (hs : 1 / 2 + A.P.θ < s.re) :
    HasProd (fun p => Lfac A.S p (T p) (A.X.val i p * (p : ℂ) ^ (-s))) (cexp (A.LogF T i s)) := by
  have h := (A.logF_summable hT i hs).of_norm
  have h2 : Summable (fun p => ∑' k, A.logLocal T i s p k) := h.prod
  have := h2.hasSum.cexp
  simp only [Function.comp_def] at this
  simp_rw [A.Lfac_eq]
  exact this

def Fix.toSol {A : Data ι} (F : A.Fix) (hS : A.Small) : Sol A.Γ where
  D := F.D
  lo := A.lo
  lo_lt_θ := by rw [A.lo_eq]; linarith [A.rc_pos]
  D_diff := F.D_diff hS
  D_le := F.D_le hS
  D'_le := F.D'_le hS
  D_conj := F.D_conj
  ℓ_big := hS.ℓ_big'

end Data


end TruthMines.Results.TwistPatterns.Reflection
