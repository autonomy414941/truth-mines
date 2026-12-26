-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/TBound.lean. Absorb the pole-subtracted logarithm in the contraction estimate.
module

public import TruthMines.Results.TwistPatterns.Reflection.Symmetry

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma rc_pos : 0 < A.rc := by unfold rc; linarith [A.P.θ_lt]

lemma rc_le : A.rc ≤ 1 / 16 := by unfold rc; linarith [A.P.θ_pos]

lemma lo_eq : A.lo = -A.P.θ - 2 * A.rc := by unfold lo rc; ring

lemma c1_nonneg : 0 ≤ A.c1 := A.CU_nonneg

lemma cη_nonneg : 0 ≤ A.cη := by
  unfold cη
  have := A.P.r_pos
  have := A.rc_pos
  have := A.CH_nonneg
  have := A.Γ.η_nonneg
  have := Real.pi_pos
  positivity

lemma τ_le_four (p : Nat.Primes) : A.τ p ≤ 4 := by
  have hp := prime_pos p
  have hp1 : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have h1 := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1 / 4)
  unfold τ
  have h2 : (p : ℝ) ^ (A.P.θ - 1 / 2) ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [A.P.θ_lt])
  have h3 : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hp]; simp
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp1
  calc Real.log p * (p : ℝ) ^ (A.P.θ - 1 / 2) ≤ Real.log p * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
    _ ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
    _ = 4 := by rw [div_mul_eq_mul_div, h3]; norm_num

lemma input_admissible : A.Admissible A.u := by
  intro p
  have ht : |A.u p| ≤ A.P.ts / 8 * A.τ p := A.u_le p
  constructor
  · nlinarith [A.P.ts_le, A.τ_nonneg p]
  · nlinarith [A.P.ts_pos, A.τ_le_four p]

lemma tr_bound {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) :
    |A.tr Dp Dm p| ≤ 2 / Real.pi * A.Γ.η * A.τ p :=
  (Complex.abs_re_le_norm _).trans (A.norm_tC_le h p)

lemma tr_sub_bound {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (p : Nat.Primes) :
    |A.trace Dp Dm p - A.trace Dp' Dm' p| ≤ (4 / Real.pi * A.Γ.η * ε) * A.τ p := by
  unfold trace tr
  rw [add_sub_add_right_eq_sub, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((A.norm_tC_sub_le h h' hp hm p).trans (le_of_eq ?_))
  ring

lemma trace_admissible (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) :
    A.Admissible (A.trace Dp Dm) := by
  intro p
  have h1 := A.tr_bound h p
  have h2 : |A.u p| ≤ A.P.ts / 8 * A.τ p := A.u_le p
  have h4 := A.τ_le_four p
  have h5 := A.τ_nonneg p
  have hη := hS.η_small3
  have hη0 := A.Γ.η_nonneg
  have hpi := Real.pi_pos
  have hts := A.P.ts_le
  have ht0 := A.P.ts_pos
  have ht : |A.trace Dp Dm p| ≤ |A.tr Dp Dm p| + |A.u p| := abs_add_le _ _
  have e1 : 2 / Real.pi * A.Γ.η ≤ A.P.ts / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi]; nlinarith
  have e2 : 2 / Real.pi * A.Γ.η * A.τ p ≤ A.P.ts / 8 * A.τ p :=
    mul_le_mul_of_nonneg_right e1 h5
  constructor
  · nlinarith
  · nlinarith

lemma T_bound (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) : ‖A.T Dp Dm i z‖ ≤ A.c1 + A.cη * (A.Lz i z.im + 1) := by
  unfold T
  have h1 := A.U_bound (A.trace_admissible hS h) i hz
  have h2 : ‖A.Lin i z‖ ≤ A.P.r * A.rc / 12 * (A.Lz i z.im + 1) := A.lin_le i z hz
  have h3 := A.Int_bound h i hz
  have e : 2 * A.CH * (A.Lz i z.im + 1) / Real.pi * A.Γ.η +
      A.P.r * A.rc / 12 * (A.Lz i z.im + 1) = A.cη * (A.Lz i z.im + 1) := by
    unfold cη
    ring
  unfold c1
  calc ‖A.U (A.trace Dp Dm) i z + A.Lin i z + A.Int Dp Dm i z‖
      ≤ ‖A.U (A.trace Dp Dm) i z‖ + ‖A.Lin i z‖ + ‖A.Int Dp Dm i z‖ := norm_add₃_le
    _ ≤ _ := by linarith


end Data
end TruthMines.Results.TwistPatterns.Reflection
