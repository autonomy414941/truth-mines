module

public import TruthMines.Results.BinarySidon.Perron

/-!
# Stability of the Rayleigh quotient under two typical restrictions
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ} {R A P Q D : Cube n}

private theorem tilt_error {X Y : Cube n} (hx : mass X ≤ 0.000000000000000001) (hy : mass Y ≤ 1) :
    pair X (tilt Y) ≤ 0.000000001 * n := by
  have hs : pair X (tilt Y) ^ 2 ≤ (0.000000001 * (n:ℝ))^2 := by
    refine (pair_sq _ _).trans ?_
    have ht := (tilt_bound Y).trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
    exact (mul_le_mul hx ht (mass_nonneg _) (by norm_num)).trans_eq (by ring)
  exact le_of_sq_le_sq hs (by positivity)

theorem compression_error (hp : Proj P) (hq : Proj Q) (hc : P * Q = Q * P)
    (hs : Rᵀ = R) (hp' : mass (R - P * R) ≤ 0.00000000000000000001)
    (hq' : mass (R - Q * R) ≤ 0.00000000000000000001) :
    mass (R - P * Q * R * (P * Q)) ≤ 0.000000000000000001 := by
  refine ((hp.mul hq hc).double_loss hs).trans ?_
  linarith [hp.loss Q R]

theorem compression_energy (hn : 0 < n) (hr : mass R = 1) (ha : mass A ≤ 1)
    (he : mass (R-A) ≤ 0.000000000000000001) (ht : 0.70110609 * n ≤ pair R (tilt R)) :
    0 < mass A ∧ 0.70110606 * n * mass A ≤ pair A (tilt A) := by
  have h1 := tilt_error he hr.le
  have h2 := tilt_error he ha
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [pair_sub, tilt_pair A R] at h1
  rw [pair_sub] at h2
  have hb : 0.70110608 * n ≤ pair A (tilt A) := by linarith
  constructor
  · rcases (mass_nonneg A).eq_or_lt with h | h
    · rw [mass_zero.mp h.symm] at hb
      simp [pair] at hb
      linarith
    · exact h
  · exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 0.70110606 * (n:ℝ))).trans
      (by linarith)

theorem compressed_trial (hn : 0 < n) (hR : R.PosSemidef) (hr : mass R = 1)
    (hi : Fixed R) (ht : 0.70110609 * n ≤ pair R (tilt R))
    (hd : Fixed D) (hD : Proj D) (hD' : mass (R - D * R) ≤ 0.00000000000000000001)
    (hp : Central P) (he : P * D = D)
    (hq : Proj Q) (hf : Fixed Q) (hq' : mass (R - Q * R) ≤ 0.00000000000000000001) :
    ∃ A : Cube n, Feasible (P * Q) A ∧ 0 < mass A ∧
      0.70110606 * n * mass A ≤ pair A (tilt A) := by
  have hpd : D * P = D := by rw [← hp.comm D hd, he]
  have hP' : mass (R - P * R) ≤ 0.00000000000000000001 := by
    have hc := hD.contract (P * R)
    rw [← Matrix.mul_assoc, hpd] at hc
    rw [hp.pythagoras]
    rw [hD.pythagoras] at hD'
    linarith
  have hc := hp.comm Q hf
  have hw := hp.toProj.mul hq hc
  have hh := compression_error hp.toProj hq hc (transpose_of_psd hR) hP' hq'
  have ha := (hw.contract_right (P * Q * R)).trans ((hw.contract R).trans_eq hr)
  exact ⟨_, compress_feasible hw (hp.fixed.mul hf) hR hi, compression_energy hn hr ha hh ht⟩

/-- All size estimates needed downstream are on the trace and the support
of the diagonal. No representation-theoretic input is required. -/
theorem compressed_witness (hn : 0 < n) (hR : R.PosSemidef) (hr : mass R = 1)
    (hi : Fixed R) (ht : 0.70110609 * n ≤ pair R (tilt R))
    (hd : Fixed D) (hD : Proj D) (hD' : mass (R - D * R) ≤ 0.00000000000000000001)
    {d : Word n → ℝ} (hq : Proj (diagonal d)) (hf : Fixed (diagonal d))
    (hq' : mass (R - diagonal d * R) ≤ 0.00000000000000000001) :
    ∃ (X : Cube n) (ρ : ℝ), Fixed X ∧ X.PosSemidef ∧ mass X = 1 ∧
      diagonal d * X = X ∧ X.trace ^ 2 ≤ ((n:ℝ)+1)^4 * D.rank ∧
      0.70110606 * n ≤ ρ ∧ (tilt X - ρ • X).PosSemidef := by
  obtain ⟨P, hp, he, hk⟩ := central_proj hd
  have hc := hp.comm _ hf
  have hw := hp.toProj.mul hq hc
  obtain ⟨A, ha, hm, ht'⟩ := compressed_trial hn hR hr hi ht hd hD hD' hp he hq hf hq'
  obtain ⟨X, hx, hx1, hmax⟩ := rayleigh_max ha hm
  obtain ⟨hxp, hxq⟩ := support_left hp.toProj hq hc hx.supported
  refine ⟨X, _, hx.fixed, hx.psd, hx1, hxq, ?_, ?_,
    dominates hp hq hf hx (perron hw (hp.fixed.mul hf) hx hx1 hmax)⟩
  · exact (hp.trace_sq hxp).trans (by rw [hx1, mul_one]; exact hk)
  · exact le_of_mul_le_mul_right (ht'.trans (hmax A ha)) hm

end TruthMines.Results.BinarySidon
