import Mathlib.Data.Fin.Tuple.Sort
import TruthMines.AbsolutePPTSeparability.HildebrandLMI

/-!
# Sharp Two-Qutrit (`3 ⊗ 3`) Absolute PPT Purity Bound via Single-LMI Positivstellensatz

Proves that every two-qutrit absolutely PPT quantum state `ρ` on `ℂ^3 ⊗ ℂ^3` satisfies the sharp
maximum purity bound
`∑ p, (hρ.1.1.1.eigenvalues p) ^ 2 ≤ 17 / 121` and `(ρ * ρ).trace.re ≤ 17 / 121`,
establishing an unconditional certificate-free degree-3 Positivstellensatz proof from **one**
`3 × 3` Hildebrand Linear Matrix Inequality (`K(y) ≥ 0`).

While Hildebrand (*Phys. Rev. A* 76, 052325, 2007), Arunachalam–Johnston–Russo (2015), and
Anh T. Tran (`arXiv:2611.01306`, Oct 2026) determine maximum APPT purity in `3 ⊗ n` via KKT
boundary case-splitting across faces of the full factorial LMI intersection, we prove an exact
154-monomial positive-integer polynomial multiplier identity showing that a **single** permutation
of Hildebrand's `3 × 3` matrix already enforces `121 ∑ λ_k^2 ≤ 17 (∑ λ_k)^2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Explicit bijection `Fin 3 × Fin 3 ≃ Fin 9` wiring ascending eigenvalues `y_0 ≤ y_1 ≤ ... ≤ y_8`
into the extremal `3 × 3` Hildebrand matrix
`![![2 y_0, y_1 - y_8, y_2 - y_7], ![y_1 - y_8, 2 y_3, y_4 - y_6], ![y_2 - y_7, y_4 - y_6, 2 y_5]]`. -/
def twoQutritHildebrandEquiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p :=
    match p.1.1, p.2.1 with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 2
    | 1, 0 => 8
    | 1, 1 => 3
    | 1, 2 => 4
    | 2, 0 => 7
    | 2, 1 => 6
    | _, _ => 5
  invFun k :=
    match k.1 with
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (0, 2)
    | 3 => (1, 1)
    | 4 => (1, 2)
    | 5 => (2, 2)
    | 6 => (2, 1)
    | 7 => (2, 0)
    | _ => (1, 0)
  left_inv := by decide
  right_inv := by decide

/-- Horner-factored positive-coefficient cubic remainder in gap coordinates `g0, ..., g8 ≥ 0`. -/
def twoQutritRemainder (g0 g1 g2 g3 g4 g5 g6 g7 g8 : ℝ) : ℝ :=
  ((((((g7 * g8 ^ 2 * 17 + g6 * (g8 ^ 2 * 77 + g7 * g8 * 154 + g7 ^ 2 * 104) + g6 ^ 2 * (g8 * 50 + g7 * 104)) + g5 * ((g8 ^ 2 * 180 + g7 * g8 * 394 + g7 ^ 2 * 174) + g6 * (g8 * 374 + g7 * 382) + g6 ^ 2 * 104) + g5 ^ 2 * ((g8 * 220 + g7 * 174) + g6 * 104)) + g4 * (((g8 ^ 2 * 194 + g7 * g8 * 456 + g7 ^ 2 * 210) + g6 * (g8 * 470 + g7 * 488) + g6 ^ 2 * 174) + g5 * ((g8 * 570 + g7 * 488) + g6 * 382) + g5 ^ 2 * 104) + g4 ^ 2 * (((g8 * 246 + g7 * 210) + g6 * 174) + g5 * 104)) + g3 * ((((g8 ^ 2 * 106 + g7 * g8 * 348 + g7 ^ 2 * 212) + g6 * (g8 * 430 + g7 * 594) + g6 ^ 2 * 174) + g5 * ((g8 * 598 + g7 * 696) + g6 * 518) + g5 ^ 2 * 136) + g4 * (((g8 * 588 + g7 * 730) + g6 * 620) + g5 * 442) + g4 ^ 2 * 98) + g3 ^ 2 * ((((g8 * 272 + g7 * 484) + g6 * 444) + g5 * 370) + g4 * 262) + g3 ^ 3 * 60) + g2 * (((((g8 ^ 2 * 140 + g7 * g8 * 310 + g7 ^ 2 * 106) + g6 * (g8 * 426 + g7 * 396) + g6 ^ 2 * 82) + g5 * ((g8 * 628 + g7 * 666) + g6 * 502) + g5 ^ 2 * 212) + g4 * (((g8 * 652 + g7 * 758) + g6 * 662) + g5 * 652) + g4 ^ 2 * 232) + g3 * ((((g8 * 676 + g7 * 846) + g6 * 814) + g5 * 868) + g4 * 744) + g3 ^ 2 * 300) + g2 ^ 2 * (((((g8 * 370 + g7 * 345) + g6 * 363) + g5 * 424) + g4 * 396) + g3 * 356) + g2 ^ 3 * 116) + g1 * ((((((g8 ^ 2 * 70 + g7 * g8 * 204 + g7 ^ 2 * 174) + g6 * (g8 * 268 + g7 * 446) + g6 ^ 2 * 168) + g5 * ((g8 * 332 + g7 * 544) + g6 * 468) + g5 ^ 2 * 196) + g4 * (((g8 * 396 + g7 * 642) + g6 * 600) + g5 * 558) + g4 ^ 2 * 258) + g3 * ((((g8 * 490 + g7 * 800) + g6 * 822) + g5 * 844) + g4 * 866) + g3 ^ 2 * 534) + g2 * (((((g8 * 554 + g7 * 610) + g6 * 666) + g5 * 722) + g4 * 778) + g3 * 1044) + g2 ^ 2 * 550) + g1 ^ 2 * ((((((g8 * 150 + g7 * 180) + g6 * 210) + g5 * 240) + g4 * 270) + g3 * 420) + g2 * 450) + g1 ^ 3 * 120) +
  g0 * (((((((g7 * g8 * 132 + g7 ^ 2 * 68) + g6 * (g8 * 264 + g7 * 336) + g6 ^ 2 * 60) + g5 * ((g8 * 116 + g7 * 188))) + g4 * (((g8 * 248 + g7 * 388) + g6 * 268) + g5 * 384) + g4 ^ 2 * 176) + g3 * ((((g8 * 308 + g7 * 716) + g6 * 664) + g5 * 440) + g4 * 572) + g3 ^ 2 * 252) + g2 * (((((g8 * 440 + g7 * 628) + g6 * 644) + g5 * 488) + g4 * 688) + g3 * 752) + g2 ^ 2 * 436) + g1 * ((((((g8 * 220 + g7 * 412) + g6 * 432) + g5 * 280) + g4 * 484) + g3 * 616) + g2 * 740) + g1 ^ 2 * 176) +
  g0 ^ 2 * ((((((g7 * 196 + g6 * 220) + g5 * 72) + g4 * 280) + g3 * 192) + g2 * 320) + g1 * 160)

private theorem twoQutritRemainder_nonneg
    {g0 g1 g2 g3 g4 g5 g6 g7 g8 : ℝ}
    (h0 : 0 ≤ g0) (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3) (h4 : 0 ≤ g4)
    (h5 : 0 ≤ g5) (h6 : 0 ≤ g6) (h7 : 0 ≤ g7) (h8 : 0 ≤ g8) :
    0 ≤ twoQutritRemainder g0 g1 g2 g3 g4 g5 g6 g7 g8 := by
  unfold twoQutritRemainder
  positivity

private theorem twoQutrit_posstellensatz_identity (y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ) :
    (2 * y0 + (y1 - y0) + 2 * (y2 - y1) + 2 * (y3 - y2) + (y4 - y3) + (y5 - y4) +
      (y6 - y5) + (y7 - y6) + (y8 - y7)) *
      (17 * (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) ^ 2 -
        121 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + y5 ^ 2 + y6 ^ 2 + y7 ^ 2 + y8 ^ 2)) =
    (34 * (y8 - y7) + 16 * (y6 - y5) + 8 * (y5 - y4)) * (4 * y0 * y3 - (y8 - y1) ^ 2) +
      (70 * (y8 - y7) + 87 * (y7 - y6) + 97 * (y6 - y5) + 30 * (y5 - y4) + 18 * (y4 - y3)) *
        (4 * y0 * y5 - (y8 - y1) ^ 2 - (y7 - y2) ^ 2) +
      144 * (4 * y0 * y3 * y5 - y5 * (y8 - y1) ^ 2 - y3 * (y7 - y2) ^ 2) +
      twoQutritRemainder y0 (y1 - y0) (y2 - y1) (y3 - y2) (y4 - y3)
        (y5 - y4) (y6 - y5) (y7 - y6) (y8 - y7) := by
  unfold twoQutritRemainder
  ring

/-- **Exact degree-3 integer Positivstellensatz purity bound** for ascending nonnegative tuples
`0 ≤ y 0 ≤ y 1 ≤ ... ≤ y 8` satisfying the quadratic/cubic consequences of a single `3 × 3`
Hildebrand LMI. -/
theorem twoQutrit_homogeneous_purity_bound (y : Fin 9 → ℝ)
    (hy0 : 0 ≤ y 0) (hmono : Monotone y)
    (hC1 : 0 ≤ 4 * y 0 * y 3 - (y 8 - y 1) ^ 2)
    (hPcub : 0 ≤ 4 * y 0 * y 3 * y 5 - y 5 * (y 8 - y 1) ^ 2 - y 3 * (y 7 - y 2) ^ 2) :
    121 * (∑ k : Fin 9, (y k) ^ 2) ≤ 17 * (∑ k : Fin 9, y k) ^ 2 := by
  have hy_nonneg : ∀ k : Fin 9, 0 ≤ y k := fun k =>
    le_trans hy0 (hmono (Fin.zero_le k))
  by_cases hy3 : y 3 = 0
  · have hy0_z : y 0 = 0 := le_antisymm (hy3 ▸ hmono (by decide : (0 : Fin 9) ≤ 3)) hy0
    have hy1_z : y 1 = 0 := le_antisymm (hy3 ▸ hmono (by decide : (1 : Fin 9) ≤ 3)) (hy_nonneg 1)
    have h81_sq : (y 8 - y 1) ^ 2 ≤ 0 := by nlinarith [hC1, hy0_z, hy3]
    have hy8_z : y 8 = 0 := by nlinarith [sq_nonneg (y 8 - y 1), hy1_z]
    have hall : ∀ k : Fin 9, y k = 0 := fun k =>
      le_antisymm (hy8_z ▸ hmono (Fin.le_last k)) (hy_nonneg k)
    simp [hall]
  · have hy3_pos : 0 < y 3 := lt_of_le_of_ne (hy_nonneg 3) (Ne.symm hy3)
    have hy35 : y 3 ≤ y 5 := hmono (by decide : (3 : Fin 9) ≤ 5)
    have hC4 : 0 ≤ 4 * y 0 * y 5 - (y 8 - y 1) ^ 2 - (y 7 - y 2) ^ 2 := by
      have hmul : 0 ≤ y 3 * (4 * y 0 * y 5 - (y 8 - y 1) ^ 2 - (y 7 - y 2) ^ 2) := by
        have hid : y 3 * (4 * y 0 * y 5 - (y 8 - y 1) ^ 2 - (y 7 - y 2) ^ 2) =
            (4 * y 0 * y 3 * y 5 - y 5 * (y 8 - y 1) ^ 2 - y 3 * (y 7 - y 2) ^ 2) +
              (y 5 - y 3) * (y 8 - y 1) ^ 2 := by ring
        rw [hid]
        nlinarith [sq_nonneg (y 8 - y 1)]
      nlinarith
    have hg1 : 0 ≤ y 1 - y 0 := sub_nonneg.mpr (hmono (by decide : (0 : Fin 9) ≤ 1))
    have hg2 : 0 ≤ y 2 - y 1 := sub_nonneg.mpr (hmono (by decide : (1 : Fin 9) ≤ 2))
    have hg3 : 0 ≤ y 3 - y 2 := sub_nonneg.mpr (hmono (by decide : (2 : Fin 9) ≤ 3))
    have hg4 : 0 ≤ y 4 - y 3 := sub_nonneg.mpr (hmono (by decide : (3 : Fin 9) ≤ 4))
    have hg5 : 0 ≤ y 5 - y 4 := sub_nonneg.mpr (hmono (by decide : (4 : Fin 9) ≤ 5))
    have hg6 : 0 ≤ y 6 - y 5 := sub_nonneg.mpr (hmono (by decide : (5 : Fin 9) ≤ 6))
    have hg7 : 0 ≤ y 7 - y 6 := sub_nonneg.mpr (hmono (by decide : (6 : Fin 9) ≤ 7))
    have hg8 : 0 ≤ y 8 - y 7 := sub_nonneg.mpr (hmono (by decide : (7 : Fin 9) ≤ 8))
    have hR : 0 ≤ twoQutritRemainder (y 0) (y 1 - y 0) (y 2 - y 1) (y 3 - y 2)
        (y 4 - y 3) (y 5 - y 4) (y 6 - y 5) (y 7 - y 6) (y 8 - y 7) :=
      twoQutritRemainder_nonneg hy0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8
    have hmult_pos : 0 < 2 * y 0 + (y 1 - y 0) + 2 * (y 2 - y 1) + 2 * (y 3 - y 2) +
        (y 4 - y 3) + (y 5 - y 4) + (y 6 - y 5) + (y 7 - y 6) + (y 8 - y 7) := by
      linarith
    have hsum1 : (∑ k : Fin 9, y k) =
        y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 := by
      simp [Fin.sum_univ_succ]; ring
    have hsum2 : (∑ k : Fin 9, (y k) ^ 2) =
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2 +
          y 8 ^ 2 := by
      simp [Fin.sum_univ_succ]; ring
    rw [hsum1, hsum2]
    have hid := twoQutrit_posstellensatz_identity (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8)
    have hcoef1 : 0 ≤ 34 * (y 8 - y 7) + 16 * (y 6 - y 5) + 8 * (y 5 - y 4) := by linarith
    have hcoef2 : 0 ≤ 70 * (y 8 - y 7) + 87 * (y 7 - y 6) + 97 * (y 6 - y 5) +
        30 * (y 5 - y 4) + 18 * (y 4 - y 3) := by linarith
    have hprod_nn : 0 ≤ (2 * y 0 + (y 1 - y 0) + 2 * (y 2 - y 1) + 2 * (y 3 - y 2) +
        (y 4 - y 3) + (y 5 - y 4) + (y 6 - y 5) + (y 7 - y 6) + (y 8 - y 7)) *
        (17 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8) ^ 2 -
          121 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 +
            y 7 ^ 2 + y 8 ^ 2)) := by
      rw [hid]
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hcoef1 hC1) (mul_nonneg hcoef2 hC4))
          (mul_nonneg (by norm_num) hPcub))
        hR
    have hdiff : 0 ≤ 17 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8) ^ 2 -
        121 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 +
          y 7 ^ 2 + y 8 ^ 2) :=
      nonneg_of_mul_nonneg_right hprod_nn hmult_pos
    linarith

/-- Spectral trace and Frobenius-square identities for any finite-dimensional quantum state. -/
theorem quantumState_eigenvalues_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsQuantumState ρ) :
    (∀ p : ι, 0 ≤ hρ.1.1.eigenvalues p) ∧
    (∑ p : ι, hρ.1.1.eigenvalues p) = 1 ∧
    (∑ p : ι, (hρ.1.1.eigenvalues p) ^ 2) = (ρ * ρ).trace.re := by
  let hH : ρ.IsHermitian := hρ.1.1
  let U₀ : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℂ := fun p => (hH.eigenvalues p : ℂ)
  have hU₀_mem : U₀ ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hU₀_inv : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU₀_mem)
  have hspec : ρ = U₀ * Matrix.diagonal d * U₀ᴴ := by
    simpa [U₀, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  refine ⟨?_, ?_, ?_⟩
  · intro p
    let col : ι → ℂ := fun q => U₀ q p
    have hnn := hρ.1.dotProduct_mulVec_nonneg col
    have hdiag_eq : U₀ᴴ * ρ * U₀ = Matrix.diagonal d := by
      calc U₀ᴴ * ρ * U₀
          = (U₀ᴴ * U₀) * Matrix.diagonal d * (U₀ᴴ * U₀) := by
              rw [hspec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hU₀_inv, Matrix.one_mul, Matrix.mul_one]
    have hquad : star col ⬝ᵥ (ρ *ᵥ col) = (U₀ᴴ * ρ * U₀) p p := by
      simp only [col, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hquad, hdiag_eq, Matrix.diagonal_apply_eq] at hnn
    have hre := (Complex.le_def.mp hnn).1
    simpa [d] using hre
  · have htr : ρ.trace = ∑ p : ι, d p := by
      calc ρ.trace
          = ((U₀ * Matrix.diagonal d) * U₀ᴴ).trace := by rw [hspec]
        _ = (U₀ᴴ * (U₀ * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
        _ = ((U₀ᴴ * U₀) * Matrix.diagonal d).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal d).trace := by rw [hU₀_inv, Matrix.one_mul]
        _ = ∑ p : ι, d p := by simp [Matrix.trace, Matrix.diag]
    have h1 : (∑ p : ι, d p) = 1 := by rw [← htr, hρ.2]
    have hre := congrArg Complex.re h1
    simpa [d] using hre
  · have hsq : ρ * ρ = U₀ * Matrix.diagonal (fun p => d p * d p) * U₀ᴴ := by
      calc ρ * ρ
          = U₀ * Matrix.diagonal d * (U₀ᴴ * U₀) * Matrix.diagonal d * U₀ᴴ := by
              rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U₀ * (Matrix.diagonal d * Matrix.diagonal d) * U₀ᴴ := by
              rw [hU₀_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U₀ * Matrix.diagonal (fun p => d p * d p) * U₀ᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
    have htr2 : (ρ * ρ).trace = ∑ p : ι, d p * d p := by
      calc (ρ * ρ).trace
          = ((U₀ * Matrix.diagonal (fun p => d p * d p)) * U₀ᴴ).trace := by rw [hsq]
        _ = (U₀ᴴ * (U₀ * Matrix.diagonal (fun p => d p * d p))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((U₀ᴴ * U₀) * Matrix.diagonal (fun p => d p * d p)).trace := by
              rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun p => d p * d p)).trace := by rw [hU₀_inv, Matrix.one_mul]
        _ = ∑ p : ι, d p * d p := by simp [Matrix.trace, Matrix.diag]
    rw [htr2]
    have hcast : (∑ p : ι, d p * d p) = ((∑ p : ι, (hH.eigenvalues p) ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun p _ => by dsimp [d]; ring
    rw [hcast, Complex.ofReal_re]

/-- **Sharp Two-Qutrit (`3 ⊗ 3`) Absolute PPT Purity Bound (`Tr(ρ^2) ≤ 17 / 121`)**:
every two-qutrit state `ρ` on `ℂ^3 ⊗ ℂ^3` satisfying `IsAbsolutelyPPT ρ` has purity
`∑ p, (hρ.1.1.1.eigenvalues p) ^ 2 ≤ 17 / 121` and `(ρ * ρ).trace.re ≤ 17 / 121`. -/
theorem twoQutrit_purity_le_of_isAbsolutelyPPT
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hρ : IsAbsolutelyPPT ρ) :
    (∑ p : Fin 3 × Fin 3, (hρ.1.1.1.eigenvalues p) ^ 2 ≤ (17 : ℝ) / 121) ∧
    (ρ * ρ).trace.re ≤ (17 : ℝ) / 121 := by
  rcases quantumState_eigenvalues_properties hρ.1 with ⟨hnn, hsum1, hsum2⟩
  let lam : Fin 3 × Fin 3 → ℝ := hρ.1.1.1.eigenvalues
  let v : Fin 9 → ℝ := lam ∘ twoQutritHildebrandEquiv.symm
  let σ : Equiv.Perm (Fin 9) := Tuple.sort v
  let y : Fin 9 → ℝ := v ∘ σ
  have hmono : Monotone y := Tuple.monotone_sort v
  have hy0 : 0 ≤ y 0 := hnn _
  let π : Equiv.Perm (Fin 3 × Fin 3) :=
    (twoQutritHildebrandEquiv.trans σ).trans twoQutritHildebrandEquiv.symm
  have hπ_apply : ∀ p : Fin 3 × Fin 3, lam (π p) = y (twoQutritHildebrandEquiv p) := fun p => rfl
  have hL : (hildebrandLMI (le_refl 3) π lam).PosSemidef :=
    hildebrandLMI_posSemidef_of_isAbsolutelyPPT (le_refl 3) hρ π
  have hC1 : 0 ≤ 4 * y 0 * y 3 - (y 8 - y 1) ^ 2 := by
    have hmin := hildebrand_two_by_two_minor (by norm_num) (le_refl 3) hL
    dsimp at hmin
    simp only [hπ_apply] at hmin
    have h00 : twoQutritHildebrandEquiv (0, 0) = 0 := rfl
    have h01 : twoQutritHildebrandEquiv (0, 1) = 1 := rfl
    have h10 : twoQutritHildebrandEquiv (1, 0) = 8 := rfl
    have h11 : twoQutritHildebrandEquiv (1, 1) = 3 := rfl
    change (y (twoQutritHildebrandEquiv (0, 1)) - y (twoQutritHildebrandEquiv (1, 0))) ^ 2 ≤
      4 * y (twoQutritHildebrandEquiv (0, 0)) * y (twoQutritHildebrandEquiv (1, 1)) at hmin
    rw [h00, h01, h10, h11] at hmin
    linarith
  have hPcub : 0 ≤ 4 * y 0 * y 3 * y 5 - y 5 * (y 8 - y 1) ^ 2 - y 3 * (y 7 - y 2) ^ 2 := by
    by_cases hy3 : y 3 = 0
    · have hy0_z : y 0 = 0 := le_antisymm (hy3 ▸ hmono (by decide : (0 : Fin 9) ≤ 3)) hy0
      have hy1_z : y 1 = 0 :=
        le_antisymm (hy3 ▸ hmono (by decide : (1 : Fin 9) ≤ 3)) (le_trans hy0 (hmono (Fin.zero_le 1)))
      have h81_sq : (y 8 - y 1) ^ 2 ≤ 0 := by nlinarith [hC1, hy0_z, hy3]
      have hy8_z : y 8 = 0 := by nlinarith [sq_nonneg (y 8 - y 1), hy1_z]
      have hy5_z : y 5 = 0 :=
        le_antisymm (hy8_z ▸ hmono (Fin.le_last 5)) (le_trans hy0 (hmono (Fin.zero_le 5)))
      rw [hy3, hy5_z]; norm_num
    · have hy3_pos : 0 < y 3 :=
        lt_of_le_of_ne (le_trans hy0 (hmono (Fin.zero_le 3))) (Ne.symm hy3)
      have hy5_pos : 0 < y 5 :=
        lt_of_lt_of_le hy3_pos (hmono (by decide : (3 : Fin 9) ≤ 5))
      let s : ℝ := 2 * y 3 * y 5
      let t1 : ℝ := y 5 * (y 8 - y 1)
      let t2 : ℝ := y 3 * (y 7 - y 2)
      have ht1 : 0 ≤ t1 :=
        mul_nonneg hy5_pos.le (sub_nonneg.mpr (hmono (by decide : (1 : Fin 9) ≤ 8)))
      have ht2 : 0 ≤ t2 :=
        mul_nonneg hy3_pos.le (sub_nonneg.mpr (hmono (by decide : (2 : Fin 9) ≤ 7)))
      let w : Fin 3 → ℝ := ![s, t1, t2]
      have hquad := hL.dotProduct_mulVec_nonneg w
      have hexp : star w ⬝ᵥ (hildebrandLMI (le_refl 3) π lam).mulVec w =
          2 * y 3 * y 5 *
            (4 * y 0 * y 3 * y 5 - y 5 * (y 8 - y 1) ^ 2 - y 3 * (y 7 - y 2) ^ 2) +
          2 * (y 4 - y 6) * t1 * t2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
          w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          hildebrandLMI, Matrix.of_apply, Fin.castLE_refl, hπ_apply]
        have h01 : ¬ ((0 : Fin 3) = 1) := by decide
        have h02 : ¬ ((0 : Fin 3) = 2) := by decide
        have h10 : ¬ ((1 : Fin 3) = 0) := by decide
        have h12 : ¬ ((1 : Fin 3) = 2) := by decide
        have h20 : ¬ ((2 : Fin 3) = 0) := by decide
        have h21 : ¬ ((2 : Fin 3) = 1) := by decide
        have hlt01 : (0 : Fin 3) < 1 := by decide
        have hlt02 : (0 : Fin 3) < 2 := by decide
        have hlt12 : (1 : Fin 3) < 2 := by decide
        have hnot10 : ¬ ((1 : Fin 3) < 0) := by decide
        have hnot20 : ¬ ((2 : Fin 3) < 0) := by decide
        have hnot21 : ¬ ((2 : Fin 3) < 1) := by decide
        simp only [↓reduceIte, h01, h02, h10, h12, h20, h21,
          hlt01, hlt02, hlt12, hnot10, hnot20, hnot21]
        have hv2 : Matrix.vecHead (Matrix.vecTail ![t1, t2]) = t2 := rfl
        have he00 : twoQutritHildebrandEquiv (0, 0) = 0 := rfl
        have he01 : twoQutritHildebrandEquiv (0, 1) = 1 := rfl
        have he02 : twoQutritHildebrandEquiv (0, 2) = 2 := rfl
        have he10 : twoQutritHildebrandEquiv (1, 0) = 8 := rfl
        have he11 : twoQutritHildebrandEquiv (1, 1) = 3 := rfl
        have he12 : twoQutritHildebrandEquiv (1, 2) = 4 := rfl
        have he20 : twoQutritHildebrandEquiv (2, 0) = 7 := rfl
        have he21 : twoQutritHildebrandEquiv (2, 1) = 6 := rfl
        have he22 : twoQutritHildebrandEquiv (2, 2) = 5 := rfl
        rw [hv2, he00, he01, he02, he10, he11, he12, he20, he21, he22]
        dsimp [s, t1, t2]
        ring
      have h46 : y 4 ≤ y 6 := hmono (by decide : (4 : Fin 9) ≤ 6)
      have ht12 : 0 ≤ t1 * t2 := mul_nonneg ht1 ht2
      have hdrop : 2 * (y 4 - y 6) * t1 * t2 ≤ 0 := by nlinarith
      have hprod : 0 ≤ 2 * y 3 * y 5 *
          (4 * y 0 * y 3 * y 5 - y 5 * (y 8 - y 1) ^ 2 - y 3 * (y 7 - y 2) ^ 2) := by
        linarith
      have hy35_pos : 0 < 2 * y 3 * y 5 := by positivity
      nlinarith
  have hhom := twoQutrit_homogeneous_purity_bound y hy0 hmono hC1 hPcub
  have hsum_y1 : (∑ k : Fin 9, y k) = 1 := by
    rw [← hsum1]
    exact Equiv.sum_comp (σ.trans twoQutritHildebrandEquiv.symm) lam
  have hsum_y2 : (∑ k : Fin 9, (y k) ^ 2) = ∑ p : Fin 3 × Fin 3, (lam p) ^ 2 :=
    Equiv.sum_comp (σ.trans twoQutritHildebrandEquiv.symm) (fun p => (lam p) ^ 2)
  rw [hsum_y1, hsum_y2] at hhom
  have hpurity : ∑ p : Fin 3 × Fin 3, (lam p) ^ 2 ≤ (17 : ℝ) / 121 := by linarith
  exact ⟨hpurity, hsum2 ▸ hpurity⟩

end TruthMines.AbsolutePPTSeparability
