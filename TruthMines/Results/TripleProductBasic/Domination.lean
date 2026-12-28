/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.EulerChamber

/-!
# A single geometric majorant for the Schur expansion

The exponent of the bounding radius is the sum of the three partition
sizes. The estimate is uniform on a closed polydisc, including the
diagonals where Satake roots coincide.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg Finset

namespace Parameters

variable (P : Parameters) (S : ℂ) (A : Weights) (R : ℝ)

private def boundX := ‖P.X‖ * R^3
private def boundY (i : B) := ‖P.Y i * A.standard i‖ * R
private def boundZ (i : B) := ‖P.Z S i * A.rankin i‖ * R^2

private def bound (t : Table) : ℝ :=
  frequency (P.boundX R) (P.boundY A R) (P.boundZ S A R) t

private lemma bound_eq (t : Table) :
    P.bound S A R t =
      ‖P.scalar S A t‖ * ∏ i, R ^ (t.n + t.k i + 2 * t.l i) := by
  simp only [bound,boundX,boundY,boundZ,frequency,scalar,Pi.mul_apply,norm_mul,norm_pow,
    norm_prod,mul_pow,pow_add,pow_mul,prod_mul_distrib,prod_const,card_univ]
  rw [show Fintype.card B = 3 from rfl,← pow_mul,← pow_mul, Nat.mul_comm t.n]
  ring

variable {P S R}

private lemma bound_summable (hc : P.Envelope S R) :
    Summable (fun r : Raw => P.bound S A R r.1) := by
  let u := rates (P.boundX R) (P.boundY A R) (P.boundZ S A R)
  have hu : ∀ a : Letter, ‖u a‖ < 1 := by
    have h := hc.pos
    rintro (c|⟨i,a⟩|⟨i,a⟩)
    · rw [Real.norm_of_nonneg (show 0 ≤ u (.inl c) from mul_nonneg (norm_nonneg _) (by positivity))]
      exact hc.tensor
    · change ‖‖P.Y i * A.standard i‖ * R‖ < 1
      rw [Real.norm_of_nonneg (by positivity),norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (A.small i)) h.le) (hc.simple i)
    · change ‖‖P.Z S i * A.rankin i‖ * R^2‖ < 1
      rw [Real.norm_of_nonneg (by positivity),norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (A.bounded i)) (sq_nonneg _)) (hc.pair i)
  have ht : Summable (P.bound S A R) :=
    (table_sum u hu).summable.congr (fun t => prod_rates _ _ _ t)
  have hs : Summable (fun _ : Weyl => (1 : ℝ)) := (hasSum_fintype _).summable
  simpa using (ht.norm.mul_norm hs.norm).of_norm

public theorem majorant (hc : P.Envelope S R) {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < R) :
    ∃ b : Raw → ℝ, Summable b ∧ ∀ D : Roots, (∀ i a, ‖D i a‖ ≤ ρ) →
      ∀ r, ‖({P with D := D} : Parameters).summand S A r‖ ≤ b r := by
  obtain ⟨C,hC,h⟩ := schur_uniform_bound (n := 3) hρ hl
  refine ⟨_,(bound_summable A hc).mul_left (C^3),?_⟩
  intro D hD r
  rw [bound_eq]
  have hR := hc.pos
  rw [summand]
  split
  next hr =>
    have hb : ‖r.schurs D hr‖ ≤
        C^3 * ∏ i, R ^ (r.1.n + r.1.k i + 2 * r.1.l i) := by
      rw [Raw.schurs,norm_prod]
      have hpow : (∏ _ : B, C) = C^3 := by simp [B]
      rw [← hpow,← prod_mul_distrib]
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [r.partition_size hr] using h (r.partition hr i) (D i) (hD i)
    rw [norm_mul,coefficient,norm_mul,norm_parity,mul_one]
    rw [mul_left_comm (C^3)]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  next =>
    rw [norm_zero]
    positivity

end Parameters

end TruthMines.Results.TripleProductBasic
