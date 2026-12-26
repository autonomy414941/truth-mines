module

public import TruthMines.Results.BinarySidon.Maximum
public import TruthMines.Results.BinarySidon.Central

/-!
# An invariant positive semidefinite eigenmatrix of the compressed multiplier
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ} {W A P Q : Cube n}

theorem Proj.sandwich (hw : Proj W) {X : Cube n} (hx : Feasible W X) :
    W * X * W = X := by
  rw [hx.supported, hw.right (transpose_of_psd hx.psd) hx.supported]

private theorem vanish {a b : ℝ} (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 < t → 2 * a ≤ t * b) :
    a = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne ha (Ne.symm hn)
  have he : 0 < |b| + 1 := by positivity
  have hi := h _ (div_pos hp he)
  rw [div_mul_eq_mul_div, le_div_iff₀ he] at hi
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) ha,
    mul_nonneg ha (abs_nonneg b)]

/-- The positive direction W T(A) W is feasible. At the maximum its first
variation forces the entire Frobenius residual to vanish. -/
theorem perron (hw : Proj W) (hf : Fixed W) (ha : Feasible W A) (hm : mass A = 1)
    (hmax : ∀ B, Feasible W B → pair B (tilt B) ≤ pair A (tilt A) * mass B) :
    W * tilt A * W = pair A (tilt A) • A := by
  let B := W * tilt A * W
  let ρ := pair A (tilt A)
  have hb : Feasible W B := compress_feasible hw hf (tilt_psd ha.psd) ha.fixed.tilted
  have he : pair B (tilt A) = mass B := by
    change pair B (tilt A) = pair B (W * tilt A * W)
    rw [← hw.move, hw.sandwich hb]
  have hr : pair A B = ρ := by
    change pair A (W * tilt A * W) = ρ
    rw [← hw.move, hw.sandwich ha]
  have hm' : mass (B - ρ • A) = mass B - ρ^2 := by
    rw [mass_sub, pair_smul_right, pair_comm B A, hr, mass_smul, hm]
    ring
  apply sub_eq_zero.mp
  apply mass_zero.mp
  apply vanish (b := ρ * mass B - pair B (tilt B)) (mass_nonneg _)
  intro t ht
  have h := hmax _ (ha.add (hb.smul ht.le))
  rw [tilt_add, tilt_smul, pair_add, pair_add_right, pair_add_right, pair_smul,
    pair_smul, pair_smul_right, pair_smul_right, tilt_pair A B, he, mass_add,
    pair_smul_right, hr, hm, mass_smul] at h
  rw [hm']
  apply le_of_mul_le_mul_left _ ht
  change ρ + t * mass B + (t * mass B + t * (t * pair B (tilt B))) ≤
    ρ * (1 + 2 * (t * ρ) + t ^ 2 * mass B) at h
  linarith

theorem support_left {A : Cube n} (hp : Proj P) (hq : Proj Q) (hc : P * Q = Q * P)
    (h : P * Q * A = A) : P * A = A ∧ Q * A = A := by
  constructor
  · calc P * A = P * (P * Q * A) := by rw [h]
         _ = A := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem, h]
  · calc Q * A = Q * (P * Q * A) := by rw [h]
         _ = A := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc P,
                    hq.idem, h]

theorem dominates (hp : Central P) {d : Word n → ℝ} (hq : Proj (diagonal d)) (hf : Fixed (diagonal d))
    (ha : Feasible (P * diagonal d) A) {ρ : ℝ}
    (he : P * diagonal d * tilt A * (P * diagonal d) = ρ • A) :
    (tilt A - ρ • A).PosSemidef := by
  have hc := hp.comm _ hf
  have hs := (support_left hp.toProj hq hc ha.supported).2
  have e1 : diagonal d * tilt A = tilt A := by rw [← tilt_diagonal, hs]
  have e2 : tilt A * diagonal d = tilt A :=
    hq.right (transpose_of_psd (tilt_psd ha.psd)) e1
  have he' : P * tilt A * P = ρ • A := by
    calc P * tilt A * P = P * (diagonal d * tilt A) * P := by rw [e1]
         _ = P * diagonal d * tilt A * (P * diagonal d) := by
           rw [Matrix.mul_assoc (P * diagonal d) (tilt A), hc, ← Matrix.mul_assoc (tilt A),
             e2, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
         _ = _ := he
  rw [← he']
  exact hp.residual (tilt_psd ha.psd) (hp.comm _ ha.fixed.tilted)

end TruthMines.Results.BinarySidon
