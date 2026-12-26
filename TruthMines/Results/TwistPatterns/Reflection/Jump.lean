-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Sol, Strip.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Ratio
public import TruthMines.Results.TwistPatterns.Reflection.FixedPoint

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma Cc_eq (i : ι) {c : ℝ} {z : ℂ}
    (h1 : Integrable (fun t => Γ.f F.D i (pt c t) / (z - pt c t)))
    (h2 : Integrable (fun t => Γ.f F.D (X.bar i) (pt c t) / (z + pt c t))) :
    Γ.Cc F.D c i z = (2 * Real.pi : ℂ)⁻¹ * ((∫ t, Γ.f F.D i (pt c t) / (z - pt c t)) -
      ∫ t, Γ.f F.D (X.bar i) (pt c t) / (z + pt c t)) := by
  unfold GammaData.Cc GammaData.Cint
  rw [integral_const_mul, integral_sub h1 h2]

theorem Cc_shift_mid (i : ι) {c : ℝ} (hc : P.θ / 8 ≤ c) {z : ℂ} (hcz : c < z.re)
    (hzθ : z.re < P.θ) :
    Γ.Cc F.D c i z = Γ.Cc F.D P.θ i z + Γ.f F.D i z := by
  have hθ := P.θ_pos
  have hcθ : c ≤ P.θ := by linarith
  have L1c := F.f_line i hc hcθ
  have L1θ := F.f_line i (c := P.θ) (by linarith) le_rfl
  have L2c := F.f_line (X.bar i) hc hcθ
  have L2θ := F.f_line (X.bar i) (c := P.θ) (by linarith) le_rfl
  have i1c := L1c.integrable_div (z := z) (c := c) (by intro h; linarith)
  have i1θ := L1θ.integrable_div (z := z) (c := P.θ) (by intro h; linarith)
  have i2c := L2c.integrable_div_add (z := z) (c := c) (by intro h; linarith)
  have i2θ := L2θ.integrable_div_add (z := z) (c := P.θ) (by intro h; linarith)
  rw [F.Cc_eq i i1c i2c, F.Cc_eq i i1θ i2θ]
  have hp := shift_pole (h := Γ.f F.D i) (a := c) (b := P.θ) hcz hzθ
    (fun w h1 h2 => F.f_diff i (by linarith) h2)
    (F.decay i hc le_rfl (den_sub z)) i1c i1θ
  have hn := shift_noPole (g := fun w => Γ.f F.D (X.bar i) w / (z + w)) hcθ
    (fun w h1 h2 => by
      refine (F.f_diff _ (by linarith) h2).div (differentiableAt_const _ |>.add differentiableAt_id) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    (F.decay (X.bar i) hc le_rfl (den_add z)) i2c i2θ
  rw [hn]
  have : (∫ t, Γ.f F.D i (pt c t) / (z - pt c t)) =
      (∫ t, Γ.f F.D i (pt P.θ t) / (z - pt P.θ t)) + (2 * Real.pi : ℂ) * Γ.f F.D i z := by
    linear_combination -hp
  rw [this]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

theorem Cc_shift_right (i : ι) {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) {z : ℂ}
    (hz : P.θ < z.re) : Γ.Cc F.D c i z = Γ.Cc F.D P.θ i z := by
  have hθ := P.θ_pos
  have L1c := F.f_line i hc hcθ
  have L1θ := F.f_line i (c := P.θ) (by linarith) le_rfl
  have L2c := F.f_line (X.bar i) hc hcθ
  have L2θ := F.f_line (X.bar i) (c := P.θ) (by linarith) le_rfl
  have i1c := L1c.integrable_div (z := z) (c := c) (by intro h; linarith)
  have i1θ := L1θ.integrable_div (z := z) (c := P.θ) (by intro h; linarith)
  have i2c := L2c.integrable_div_add (z := z) (c := c) (by intro h; linarith)
  have i2θ := L2θ.integrable_div_add (z := z) (c := P.θ) (by intro h; linarith)
  rw [F.Cc_eq i i1c i2c, F.Cc_eq i i1θ i2θ]
  have h1 := shift_noPole (g := fun w => Γ.f F.D i w / (z - w)) hcθ
    (fun w h1 h2 => by
      refine (F.f_diff _ (by linarith) h2).div (differentiableAt_const _ |>.sub differentiableAt_id) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    (F.decay i hc le_rfl (den_sub z)) i1c i1θ
  have h2 := shift_noPole (g := fun w => Γ.f F.D (X.bar i) w / (z + w)) hcθ
    (fun w h1 h2 => by
      refine (F.f_diff _ (by linarith) h2).div (differentiableAt_const _ |>.add differentiableAt_id) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    (F.decay (X.bar i) hc le_rfl (den_add z)) i2c i2θ
  rw [h1, h2]

end Sol

end TruthMines.Results.TwistPatterns.Reflection

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Data

variable {ι : Type*} [DecidableEq ι]

namespace Fix

variable {A : Data ι} (F : A.Fix) (hS : A.Small)

include hS

lemma D_diff (i : ι) : DifferentiableOn ℂ (F.D i) {z | A.lo < z.re} :=
  A.T_differentiableOn hS F.ball i

lemma D_le (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) : ‖F.D i z‖ ≤ A.P.r * A.Γ.ℓ i z.im :=
  A.T_le hS F.ball i hz

lemma D'_le (i : ι) {z : ℂ} (hz : -A.P.θ ≤ z.re) : ‖deriv (F.D i) z‖ ≤ A.P.r * A.Γ.ℓ i z.im :=
  A.T_deriv_le hS F.ball i hz

omit hS in
lemma D_conj (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) : F.D (A.X.bar i) (conj z) = conj (F.D i z) :=
  (A.conj_T F.ball i hz).symm

omit hS in
lemma Rb_eq (i : ι) (t : ℝ) : A.Γ.Rb F.Dp F.Dm i t = A.Γ.R F.D i (pt A.P.θ t) := by
  have e1 : (fun j s => F.D j (pt A.P.θ s)) = F.Dp := by funext j s; exact F.eq_p j s
  have e2 : (fun j s => F.D j (pt (-A.P.θ) s)) = F.Dm := by funext j s; exact F.eq_m j s
  rw [← A.Γ.Rb_eq_R F.D i t, e1, e2]

end Fix

end Data

end TruthMines.Results.TwistPatterns.Reflection
