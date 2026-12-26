-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/SolLambda.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Jump

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma R_conj (i : ι) {w : ℂ} (hw : |w.re| ≤ P.θ) :
    Γ.R F.D (X.bar i) (conj w) = conj (Γ.R F.D i w) := by
  have h1 : -P.θ ≤ w.re := by have := neg_abs_le w.re; linarith
  have h2 : -P.θ ≤ (-w).re := by have := le_abs_self w.re; simp; linarith
  unfold GammaData.R
  rw [X.bar_bar, Γ.ω_bar, map_div₀, map_mul, F.B_conj i h1]
  have h3 := F.B_conj (X.bar i) h2
  rw [X.bar_bar] at h3
  have e : -(conj w) = conj (-w) := by simp
  rw [e, h3]

lemma f_conj (i : ι) {w : ℂ} (hw0 : 0 < w.re) (hw : w.re ≤ P.θ) :
    Γ.f F.D (X.bar i) (conj w) = conj (Γ.f F.D i w) := by
  unfold GammaData.f
  have hR := F.norm_R_lt i hw0 hw
  have hre : 0 < (1 + Γ.R F.D i w).re := by
    have := Complex.abs_re_le_norm (Γ.R F.D i w)
    have := neg_abs_le (Γ.R F.D i w).re
    simp only [add_re, one_re]
    linarith
  rw [F.R_conj i (by rw [abs_of_pos hw0]; exact hw), ← Complex.log_conj _ (arg_ne_pi_of_re_pos hre),
    map_add, map_one]

lemma Cc_conj {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (i : ι) (z : ℂ) :
    Γ.Cc F.D c (X.bar i) (conj z) = conj (Γ.Cc F.D c i z) := by
  have hθ := P.θ_pos
  unfold GammaData.Cc
  rw [← integral_conj, ← integral_neg_eq_self]
  congr 1
  funext t
  have e1 := F.f_conj i (w := pt c t) (by simp; linarith) (by simp; linarith)
  have e2 := F.f_conj (X.bar i) (w := pt c t) (by simp; linarith) (by simp; linarith)
  rw [X.bar_bar, conj_pt] at e2
  rw [conj_pt] at e1
  unfold GammaData.Cint
  rw [X.bar_bar, e1, e2]
  simp only [map_mul, map_inv₀, map_sub, map_div₀, map_add, conj_ofReal, map_ofNat, conj_pt]

lemma Cc_eqOn {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (i : ι) :
    EqOn (Γ.Cc F.D c i) (fun z => (2 * Real.pi : ℂ)⁻¹ *
      (Lint (fun t => Γ.f F.D i (pt c t)) c z +
        Lint (fun t => Γ.f F.D (X.bar i) (pt c t)) c (-z)))
      {z | z.re ≠ c ∧ z.re ≠ -c} := by
  intro z hz
  have L1 := F.f_line i hc hcθ
  have L2 := F.f_line (X.bar i) hc hcθ
  rw [F.Cc_eq i (L1.integrable_div (c := c) hz.1) (L2.integrable_div_add (c := c) hz.2)]
  congr 1
  unfold Lint
  rw [sub_eq_add_neg, ← integral_neg]
  congr 1
  congr 1
  funext t
  have e : -z - pt c t = -(z + pt c t) := by ring
  rw [e, div_neg]

lemma Cc_diff {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (i : ι) {z : ℂ} (hz1 : z.re ≠ c)
    (hz2 : z.re ≠ -c) : DifferentiableAt ℂ (Γ.Cc F.D c i) z := by
  have L1 := F.f_line i hc hcθ
  have L2 := F.f_line (X.bar i) hc hcθ
  have hU : IsOpen {z : ℂ | z.re ≠ c ∧ z.re ≠ -c} :=
    (isOpen_ne_fun Complex.continuous_re continuous_const).inter
      (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hd1 := (L1.hasDerivAt_Lint hz1).differentiableAt
  have hd2 : DifferentiableAt ℂ (fun z => Lint (fun t => Γ.f F.D (X.bar i) (pt c t)) c (-z)) z :=
    DifferentiableAt.comp (g := Lint (fun t => Γ.f F.D (X.bar i) (pt c t)) c) z
      (L2.hasDerivAt_Lint (z₀ := -z) (by simp; intro h; exact hz2 (by linarith))).differentiableAt
      differentiable_neg.differentiableAt
  exact ((hd1.add hd2).const_mul _).congr_of_eventuallyEq
    (eventually_of_mem (hU.mem_nhds ⟨hz1, hz2⟩) (F.Cc_eqOn hc hcθ i))

lemma Xi_neg (i : ι) (z : ℂ) : F.Xi i z = Γ.ω i * F.Xi (X.bar i) (-z) := by
  unfold Xi
  rw [X.bar_bar, neg_neg, Γ.Cc_neg]
  have := Γ.ω_mul_bar i
  linear_combination (Γ.B F.D i z * cexp (Γ.Cc F.D P.θ i z)) * this.symm

lemma Xi_eq_E1 (i : ι) {z : ℂ} (h1 : P.θ / 4 < z.re) (h2 : z.re < P.θ) :
    F.Xi i z = F.E1 i z := by
  have hθ := P.θ_pos
  unfold Xi E1
  rw [F.Cc_shift_mid i (c := P.θ / 4) (by linarith) h1 h2, Complex.exp_add]
  have hR := F.norm_R_lt i (w := z) (by linarith) h2.le
  have h1R : 1 + Γ.R F.D i z ≠ 0 := by
    intro h
    have : Γ.R F.D i z = -1 := by linear_combination h
    rw [this] at hR
    simp at hR
  have hB := F.B_ne i (z := z) (by linarith)
  unfold GammaData.f
  rw [Complex.exp_log h1R]
  unfold GammaData.R
  field_simp

lemma E1_diff (i : ι) {z : ℂ} (hz : P.θ / 4 < z.re) : DifferentiableAt ℂ (F.E1 i) z := by
  have hθ := P.θ_pos
  exact (F.B_diff i (by linarith)).mul
    (F.Cc_diff (c := P.θ / 4) (by linarith) (by linarith) i (by intro h; linarith)
      (by intro h; linarith)).cexp

lemma Xi_diff (i : ι) {z : ℂ} (hz : |z.re| < P.θ) : DifferentiableAt ℂ (F.Xi i) z := by
  have hθ := P.θ_pos
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  have hb : DifferentiableAt ℂ (fun z => Γ.B F.D (X.bar i) (-z)) z :=
    DifferentiableAt.comp (g := Γ.B F.D (X.bar i)) z (F.B_diff _ (by simp; linarith))
      differentiable_neg.differentiableAt
  exact ((F.B_diff i (by linarith)).add (hb.const_mul _)).mul
    (F.Cc_diff (c := P.θ) (by linarith) le_rfl i (by intro h; linarith)
      (by intro h; linarith)).cexp

lemma Lz_eq_E1 (i : ι) {z : ℂ} (hz : P.θ / 4 < z.re) : F.Lz i z = F.E1 i z := by
  have hθ := P.θ_pos
  unfold Lz
  by_cases h : P.θ / 2 ≤ z.re
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right (by intro h'; linarith)]
    exact F.Xi_eq_E1 i hz (by linarith)

lemma Lz_eq_E2 (i : ι) {z : ℂ} (hz : z.re < -(P.θ / 4)) :
    F.Lz i z = Γ.ω i * F.E1 (X.bar i) (-z) := by
  have hθ := P.θ_pos
  unfold Lz
  rw [ite_eq_right (by intro h'; linarith)]
  by_cases h : z.re ≤ -(P.θ / 2)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, F.Xi_neg i z, F.Xi_eq_E1 _ (by simp; linarith) (by simp; linarith)]

lemma Lz_eq_Xi (i : ι) {z : ℂ} (hz : |z.re| < P.θ / 2) : F.Lz i z = F.Xi i z := by
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  unfold Lz
  rw [ite_eq_right (by intro h'; linarith), ite_eq_right (by intro h'; linarith)]


end Sol

end TruthMines.Results.TwistPatterns.Reflection
