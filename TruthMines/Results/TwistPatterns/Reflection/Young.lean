-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Sol.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Functions
public import TruthMines.Results.TwistPatterns.Reflection.Line
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

lemma hasDerivAt_log_norm {F : ℝ → ℂ} {F' : ℂ} {x : ℝ} (hF : HasDerivAt F F' x)
    (hne : F x ≠ 0) : HasDerivAt (fun y => Real.log ‖F y‖) (F' / F x).re x := by
  have h1 := hF.norm_sq
  have h2 : 0 < ‖F x‖ ^ 2 := by positivity
  have h3 := (h1.log h2.ne').const_mul (1 / 2 : ℝ)
  have e : (fun y => Real.log ‖F y‖) = fun y => 1 / 2 * Real.log (‖F y‖ ^ 2) := by
    funext y; rw [Real.log_pow]; push_cast; ring
  rw [e]
  convert h3 using 1
  rw [Complex.inner, Complex.div_re, Complex.sq_norm]
  have hn : Complex.normSq (F x) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

lemma qE_conj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2) : (2 / c).HolderConjugate (qE c) :=
  Real.HolderConjugate.conjExponent (by rw [lt_div_iff₀ hc0]; linarith)

lemma integrable_one_add_rpow {q : ℝ} (hq : 1 < q) :
    Integrable (fun u : ℝ => (1 + |u|) ^ (-q)) := by
  simpa [Real.norm_eq_abs] using
    integrable_one_add_norm (E := ℝ) (μ := volume) (r := q) (by simpa using hq)

lemma K2_nonneg : 0 ≤ K2 := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _

lemma Kq_nonneg (c : ℝ) : 0 ≤ Kq c := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _

lemma Cb_nonneg (c : ℝ) {d : ℝ} (hd : 0 < d) : 0 ≤ Cb c d := by
  unfold Cb
  have := K2_nonneg
  have := Kq_nonneg c
  have := Real.pi_pos
  positivity

lemma young_pt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2) (t u : ℝ) :
    (2 + |t|) ^ (-c) * (1 + |u|)⁻¹ ≤ (2 + |t|) ^ (-2 : ℝ) + (1 + |u|) ^ (-qE c) := by
  have h := qE_conj hc0 hc1
  have hy := Real.young_inequality_of_nonneg (a := (2 + |t|) ^ (-c)) (b := (1 + |u|)⁻¹)
    (Real.rpow_nonneg (by positivity) _) (by positivity) h
  have e1 : ((2 + |t|) ^ (-c)) ^ (2 / c) = (2 + |t|) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
  have e2 : ((1 + |u|)⁻¹) ^ (qE c) = (1 + |u|) ^ (-qE c) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  rw [e1, e2] at hy
  have hp : 1 ≤ 2 / c := h.lt.le
  have hq : 1 ≤ qE c := h.symm.lt.le
  have a1 : (2 + |t|) ^ (-2 : ℝ) / (2 / c) ≤ (2 + |t|) ^ (-2 : ℝ) :=
    div_le_self (Real.rpow_nonneg (by positivity) _) hp
  have a2 : (1 + |u|) ^ (-qE c) / qE c ≤ (1 + |u|) ^ (-qE c) :=
    div_le_self (Real.rpow_nonneg (by positivity) _) hq
  linarith

lemma inv_norm_le {v : ℂ} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (h : d ≤ |v.re|) :
    ‖v‖⁻¹ ≤ 2 / d * (1 + |v.im|)⁻¹ := by
  have h1 : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have h2 : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have h3 : d * (1 + |v.im|) ≤ 2 * ‖v‖ := by
    have := abs_nonneg v.im
    nlinarith
  have e : 2 / d * (1 + |v.im|)⁻¹ = (d * (1 + |v.im|) / 2)⁻¹ := by
    field_simp
  rw [e]
  exact inv_anti₀ (by positivity) (by linarith)

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma Cc_neg (D : ι → ℂ → ℂ) (c : ℝ) (i : ι) (z : ℂ) :
    Γ.Cc D c (X.bar i) (-z) = Γ.Cc D c i z := by
  unfold Cc Cint
  congr 1
  funext t
  rw [X.bar_bar]
  have e1 : -z - pt c t = -(z + pt c t) := by ring
  have e2 : -z + pt c t = -(z - pt c t) := by ring
  rw [e1, e2, div_neg, div_neg]
  ring

lemma ω_mul_bar (i : ι) : Γ.ω i * Γ.ω (X.bar i) = 1 := by
  rw [Γ.ω_bar, Complex.mul_conj, Complex.normSq_eq_norm_sq, Γ.ω_norm]
  simp

lemma ω_ne (i : ι) : Γ.ω i ≠ 0 := by
  intro h; have := Γ.ω_norm i; rw [h, norm_zero] at this; norm_num at this

end GammaData

end TruthMines.Results.TwistPatterns.Reflection
