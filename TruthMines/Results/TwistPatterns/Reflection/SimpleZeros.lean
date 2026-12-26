-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/SolLambda.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Completed

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma Bneg_hasDerivAt (i : ι) {z : ℂ} (hz : z.re ≤ P.θ) :
    HasDerivAt (fun z => Γ.B F.D (X.bar i) (-z)) (-F.B' (X.bar i) (-z)) z := by
  have h : -P.θ ≤ (-z).re := by simp; linarith
  have hb : DifferentiableAt ℂ (fun z => Γ.B F.D (X.bar i) (-z)) z :=
    DifferentiableAt.comp (g := Γ.B F.D (X.bar i)) z (F.B_diff _ h)
      differentiable_neg.differentiableAt
  have := hb.hasDerivAt
  rw [deriv_comp_neg, (F.B_hasDerivAt (X.bar i) h).deriv] at this
  exact this

lemma P_hasDerivAt (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ) :
    HasDerivAt (fun z => Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z))
      (F.B' i z - Γ.ω i * F.B' (X.bar i) (-z)) z := by
  have h1 : -P.θ ≤ z.re := by have := neg_abs_le z.re; linarith
  have h2 : z.re ≤ P.θ := by have := le_abs_self z.re; linarith
  have := (F.B_hasDerivAt i h1).add ((F.Bneg_hasDerivAt i h2).const_mul (Γ.ω i))
  convert this using 1
  ring

theorem Lz_deriv_ne (i : ι) {z : ℂ} (hz0 : z.re = 0) (hzero : F.Lz i z = 0) :
    deriv (F.Lz i) z ≠ 0 := by
  have hθ := P.θ_pos
  have hz : |z.re| < P.θ / 2 := by rw [hz0, abs_zero]; linarith
  have ho : IsOpen {z : ℂ | |z.re| < P.θ / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hev : F.Lz i =ᶠ[𝓝 z] F.Xi i := eventually_of_mem (ho.mem_nhds hz) fun w hw => F.Lz_eq_Xi i hw
  rw [hev.deriv_eq]
  have hC := (F.Cc_diff (c := P.θ) (by linarith) le_rfl i (z := z) (by intro h; linarith)
    (by intro h; linarith)).hasDerivAt
  have hD : HasDerivAt (F.Xi i) _ z :=
    (F.P_hasDerivAt i (z := z) (by rw [hz0, abs_zero]; linarith)).mul hC.cexp
  rw [hD.deriv]
  rw [F.Lz_eq_Xi i hz] at hzero
  unfold Xi at hzero
  have hP : Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z) = 0 :=
    (mul_eq_zero.mp hzero).resolve_right (Complex.exp_ne_zero _)
  rw [hP, zero_mul, add_zero]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro hP'
  have hB1 := F.B_ne i (z := z) (by linarith)
  have hB2 := F.B_ne (X.bar i) (z := -z) (by simp; linarith)
  have hω := Γ.ω_ne i
  have hl1 := F.logderiv_re i (z := z) (by rw [hz0, abs_zero]; linarith)
  have hl2 := F.logderiv_re (X.bar i) (z := -z) (by simp [hz0]; linarith)
  have e1 : F.B' i z = Γ.ω i * F.B' (X.bar i) (-z) := by linear_combination hP'
  have e2 : Γ.B F.D i z = -(Γ.ω i * Γ.B F.D (X.bar i) (-z)) := by linear_combination hP
  have key : F.B' i z / Γ.B F.D i z + F.B' (X.bar i) (-z) / Γ.B F.D (X.bar i) (-z) = 0 := by
    rw [e1, e2]
    field_simp
    ring
  have := congrArg Complex.re key
  rw [add_re, zero_re] at this
  have := Γ.ℓ_one i z.im
  have := Γ.ℓ_one (X.bar i) (-z).im
  linarith

theorem Lam_deriv_ne (i : ι) {s : ℂ} (hs : F.Lam i s = 0) : deriv (F.Lam i) s ≠ 0 := by
  have hre := F.Lam_zero_re i hs
  have e : F.Lam i = fun s => F.Lz i (s - 1 / 2) := rfl
  rw [e, deriv_comp_sub_const]
  exact F.Lz_deriv_ne i (by simp [hre]) hs

lemma Cint_norm_le (i : ι) {c d : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (hd : 0 < d)
    (hd1 : d ≤ 1) {z : ℂ} (h1 : d ≤ |z.re - c|) (h2 : d ≤ |z.re + c|) (t : ℝ) :
    ‖Γ.Cint F.D c i z t‖ ≤ 2 / (Real.pi * d) * (2 * (2 + |t|) ^ (-2 : ℝ) +
      (1 + |z.im - t|) ^ (-qE c) + (1 + |z.im + t|) ^ (-qE c)) := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hf1 := F.norm_f_le i hc hcθ t
  have hf2 := F.norm_f_le (X.bar i) hc hcθ t
  have hi1 := inv_norm_le (v := z - pt c t) hd hd1 (by simpa using h1)
  have hi2 := inv_norm_le (v := z + pt c t) hd hd1 (by simpa using h2)
  simp only [sub_im, add_im, pt_im] at hi1 hi2
  have y1 := young_pt hc0 (by linarith) t (z.im - t)
  have y2 := young_pt hc0 (by linarith) t (z.im + t)
  unfold GammaData.Cint
  rw [norm_mul, norm_inv]
  have hn : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn]
  have hs := norm_sub_le (Γ.f F.D i (pt c t) / (z - pt c t))
    (Γ.f F.D (X.bar i) (pt c t) / (z + pt c t))
  rw [norm_div, norm_div, div_eq_mul_inv, div_eq_mul_inv] at hs
  have hr : 0 ≤ (2 + |t|) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have k1 : ‖Γ.f F.D i (pt c t)‖ * ‖z - pt c t‖⁻¹ ≤
      2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im - t|)⁻¹) :=
    mul_le_mul hf1 hi1 (by positivity) (by positivity)
  have k2 : ‖Γ.f F.D (X.bar i) (pt c t)‖ * ‖z + pt c t‖⁻¹ ≤
      2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im + t|)⁻¹) :=
    mul_le_mul hf2 hi2 (by positivity) (by positivity)
  have hsum : ‖Γ.f F.D i (pt c t) / (z - pt c t) - Γ.f F.D (X.bar i) (pt c t) / (z + pt c t)‖
      ≤ 4 / d * ((2 + |t|) ^ (-2 : ℝ) + (1 + |z.im - t|) ^ (-qE c) +
        ((2 + |t|) ^ (-2 : ℝ) + (1 + |z.im + t|) ^ (-qE c))) := by
    have hd' : 0 ≤ 4 / d := by positivity
    calc _ ≤ _ := hs
      _ ≤ 2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im - t|)⁻¹) +
          2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im + t|)⁻¹) := add_le_add k1 k2
      _ = 4 / d * ((2 + |t|) ^ (-c) * (1 + |z.im - t|)⁻¹ +
          (2 + |t|) ^ (-c) * (1 + |z.im + t|)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add y1 y2) hd'
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (4 / d * ((2 + |t|) ^ (-2 : ℝ) +
        (1 + |z.im - t|) ^ (-qE c) + ((2 + |t|) ^ (-2 : ℝ) + (1 + |z.im + t|) ^ (-qE c)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp; ring

lemma Cc_norm_le (i : ι) {c d : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (hd : 0 < d)
    (hd1 : d ≤ 1) {z : ℂ} (h1 : d ≤ |z.re - c|) (h2 : d ≤ |z.re + c|) :
    ‖Γ.Cc F.D c i z‖ ≤ Cb c d := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  have hc0 : 0 < c := by linarith
  have hq : 1 < qE c := (qE_conj hc0 (by linarith)).symm.lt
  have i0 := (integrable_two_add_rpow (σ := 2) (by norm_num)).const_mul 2
  have i1 := (integrable_one_add_rpow hq).comp_sub_left z.im
  have i2 := (integrable_one_add_rpow hq).comp_add_left z.im
  have hint := ((i0.add i1).add i2).const_mul (2 / (Real.pi * d))
  unfold GammaData.Cc
  refine (norm_integral_le_of_norm_le hint
    (Eventually.of_forall fun t => F.Cint_norm_le i hc hcθ hd hd1 h1 h2 t)).trans (le_of_eq ?_)
  have i01 : Integrable (fun t : ℝ => 2 * (2 + |t|) ^ (-2 : ℝ) + (1 + |z.im - t|) ^ (-qE c)) :=
    i0.add i1
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add i01 i2, integral_add i0 i1, integral_const_mul]
  have e1 := integral_sub_left_eq_self (fun u : ℝ => (1 + |u|) ^ (-qE c)) volume z.im
  have e2 := integral_add_left_eq_self (μ := volume) (fun u : ℝ => (1 + |u|) ^ (-qE c)) z.im
  rw [e1, e2]
  unfold Cb K2 Kq
  ring


end Sol

end TruthMines.Results.TwistPatterns.Reflection
