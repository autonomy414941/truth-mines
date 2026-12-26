-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Sol.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Young

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma D_hasDerivAt (i : ι) {z : ℂ} (hz : F.lo < z.re) :
    HasDerivAt (F.D i) (deriv (F.D i) z) z :=
  ((F.D_diff i).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)).hasDerivAt

lemma lo_lt {z : ℂ} (hz : -P.θ ≤ z.re) : F.lo < z.re := by
  linarith [F.lo_lt_θ]

lemma G_half_re {z : ℂ} (hz : -P.θ ≤ z.re) : 1 / 2 - P.θ ≤ (1 / 2 + z).re := by
  simp; linarith

lemma B_ne (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) : Γ.B F.D i z ≠ 0 :=
  mul_ne_zero (Γ.G_ne i _ (G_half_re hz)) (Complex.exp_ne_zero _)

def B' (i : ι) (z : ℂ) : ℂ :=
  deriv (Γ.G i) (1 / 2 + z) * cexp (F.D i z) + Γ.G i (1 / 2 + z) *
    (cexp (F.D i z) * deriv (F.D i) z)

lemma B_hasDerivAt (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    HasDerivAt (Γ.B F.D i) (F.B' i z) z := by
  have hG := (Γ.G_an i _ (G_half_re hz)).differentiableAt.hasDerivAt
  have hG' : HasDerivAt (fun z => Γ.G i (1 / 2 + z)) (deriv (Γ.G i) (1 / 2 + z)) z := by
    have := hG.comp z ((hasDerivAt_id z).const_add (1 / 2))
    simp only [mul_one] at this
    exact this
  have hD := (F.D_hasDerivAt i (F.lo_lt hz)).cexp
  unfold GammaData.B B'
  exact hG'.mul hD

lemma logderiv_eq (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    F.B' i z / Γ.B F.D i z =
      deriv (Γ.G i) (1 / 2 + z) / Γ.G i (1 / 2 + z) + deriv (F.D i) z := by
  have hG := Γ.G_ne i _ (G_half_re hz)
  have hE := Complex.exp_ne_zero (F.D i z)
  unfold B' GammaData.B
  set g := Γ.G i (1 / 2 + z)
  set g' := deriv (Γ.G i) (1 / 2 + z)
  set e := cexp (F.D i z)
  rw [div_eq_iff (mul_ne_zero hG hE)]
  field_simp

lemma logderiv_re (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ) :
    Γ.ℓ i z.im / 2 ≤ (F.B' i z / Γ.B F.D i z).re := by
  have hz' : -P.θ ≤ z.re := by have := neg_abs_le z.re; linarith
  rw [F.logderiv_eq i hz', Complex.add_re]
  have h1 := Γ.G3 i z.re z.im hz
  rw [← eq_pt z] at h1
  have h2 := F.D'_le i hz'
  have h3 : -‖deriv (F.D i) z‖ ≤ (deriv (F.D i) z).re := by
    have := Complex.abs_re_le_norm (deriv (F.D i) z)
    have := neg_abs_le (deriv (F.D i) z).re
    linarith
  linarith

lemma B_conj (i : ι) {w : ℂ} (hw : -P.θ ≤ w.re) :
    Γ.B F.D (X.bar i) (conj w) = conj (Γ.B F.D i w) := by
  have hw' : F.lo ≤ w.re := by
    have := F.lo_lt_θ
    linarith
  unfold GammaData.B
  rw [F.D_conj i hw', map_mul, ← Complex.exp_conj, Γ.G_bar i _ (by simp; linarith)]
  congr 2
  rw [map_add, Complex.conj_conj]
  simp [map_ofNat]

lemma norm_R_eq (i : ι) (x t : ℝ) (hx : |x| ≤ P.θ) :
    ‖Γ.R F.D i (pt x t)‖ = ‖Γ.B F.D i (pt (-x) t)‖ / ‖Γ.B F.D i (pt x t)‖ := by
  have hx' : -P.θ ≤ -x := by have := le_abs_self x; linarith
  unfold GammaData.R
  rw [norm_div, norm_mul, Γ.ω_norm, one_mul, neg_pt, ← conj_pt,
    F.B_conj i (by simpa using hx'), norm_conj]

lemma log_norm_B_mono (i : ι) (t : ℝ) :
    MonotoneOn (fun v => Real.log ‖Γ.B F.D i (pt v t)‖ - Γ.ℓ i t / 2 * v)
      (Icc (-P.θ) P.θ) := by
  have hpath : ∀ v : ℝ, HasDerivAt (fun v : ℝ => pt v t) 1 v := by
    intro v
    have : (fun v : ℝ => pt v t) = fun v : ℝ => (v : ℂ) + t * I := by funext v; rfl
    rw [this]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).add_const ((t : ℂ) * I)
  have hB : ∀ v ∈ Icc (-P.θ) P.θ, HasDerivAt (fun v : ℝ => Γ.B F.D i (pt v t))
      (F.B' i (pt v t)) v := by
    intro v hv
    have := (F.B_hasDerivAt i (z := pt v t) (by simpa using hv.1)).comp v (hpath v)
    simp only [mul_one] at this
    exact this
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun v => (F.B' i (pt v t) / Γ.B F.D i (pt v t)).re - Γ.ℓ i t / 2)
  · intro v hv
    apply ContinuousAt.continuousWithinAt
    have hne := F.B_ne i (z := pt v t) (by simpa using hv.1)
    refine ContinuousAt.sub ?_ (continuousAt_const.mul continuousAt_id)
    exact ((hB v hv).continuousAt.norm).log (norm_ne_zero_iff.mpr hne)
  · intro v hv
    rw [interior_Icc] at hv
    have hv' := Ioo_subset_Icc_self hv
    have hne := F.B_ne i (z := pt v t) (by simpa using hv'.1)
    have := (hasDerivAt_log_norm (hB v hv') hne).sub
      ((hasDerivAt_id v).const_mul (Γ.ℓ i t / 2))
    simp only [mul_one] at this
    exact this.hasDerivWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    have := F.logderiv_re i (z := pt v t) (by
      simp only [pt_re]; exact abs_le.mpr ⟨hv.1.le, hv.2.le⟩)
    simp only [pt_im] at this
    linarith

lemma norm_R_le (i : ι) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.R F.D i (pt x t)‖ ≤ Real.exp (-(x * Γ.ℓ i t)) := by
  have hθ := P.θ_pos
  have hm := F.log_norm_B_mono i t (a := -x) (b := x) ⟨by linarith, by linarith⟩
    ⟨by linarith, hx⟩ (by linarith)
  simp only at hm
  have hx' : |x| ≤ P.θ := by rw [abs_of_nonneg hx0]; exact hx
  rw [F.norm_R_eq i x t hx']
  have h1 := F.B_ne i (z := pt x t) (by simp; linarith)
  have h2 := F.B_ne i (z := pt (-x) t) (by simp; linarith)
  have hp1 := norm_pos_iff.mpr h1
  have hp2 := norm_pos_iff.mpr h2
  rw [div_le_iff₀ hp1]
  have : Real.log ‖Γ.B F.D i (pt (-x) t)‖ ≤ Real.log ‖Γ.B F.D i (pt x t)‖ - x * Γ.ℓ i t := by
    linarith
  calc ‖Γ.B F.D i (pt (-x) t)‖ = Real.exp (Real.log ‖Γ.B F.D i (pt (-x) t)‖) :=
        (Real.exp_log hp2).symm
    _ ≤ Real.exp (Real.log ‖Γ.B F.D i (pt x t)‖ - x * Γ.ℓ i t) := Real.exp_le_exp.mpr this
    _ = Real.exp (-(x * Γ.ℓ i t)) * ‖Γ.B F.D i (pt x t)‖ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp1, mul_comm]


end Sol

end TruthMines.Results.TwistPatterns.Reflection
