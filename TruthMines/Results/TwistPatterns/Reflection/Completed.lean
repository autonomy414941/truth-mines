-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/SolLambda.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Gluing

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma Lz_diff (i : ι) : Differentiable ℂ (F.Lz i) := by
  intro z
  have hθ := P.θ_pos
  have ho1 : IsOpen {z : ℂ | P.θ / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ho2 : IsOpen {z : ℂ | z.re < -(P.θ / 4)} := isOpen_lt Complex.continuous_re continuous_const
  have ho3 : IsOpen {z : ℂ | |z.re| < P.θ / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  by_cases c1 : P.θ / 4 < z.re
  · exact (F.E1_diff i c1).congr_of_eventuallyEq
      (eventually_of_mem (ho1.mem_nhds c1) fun w hw => F.Lz_eq_E1 i hw)
  by_cases c2 : z.re < -(P.θ / 4)
  · have hd : DifferentiableAt ℂ (fun w => Γ.ω i * F.E1 (X.bar i) (-w)) z :=
      (DifferentiableAt.comp (g := F.E1 (X.bar i)) z (F.E1_diff _ (by simp; linarith))
        differentiable_neg.differentiableAt).const_mul _
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (ho2.mem_nhds c2) fun w hw => F.Lz_eq_E2 i hw)
  have c3 : |z.re| < P.θ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hX := F.Xi_diff i (z := z) (by linarith)
  exact hX.congr_of_eventuallyEq
    (eventually_of_mem (ho3.mem_nhds c3) fun w hw => F.Lz_eq_Xi i hw)

lemma Lz_neg (i : ι) (z : ℂ) : F.Lz i z = Γ.ω i * F.Lz (X.bar i) (-z) := by
  have hθ := P.θ_pos
  have hw := Γ.ω_mul_bar i
  unfold Lz
  simp only [neg_re, X.bar_bar, neg_neg]
  by_cases h1 : P.θ / 2 ≤ z.re
  · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    linear_combination (F.E1 i z) * hw.symm
  by_cases h2 : z.re ≤ -(P.θ / 2)
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by linarith)]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by linarith), ite_eq_right (by linarith), F.Xi_neg i z]

lemma E1_conj (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    F.E1 (X.bar i) (conj z) = conj (F.E1 i z) := by
  have hθ := P.θ_pos
  unfold E1
  rw [F.B_conj i hz, F.Cc_conj (by linarith) (by linarith) i z, map_mul, ← Complex.exp_conj]

lemma Xi_conj (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ) :
    F.Xi (X.bar i) (conj z) = conj (F.Xi i z) := by
  have hθ := P.θ_pos
  have h1 : -P.θ ≤ z.re := by have := neg_abs_le z.re; linarith
  have h2 : -P.θ ≤ (-z).re := by have := le_abs_self z.re; simp; linarith
  have h3 := F.B_conj (X.bar i) h2
  rw [X.bar_bar] at h3
  unfold Xi
  have e : -(conj z) = conj (-z) := by simp
  rw [F.B_conj i h1, X.bar_bar, e, h3, Γ.ω_bar, F.Cc_conj (by linarith) le_rfl i z, map_mul,
    map_add, map_mul, ← Complex.exp_conj]

lemma Lz_conj (i : ι) (z : ℂ) : F.Lz (X.bar i) (conj z) = conj (F.Lz i z) := by
  have hθ := P.θ_pos
  unfold Lz
  simp only [conj_re, X.bar_bar]
  by_cases h1 : P.θ / 2 ≤ z.re
  · rw [ite_eq_left h1, ite_eq_left h1, F.E1_conj i (by linarith)]
  by_cases h2 : z.re ≤ -(P.θ / 2)
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, map_mul, ← Γ.ω_bar]
    have e : -(conj z) = conj (-z) := by simp
    have h3 := F.E1_conj (X.bar i) (z := -z) (by simp; linarith)
    rw [X.bar_bar] at h3
    rw [e, h3]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
      F.Xi_conj i (abs_le.mpr ⟨by linarith, by linarith⟩)]

theorem Lam_entire (i : ι) : Differentiable ℂ (F.Lam i) :=
  (F.Lz_diff i).comp (differentiable_id.sub_const _)

theorem Lam_fe (i : ι) (s : ℂ) : F.Lam i s = Γ.ω i * F.Lam (X.bar i) (1 - s) := by
  unfold Lam
  rw [F.Lz_neg i]
  congr 2
  ring

theorem Lam_conj (i : ι) (s : ℂ) : F.Lam (X.bar i) s = conj (F.Lam i (conj s)) := by
  unfold Lam
  rw [← F.Lz_conj i]
  congr 1
  simp [map_ofNat]

theorem Lam_euler (i : ι) {s : ℂ} (hs : 1 / 2 + P.θ < s.re) :
    F.Lam i s = Γ.G i s * cexp (F.D i (s - 1 / 2) + Γ.Cc F.D P.θ i (s - 1 / 2)) := by
  have hθ := P.θ_pos
  have hz : P.θ < (s - 1 / 2).re := by simp; linarith
  unfold Lam
  rw [F.Lz_eq_E1 i (by linarith), E1, F.Cc_shift_right i (by linarith) (by linarith) hz]
  unfold GammaData.B
  rw [Complex.exp_add]
  simp only [add_sub_cancel]
  ring

lemma Bsum_eq (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z) =
      Γ.B F.D i z * (1 + Γ.R F.D i z) := by
  have hB := F.B_ne i hz
  unfold GammaData.R
  field_simp

lemma Xi_eq_mul (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    F.Xi i z = Γ.B F.D i z * (1 + Γ.R F.D i z) * cexp (Γ.Cc F.D P.θ i z) := by
  unfold Xi; rw [F.Bsum_eq i hz]

lemma Lam_half_add (i : ι) (w : ℂ) : F.Lam i (1 / 2 + w) = F.Lz i w := by
  unfold Lam; congr 1; ring

lemma Lz_ne_zero_pos (i : ι) {z : ℂ} (hz : 0 < z.re) : F.Lz i z ≠ 0 := by
  have hθ := P.θ_pos
  by_cases h : P.θ / 4 < z.re
  · rw [F.Lz_eq_E1 i h]
    exact mul_ne_zero (F.B_ne i (by linarith)) (Complex.exp_ne_zero _)
  · rw [F.Lz_eq_Xi i (abs_lt.mpr ⟨by linarith, by linarith⟩), F.Xi_eq_mul i (by linarith)]
    refine mul_ne_zero (mul_ne_zero (F.B_ne i (by linarith)) ?_) (Complex.exp_ne_zero _)
    intro h1
    have hR := F.norm_R_lt i hz (by linarith)
    have : Γ.R F.D i z = -1 := by linear_combination h1
    rw [this] at hR
    simp at hR

theorem Lam_ne_zero_right (i : ι) {s : ℂ} (hs : 1 / 2 < s.re) : F.Lam i s ≠ 0 :=
  F.Lz_ne_zero_pos i (by simp; linarith)

theorem Lam_ne_zero_left (i : ι) {s : ℂ} (hs : s.re < 1 / 2) : F.Lam i s ≠ 0 := by
  rw [F.Lam_fe i s]
  exact mul_ne_zero (Γ.ω_ne i) (F.Lam_ne_zero_right _ (by simp; linarith))

theorem Lam_zero_re (i : ι) {s : ℂ} (hs : F.Lam i s = 0) : s.re = 1 / 2 := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact F.Lam_ne_zero_left i h hs
  · exact F.Lam_ne_zero_right i h hs


end Sol

end TruthMines.Results.TwistPatterns.Reflection
