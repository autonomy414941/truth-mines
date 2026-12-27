module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineQuietOptics

/-! Exact characteristic evolution identities for an arbitrary genuine vacuum history. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open TruthMines.BlackHoleUniqueness Pulse

variable {P : Patch} {J : DoubleNullJetData4} {r : ℕ} (h : Einstein P r J)
variable (hr : 3≤r) {w : Vec4} (hw : w∈cylH4 P.lo P.hi) (hw0 : w 0=0)

def shiftPair (J : DoubleNullJetData4) (i : Fin 2) : Vec4→ℝ := ![stage1P2 J,stage1P3 J] i

def curvaturePair (J : DoubleNullJetData4) (i : Fin 2) : Vec4→ℝ := ![J.h22,J.h23] i

include hr h hw hw0

lemma Einstein.shift_evolution (i : Fin 2) :
    pderiv4 1 (shiftPair J i) w=
      stage1Drift4 J.Ω₀ J.g22 J.g23 J.g33 w*shiftPair J i w+stage1ODE_F4 J.toStage0 w i := by
  have hcd2 := h.cd.of_le (by omega : 2≤r)
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (h.lapse w hw)
  have h4Ω_ne : 4 * (J.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  obtain ⟨_, hE12, hE13⟩ :=
    ricci4_jet_toStage1_sub_toStage0 hcd2 h.lapse h.xx h.det hw hw0
  have h12 : ricci4 (jetDoubleNullMetric4 J.toStage1) w 1 2 = 0 := by
    have h2 := ricci4_jet_toStage2_sub_toStage1 hcd2 h.lapse h.xx h.det
      hw hw0 (μ := 1) (ν := 2) (by decide) (by decide)
    have h3 := (ricci4_jet_toStage3_sub_toStage2 hcd2 h.lapse h.xx h.det
      hw hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
    have h4 := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 1 2
    simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
      ↓reduceIte] at h2 h4
    linarith [h2, h3, h4, h.ricci w hw hw0 1 2]
  have h13 : ricci4 (jetDoubleNullMetric4 J.toStage1) w 1 3 = 0 := by
    have h2 := ricci4_jet_toStage2_sub_toStage1 hcd2 h.lapse h.xx h.det
      hw hw0 (μ := 1) (ν := 3) (by decide) (by decide)
    have h3 := (ricci4_jet_toStage3_sub_toStage2 hcd2 h.lapse h.xx h.det
      hw hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
    have h4 := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 1 3
    simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
      ↓reduceIte] at h2 h4
    linarith [h2, h3, h4, h.ricci w hw hw0 1 3]
  rw [h12] at hE12; rw [h13] at hE13
  have hpz : projH4 w = w := projH4_eq_self hw0
  have hΩ0 : J.toStage0.Ω₀ = J.Ω₀ := rfl
  fin_cases i <;>
    simp only [shiftPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, stage1Drift4,
      stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add]
  · change pderiv4 1 (stage1P2 J) w = _
    have hmul := congr_arg (fun x => (4 * (J.Ω₀ w) ^ 2) * x) hE12
    rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
    linear_combination -hmul
  · change pderiv4 1 (stage1P3 J) w = _
    have hmul := congr_arg (fun x => (4 * (J.Ω₀ w) ^ 2) * x) hE13
    rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
    linear_combination -hmul

lemma Einstein.curvature_evolution (i : Fin 3) :
    pderiv4 1 (K J i) w=
      (∑ j : Fin 3, stage2ODE_Mat4 J.g22 J.g23 J.g33 i j w*K J j w)+stage2ODE_F4 J.toStage1 w i := by
  have hcd2 := h.cd.of_le (by omega : 2≤r)
  have hpz : projH4 w = w := projH4_eq_self hw0
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (h.lapse w hw)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (h.det w hw)
  have h8ΔΩ_ne : 8 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2) * (J.Ω₀ w) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
  have h4Δ_ne : 4 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hdet_ne
  have hR2_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
      ricci4 (jetDoubleNullMetric4 J.toStage2) w a b = 0 := by
    intro a b ha hb
    have h3 := (ricci4_jet_toStage3_sub_toStage2 hcd2 h.lapse h.xx h.det
      hw hw0).1 ha hb
    have h4 := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 a b
    have hne00 : ¬(a = 0 ∧ b = 0) := fun h => ha h.1
    have hne02 : ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) := by
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
    have hne03 : ¬((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
    simp only [hne00, hne02, hne03, ↓reduceIte] at h4
    linarith [h3, h4, h.ricci w hw hw0 a b]
  have hΩ1 : J.toStage1.Ω₀ = J.Ω₀ := rfl
  fin_cases i
  · have hD1 := ricci4_jet_toStage2_sub_toStage1 hcd2 h.lapse h.xx h.det
      hw hw0 (μ := 2) (ν := 2) (by decide) (by decide)
    rw [hR2_zero (by decide) (by decide)] at hD1
    dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
    simp only [Fin.isValue, and_self, ↓reduceIte] at hD1
    rw [eq_div_iff h8ΔΩ_ne] at hD1
    simp only [K, triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, hΩ1,
      Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, hpz]
    change pderiv4 1 J.k22 w = _
    apply mul_left_cancel₀ h4Δ_ne
    field_simp [hdet_ne, h4Δ_ne]
    linear_combination -hD1
  · have hD1 := ricci4_jet_toStage2_sub_toStage1 hcd2 h.lapse h.xx h.det
      hw hw0 (μ := 2) (ν := 3) (by decide) (by decide)
    rw [hR2_zero (by decide) (by decide)] at hD1
    dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte] at hD1
    rw [eq_div_iff h8ΔΩ_ne] at hD1
    simp only [K, triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, hΩ1,
      Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, hpz]
    change pderiv4 1 J.k23 w = _
    apply mul_left_cancel₀ h4Δ_ne
    field_simp [hdet_ne, h4Δ_ne]
    linear_combination -hD1
  · have hD1 := ricci4_jet_toStage2_sub_toStage1 hcd2 h.lapse h.xx h.det
      hw hw0 (μ := 3) (ν := 3) (by decide) (by decide)
    rw [hR2_zero (by decide) (by decide)] at hD1
    dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
    simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_false, false_or,
      or_self, and_self, ↓reduceIte] at hD1
    rw [eq_div_iff h8ΔΩ_ne] at hD1
    simp only [K, triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, hΩ1,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, hpz]
    change pderiv4 1 J.k33 w = _
    apply mul_left_cancel₀ h4Δ_ne
    field_simp [hdet_ne, h4Δ_ne]
    linear_combination -hD1

lemma Einstein.lapse_evolution :
    pderiv4 1 J.w1 w= (1/2:ℝ)*ricci4 (jetDoubleNullMetric4 J.toStage2) w 0 1 := by
  have hcd2 := h.cd.of_le (by omega : 2≤r)
  have hC1 := (ricci4_jet_toStage3_sub_toStage2 hcd2 h.lapse h.xx h.det hw hw0).2
  have hA := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 0 1
  simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hA
  linarith [hC1,hA,h.ricci w hw hw0 0 1]

lemma Einstein.shift2_algebra :
    J.g22 w*J.b22 w+J.g23 w*J.b23 w= -4*(J.Ω₀ w)^2*ricci4 (jetDoubleNullMetric4 J.toStage3) w 0 2 ∧
    J.g23 w*J.b22 w+J.g33 w*J.b23 w= -4*(J.Ω₀ w)^2*ricci4 (jetDoubleNullMetric4 J.toStage3) w 0 3 := by
  have hcd2 := h.cd.of_le (by omega : 2≤r)
  have hΩ : 4*(J.Ω₀ w)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ (h.lapse w hw).ne')
  have h2 := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 0 2
  have h3 := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 0 3
  simp only [Fin.isValue,Fin.reduceEq,and_false,and_self,true_or,false_or,or_self,↓reduceIte,
    h.ricci w hw hw0,zero_sub] at h2 h3
  rw [eq_div_iff hΩ] at h2 h3
  constructor <;> linarith

lemma Einstein.angularTrace :
    J.h33 w=(2*(J.g22 w*J.g33 w-J.g23 w^2)*ricci4 (jetDoubleNullMetric4 J.toStage3) w 0 0-
      J.g33 w*J.h22 w+2*J.g23 w*J.h23 w)/J.g22 w := by
  have hcd2 := h.cd.of_le (by omega : 2≤r)
  have hA := ricci4_jet_sub_toStage3 hcd2 h.lapse h.xx h.det hw hw0 0 0
  simp only [and_self,↓reduceIte,h.ricci w hw hw0 0 0,zero_sub] at hA
  rw [eq_div_iff (h.det w hw).ne'] at hA
  rw [eq_div_iff (h.xx w hw).ne']
  linarith [hA]

lemma Einstein.angular_evolution (i : Fin 2) :
    pderiv4 1 (curvaturePair J i) w=
      (∑ j : Fin 2, stage5ODE_Mat4 J.g22 J.g23 J.g33 i j w*curvaturePair J j w)+stage5ODE_F4 J.toStage3 J.toStage4 w i := by
  have hcd3 := h.cd.of_le hr
  have hH:=h.angularTrace hr hw hw0
  have hpz : projH4 w = w := projH4_eq_self hw0
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (h.lapse w hw)
  have hg22_ne : J.g22 w ≠ 0 := ne_of_gt (h.xx w hw)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (h.det w hw)
  have h8ΔΩ_ne : 8 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2) * (J.Ω₀ w) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
  have h4Δ_ne : 4 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hdet_ne
  have hdR5_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
      (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J.toStage5) u a b) w = 0 := by
    intro a b ha hb hab
    have h6 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hcd3 h.lapse h.xx
      h.det hw hw0).1 ha hb
    have h7 := pderiv4_zero_ricci4_jet_sub_toStage6 hcd3 h.lapse h.xx h.det
      hw hw0 a b
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
      linarith [h6, h7, h.normal w hw hw0 2 2]
    · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
      linarith [h6, h7, h.normal w hw hw0 2 3]
  fin_cases i
  · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hcd3 h.lapse h.xx
      h.det hw hw0 (μ := 2) (ν := 2) (by decide) (by decide)
    rw [hdR5_zero (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)] at hD2
    dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
    simp only [Fin.isValue, and_self, ↓reduceIte, hH] at hD2
    rw [eq_div_iff h8ΔΩ_ne] at hD2
    have hs4 : J.toStage4.Ω₀ = J.Ω₀ ∧ J.toStage4.g22 = J.g22 ∧
        J.toStage4.g23 = J.g23 := ⟨rfl, rfl, rfl⟩
    simp only [curvaturePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_two,
      stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
      Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz]
    change pderiv4 1 J.h22 w = _
    have h0 := sub_eq_zero.mpr hD2.symm
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ h4Δ_ne
    rw [mul_zero, ← h0]
    field_simp [hg22_ne, hdet_ne, h4Δ_ne]
    ring
  · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hcd3 h.lapse h.xx
      h.det hw hw0 (μ := 2) (ν := 3) (by decide) (by decide)
    rw [hdR5_zero (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)] at hD2
    dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte,
      hH] at hD2
    rw [eq_div_iff h8ΔΩ_ne] at hD2
    have hs4 : J.toStage4.Ω₀ = J.Ω₀ ∧ J.toStage4.g22 = J.g22 ∧
        J.toStage4.g23 = J.g23 := ⟨rfl, rfl, rfl⟩
    simp only [curvaturePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_two,
      stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
      Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz]
    change pderiv4 1 J.h23 w = _
    have h0 := sub_eq_zero.mpr hD2.symm
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ h4Δ_ne
    rw [mul_zero, ← h0]
    field_simp [hg22_ne, hdet_ne, h4Δ_ne]
    ring

end TruthMines.SubextremalKerrHorizonGluing.Collar
