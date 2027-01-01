module

public import TruthMines.Results.PostHocOraclePowerLoss.Score

/-! # A pooled likelihood ratio for an entire interval of levels -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

private theorem cap_mix {A B c y k : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1) :
    A * min 1 (k*c) + (B-A)*min 1 (k*y) ≤ min 1 (k*(A*c+(B-A)*y)) := by
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left 1 (k*c)) hA,
      mul_le_mul_of_nonneg_left (min_le_left 1 (k*y)) (sub_nonneg.mpr hAB)]
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 (k*c)) hA,
      mul_le_mul_of_nonneg_left (min_le_right 1 (k*y)) (sub_nonneg.mpr hAB)]

private theorem uncapped_envelope {k : ℝ} (hk : 0 < k) (s u z : ℝ) :
    z * (u - k*z) ≤ (u+s)^2 / (4*k) - s*z := by
  apply (le_sub_iff_add_le).2
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (2*k*z - (u+s))]

/-- When the pooled height is saturated, only the portion between the two
thresholds can contribute positively to regret. -/
private theorem gap_high {A T B c y k : ℝ}
    (hA : 0 ≤ A) (hAT : A ≤ T) (hTB : T ≤ B) (hB : B ≤ 1)
    (hy : 0 ≤ y) (hk : 0 < k) (hsat : A = 0 ∨ 1 ≤ k*c) :
    T*y - min 1 (k*(A*c+(B-A)*y))*y ≤ (T-A)/(4*k) := by
  have hm := mul_le_mul_of_nonneg_right (cap_mix (c := c) (y := y) (k := k)
    hA (hAT.trans hTB) hB) hy
  have hau : A * min 1 (k*c) = A := by
    rcases hsat with h|h
    · simp [h]
    · simp [min_eq_left h]
  rw [hau] at hm
  have he := mul_le_mul_of_nonneg_left (likelihood_cap_gap hk y) (sub_nonneg.mpr hAT)
  have hn := mul_nonneg (sub_nonneg.mpr hTB)
    (mul_nonneg hy (le_min zero_le_one (mul_nonneg hk.le hy)))
  rw [div_eq_mul_inv] at he ⊢
  linarith only [show T*y - min 1 (k*(A*c+(B-A)*y))*y ≤
    (T-A) * (y*(1-min 1 (k*y))) - (B-T)*(y*min 1 (k*y)) by linarith only [hm],
    he, hn]

/-- The affine majorants for the selected and the unselected portions
use the same slope. This lets the total mass fix the linear term. -/
private theorem gap_low {A T B c y k s : ℝ}
    (hA : 0 ≤ A) (hAT : A ≤ T) (hTB : T ≤ B) (hB : B ≤ 1)
    (hy : 0 ≤ y) (hk : 0 < k) (hc : k*c ≤ 1) (hb : B = A ∨ k*y ≤ 1) :
    T*y - min 1 (k*(A*c+(B-A)*y))*y ≤
      (1-k*c)*(A*y-c*A) + ((1+s)^2/(4*k))*T +
      (s^2/(4*k))*(B-T) - s*(A*c+(B-A)*y) := by
  have hm := mul_le_mul_of_nonneg_right (cap_mix (c := c) (y := y) (k := k)
    hA (hAT.trans hTB) hB) hy
  rw [min_eq_right hc] at hm
  have hmid : (B-A) * min 1 (k*y) = (B-A)*(k*y) := by
    rcases hb with h|h
    · simp [h]
    · rw [min_eq_right h]
  rw [hmid] at hm
  have hc₁ := mul_le_mul_of_nonneg_left (uncapped_envelope hk s 1 c) hA
  have hy₁ := mul_le_mul_of_nonneg_left (uncapped_envelope hk s 1 y) (sub_nonneg.mpr hAT)
  have hy₀ := mul_le_mul_of_nonneg_left (uncapped_envelope hk s 0 y) (sub_nonneg.mpr hTB)
  simp only [zero_add] at hy₀
  linarith only [hm, hc₁, hy₁, hy₀]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem pooled_score {R A B : Ω → ℝ} {a b c M : ℝ}
    (hR : Measurable R) (hi : Integrable R P) (hR0 : ∀ x, 0 ≤ R x)
    (hA : IsTest P a A) (hB : IsTest P b B)
    (hmA : ∫ x, A x ∂P = a) (hmB : ∫ x, B x ∂P = b)
    (hAB : ∀ x, A x ≤ B x) (hc : 0 ≤ c) (hM : 0 < M)
    (hm : ∫ x, B x * R x ∂P = M) (hpool : ∫ x, A x * R x ∂P = c*a)
    (hb : 0 < b)
    (horder : (∀ x, A x = 0) ∨ ∀ x, B x = A x ∨ R x ≤ c)
    (hsel : ∀ α, 0 < α → a ≤ α → α ≤ b → ∀ φ, IsTest P α φ →
      ∃ T, IsTest P α T ∧ (∫ x, T x ∂P) = α ∧ (∀ x, A x ≤ T x) ∧ (∀ x, T x ≤ B x) ∧
        (∫ x, φ x * R x ∂P) ≤ ∫ x, T x * R x ∂P) :
    ∃ E, IsScore P E ∧ ∀ α, 0 < α → a ≤ α → α ≤ b → ∀ φ, IsTest P α φ →
      (∫ x, φ x * R x ∂P) - (∫ x, min 1 (α * E x) * R x ∂P) ≤
        M/4 * max (1-α/b) (1-a/α) := by
  let N := fun x => A x*c + (B x-A x)*R x
  let E := fun x => N x/M
  have hAm := hA.1
  have hBm := hB.1
  have iA : Integrable A P := integrable_unit hAm hA.2.1
  have iB : Integrable B P := integrable_unit hBm hB.2.1
  have iAR := integrable_test_mul hAm hA.2.1 hi
  have iBR := integrable_test_mul hBm hB.2.1 hi
  have mN : Measurable N := (hAm.mul measurable_const).add ((hBm.sub hAm).mul hR)
  have mE : Measurable E := mN.div_const M
  have hN x : N x = A x*c + (B x*R x - A x*R x) := by dsimp [N]; ring
  have iN : Integrable N P := ((iA.mul_const c).add (iBR.sub iAR)).congr
    (ae_of_all P fun x => (hN x).symm)
  have massN : ∫ x, N x ∂P = M := by
    simp_rw [hN]
    erw [integral_add (iA.mul_const c) (iBR.sub iAR), integral_sub iBR iAR,
      integral_mul_const, hm, hmA, hpool]
    ring
  have hp x : 0 ≤ E x := div_nonneg
    (add_nonneg (mul_nonneg (hA.2.1 x).1 hc) (mul_nonneg (sub_nonneg.mpr (hAB x)) (hR0 x))) hM.le
  refine ⟨E, ⟨mE, hp, iN.div_const _, ?_⟩, ?_⟩
  · dsimp [E]
    rw [integral_div, massN, div_self (ne_of_gt hM)]
  intro α hα haα hαb φ hφ
  obtain ⟨T, hT, hmT, hAT, hTB, hopt⟩ := hsel α hα haα hαb φ hφ
  have iT : Integrable T P := integrable_unit hT.1 hT.2.1
  have iTR := integrable_test_mul hT.1 hT.2.1 hi
  have iER : Integrable (fun x => min 1 (α * E x) * R x) P := integrable_test_mul
    (measurable_const.min (measurable_const.mul mE))
    (fun x => ⟨le_min zero_le_one (mul_nonneg hα.le (hp x)), min_le_left 1 (α*E x)⟩) hi
  let k := α/M
  let s := α/b
  have hk : 0 < k := div_pos hα hM
  have hscaled x : α * E x = k * N x := by dsimp [E,k]; ring
  have haux := iTR.sub iER
  change Integrable (fun x => T x*R x - min 1 (α*E x)*R x) P at haux
  refine (sub_le_sub_right hopt _).trans ?_
  erw [← integral_sub iTR iER]
  by_cases high : (∀ x, A x = 0) ∨ 1 ≤ k*c
  · have H := integral_mono haux ((iT.sub iA).div_const (4*k)) (fun x => by
      change T x*R x - min 1 (α*E x)*R x ≤ (T x-A x)/(4*k)
      rw [hscaled]
      exact gap_high (hA.2.1 x).1 (hAT x) (hTB x) (hB.2.1 x).2 (hR0 x) hk
        (high.imp (fun q => q x) id))
    change _ ≤ ∫ x, (T x - A x)/(4*k) ∂P at H
    rw [integral_div, integral_sub iT iA, hmT, hmA] at H
    refine H.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    apply le_of_eq
    dsimp [k]
    field_simp
  · have hkc : k*c ≤ 1 := le_of_not_ge (fun hh => high (Or.inr hh))
    have hsmall := horder.resolve_left (fun hh => high (Or.inl hh))
    let p := (1+s)^2/(4*k)
    let q := s^2/(4*k)
    have iDiff := iAR.sub (iA.const_mul c)
    have H := integral_mono haux
      ((((iDiff.const_mul (1-k*c)).add (iT.const_mul p)).add ((iB.sub iT).const_mul q)).sub
        (iN.const_mul s)) (fun x => by
        change T x*R x-min 1 (α*E x)*R x ≤ (1-k*c)*(A x*R x-c*A x)+p*T x+q*(B x-T x)-s*N x
        rw [hscaled]
        exact gap_low (hA.2.1 x).1 (hAT x) (hTB x) (hB.2.1 x).2 (hR0 x) hk hkc
          ((hsmall x).imp_right (fun hh => (mul_le_mul_of_nonneg_left hh hk.le).trans hkc)))
    change _ ≤ ∫ x, ((1-k*c)*(A x*R x-c*A x)+p*T x+q*(B x-T x)-s*N x) ∂P at H
    erw [integral_sub (((iDiff.const_mul _).add (iT.const_mul _)).add ((iB.sub iT).const_mul _))
        (iN.const_mul _), integral_add ((iDiff.const_mul _).add (iT.const_mul _))
        ((iB.sub iT).const_mul _), integral_add (iDiff.const_mul _) (iT.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sub iAR (iA.const_mul _), integral_const_mul, integral_sub iB iT,
        hpool, hmA, hmB, hmT, massN] at H
    refine H.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    apply le_of_eq
    dsimp [p,q,s,k]
    field_simp
    ring

/-- One pooled score gives the levelwise bound for every randomized test in the
interval, including tests on spaces with atoms. -/
theorem density_levelwise_upper {R : Ω → ℝ}
    (hR : Measurable R) (hi : Integrable R P) (hR0 : ∀ x, 0 ≤ R x)
    (hmR : ∫ x, R x ∂P = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ E, IsScore P E ∧ ∀ α, 0 < α → a ≤ α → α ≤ b → ∀ φ, IsTest P α φ →
      (∫ x, φ x * R x ∂P) - (∫ x, min 1 (α * E x) * R x ∂P) ≤
        (∫ x, (thresholdTest P R hR hR0 hb hb1).test x * R x ∂P)/4 *
          max (1-α/b) (1-a/α) := by
  let pick := fun (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) => thresholdTest P R hR hR0 ht ht1
  let B := pick b hb hb1
  let M := ∫ x, B.test x * R x ∂P
  have hM : 0 < M := by
    have H := B.optimal hi (ψ := fun _ => b) measurable_const (fun _ => hb.le)
      (fun _ => hb1) (by simp)
    rw [integral_mul_const, hmR, one_mul] at H
    exact hb.trans_le (by simpa only [M, mul_comm] using H)
  have hs : ∃ (A : Ω → ℝ) (c : ℝ), IsTest P a A ∧ (∫ x, A x ∂P) = a ∧ 0 ≤ c ∧
      (∫ x, A x * R x ∂P) = c*a ∧
      ((∀ x, A x = 0) ∨ ∀ x, B.test x = A x ∨ R x ≤ c) ∧
      ∀ t (ht : 0 < t) (ht1 : t ≤ 1), a ≤ t → ∀ x, A x ≤ (pick t ht ht1).test x := by
    rcases ha.eq_or_lt with hzero|ha
    · subst a
      exact ⟨fun _ => 0, 0, zero_test le_rfl, by simp, le_rfl, by simp,
        Or.inl (fun _ => rfl), fun t ht ht1 _ x => (pick t ht ht1).nonneg x⟩
    let A := pick a ha (hab.trans hb1)
    let c := (∫ x, A.test x*R x ∂P)/a
    have hcut : A.cut ≤ c := by
      apply (le_div_iff₀ ha).mpr
      calc
        A.cut*a = ∫ x, A.cut*A.test x ∂P := by rw [integral_const_mul, A.mass]
        _ ≤ ∫ x, A.test x*R x ∂P := integral_mono (A.integrable.const_mul _)
            (integrable_test_mul A.measurable A.isTest.2.1 hi) (fun x => by
              rcases lt_or_ge (R x) A.cut with h|h
              · rw [A.below x h, zero_mul, mul_zero]
              · simpa [mul_comm] using mul_le_mul_of_nonneg_right h (A.nonneg x))
    refine ⟨A.test, c, A.isTest, A.mass, A.cut_nonneg.trans hcut, ?_, Or.inr ?_, ?_⟩
    · dsimp [c]; field_simp
    · intro x
      rcases le_or_gt (R x) c with h|h
      · exact Or.inr h
      · have hA := A.above x (hcut.trans_lt h)
        have hAB := thresholdTest_mono P R hR hR0 ha (hab.trans hb1) hb hb1 hab x
        change A.test x ≤ B.test x at hAB
        exact Or.inl (le_antisymm (by simpa [hA] using B.le_one x) hAB)
    · intro t ht ht1 hat x
      exact thresholdTest_mono P R hR hR0 ha (hab.trans hb1) ht ht1 hat x
  obtain ⟨A,c,hA,hmA,hc,hpool,horder,hAT⟩ := hs
  apply pooled_score (A := A) (B := B.test) (M := M) hR hi hR0 hA B.isTest
    hmA B.mass (hAT _ hb hb1 hab) hc hM rfl hpool hb horder
  intro α hα haα hαb φ hφ
  let T := pick α hα (hαb.trans hb1)
  refine ⟨T.test, T.isTest, T.mass, hAT _ hα (hαb.trans hb1) haα,
    thresholdTest_mono P R hR hR0 hα (hαb.trans hb1) hb hb1 hαb, ?_⟩
  simpa only [mul_comm] using T.optimal hi hφ.1 (fun x => (hφ.2.1 x).1)
    (fun x => (hφ.2.1 x).2) hφ.2.2

/-- The power cost of the same score is at most a quarter of the relative
width of the menu. -/
theorem density_upper {R : Ω → ℝ}
    (hR : Measurable R) (hi : Integrable R P) (hR0 : ∀ x, 0 ≤ R x)
    (hmR : ∫ x, R x ∂P = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ E, IsScore P E ∧ ∀ α, 0 < α → a ≤ α → α ≤ b → ∀ φ, IsTest P α φ →
      (∫ x, φ x * R x ∂P) - (∫ x, min 1 (α * E x) * R x ∂P) ≤ (1-a/b)/4 := by
  obtain ⟨E,hE,H⟩ := density_levelwise_upper hR hi hR0 hmR ha hab hb hb1
  refine ⟨E,hE,fun α hα haα hαb φ hφ => (H _ hα haα hαb _ hφ).trans ?_⟩
  let B := thresholdTest P R hR hR0 hb hb1
  have hm : (∫ x, B.test x*R x ∂P) ≤ 1 := by
    rw [← hmR]
    exact integral_mono (integrable_test_mul B.measurable B.isTest.2.1 hi)
      hi (fun x => mul_le_of_le_one_left (hR0 x) (B.le_one x))
  have hmax : max (1-α/b) (1-a/α) ≤ 1-a/b := by
    apply max_le
    · exact sub_le_sub_left (div_le_div_of_nonneg_right haα hb.le) _
    · exact sub_le_sub_left (div_le_div_of_nonneg_left ha hα hαb) _
  have hn : 0 ≤ max (1-α/b) (1-a/α) := le_trans
    (sub_nonneg.mpr ((div_le_one hb).mpr hαb)) (le_max_left _ _)
  calc
    _ ≤ 1/4 * max (1-α/b) (1-a/α) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (by norm_num)) hn
    _ ≤ 1/4 * (1-a/b) := mul_le_mul_of_nonneg_left hmax (by norm_num)
    _ = _ := by ring

end TruthMines.Results.PostHocOraclePowerLoss
