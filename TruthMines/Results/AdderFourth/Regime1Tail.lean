module

public import TruthMines.Results.AdderFourth.Regime1LDL

/-!
# Regime 1 Tail Verifier (`c ≥ 7/4`, `a ∈ (1, 61/50]`)

Certifies the homogeneous second-derivative inequality
`W1SecondDerivLHS v w c ≤ (1 + c²) / (1 + v.b c²)` across all `c ≥ 7/4` (`56/32`) and all
`88` parameter steps `kb ∈ {0, …, 87}` (`b ∈ (0, 11/50]`, `D = 400`) by splitting `[7/4, ∞)`
into 8 dyadic slices `[(56,58), (58,60), (60,64), (64,72), (72,84), (84,104), (104,128), (128,0)]`
(in units of `1/32`, with `0` denoting `+∞`).
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

open Finset Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

private theorem int_nonneg_of_div_S {z : ℤ} (h : (0 : ℝ) ≤ (z : ℝ) / (S : ℝ)) : 0 ≤ z := by
  have hS := S_real_pos
  have : (0 : ℝ) ≤ (z : ℝ) := by
    have := mul_le_mul_of_nonneg_right h hS.le
    rwa [zero_mul, div_mul_cancel₀ _ hS.ne'] at this
  exact_mod_cast this

theorem peelBindZ {x : ℤ} {k : ℤ → Bool} (h : bindZ x k = true) :
    ∃ y : ℤ, x = y ∧ k y = true :=
  ⟨x, rfl, by rwa [bindZ_eq] at h⟩

theorem peelBindZOpt {α : Type} {x : ℤ} {k : ℤ → Option α} {r : α} (h : bindZ x k = some r) :
    ∃ y : ℤ, x = y ∧ k y = some r :=
  ⟨x, rfl, by rwa [bindZ_eq] at h⟩

theorem peelBindIvOpt {α : Type} {x : ℤ × ℤ} {k : ℤ × ℤ → Option α} {r : α} (h : bindIv x k = some r) :
    ∃ a b : ℤ, x = (a, b) ∧ k (a, b) = some r :=
  ⟨x.1, x.2, (Prod.mk.eta (p := x)).symm, by rwa [bindIv_eq] at h⟩

theorem ite_true_opt {α : Type} {c : Prop} [Decidable c] {t e : Option α} {r : α}
    (hc : c) (h : (if c then t else e) = some r) : t = some r := by
  split_ifs at h; exact h

theorem ite_false_opt {α : Type} {c : Prop} [Decidable c] {t e : Option α} {r : α}
    (hc : ¬c) (h : (if c then t else e) = some r) : e = some r := by
  split_ifs at h; exact h

private theorem cast_le_divS {a b : ℤ} {x : ℝ} (h : a = b) (ha : x ≤ (a : ℝ) / S) : x ≤ (b : ℝ) / S := h ▸ ha
private theorem cast_ivMem {a b : ℤ × ℤ} {x : ℝ} (h : a = b) (ha : IvMem a x) : IvMem b x := h ▸ ha
private theorem ivMem_hi {l r : ℤ} {x : ℝ} (hm : IvMem (l, r) x) : x ≤ (r : ℝ) / S := hm.2

def bindOptBool {α : Type} (x : Option α) (f : α → Bool) : Bool :=
  match x with
  | none => false
  | some a => f a

theorem peelBindOptBool {α : Type} {x : Option α} {f : α → Bool}
    (h : bindOptBool x f = true) : ∃ a : α, x = some a ∧ f a = true := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- Left-hand side of the homogeneous second-derivative bound in `bounded_of_W1_second_deriv`. -/
noncomputable def W1SecondDerivLHS (v : Param) (w : Fin 4 → ℝ) (c : ℝ) : ℝ :=
  ∑ k : Count 4, ((ways k : ℝ) / (16 * v.g k)) *
    (∑ r : Fin 4, w r * Eta v.b r k) ^ 2 *
    (|1 + v.b * c * ((∑ r : Fin 4, w r * Eta v.b r k) / v.g k)| /
      Real.sqrt (1 + v.b * c ^ 2)) ^ ((1 - v.b) / v.b)

/-- Symmetric counterpart of `ratio_sq_sub_one_div_b_le` when `0 ≤ c ≤ cR ≤ X`. -/
theorem ratio_sq_sub_one_div_b_le_right {b c cR X : ℝ} (hb : 0 < b) (hc0 : 0 ≤ c)
    (hc : c ≤ cR) (hcR : cR ≤ X) {x : ℝ} (hx : |x| ≤ X) :
    (((1 + b * c * x) ^ 2 / (1 + b * c ^ 2)) - 1) / b ≤
      X ^ 2 - (X - cR) ^ 2 / (1 + b * cR ^ 2) := by
  have hbc : 0 ≤ b * c := mul_nonneg hb.le hc0
  have habs_le : (1 + b * c * x) ^ 2 ≤ (1 + b * c * X) ^ 2 := by
    have h1 : |1 + b * c * x| ≤ 1 + b * c * X := by
      refine (abs_add_le 1 (b * c * x)).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg hbc]
      linarith [mul_le_mul_of_nonneg_left hx hbc]
    rw [← sq_abs (1 + b * c * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hden_c : 0 < 1 + b * c ^ 2 := by positivity
  have hden_cR : 0 < 1 + b * cR ^ 2 := by positivity
  have hid : (((1 + b * c * X) ^ 2 / (1 + b * c ^ 2)) - 1) / b =
      X ^ 2 - (X - c) ^ 2 / (1 + b * c ^ 2) := by
    field_simp [hb.ne', hden_c.ne']; ring
  have hstep1 : (((1 + b * c * x) ^ 2 / (1 + b * c ^ 2)) - 1) / b ≤
      (((1 + b * c * X) ^ 2 / (1 + b * c ^ 2)) - 1) / b :=
    div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right habs_le hden_c.le) 1) hb.le
  rw [hid] at hstep1
  suffices hsub : (X - cR) ^ 2 / (1 + b * cR ^ 2) ≤ (X - c) ^ 2 / (1 + b * c ^ 2) by linarith
  rw [div_le_div_iff₀ hden_cR hden_c]
  suffices hnn : 0 ≤ (X - c) ^ 2 * (1 + b * cR ^ 2) - (X - cR) ^ 2 * (1 + b * c ^ 2) by linarith
  have hexact : (X - c) ^ 2 * (1 + b * cR ^ 2) - (X - cR) ^ 2 * (1 + b * c ^ 2) =
      (cR - c) * ((X - c) + (X - cR) + b * X * (cR * (X - c) + c * (X - cR))) := by ring
  rw [hexact]
  have : 0 ≤ cR - c := sub_nonneg.mpr hc
  have : 0 ≤ X - cR := sub_nonneg.mpr hcR
  have : 0 ≤ X - c := by linarith
  have : 0 ≤ cR := hc0.trans hc
  have : 0 ≤ X := this.trans hcR
  positivity

/-- Monotonicity of `c ↦ (1 + c²) / (1 + b c²)` for `0 ≤ cL ≤ c` and `0 < b < 1`. -/
theorem rhs_mono_c {b cL c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hcL0 : 0 ≤ cL) (hc : cL ≤ c) :
    (1 + cL ^ 2) / (1 + b * cL ^ 2) ≤ (1 + c ^ 2) / (1 + b * c ^ 2) := by
  have hdL : 0 < 1 + b * cL ^ 2 := by positivity
  have hdc : 0 < 1 + b * c ^ 2 := by positivity
  rw [div_le_div_iff₀ hdL hdc]
  have h1 : cL ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hcL0 hc 2
  have hid : (1 + c ^ 2) * (1 + b * cL ^ 2) - (1 + cL ^ 2) * (1 + b * c ^ 2) =
      (1 - b) * (c ^ 2 - cL ^ 2) := by ring
  nlinarith

/-- Integer upper bound on `max_{u² + v² = 1} (A u² + 2 B u v + C v²)` from interval bounds. -/
def quadIvMaxHi (q00 q01 q11 : ℤ × ℤ) : ℤ :=
  bindZ (max (iabs (q00.2 - q11.1)) (iabs (q00.1 - q11.2))) fun diff_max =>
  bindZ (max (iabs q01.1) (iabs q01.2)) fun q01_max =>
  bindZ (cdiv (diff_max * diff_max) S + 4 * cdiv (q01_max * q01_max) S) fun disc_hi =>
  cdiv (q00.2 + q11.2 + isqrtHi disc_hi) 2

theorem quadIvMaxHi_sound {q00 q01 q11 : ℤ × ℤ} {A B C u v : ℝ}
    (hA : IvMem q00 A) (hB : IvMem q01 B) (hC : IvMem q11 C) (huv : u ^ 2 + v ^ 2 = 1) :
    A * u ^ 2 + 2 * B * u * v + C * v ^ 2 ≤ (quadIvMaxHi q00 q01 q11 : ℝ) / (S : ℝ) := by
  unfold quadIvMaxHi; simp only [bindZ_eq]
  have hS := S_real_pos
  have hSi := S_int_pos
  set diff_max := max (iabs (q00.2 - q11.1)) (iabs (q00.1 - q11.2))
  set q01_max := max (iabs q01.1) (iabs q01.2)
  set disc_hi := cdiv (diff_max * diff_max) S + 4 * cdiv (q01_max * q01_max) S
  set lam_z := cdiv (q00.2 + q11.2 + isqrtHi disc_hi) 2
  have hdiff_abs : |A - C| ≤ (diff_max : ℝ) / S := by
    have h1 : ((q00.1 - q11.2 : ℤ) : ℝ) / S ≤ A - C := by push_cast; rw [sub_div]; linarith [hA.1, hC.2]
    have h2 : A - C ≤ ((q00.2 - q11.1 : ℤ) : ℝ) / S := by push_cast; rw [sub_div]; linarith [hA.2, hC.1]
    simp only [diff_max, iabs_eq, Int.cast_max, Int.cast_abs]
    rw [abs_le]
    constructor
    · have : -(max |((q00.2 - q11.1 : ℤ) : ℝ)| |((q00.1 - q11.2 : ℤ) : ℝ)| / S) ≤
          ((q00.1 - q11.2 : ℤ) : ℝ) / S := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by
          linarith [le_max_right |((q00.2 - q11.1 : ℤ) : ℝ)| |((q00.1 - q11.2 : ℤ) : ℝ)|,
            neg_le_abs ((q00.1 - q11.2 : ℤ) : ℝ)]) hS.le
      exact this.trans h1
    · exact h2.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hS.le)
  have hB_abs : |B| ≤ (q01_max : ℝ) / S := by
    simp only [q01_max, iabs_eq, Int.cast_max, Int.cast_abs]
    rw [abs_le]
    constructor
    · have : -(max |(q01.1 : ℝ)| |(q01.2 : ℝ)| / S) ≤ (q01.1 : ℝ) / S := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right
          (by linarith [le_max_left |(q01.1 : ℝ)| |(q01.2 : ℝ)|, neg_le_abs (q01.1 : ℝ)]) hS.le
      exact this.trans hB.1
    · exact hB.2.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hS.le)
  have hsq1 : (A - C) ^ 2 ≤ ((cdiv (diff_max * diff_max) S : ℤ) : ℝ) / S := by
    rw [← sq_abs (A - C)]
    have h1 : |A - C| ^ 2 ≤ ((diff_max : ℝ) / S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    have h2 := div_le_div_of_nonneg_right (le_cdiv (diff_max * diff_max) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; field_simp [hS.ne']
  have hsq2 : B ^ 2 ≤ ((cdiv (q01_max * q01_max) S : ℤ) : ℝ) / S := by
    rw [← sq_abs B]
    have h1 : |B| ^ 2 ≤ ((q01_max : ℝ) / S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB_abs 2
    have h2 := div_le_div_of_nonneg_right (le_cdiv (q01_max * q01_max) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; field_simp [hS.ne']
  have hdisc_le : (A - C) ^ 2 + 4 * B ^ 2 ≤ (disc_hi : ℝ) / S := by
    have : (disc_hi : ℝ) / S = ((cdiv (diff_max * diff_max) S : ℤ) : ℝ) / S +
        4 * (((cdiv (q01_max * q01_max) S : ℤ) : ℝ) / S) := by
      simp only [disc_hi]; push_cast; ring
    rw [this]; linarith
  have hdisc_nn : 0 ≤ disc_hi :=
    int_nonneg_of_div_S (le_trans (by positivity) hdisc_le)
  have hsqrt_le : Real.sqrt ((disc_hi : ℝ) / S) ≤ (isqrtHi disc_hi : ℝ) / S :=
    isqrtHi_sound hdisc_nn le_rfl
  have hdisc_sq : (disc_hi : ℝ) / S ≤ ((isqrtHi disc_hi : ℝ) / S) ^ 2 := by
    have h0 : 0 ≤ (disc_hi : ℝ) / S := div_nonneg (by exact_mod_cast hdisc_nn) hS.le
    calc (disc_hi : ℝ) / S = (Real.sqrt ((disc_hi : ℝ) / S)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ ((isqrtHi disc_hi : ℝ) / S) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have h2lam : ((q00.2 + q11.2 + isqrtHi disc_hi : ℤ) : ℝ) / S ≤ 2 * ((lam_z : ℝ) / S) := by
    have hc := div_le_div_of_nonneg_right
      (le_cdiv (q00.2 + q11.2 + isqrtHi disc_hi) 2 (by norm_num)) hS.le
    have heq : ((q00.2 + q11.2 + isqrtHi disc_hi : ℤ) : ℝ) / (2 : ℤ) / S =
        (((q00.2 + q11.2 + isqrtHi disc_hi : ℤ) : ℝ) / S) / 2 := by push_cast; ring
    rw [heq] at hc; linarith
  have hisqrt_nn : (0 : ℝ) ≤ (isqrtHi disc_hi : ℝ) / S :=
    div_nonneg (by exact_mod_cast isqrtHi_nonneg disc_hi) hS.le
  have hsum_hi : A + C + (isqrtHi disc_hi : ℝ) / S ≤ 2 * ((lam_z : ℝ) / S) := by
    have : ((q00.2 + q11.2 + isqrtHi disc_hi : ℤ) : ℝ) / S =
        (q00.2 : ℝ) / S + (q11.2 : ℝ) / S + (isqrtHi disc_hi : ℝ) / S := by
      push_cast; field_simp [hS.ne']
    linarith [hA.2, hC.2]
  refine quad_form_s1_le huv (by linarith) ?_
  have hgap : (isqrtHi disc_hi : ℝ) / S ≤ 2 * ((lam_z : ℝ) / S) - (A + C) := by linarith
  exact (hdisc_le.trans hdisc_sq).trans (pow_le_pow_left₀ hisqrt_nn hgap 2)

/-! ### Tail helper functions and modular soundness proofs -/

def tailGetDHi (X_hi cL cR bR : ℤ) : ℤ :=
  bindZ (cdiv (X_hi * X_hi) S) fun X2_hi =>
  if X_hi ≤ cL then
    bindZ (cL - X_hi) fun diff =>
    bindZ (fdiv (diff * diff) S) fun diff2_lo =>
    bindZ (S + cdiv (bR * cdiv (cL * cL) S) S) fun den_hi =>
    X2_hi - fdiv (diff2_lo * S) den_hi
  else if 0 < cR && cR ≤ X_hi then
    bindZ (X_hi - cR) fun diff =>
    bindZ (fdiv (diff * diff) S) fun diff2_lo =>
    bindZ (S + cdiv (bR * cdiv (cR * cR) S) S) fun den_hi =>
    X2_hi - fdiv (diff2_lo * S) den_hi
  else
    X2_hi

theorem tailGetDHi_sound {X_hi cL cR bR : ℤ} {b c x : ℝ}
    (hb0 : 0 < b) (hbR : b ≤ (bR : ℝ) / S)
    (hX0 : 0 ≤ X_hi) (hcL0 : 0 ≤ cL) (hcL : (cL : ℝ) / S ≤ c)
    (hcR : 0 < cR → c ≤ (cR : ℝ) / S) (hx : |x| ≤ (X_hi : ℝ) / S) :
    (((1 + b * c * x) ^ 2 / (1 + b * c ^ 2)) - 1) / b ≤
      (tailGetDHi X_hi cL cR bR : ℝ) / (S : ℝ) := by
  unfold tailGetDHi; simp only [bindZ_eq]
  have hS := S_real_pos
  have hSi := S_int_pos
  have hbR_nn : (0 : ℝ) ≤ (bR : ℝ) / S := hb0.le.trans hbR
  have hbR_int_nn : 0 ≤ bR := int_nonneg_of_div_S hbR_nn
  have hXR_nn : 0 ≤ (X_hi : ℝ) / S := div_nonneg (by exact_mod_cast hX0) hS.le
  have hc0 : 0 ≤ c := (div_nonneg (by exact_mod_cast hcL0) hS.le).trans hcL
  have hX2 : ((X_hi : ℝ) / S) ^ 2 ≤ ((cdiv (X_hi * X_hi) S : ℤ) : ℝ) / S := by
    have hc := div_le_div_of_nonneg_right (le_cdiv (X_hi * X_hi) S hSi) hS.le
    refine le_trans (le_of_eq ?_) hc; push_cast; field_simp [hS.ne']
  have hsub_lo : ∀ {u d : ℤ}, 0 ≤ d → 0 ≤ u →
      (((fdiv (fdiv (u * u) S * S) (S + cdiv (bR * cdiv (d * d) S) S) : ℤ) : ℝ) / S) ≤
        ((u : ℝ) / S) ^ 2 / (1 + b * ((d : ℝ) / S) ^ 2) := by
    intro u d hd0 hu0
    set u2_lo := fdiv (u * u) S
    set d2_hi := cdiv (d * d) S
    set den_hi := S + cdiv (bR * d2_hi) S
    have hd2_nn : 0 ≤ d2_hi := by
      unfold d2_hi cdiv; exact Int.ediv_nonneg (by nlinarith) hSi.le
    have hbd2_nn : 0 ≤ cdiv (bR * d2_hi) S := by
      unfold cdiv; exact Int.ediv_nonneg (by nlinarith [mul_nonneg hbR_int_nn hd2_nn]) hSi.le
    have hden_pos : 0 < den_hi := by omega
    have hu2_le : (u2_lo : ℝ) / S ≤ ((u : ℝ) / S) ^ 2 := by
      have hf := div_le_div_of_nonneg_right (fdiv_le (u * u) S hSi) hS.le
      refine hf.trans_eq ?_; push_cast; field_simp [hS.ne']
    have hu2_nn : 0 ≤ u2_lo := Int.ediv_nonneg (mul_nonneg hu0 hu0) hSi.le
    have hden_ge : 1 + b * ((d : ℝ) / S) ^ 2 ≤ (den_hi : ℝ) / S := by
      have hd2 : ((d : ℝ) / S) ^ 2 ≤ (d2_hi : ℝ) / S := by
        have hc := div_le_div_of_nonneg_right (le_cdiv (d * d) S hSi) hS.le
        refine le_trans (le_of_eq ?_) hc; push_cast; field_simp [hS.ne']
      have hbd : b * ((d : ℝ) / S) ^ 2 ≤ ((cdiv (bR * d2_hi) S : ℤ) : ℝ) / S := by
        have h1 : b * ((d : ℝ) / S) ^ 2 ≤ ((bR : ℝ) / S) * ((d2_hi : ℝ) / S) :=
          mul_le_mul hbR hd2 (sq_nonneg _) hbR_nn
        have h2 := div_le_div_of_nonneg_right (le_cdiv (bR * d2_hi) S hSi) hS.le
        refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
      have hsplit : (den_hi : ℝ) / S = 1 + ((cdiv (bR * d2_hi) S : ℤ) : ℝ) / S := by
        simp only [den_hi]; push_cast; field_simp [hS.ne']
      rw [hsplit]; linarith
    have hf1 := div_le_div_of_nonneg_right (fdiv_le (u2_lo * S) den_hi hden_pos) hS.le
    have hf1' : ((fdiv (u2_lo * S) den_hi : ℤ) : ℝ) / S ≤ ((u2_lo : ℝ) / S) / ((den_hi : ℝ) / S) := by
      refine hf1.trans_eq ?_
      have hdR : (den_hi : ℝ) ≠ 0 := (Int.cast_pos.mpr hden_pos).ne'
      push_cast; field_simp [hS.ne', hdR]
    have h1bd_pos : 0 < 1 + b * ((d : ℝ) / S) ^ 2 := by positivity
    have hq2 : ((u2_lo : ℝ) / S) / ((den_hi : ℝ) / S) ≤ ((u : ℝ) / S) ^ 2 / (1 + b * ((d : ℝ) / S) ^ 2) := by
      calc ((u2_lo : ℝ) / S) / ((den_hi : ℝ) / S)
          ≤ ((u2_lo : ℝ) / S) / (1 + b * ((d : ℝ) / S) ^ 2) :=
            div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hu2_nn) hS.le) h1bd_pos hden_ge
        _ ≤ ((u : ℝ) / S) ^ 2 / (1 + b * ((d : ℝ) / S) ^ 2) :=
            div_le_div_of_nonneg_right hu2_le h1bd_pos.le
    exact hf1'.trans hq2
  split_ifs with h1 h2
  · have hXcL : (X_hi : ℝ) / S ≤ (cL : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) hS.le
    have hmain := ratio_sq_sub_one_div_b_le hb0 hXR_nn hXcL hcL hx
    have hsub := hsub_lo hcL0 (by omega : 0 ≤ cL - X_hi)
    have hdiff_eq : ((cL - X_hi : ℤ) : ℝ) / S = (cL : ℝ) / S - (X_hi : ℝ) / S := by
      push_cast; rw [sub_div]
    rw [hdiff_eq] at hsub
    refine hmain.trans ?_
    push_cast; rw [sub_div]; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hcR_le_X : (cR : ℝ) / S ≤ (X_hi : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2.2) hS.le
    have hmain := ratio_sq_sub_one_div_b_le_right hb0 hc0 (hcR h2.1) hcR_le_X hx
    have hsub := hsub_lo (by omega : 0 ≤ cR) (by omega : 0 ≤ X_hi - cR)
    have hdiff_eq : ((X_hi - cR : ℤ) : ℝ) / S = (X_hi : ℝ) / S - (cR : ℝ) / S := by
      push_cast; rw [sub_div]
    rw [hdiff_eq] at hsub
    refine hmain.trans ?_
    push_cast; rw [sub_div]; linarith
  · exact (ratio_sq_sub_one_div_b_le_sq hb0 hc0 hx).trans hX2

def tailPowDHi (d_hi bL bR : ℤ) : Option ℤ :=
  if d_hi ≤ 0 then some S
  else if cdiv (bR * d_hi) S > (3 * S) / 2 then none
  else
    bindZ (d_hi - fdiv (bL * fdiv (d_hi * d_hi) S) (5 * S)) fun q_hi =>
    if q_hi < 0 || bL > S then none
    else
      bindZ (cdiv ((S - bL) * q_hi) (2 * S)) fun e_hi =>
      if e_hi > 16 * S then none
      else some (expIvScalar e_hi).2

theorem tailPowDHi_sound {d_hi bL bR f_hi : ℤ} {b r d : ℝ}
    (hb0 : 0 < b) (hb : b ≤ 11 / 50) (_hbL0 : 0 ≤ bL) (hb_mem : IvMem (bL, bR) b)
    (hr0 : 0 ≤ r) (hr2 : r ^ 2 = 1 + b * d) (hd : d ≤ (d_hi : ℝ) / S)
    (hok : tailPowDHi d_hi bL bR = some f_hi) :
    0 ≤ f_hi ∧ r ^ ((1 - b) / b) ≤ (f_hi : ℝ) / (S : ℝ) := by
  unfold tailPowDHi at hok; simp only [bindZ_eq] at hok
  have hS := S_real_pos
  have hSi := S_int_pos
  have hp_pos : 0 < (1 - b) / b := div_pos (by linarith) hb0
  have hp2_pos : 0 < (1 - b) / (2 * b) := div_pos (by linarith) (by linarith)
  split_ifs at hok with hd0 hbd_gt hq_lt he_gt
  · injection hok with heq; subst heq
    refine ⟨hSi.le, ?_⟩
    rw [div_self hS.ne']
    have hd_nonpos : d ≤ 0 := hd.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd0) hS.le)
    have hr2_le1 : r ^ 2 ≤ 1 := by rw [hr2]; nlinarith
    have hr_le1 : r ≤ 1 := by nlinarith
    exact rpow_le_one hr0 hr_le1 hp_pos.le
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hq_lt
    injection hok with heq; subst heq
    set q_hi := d_hi - fdiv (bL * fdiv (d_hi * d_hi) S) (5 * S)
    set e_hi := cdiv ((S - bL) * q_hi) (2 * S)
    have he_nn : 0 ≤ e_hi := by
      unfold e_hi cdiv
      have : 0 ≤ (S - bL) * q_hi := mul_nonneg (by omega) hq_lt.1
      exact Int.ediv_nonneg (by omega) (by linarith)
    have he_16 : |e_hi| ≤ 16 * S := by rw [abs_of_nonneg he_nn]; omega
    have hexp_mem := (expIvScalar_sound he_16).2
    have hexp_ge1 : (1 : ℝ) ≤ ((expIvScalar e_hi).2 : ℝ) / S := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((e_hi : ℝ) / S) := Real.exp_le_exp.mpr (div_nonneg (by exact_mod_cast he_nn) hS.le)
        _ ≤ ((expIvScalar e_hi).2 : ℝ) / S := hexp_mem.2
    have hf_nn : 0 ≤ (expIvScalar e_hi).2 :=
      int_nonneg_of_div_S (le_trans zero_le_one hexp_ge1)
    refine ⟨hf_nn, ?_⟩
    by_cases hr_le1 : r ≤ 1
    · exact (rpow_le_one hr0 hr_le1 hp_pos.le).trans hexp_ge1
    · have hr_gt1 : 1 < r := lt_of_not_ge hr_le1
      have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
      have hr2_gt1 : 1 < r ^ 2 := by nlinarith
      have hd_pos : 0 < d := by nlinarith [hr2]
      have hd1_le : b * ((d_hi : ℝ) / S) ≤ 3 / 2 := by
        have hbd_le := not_lt.mp hbd_gt
        have hd_hi_pos : 0 < d_hi := not_le.mp hd0
        have h1 : b * ((d_hi : ℝ) / S) ≤ ((bR : ℝ) / S) * ((d_hi : ℝ) / S) :=
          mul_le_mul_of_nonneg_right hb_mem.2 (div_nonneg (by exact_mod_cast hd_hi_pos.le) hS.le)
        have h2 := div_le_div_of_nonneg_right (le_cdiv (bR * d_hi) S hSi) hS.le
        have h2' : ((bR : ℝ) / S) * ((d_hi : ℝ) / S) ≤ ((cdiv (bR * d_hi) S : ℤ) : ℝ) / S := by
          refine le_trans (le_of_eq ?_) h2; push_cast; ring
        have h3 : (((3 * S) / 2 : ℤ) : ℝ) / S ≤ 3 / 2 := by unfold S iaffScale; norm_num
        exact (h1.trans h2').trans ((div_le_div_of_nonneg_right (by exact_mod_cast hbd_le) hS.le).trans h3)
      have hbd_le : b * d ≤ 3 / 2 := (mul_le_mul_of_nonneg_left hd hb0.le).trans hd1_le
      have hquint := log_one_add_le_quint (mul_nonneg hb0.le hd_pos.le) hbd_le
      have hlog_div : Real.log (1 + b * d) / b ≤ (d_hi : ℝ) / S - b * ((d_hi : ℝ) / S) ^ 2 / 5 := by
        have h1 : Real.log (1 + b * d) / b ≤ d - b * d ^ 2 / 5 := by
          have := div_le_div_of_nonneg_right hquint hb0.le
          refine this.trans_eq ?_; field_simp [hb0.ne']
        have hmono : d - b * d ^ 2 / 5 ≤ (d_hi : ℝ) / S - b * ((d_hi : ℝ) / S) ^ 2 / 5 := by
          have hid : ((d_hi : ℝ) / S - b * ((d_hi : ℝ) / S) ^ 2 / 5) - (d - b * d ^ 2 / 5) =
              ((d_hi : ℝ) / S - d) * (1 - (b * ((d_hi : ℝ) / S) + b * d) / 5) := by ring
          nlinarith
        exact h1.trans hmono
      have hq_ge : (d_hi : ℝ) / S - b * ((d_hi : ℝ) / S) ^ 2 / 5 ≤ (q_hi : ℝ) / S := by
        have hf1 := div_le_div_of_nonneg_right (fdiv_le (d_hi * d_hi) S hSi) hS.le
        have hf1_nn : 0 ≤ fdiv (d_hi * d_hi) S := Int.ediv_nonneg (by nlinarith) hSi.le
        have hf2 := div_le_div_of_nonneg_right
          (fdiv_le (bL * fdiv (d_hi * d_hi) S) (5 * S) (by linarith)) hS.le
        have hf2' : ((fdiv (bL * fdiv (d_hi * d_hi) S) (5 * S) : ℤ) : ℝ) / S ≤
            ((bL : ℝ) / S) * (((fdiv (d_hi * d_hi) S : ℤ) : ℝ) / S) / 5 := by
          refine hf2.trans_eq ?_; push_cast; field_simp [hS.ne']
        have hf1' : ((fdiv (d_hi * d_hi) S : ℤ) : ℝ) / S ≤ ((d_hi : ℝ) / S) ^ 2 := by
          refine hf1.trans_eq ?_; push_cast; field_simp [hS.ne']
        have hmul : ((bL : ℝ) / S) * (((fdiv (d_hi * d_hi) S : ℤ) : ℝ) / S) ≤ b * ((d_hi : ℝ) / S) ^ 2 :=
          mul_le_mul hb_mem.1 hf1' (div_nonneg (by exact_mod_cast hf1_nn) hS.le) hb0.le
        have hq_eq : (q_hi : ℝ) / S = (d_hi : ℝ) / S -
            ((fdiv (bL * fdiv (d_hi * d_hi) S) (5 * S) : ℤ) : ℝ) / S := by
          simp only [q_hi]; push_cast; rw [sub_div]
        rw [hq_eq]; linarith
      have hexp_arg : ((1 - b) / (2 * b)) * Real.log (1 + b * d) ≤ (e_hi : ℝ) / S := by
        have h1 : ((1 - b) / (2 * b)) * Real.log (1 + b * d) =
            ((1 - b) / 2) * (Real.log (1 + b * d) / b) := by ring
        rw [h1]
        have h2 : ((1 - b) / 2) * (Real.log (1 + b * d) / b) ≤
            ((1 - (bL : ℝ) / S) / 2) * ((q_hi : ℝ) / S) :=
          mul_le_mul (by linarith [hb_mem.1]) (hlog_div.trans hq_ge)
            (by have := Real.log_pos hr2_gt1; rw [hr2] at this; exact div_nonneg this.le hb0.le)
            (by linarith [hb_mem.1, hb])
        have hc := div_le_div_of_nonneg_right (le_cdiv ((S - bL) * q_hi) (2 * S) (by linarith)) hS.le
        refine h2.trans (le_trans (le_of_eq ?_) hc); push_cast; field_simp [hS.ne']
      have hrpow_eq : r ^ ((1 - b) / b) = Real.exp (((1 - b) / (2 * b)) * Real.log (1 + b * d)) := by
        rw [rpow_def_of_pos hr_pos]
        congr 1
        have hlog2 : Real.log (1 + b * d) = 2 * Real.log r := by
          rw [← hr2, Real.log_pow]; push_cast; rfl
        rw [hlog2]; ring
      rw [hrpow_eq]
      exact (Real.exp_le_exp.mpr hexp_arg).trans hexp_mem.2

def tailNegCase2 (r2_c2 fn_c1 bL : ℤ) : Option ℤ :=
  if r2_c2 ≤ S then some (max fn_c1 S)
  else if bL ≤ 0 then none
  else
    bindZ (r2_c2 - S) fun wd =>
    if wd > (3 * S) / 2 then none
    else
      bindZ (wd - fdiv (wd * wd) (5 * S)) fun qd =>
      if qd < 0 then none
      else
        bindZ (cdiv ((S - bL) * qd) (2 * bL)) fun e_c2 =>
        if e_c2 > 16 * S then none
        else some (max fn_c1 (expIvScalar e_c2).2)

def tailNegHi (X_hi cL cR bL bR : ℤ) : Option ℤ :=
  if bR > S then none
  else
    bindZ (-fdiv (fdiv (cL * cL) S * S) (S + cdiv (bR * cdiv (cL * cL) S) S)) fun d_c1 =>
    bindZ (cdiv ((S - bR) * d_c1) (2 * S)) fun e_c1 =>
    if iabs e_c1 > 16 * S then none
    else
      bindZ (expIvScalar e_c1).2 fun fn_c1 =>
      if 0 < cR then
        bindZ (cdiv (bR * cdiv (cR * X_hi) S) S) fun bcX_hi =>
        if bcX_hi ≤ S then some fn_c1
        else
          bindZ (cdiv ((bcX_hi - S) * (bcX_hi - S)) S) fun num2_hi =>
          bindZ (S + fdiv (bL * fdiv (cL * cL) S) S) fun den_lo =>
          bindZ (cdiv (num2_hi * S) den_lo) fun r2_c2 =>
          tailNegCase2 r2_c2 fn_c1 bL
      else
        bindZ (cdiv (bR * cdiv (X_hi * X_hi) S) S) fun r2_c2 =>
        tailNegCase2 r2_c2 fn_c1 bL

private theorem tailNegCase2_ge {r2_c2 fn_c1 bL res : ℤ} (hfn_c1_nn : 0 ≤ fn_c1)
    (hok : tailNegCase2 r2_c2 fn_c1 bL = some res) :
    0 ≤ res ∧ fn_c1 ≤ res := by
  unfold tailNegCase2 at hok
  by_cases hr2S : r2_c2 ≤ S
  · replace hok := ite_true_opt hr2S hok; injection hok with heq; subst heq
    exact ⟨le_trans hfn_c1_nn (le_max_left _ _), le_max_left _ _⟩
  · replace hok := ite_false_opt hr2S hok
    obtain ⟨_, hok⟩ := ite_none_some hok
    obtain ⟨wd, _, hok⟩ := peelBindZOpt hok
    obtain ⟨_, hok⟩ := ite_none_some hok
    obtain ⟨qd, _, hok⟩ := peelBindZOpt hok
    obtain ⟨_, hok⟩ := ite_none_some hok
    obtain ⟨e_c2, _, hok⟩ := peelBindZOpt hok
    obtain ⟨_, hok⟩ := ite_none_some hok
    injection hok with heq; subst heq
    exact ⟨le_trans hfn_c1_nn (le_max_left _ _), le_max_left _ _⟩

private theorem tailNegHi_case2_finish {r2_c2 fn_c1 bL bR res : ℤ} {b r : ℝ}
    (hb0 : 0 < b) (hb : b ≤ 11 / 50) (hbR_le_S : bR ≤ S)
    (hb_mem : IvMem (bL, bR) b) (hfn_c1_nn : 0 ≤ fn_c1)
    (hr0 : 0 ≤ r) (hr2_le : r ^ 2 ≤ (r2_c2 : ℝ) / S)
    (hok : tailNegCase2 r2_c2 fn_c1 bL = some res) :
    0 ≤ res ∧ r ^ ((1 - b) / b) ≤ (res : ℝ) / (S : ℝ) := by
  unfold tailNegCase2 at hok
  have hS := S_real_pos
  have hSi := S_int_pos
  have hp_pos : 0 < (1 - b) / b := div_pos (by linarith) hb0
  by_cases hr2S : r2_c2 ≤ S
  · replace hok := ite_true_opt hr2S hok
    injection hok with heq; subst heq
    refine ⟨le_trans hfn_c1_nn (le_max_left _ _), ?_⟩
    have hr2_le1 : r ^ 2 ≤ 1 := hr2_le.trans ((div_le_one hS).mpr (by exact_mod_cast hr2S))
    have hr_le1 : r ≤ 1 := by nlinarith
    calc r ^ ((1 - b) / b) ≤ 1 := rpow_le_one hr0 hr_le1 hp_pos.le
      _ = (S : ℝ) / S := (div_self hS.ne').symm
      _ ≤ ((max fn_c1 S : ℤ) : ℝ) / S :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right fn_c1 S) hS.le
  · replace hok := ite_false_opt hr2S hok
    obtain ⟨hbL_np, hok⟩ := ite_none_some hok
    have hbL_pos : 0 < bL := lt_of_not_ge hbL_np
    obtain ⟨wd, hwd_eq, hok⟩ := peelBindZOpt hok
    obtain ⟨hwd_gt, hok⟩ := ite_none_some hok
    obtain ⟨qd, hqd_eq, hok⟩ := peelBindZOpt hok
    obtain ⟨hqd_lt, hok⟩ := ite_none_some hok
    obtain ⟨e_c2, he_c2_eq, hok⟩ := peelBindZOpt hok
    obtain ⟨he_gt, hok⟩ := ite_none_some hok
    injection hok with heq; subst heq
    have hqd_nn : 0 ≤ qd := not_lt.mp hqd_lt
    have he_nn : 0 ≤ e_c2 := by
      rw [← he_c2_eq]; unfold cdiv
      have : 0 ≤ (S - bL) * qd := mul_nonneg (by
        have : (bL : ℝ) ≤ (bR : ℝ) := (div_le_div_iff_of_pos_right hS).mp (hb_mem.1.trans hb_mem.2)
        have : bL ≤ bR := by exact_mod_cast this
        omega) hqd_nn
      exact Int.ediv_nonneg (by omega) (by omega)
    have he_16 : |e_c2| ≤ 16 * S := by rw [abs_of_nonneg he_nn]; exact not_lt.mp he_gt
    have hexp_mem := (expIvScalar_sound he_16).2
    have hexp_ge1 : (1 : ℝ) ≤ ((expIvScalar e_c2).2 : ℝ) / S := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((e_c2 : ℝ) / S) := Real.exp_le_exp.mpr (div_nonneg (by exact_mod_cast he_nn) hS.le)
        _ ≤ ((expIvScalar e_c2).2 : ℝ) / S := hexp_mem.2
    refine ⟨le_trans hfn_c1_nn (le_max_left _ _), ?_⟩
    have hmax_ge : ((expIvScalar e_c2).2 : ℝ) / S ≤ ((max fn_c1 (expIvScalar e_c2).2 : ℤ) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_max_right fn_c1 _) hS.le
    by_cases hr_le1 : r ≤ 1
    · exact (rpow_le_one hr0 hr_le1 hp_pos.le).trans (hexp_ge1.trans hmax_ge)
    · have hr_gt1 : 1 < r := lt_of_not_ge hr_le1
      have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
      have hwd_pos : 0 < wd := by omega
      have hwd_le : (wd : ℝ) / S ≤ 3 / 2 := by
        have h1 : (wd : ℝ) / S ≤ (((3 * S) / 2 : ℤ) : ℝ) / S :=
          div_le_div_of_nonneg_right (by exact_mod_cast not_lt.mp hwd_gt) hS.le
        exact h1.trans (by unfold S iaffScale; norm_num)
      have hr2_bound : r ^ 2 ≤ 1 + (wd : ℝ) / S := by
        refine hr2_le.trans_eq ?_; rw [← hwd_eq]; push_cast; field_simp [hS.ne']; ring
      have hlog_le : Real.log (r ^ 2) ≤ (qd : ℝ) / S := by
        have h1 := (Real.log_le_log (sq_pos_of_pos hr_pos) hr2_bound).trans
          (log_one_add_le_quint (div_nonneg (by exact_mod_cast hwd_pos.le) hS.le) hwd_le)
        have hf := div_le_div_of_nonneg_right (fdiv_le (wd * wd) (5 * S) (by linarith)) hS.le
        have hf' : ((fdiv (wd * wd) (5 * S) : ℤ) : ℝ) / S ≤ ((wd : ℝ) / S) ^ 2 / 5 := by
          refine hf.trans_eq ?_; push_cast; field_simp [hS.ne']
        have hq_eq : (qd : ℝ) / S = (wd : ℝ) / S - ((fdiv (wd * wd) (5 * S) : ℤ) : ℝ) / S := by
          rw [← hqd_eq]; push_cast; rw [sub_div]
        rw [hq_eq]; linarith
      have hexp_arg : ((1 - b) / (2 * b)) * Real.log (r ^ 2) ≤ (e_c2 : ℝ) / S := by
        rw [← he_c2_eq]
        have hbL_real_pos : (0 : ℝ) < (bL : ℝ) := Int.cast_pos.mpr hbL_pos
        have h1 : (1 - b) / (2 * b) ≤ (1 - (bL : ℝ) / S) / (2 * ((bL : ℝ) / S)) := by
          have hbL_div_pos : 0 < (bL : ℝ) / S := div_pos hbL_real_pos hS
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [hb_mem.1]
        have hlog_pos : 0 ≤ Real.log (r ^ 2) := (Real.log_pos (by nlinarith : 1 < r ^ 2)).le
        have h2 := mul_le_mul h1 hlog_le hlog_pos
          (div_nonneg (by linarith [hb_mem.1, hb]) (by positivity))
        have hc := div_le_div_of_nonneg_right
          (le_cdiv ((S - bL) * qd) (2 * bL) (by omega)) hS.le
        refine h2.trans (le_trans (le_of_eq ?_) hc)
        push_cast; field_simp [hS.ne', hbL_real_pos.ne']
      have hrpow_eq : r ^ ((1 - b) / b) = Real.exp (((1 - b) / (2 * b)) * Real.log (r ^ 2)) := by
        rw [rpow_def_of_pos hr_pos]; congr 1
        rw [Real.log_pow]; push_cast; ring
      rw [hrpow_eq]
      exact ((Real.exp_le_exp.mpr hexp_arg).trans hexp_mem.2).trans hmax_ge

theorem tailNegHi_sound {X_hi cL cR bL bR fn : ℤ} {b c x : ℝ}
    (hb0 : 0 < b) (hb : b ≤ 11 / 50) (hbL0 : 0 ≤ bL) (hb_mem : IvMem (bL, bR) b)
    (hX0 : 0 ≤ X_hi) (hcL0 : 0 ≤ cL) (hcL : (cL : ℝ) / S ≤ c)
    (hcR : 0 < cR → c ≤ (cR : ℝ) / S) (hx_lo : -((X_hi : ℝ) / S) ≤ x) (hx_hi : x ≤ 0)
    (hok : tailNegHi X_hi cL cR bL bR = some fn) :
    0 ≤ fn ∧ (|1 + b * c * x| / Real.sqrt (1 + b * c ^ 2)) ^ ((1 - b) / b) ≤ (fn : ℝ) / (S : ℝ) := by
  unfold tailNegHi at hok
  have hS := S_real_pos
  have hSi := S_int_pos
  have hc0 : 0 ≤ c := (div_nonneg (by exact_mod_cast hcL0) hS.le).trans hcL
  have hden_pos : 0 < 1 + b * c ^ 2 := by positivity
  have hR_pos : 0 < Real.sqrt (1 + b * c ^ 2) := Real.sqrt_pos.mpr hden_pos
  let r := |1 + b * c * x| / Real.sqrt (1 + b * c ^ 2)
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg _) hR_pos.le
  have hr2 : r ^ 2 = (1 + b * c * x) ^ 2 / (1 + b * c ^ 2) := by
    simp only [r, div_pow, sq_abs, Real.sq_sqrt hden_pos.le]
  obtain ⟨hbR_gt, hok⟩ := ite_none_some hok
  have hbR_le_S : bR ≤ S := not_lt.mp hbR_gt
  have hbR_int_nn : 0 ≤ bR := int_nonneg_of_div_S (hb0.le.trans hb_mem.2)
  obtain ⟨d_c1, hd_c1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨e_c1, he_c1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨he1_gt, hok⟩ := ite_none_some hok
  have he1_16 : |e_c1| ≤ 16 * S := by rw [← iabs_eq]; exact not_lt.mp he1_gt
  obtain ⟨fn_c1, hfn_c1_eq, hok⟩ := peelBindZOpt hok
  have hfn_c1_hi : Real.exp ((e_c1 : ℝ) / S) ≤ (fn_c1 : ℝ) / S :=
    hfn_c1_eq ▸ (expIvScalar_sound he1_16).2.2
  clear hfn_c1_eq
  have hfn_c1_nn : 0 ≤ fn_c1 :=
    int_nonneg_of_div_S ((Real.exp_pos _).le.trans hfn_c1_hi)
  -- Proof that Case 1 (`0 ≤ 1 + b * c * x`) always satisfies `r^((1-b)/b) ≤ fn_c1 / S`:
  have hcase1 : 0 ≤ 1 + b * c * x → r ^ ((1 - b) / b) ≤ (fn_c1 : ℝ) / S := by
    intro h1bcx
    by_cases hzero : 1 + b * c * x = 0
    · have hr_zero : r = 0 := by simp [r, hzero]
      rw [hr_zero, zero_rpow (div_pos (by linarith) hb0).ne']
      exact div_nonneg (by exact_mod_cast hfn_c1_nn) hS.le
    · have hpos : 0 < 1 + b * c * x := lt_of_le_of_ne h1bcx (Ne.symm hzero)
      have hr_pos : 0 < r := div_pos (abs_pos.mpr hpos.ne') hR_pos
      have h1bcx_le1 : 1 + b * c * x ≤ 1 := by nlinarith [mul_nonneg hb0.le hc0]
      have hr2_le_inv : r ^ 2 ≤ 1 / (1 + b * c ^ 2) := by
        rw [hr2]; exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
      let cL2_lo := fdiv (cL * cL) S
      let cL2_hi := cdiv (cL * cL) S
      let den_hi := S + cdiv (bR * cL2_hi) S
      have hcL2_nn : 0 ≤ cL2_hi := by unfold cL2_hi cdiv; exact Int.ediv_nonneg (by nlinarith) hSi.le
      have hbd2_nn : 0 ≤ cdiv (bR * cL2_hi) S := by
        unfold cdiv; exact Int.ediv_nonneg (by nlinarith [mul_nonneg hbR_int_nn hcL2_nn]) hSi.le
      have hden_hi_pos : 0 < den_hi := by omega
      have hsub_lo : ((-d_c1 : ℤ) : ℝ) / S ≤ c ^ 2 / (1 + b * c ^ 2) := by
        have hcL_sq : ((cL : ℝ) / S) ^ 2 ≤ c ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hcL0) hS.le) hcL 2
        have hcL2_lo_le : (cL2_lo : ℝ) / S ≤ ((cL : ℝ) / S) ^ 2 := by
          have hf := div_le_div_of_nonneg_right (fdiv_le (cL * cL) S hSi) hS.le
          refine hf.trans_eq ?_; push_cast; field_simp [hS.ne']
        have hcL2_lo_nn : 0 ≤ cL2_lo := Int.ediv_nonneg (mul_nonneg hcL0 hcL0) hSi.le
        have hden_ge : 1 + b * ((cL : ℝ) / S) ^ 2 ≤ (den_hi : ℝ) / S := by
          have hd2 : ((cL : ℝ) / S) ^ 2 ≤ (cL2_hi : ℝ) / S := by
            have hc := div_le_div_of_nonneg_right (le_cdiv (cL * cL) S hSi) hS.le
            refine le_trans (le_of_eq ?_) hc; push_cast; field_simp [hS.ne']
          have hbd : b * ((cL : ℝ) / S) ^ 2 ≤ ((cdiv (bR * cL2_hi) S : ℤ) : ℝ) / S := by
            have h1 := mul_le_mul hb_mem.2 hd2 (sq_nonneg _) (hb0.le.trans hb_mem.2)
            have h2 := div_le_div_of_nonneg_right (le_cdiv (bR * cL2_hi) S hSi) hS.le
            refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
          have hsplit : (den_hi : ℝ) / S = 1 + ((cdiv (bR * cL2_hi) S : ℤ) : ℝ) / S := by
            simp only [den_hi]; push_cast; field_simp [hS.ne']
          rw [hsplit]; linarith
        have hf1 := div_le_div_of_nonneg_right (fdiv_le (cL2_lo * S) den_hi hden_hi_pos) hS.le
        have hf1' : ((-d_c1 : ℤ) : ℝ) / S ≤ ((cL2_lo : ℝ) / S) / ((den_hi : ℝ) / S) := by
          rw [← hd_c1_eq, neg_neg]
          refine hf1.trans_eq ?_
          have hdR : (den_hi : ℝ) ≠ 0 := (Int.cast_pos.mpr hden_hi_pos).ne'
          push_cast; field_simp [hS.ne', hdR]
        have h1bcL_pos : 0 < 1 + b * ((cL : ℝ) / S) ^ 2 := by positivity
        have hmono : ((cL : ℝ) / S) ^ 2 / (1 + b * ((cL : ℝ) / S) ^ 2) ≤ c ^ 2 / (1 + b * c ^ 2) := by
          rw [div_le_div_iff₀ h1bcL_pos hden_pos]; nlinarith
        exact hf1'.trans ((div_le_div_of_nonneg_left
          (div_nonneg (by exact_mod_cast hcL2_lo_nn) hS.le) h1bcL_pos hden_ge).trans
          ((div_le_div_of_nonneg_right hcL2_lo_le h1bcL_pos.le).trans hmono))
      have hr2_le_d : r ^ 2 ≤ 1 + b * ((d_c1 : ℝ) / S) := by
        have hid : 1 / (1 + b * c ^ 2) = 1 - b * (c ^ 2 / (1 + b * c ^ 2)) := by
          field_simp [hden_pos.ne']; ring
        rw [hid] at hr2_le_inv
        have : -((d_c1 : ℝ) / S) ≤ c ^ 2 / (1 + b * c ^ 2) := by
          simpa [neg_div] using hsub_lo
        nlinarith
      have hlog_r2 : Real.log (r ^ 2) ≤ b * ((d_c1 : ℝ) / S) := by
        calc Real.log (r ^ 2) ≤ r ^ 2 - 1 := Real.log_le_sub_one_of_pos (sq_pos_of_pos hr_pos)
          _ ≤ b * ((d_c1 : ℝ) / S) := by linarith
      have hd_c1_np : d_c1 ≤ 0 := by
        rw [← hd_c1_eq]
        have : 0 ≤ fdiv (fdiv (cL * cL) S * S) (S + cdiv (bR * cdiv (cL * cL) S) S) :=
          Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_nonneg hcL0 hcL0) hSi.le) hSi.le) hden_hi_pos.le
        linarith
      have hexp_arg : ((1 - b) / (2 * b)) * Real.log (r ^ 2) ≤ (e_c1 : ℝ) / S := by
        rw [← he_c1_eq]
        have h1 : ((1 - b) / (2 * b)) * Real.log (r ^ 2) ≤ ((1 - b) / 2) * ((d_c1 : ℝ) / S) := by
          have : (1 - b) / (2 * b) * (b * ((d_c1 : ℝ) / S)) = ((1 - b) / 2) * ((d_c1 : ℝ) / S) := by
            field_simp [hb0.ne']
          rw [← this]
          exact mul_le_mul_of_nonneg_left hlog_r2 (div_nonneg (by linarith) (by linarith))
        have h2 : ((1 - b) / 2) * ((d_c1 : ℝ) / S) ≤ ((1 - (bR : ℝ) / S) / 2) * ((d_c1 : ℝ) / S) :=
          mul_le_mul_of_nonpos_right (by linarith [hb_mem.2])
            (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd_c1_np) hS.le)
        have hc := div_le_div_of_nonneg_right (le_cdiv ((S - bR) * d_c1) (2 * S) (by linarith)) hS.le
        refine h1.trans (h2.trans (le_trans (le_of_eq ?_) hc)); push_cast; field_simp [hS.ne']
      have hrpow_eq : r ^ ((1 - b) / b) = Real.exp (((1 - b) / (2 * b)) * Real.log (r ^ 2)) := by
        rw [rpow_def_of_pos hr_pos]; congr 1; rw [Real.log_pow]; push_cast; ring
      rw [hrpow_eq]
      exact (Real.exp_le_exp.mpr hexp_arg).trans hfn_c1_hi
  -- Now dispatch on `0 < cR` vs `cR ≤ 0`:
  by_cases hcR_pos : 0 < cR
  · replace hok := ite_true_opt hcR_pos hok
    obtain ⟨bcX_hi, hbcX_eq, hok⟩ := peelBindZOpt hok
    by_cases hbcX_leS : bcX_hi ≤ S
    · replace hok := ite_true_opt hbcX_leS hok
      injection hok with heq; subst heq
      refine ⟨hfn_c1_nn, ?_⟩
      rcases le_or_gt 0 (1 + b * c * x) with h1 | h1
      · exact hcase1 h1
      · exfalso
        have hbcX : b * c * ((X_hi : ℝ) / S) ≤ 1 := by
          have h1' : c * ((X_hi : ℝ) / S) ≤ ((cdiv (cR * X_hi) S : ℤ) : ℝ) / S := by
            have ha := mul_le_mul (hcR hcR_pos) (le_refl ((X_hi : ℝ) / S))
              (div_nonneg (by exact_mod_cast hX0) hS.le) (div_nonneg (by exact_mod_cast hcR_pos.le) hS.le)
            have hb' := div_le_div_of_nonneg_right (le_cdiv (cR * X_hi) S hSi) hS.le
            refine ha.trans (le_trans (le_of_eq ?_) hb'); push_cast; ring
          have h2' : b * (c * ((X_hi : ℝ) / S)) ≤ (bcX_hi : ℝ) / S := by
            rw [← hbcX_eq]
            have ha := mul_le_mul hb_mem.2 h1' (mul_nonneg hc0 (div_nonneg (by exact_mod_cast hX0) hS.le))
              (hb0.le.trans hb_mem.2)
            have hb' := div_le_div_of_nonneg_right (le_cdiv (bR * cdiv (cR * X_hi) S) S hSi) hS.le
            refine ha.trans (le_trans (le_of_eq ?_) hb'); push_cast; ring
          have h3' : (bcX_hi : ℝ) / S ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hbcX_leS)
          linarith
        have : -b * c * ((X_hi : ℝ) / S) ≤ b * c * x := by
          have := mul_le_mul_of_nonneg_left hx_lo (mul_nonneg hb0.le hc0)
          linarith
        linarith
    · replace hok := ite_false_opt hbcX_leS hok
      obtain ⟨num2_hi, hnum2_eq, hok⟩ := peelBindZOpt hok
      obtain ⟨den_lo, hden_lo_eq, hok⟩ := peelBindZOpt hok
      obtain ⟨r2_c2, hr2_c2_eq, hok⟩ := peelBindZOpt hok
      rcases le_or_gt 0 (1 + b * c * x) with h1 | h1
      · obtain ⟨hfn_nn, hfn_ge⟩ := tailNegCase2_ge hfn_c1_nn hok
        exact ⟨hfn_nn, (hcase1 h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hfn_ge) hS.le)⟩
      · refine tailNegHi_case2_finish hb0 hb hbR_le_S hb_mem hfn_c1_nn hr0 ?_ hok
        have hbcX : b * c * ((X_hi : ℝ) / S) ≤ (bcX_hi : ℝ) / S := by
          rw [← hbcX_eq]
          have h1' : c * ((X_hi : ℝ) / S) ≤ ((cdiv (cR * X_hi) S : ℤ) : ℝ) / S := by
            have ha := mul_le_mul (hcR hcR_pos) (le_refl ((X_hi : ℝ) / S))
              (div_nonneg (by exact_mod_cast hX0) hS.le) (div_nonneg (by exact_mod_cast hcR_pos.le) hS.le)
            have hb' := div_le_div_of_nonneg_right (le_cdiv (cR * X_hi) S hSi) hS.le
            refine ha.trans (le_trans (le_of_eq ?_) hb'); push_cast; ring
          have ha := mul_le_mul hb_mem.2 h1' (mul_nonneg hc0 (div_nonneg (by exact_mod_cast hX0) hS.le))
            (hb0.le.trans hb_mem.2)
          have hb' := div_le_div_of_nonneg_right (le_cdiv (bR * cdiv (cR * X_hi) S) S hSi) hS.le
          rw [mul_assoc]; refine ha.trans (le_trans (le_of_eq ?_) hb'); push_cast; ring
        have hnum_le : (1 + b * c * x) ^ 2 ≤ (num2_hi : ℝ) / S := by
          rw [← hnum2_eq]
          have hneg : 0 < -(1 + b * c * x) := by linarith
          have hle1 : -(1 + b * c * x) ≤ ((bcX_hi - S : ℤ) : ℝ) / S := by
            have hx1 := mul_le_mul_of_nonneg_left hx_lo (mul_nonneg hb0.le hc0)
            have hsub : ((bcX_hi - S : ℤ) : ℝ) / S = (bcX_hi : ℝ) / S - 1 := by
              push_cast; field_simp [hS.ne']
            rw [hsub]; linarith
          have hsq : (1 + b * c * x) ^ 2 ≤ (((bcX_hi - S : ℤ) : ℝ) / S) ^ 2 := by
            calc (1 + b * c * x) ^ 2 = (-(1 + b * c * x)) ^ 2 := by ring
              _ ≤ (((bcX_hi - S : ℤ) : ℝ) / S) ^ 2 := pow_le_pow_left₀ hneg.le hle1 2
          have hc := div_le_div_of_nonneg_right (le_cdiv ((bcX_hi - S) * (bcX_hi - S)) S hSi) hS.le
          refine hsq.trans (le_trans (le_of_eq ?_) hc); push_cast; field_simp [hS.ne']
        have hden_lo_pos : 0 < den_lo := by
          rw [← hden_lo_eq]
          have : 0 ≤ fdiv (bL * fdiv (cL * cL) S) S :=
            Int.ediv_nonneg (mul_nonneg hbL0 (Int.ediv_nonneg (mul_nonneg hcL0 hcL0) hSi.le)) hSi.le
          omega
        have hden_ge : (den_lo : ℝ) / S ≤ 1 + b * c ^ 2 := by
          have hf1 := div_le_div_of_nonneg_right (fdiv_le (cL * cL) S hSi) hS.le
          have hf1' : ((fdiv (cL * cL) S : ℤ) : ℝ) / S ≤ c ^ 2 := by
            refine (hf1.trans_eq (by push_cast; field_simp [hS.ne'])).trans
              (pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hcL0) hS.le) hcL 2)
          have hf2 := div_le_div_of_nonneg_right (fdiv_le (bL * fdiv (cL * cL) S) S hSi) hS.le
          have hf2' : ((fdiv (bL * fdiv (cL * cL) S) S : ℤ) : ℝ) / S ≤ b * c ^ 2 := by
            refine (hf2.trans_eq (by push_cast; ring)).trans
              (mul_le_mul hb_mem.1 hf1'
                (div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_nonneg hcL0 hcL0) hSi.le) hS.le) hb0.le)
          have hsplit : (den_lo : ℝ) / S = 1 + ((fdiv (bL * fdiv (cL * cL) S) S : ℤ) : ℝ) / S := by
            rw [← hden_lo_eq]; push_cast; field_simp [hS.ne']
          rw [hsplit]; linarith
        rw [hr2, ← hr2_c2_eq]
        have hnum_nn : 0 ≤ (num2_hi : ℝ) / S := le_trans (sq_nonneg _) hnum_le
        have hq1 : (1 + b * c * x) ^ 2 / (1 + b * c ^ 2) ≤ ((num2_hi : ℝ) / S) / ((den_lo : ℝ) / S) :=
          (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
            (div_le_div_of_nonneg_left hnum_nn (div_pos (Int.cast_pos.mpr hden_lo_pos) hS) hden_ge)
        have hc := div_le_div_of_nonneg_right (le_cdiv (num2_hi * S) den_lo hden_lo_pos) hS.le
        refine hq1.trans (le_trans (le_of_eq ?_) hc)
        have hdR : (den_lo : ℝ) ≠ 0 := (Int.cast_pos.mpr hden_lo_pos).ne'
        push_cast; field_simp [hS.ne', hdR]
  · replace hok := ite_false_opt hcR_pos hok
    obtain ⟨r2_c2, hr2_c2_eq, hok⟩ := peelBindZOpt hok
    rcases le_or_gt 0 (1 + b * c * x) with h1 | h1
    · obtain ⟨hfn_nn, hfn_ge⟩ := tailNegCase2_ge hfn_c1_nn hok
      exact ⟨hfn_nn, (hcase1 h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hfn_ge) hS.le)⟩
    · refine tailNegHi_case2_finish hb0 hb hbR_le_S hb_mem hfn_c1_nn hr0 ?_ hok
      have hneg : 0 < -(1 + b * c * x) := by linarith
      have hle_bcX : -(1 + b * c * x) ≤ b * c * ((X_hi : ℝ) / S) - 1 := by
        have := mul_le_mul_of_nonneg_left hx_lo (mul_nonneg hb0.le hc0)
        linarith
      have hbcX_gt1 : 1 < b * c * ((X_hi : ℝ) / S) := by linarith
      have hsq_lt : (1 + b * c * x) ^ 2 ≤ (b * c * ((X_hi : ℝ) / S)) ^ 2 := by
        have h1' : (1 + b * c * x) ^ 2 ≤ (b * c * ((X_hi : ℝ) / S) - 1) ^ 2 := by
          calc (1 + b * c * x) ^ 2 = (-(1 + b * c * x)) ^ 2 := by ring
            _ ≤ (b * c * ((X_hi : ℝ) / S) - 1) ^ 2 := pow_le_pow_left₀ hneg.le hle_bcX 2
        nlinarith
      have hdiv_le : (1 + b * c * x) ^ 2 / (1 + b * c ^ 2) ≤ b * ((X_hi : ℝ) / S) ^ 2 := by
        rw [div_le_iff₀ hden_pos]
        have : (b * c * ((X_hi : ℝ) / S)) ^ 2 = b * ((X_hi : ℝ) / S) ^ 2 * (b * c ^ 2) := by ring
        nlinarith [mul_nonneg hb0.le (sq_nonneg ((X_hi : ℝ) / S))]
      rw [hr2, ← hr2_c2_eq]
      have hX2 : ((X_hi : ℝ) / S) ^ 2 ≤ ((cdiv (X_hi * X_hi) S : ℤ) : ℝ) / S := by
        have hc := div_le_div_of_nonneg_right (le_cdiv (X_hi * X_hi) S hSi) hS.le
        refine le_trans (le_of_eq ?_) hc; push_cast; field_simp [hS.ne']
      have hbX2 := mul_le_mul hb_mem.2 hX2 (sq_nonneg _) (hb0.le.trans hb_mem.2)
      have hc2 := div_le_div_of_nonneg_right (le_cdiv (bR * cdiv (X_hi * X_hi) S) S hSi) hS.le
      refine hdiv_le.trans (hbX2.trans (le_trans (le_of_eq ?_) hc2)); push_cast; ring

/-! ### Per-`kb` precomputed context and 8-slice tail checker -/

structure TailCtx where
  bL : ℤ
  bR : ℤ
  wtR0 : ℤ
  wtR1 : ℤ
  wtR2 : ℤ
  meR0 : ℤ
  meR1 : ℤ
  meR2 : ℤ
  smeR0 : ℤ
  smeR1 : ℤ
  smoR0 : ℤ
  smoR1 : ℤ
  X0 : ℤ
  Xe0 : ℤ
  X1 : ℤ
  Xe1 : ℤ
  X2 : ℤ
  m0_00 : ℤ × ℤ
  m0_01 : ℤ × ℤ
  m0_11 : ℤ × ℤ
  m1_00 : ℤ × ℤ
  m1_01 : ℤ × ℤ
  m1_11 : ℤ × ℤ

def mkTailCtx (kb : Nat) : Option TailCtx :=
  bindZ (fdiv ((kb : ℤ) * S) 400) fun bL =>
  bindZ (cdiv (((kb : ℤ) + 1) * S) 400) fun bR =>
  bindZ (fdiv (bL * LN4_L) S) fun u4L =>
  bindZ (cdiv (bR * LN4_R) S) fun u4R =>
  bindZ (fdiv (bL * LN6_L) S) fun u6L =>
  bindZ (cdiv (bR * LN6_R) S) fun u6R =>
  bindZ (fdiv (bL * LN32_L) S) fun u32L =>
  bindZ (cdiv (bR * LN32_R) S) fun u32R =>
  if u6R > 16 * S || u4R > 16 * S || u32R > 16 * S then none
  else
    bindZ (expIvScalar u4L).1 fun t1L =>
    bindZ (expIvScalar u4R).2 fun t1R =>
    bindZ (expIvScalar u6L).1 fun t2L =>
    bindZ (expIvScalar u6R).2 fun t2R =>
    bindZ (expIvScalar u32L).1 fun r32L =>
    bindZ (expIvScalar u32R).2 fun r32R =>
    if t1L ≤ 0 || t2L ≤ 0 || r32L ≤ 0 then none
    else
      bindZ (cdiv (S * S) r32L) fun r23R =>
      bindZ (cdiv (2 * S + 8 * t1R + 6 * t2R) 16) fun invGR0 =>
      bindZ (cdiv (2 * cdiv (S * S) t1L + 8 * S + 6 * r32R) 16) fun invGR1 =>
      bindZ (cdiv (2 * cdiv (S * S) t2L + 8 * r23R + 6 * S) 16) fun invGR2 =>
      bindZ (cdiv (256 * S + 100 * bR) 1000) fun meR0 =>
      bindZ (cdiv (160 * S + 100 * bR) 1000) fun meR1 =>
      bindZ (cdiv (224 * S + 100 * bR) 1000) fun meR2 =>
      bindZ (cdiv (4192 * S - 4000 * bL) 1000) fun moR0 =>
      bindZ (cdiv (1048 * S - 200 * bL) 1000) fun moR1 =>
      bindZ (isqrtHi meR0) fun smeR0 =>
      bindZ (isqrtHi meR1) fun smeR1 =>
      bindZ (isqrtHi meR2) fun smeR2 =>
      bindZ (isqrtHi moR0) fun smoR0 =>
      bindZ (isqrtHi moR1) fun smoR1 =>
      bindZ (isqrtLo (fdiv (236 * S - 150 * bR) 1000)) fun Lo00_L =>
      bindZ (isqrtHi (cdiv (236 * S - 150 * bL) 1000)) fun Lo00_R =>
      if Lo00_L ≤ 0 then none
      else
        bindZ (fdiv (-50 * bR * S) (1000 * Lo00_L)) fun Lo10_L =>
        bindZ (cdiv (-50 * bL * S) (1000 * Lo00_R)) fun Lo10_R =>
        bindZ (isqrtLo (fdiv (26 * S) 1000 - cdiv (Lo10_L * Lo10_L) S)) fun Lo11_L =>
        bindZ (isqrtHi (cdiv (26 * S) 1000 - fdiv (Lo10_R * Lo10_R) S)) fun Lo11_R =>
        bindIv (-4 * Lo00_R - 4 * Lo10_R, -4 * Lo00_L - 4 * Lo10_L) fun v0_0 =>
        bindIv (-4 * Lo11_R, -4 * Lo11_L) fun v0_1 =>
        bindIv (-2 * Lo00_R + 2 * Lo10_L, -2 * Lo00_L + 2 * Lo10_R) fun v1_0 =>
        bindIv (2 * Lo11_L, 2 * Lo11_R) fun v1_1 =>
        bindZ (isqrtHi (meR0 + moR0)) fun sm2_0 =>
        bindZ (isqrtHi (meR1 + moR1)) fun sm2_1 =>
        some
          { bL := bL
            bR := bR
            wtR0 := cdiv (1 * invGR0) 16
            wtR1 := cdiv (4 * invGR1) 16
            wtR2 := cdiv (6 * invGR2) 16
            meR0 := meR0
            meR1 := meR1
            meR2 := meR2
            smeR0 := smeR0
            smeR1 := smeR1
            smoR0 := smoR0
            smoR1 := smoR1
            X0 := cdiv (sm2_0 * invGR0) S
            Xe0 := cdiv (smeR0 * invGR0) S
            X1 := cdiv (sm2_1 * invGR1) S
            Xe1 := cdiv (smeR1 * invGR1) S
            X2 := cdiv (smeR2 * invGR2) S
            m0_00 := ivSq v0_0
            m0_01 := ivMul v0_0 v0_1
            m0_11 := ivSq v0_1
            m1_00 := ivSq v1_0
            m1_01 := ivMul v1_0 v1_1
            m1_11 := ivSq v1_1 }

def TailCtx.Valid (ctx : TailCtx) (v : Param) : Prop :=
  0 ≤ ctx.bL ∧ IvMem (ctx.bL, ctx.bR) v.b ∧
  1 / (16 * v.g 0) ≤ (ctx.wtR0 : ℝ) / S ∧
  4 / (16 * v.g 1) ≤ (ctx.wtR1 : ℝ) / S ∧
  6 / (16 * v.g 2) ≤ (ctx.wtR2 : ℝ) / S ∧
  meVal v.b 0 ≤ (ctx.meR0 : ℝ) / S ∧
  meVal v.b 1 ≤ (ctx.meR1 : ℝ) / S ∧
  meVal v.b 2 ≤ (ctx.meR2 : ℝ) / S ∧
  Real.sqrt (meVal v.b 0) ≤ (ctx.smeR0 : ℝ) / S ∧
  Real.sqrt (meVal v.b 1) ≤ (ctx.smeR1 : ℝ) / S ∧
  Real.sqrt (moVal v.b 0) ≤ (ctx.smoR0 : ℝ) / S ∧
  Real.sqrt (moVal v.b 1) ≤ (ctx.smoR1 : ℝ) / S ∧
  0 ≤ ctx.X0 ∧ Real.sqrt (meVal v.b 0 + moVal v.b 0) / v.g 0 ≤ (ctx.X0 : ℝ) / S ∧
  0 ≤ ctx.Xe0 ∧ Real.sqrt (meVal v.b 0) / v.g 0 ≤ (ctx.Xe0 : ℝ) / S ∧
  0 ≤ ctx.X1 ∧ Real.sqrt (meVal v.b 1 + moVal v.b 1) / v.g 1 ≤ (ctx.X1 : ℝ) / S ∧
  0 ≤ ctx.Xe1 ∧ Real.sqrt (meVal v.b 1) / v.g 1 ≤ (ctx.Xe1 : ℝ) / S ∧
  0 ≤ ctx.X2 ∧ Real.sqrt (meVal v.b 2) / v.g 2 ≤ (ctx.X2 : ℝ) / S ∧
  IvMem ctx.m0_00 ((-4 * Lo00 v.b - 4 * Lo10 v.b) ^ 2) ∧
  IvMem ctx.m0_01 ((-4 * Lo00 v.b - 4 * Lo10 v.b) * (-4 * Lo11 v.b)) ∧
  IvMem ctx.m0_11 ((-4 * Lo11 v.b) ^ 2) ∧
  IvMem ctx.m1_00 ((-2 * Lo00 v.b + 2 * Lo10 v.b) ^ 2) ∧
  IvMem ctx.m1_01 ((-2 * Lo00 v.b + 2 * Lo10 v.b) * (2 * Lo11 v.b)) ∧
  IvMem ctx.m1_11 ((2 * Lo11 v.b) ^ 2)

theorem mkTailCtx_sound {kb : Nat} {ctx : TailCtx} {v : Param}
    (hb : v.b ≤ 11 / 50)
    (hb_step : (kb : ℝ) / 400 ≤ v.b ∧ v.b ≤ ((kb : ℝ) + 1) / 400)
    (hok : mkTailCtx kb = some ctx) :
    ctx.Valid v := by
  unfold mkTailCtx at hok
  have hS := S_real_pos
  have hSi := S_int_pos
  obtain ⟨bL, hbL_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨bR, hbR_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨u4L, hu4L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨u4R, hu4R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨u6L, hu6L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨u6R, hu6R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨u32L, hu32L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨u32R, hu32R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨hu_guard, hok⟩ := ite_none_some hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt, not_lt] at hu_guard
  obtain ⟨⟨hu6R, hu4R⟩, hu32R⟩ := hu_guard
  obtain ⟨t1L, ht1L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨t1R, ht1R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨t2L, ht2L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨t2R, ht2R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨r32L, hr32L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨r32R, hr32R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨ht_guard, hok⟩ := ite_none_some hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at ht_guard
  obtain ⟨⟨ht1L_pos, ht2L_pos⟩, hr32L_pos⟩ := ht_guard
  obtain ⟨r23R, hr23R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨invGR0, hinv0_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨invGR1, hinv1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨invGR2, hinv2_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨meR0, hmeR0_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨meR1, hmeR1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨meR2, hmeR2_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨moR0, hmoR0_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨moR1, hmoR1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨smeR0, hsmeR0_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨smeR1, hsmeR1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨smeR2, hsmeR2_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨smoR0, hsmoR0_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨smoR1, hsmoR1_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨Lo00_L, hLo00_L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨Lo00_R, hLo00_R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨hLo00_np, hok⟩ := ite_none_some hok
  have hLo00_pos : 0 < Lo00_L := lt_of_not_ge hLo00_np
  obtain ⟨Lo10_L, hLo10_L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨Lo10_R, hLo10_R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨Lo11_L, hLo11_L_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨Lo11_R, hLo11_R_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨v00a, v00b, hv0_0_eq, hok⟩ := peelBindIvOpt hok
  obtain ⟨v01a, v01b, hv0_1_eq, hok⟩ := peelBindIvOpt hok
  obtain ⟨v10a, v10b, hv1_0_eq, hok⟩ := peelBindIvOpt hok
  obtain ⟨v11a, v11b, hv1_1_eq, hok⟩ := peelBindIvOpt hok
  obtain ⟨sm2_0, hsm2_0_eq, hok⟩ := peelBindZOpt hok
  obtain ⟨sm2_1, hsm2_1_eq, hok⟩ := peelBindZOpt hok
  injection hok with hctx_def; clear hok
  obtain ⟨hbL0, hb_mem, hg0_raw, hg1_raw, hg2_raw⟩ :=
    step400_invG_bounds (v := v) hb_step.1 hb_step.2
      hbL_eq hbR_eq hu4L_eq hu4R_eq hu6L_eq hu6R_eq hu32L_eq hu32R_eq
      hu6R hu4R hu32R ht1L_eq ht1R_eq ht2L_eq ht2R_eq hr32L_eq hr32R_eq
      ht1L_pos ht2L_pos hr32L_pos
  have hg0_hi : 1 / v.g 0 ≤ (invGR0 : ℝ) / S := cast_le_divS hinv0_eq (ivMem_hi hg0_raw)
  have hg1_hi : 1 / v.g 1 ≤ (invGR1 : ℝ) / S := cast_le_divS hinv1_eq (ivMem_hi hg1_raw)
  have hg2_hi : 1 / v.g 2 ≤ (invGR2 : ℝ) / S :=
    cast_le_divS ((congrArg (fun z ↦ cdiv (2 * cdiv (S * S) t2L + 8 * z + 6 * S) 16) hr23R_eq).trans hinv2_eq)
      (ivMem_hi hg2_raw)
  clear hg0_raw hg1_raw hg2_raw
    hbL_eq hbR_eq hu4L_eq hu4R_eq hu6L_eq hu6R_eq hu32L_eq hu32R_eq
    ht1L_eq ht1R_eq ht2L_eq ht2R_eq hr32L_eq hr32R_eq hr23R_eq hinv0_eq hinv1_eq hinv2_eq
  obtain ⟨hme0_raw, hme1_raw, hme2_raw, hmo0_raw, hmo1_raw⟩ := step400_me_mo_bounds hb_mem
  have hme0 : meVal v.b 0 ≤ (meR0 : ℝ) / S := cast_le_divS hmeR0_eq hme0_raw
  have hme1 : meVal v.b 1 ≤ (meR1 : ℝ) / S := cast_le_divS hmeR1_eq hme1_raw
  have hme2 : meVal v.b 2 ≤ (meR2 : ℝ) / S := cast_le_divS hmeR2_eq hme2_raw
  have hmo0 : moVal v.b 0 ≤ (moR0 : ℝ) / S := cast_le_divS hmoR0_eq hmo0_raw
  have hmo1 : moVal v.b 1 ≤ (moR1 : ℝ) / S := cast_le_divS hmoR1_eq hmo1_raw
  clear hme0_raw hme1_raw hme2_raw hmo0_raw hmo1_raw hmeR0_eq hmeR1_eq hmeR2_eq hmoR0_eq hmoR1_eq
  obtain ⟨hv00_raw, hv01_raw, hv10_raw, hv11_raw⟩ :=
    oddGram_iv_bounds v.hb0 hb hbL0 hb_mem
      hLo00_L_eq hLo00_R_eq hLo00_pos hLo10_L_eq hLo10_R_eq hLo11_L_eq hLo11_R_eq
  have hv00 : IvMem (v00a, v00b) (-4 * Lo00 v.b - 4 * Lo10 v.b) := cast_ivMem hv0_0_eq hv00_raw
  have hv01 : IvMem (v01a, v01b) (-4 * Lo11 v.b) := cast_ivMem hv0_1_eq hv01_raw
  have hv10 : IvMem (v10a, v10b) (-2 * Lo00 v.b + 2 * Lo10 v.b) := cast_ivMem hv1_0_eq hv10_raw
  have hv11 : IvMem (v11a, v11b) (2 * Lo11 v.b) := cast_ivMem hv1_1_eq hv11_raw
  clear hv00_raw hv01_raw hv10_raw hv11_raw
    hLo00_L_eq hLo00_R_eq hLo10_L_eq hLo10_R_eq hLo11_L_eq hLo11_R_eq
    hv0_0_eq hv0_1_eq hv1_0_eq hv1_1_eq
  have hme0_nn : 0 ≤ meVal v.b 0 := by simp [meVal]; linarith [v.hb0]
  have hme1_nn : 0 ≤ meVal v.b 1 := by simp [meVal]; linarith [v.hb0]
  have hme2_nn : 0 ≤ meVal v.b 2 := by simp [meVal]; linarith [v.hb0]
  have hmo0_nn : 0 ≤ moVal v.b 0 := by simp [moVal]; linarith [hb]
  have hmo1_nn : 0 ≤ moVal v.b 1 := by simp [moVal]; linarith [hb]
  have hnn_of_le : ∀ {z : ℤ} {x : ℝ}, 0 ≤ x → x ≤ (z : ℝ) / S → 0 ≤ z := fun hx0 hxz ↦
    int_nonneg_of_div_S (hx0.trans hxz)
  have hsme : ∀ {m s : ℤ} {x : ℝ}, isqrtHi m = s → 0 ≤ x → x ≤ (m : ℝ) / S → Real.sqrt x ≤ (s : ℝ) / S :=
    fun heq hx hxm ↦ cast_le_divS heq (isqrtHi_sound (hnn_of_le hx hxm) hxm)
  have hsme0 := hsme hsmeR0_eq hme0_nn hme0
  have hsme1 := hsme hsmeR1_eq hme1_nn hme1
  have hsme2 := hsme hsmeR2_eq hme2_nn hme2
  have hsmo0 := hsme hsmoR0_eq hmo0_nn hmo0
  have hsmo1 := hsme hsmoR1_eq hmo1_nn hmo1
  have hm2_0 : meVal v.b 0 + moVal v.b 0 ≤ ((meR0 + moR0 : ℤ) : ℝ) / S := by
    push_cast; rw [add_div]; linarith
  have hm2_1 : meVal v.b 1 + moVal v.b 1 ≤ ((meR1 + moR1 : ℤ) : ℝ) / S := by
    push_cast; rw [add_div]; linarith
  have hsm2_0 := hsme hsm2_0_eq (add_nonneg hme0_nn hmo0_nn) hm2_0
  have hsm2_1 := hsme hsm2_1_eq (add_nonneg hme1_nn hmo1_nn) hm2_1
  clear hsmeR0_eq hsmeR1_eq hsmeR2_eq hsmoR0_eq hsmoR1_eq hsm2_0_eq hsm2_1_eq
  have hwt : ∀ (w : ℤ) {invR : ℤ} {g : ℝ}, 0 ≤ w → 0 < g → 1 / g ≤ (invR : ℝ) / S →
      (w : ℝ) / (16 * g) ≤ ((cdiv (w * invR) 16 : ℤ) : ℝ) / S := by
    intro w invR g hw0 hg hinv
    have h1 : (w : ℝ) / (16 * g) = ((w : ℝ) / 16) * (1 / g) := by ring
    rw [h1]
    have h2 : ((w : ℝ) / 16) * (1 / g) ≤ ((w : ℝ) / 16) * ((invR : ℝ) / S) :=
      mul_le_mul_of_nonneg_left hinv (div_nonneg (by exact_mod_cast hw0) (by norm_num))
    have hc := div_le_div_of_nonneg_right (le_cdiv (w * invR) 16 (by norm_num)) hS.le
    refine h2.trans (le_trans (le_of_eq ?_) hc); push_cast; ring
  have hX : ∀ {s invR : ℤ} {x g : ℝ}, 0 ≤ x → 0 < g → x ≤ (s : ℝ) / S → 1 / g ≤ (invR : ℝ) / S →
      0 ≤ cdiv (s * invR) S ∧ x / g ≤ ((cdiv (s * invR) S : ℤ) : ℝ) / S := by
    intro s invR x g hx0 hg hxs hinv
    have hs_nn := hnn_of_le hx0 hxs
    have hinv_nn := hnn_of_le (by positivity) hinv
    refine ⟨by unfold cdiv; exact Int.ediv_nonneg (by nlinarith [mul_nonneg hs_nn hinv_nn]) hSi.le, ?_⟩
    rw [div_eq_mul_one_div]
    have h1 := mul_le_mul hxs hinv (by positivity) (div_nonneg (by exact_mod_cast hs_nn) hS.le)
    have h2 := div_le_div_of_nonneg_right (le_cdiv (s * invR) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  obtain ⟨hX0_nn, hX0⟩ := hX (Real.sqrt_nonneg _) (v.g_pos 0) hsm2_0 hg0_hi
  obtain ⟨hXe0_nn, hXe0⟩ := hX (Real.sqrt_nonneg _) (v.g_pos 0) hsme0 hg0_hi
  obtain ⟨hX1_nn, hX1⟩ := hX (Real.sqrt_nonneg _) (v.g_pos 1) hsm2_1 hg1_hi
  obtain ⟨hXe1_nn, hXe1⟩ := hX (Real.sqrt_nonneg _) (v.g_pos 1) hsme1 hg1_hi
  obtain ⟨hX2_nn, hX2⟩ := hX (Real.sqrt_nonneg _) (v.g_pos 2) hsme2 hg2_hi
  have hwt0 : 1 / (16 * v.g 0) ≤ ((cdiv (1 * invGR0) 16 : ℤ) : ℝ) / S := by
    simpa only [Int.cast_one] using hwt 1 (by norm_num) (v.g_pos 0) hg0_hi
  have hwt1 : 4 / (16 * v.g 1) ≤ ((cdiv (4 * invGR1) 16 : ℤ) : ℝ) / S := by
    simpa only [Int.cast_ofNat] using hwt 4 (by norm_num) (v.g_pos 1) hg1_hi
  have hwt2 : 6 / (16 * v.g 2) ≤ ((cdiv (6 * invGR2) 16 : ℤ) : ℝ) / S := by
    simpa only [Int.cast_ofNat] using hwt 6 (by norm_num) (v.g_pos 2) hg2_hi
  rw [← hctx_def]
  exact ⟨hbL0, hb_mem, hwt0, hwt1, hwt2,
    hme0, hme1, hme2, hsme0, hsme1, hsmo0, hsmo1,
    hX0_nn, hX0, hXe0_nn, hXe0, hX1_nn, hX1, hXe1_nn, hXe1, hX2_nn, hX2,
    ivSq_mem hv00, ivMul_mem hv00 hv01, ivSq_mem hv01,
    ivSq_mem hv10, ivMul_mem hv10 hv11, ivSq_mem hv11⟩

def checkTailSliceCtx (ctx : TailCtx) (nL nR : ℤ) : Bool :=
  bindZ ((nL * S) / 32) fun cL =>
  bindZ ((nR * S) / 32) fun cR =>
  bindOptBool (tailPowDHi (tailGetDHi ctx.X0 cL cR ctx.bR) ctx.bL ctx.bR) fun fc0 =>
  bindOptBool (tailPowDHi (tailGetDHi ctx.Xe0 cL cR ctx.bR) ctx.bL ctx.bR) fun fde0 =>
  bindOptBool (tailNegHi ctx.X0 cL cR ctx.bL ctx.bR) fun fn0_raw =>
  bindOptBool (tailPowDHi (tailGetDHi ctx.X1 cL cR ctx.bR) ctx.bL ctx.bR) fun fc1 =>
  bindOptBool (tailPowDHi (tailGetDHi ctx.Xe1 cL cR ctx.bR) ctx.bL ctx.bR) fun fde1 =>
  bindOptBool (tailNegHi ctx.X1 cL cR ctx.bL ctx.bR) fun fn1_raw =>
  bindOptBool (tailPowDHi (tailGetDHi ctx.X2 cL cR ctx.bR) ctx.bL ctx.bR) fun f2 =>
  bindZ (min fc0 fn0_raw) fun fn0 =>
  bindZ (min fc1 fn1_raw) fun fn1 =>
  bindZ (fc0 + fn0 + max 0 (fde0 - fn0)) fun ce0 =>
  bindZ (fc1 + fn1 + max 0 (fde1 - fn1)) fun ce1 =>
  bindZ (cdiv (ctx.wtR2 * cdiv (ctx.meR2 * f2) S) S +
         cdiv (ctx.wtR0 * cdiv (ce0 * ctx.meR0) S) S +
         cdiv (ctx.wtR1 * cdiv (ce1 * ctx.meR1) S) S) fun A_re2 =>
  bindZ (cdiv (ctx.wtR0 * cdiv ((fc0 - fn0) * cdiv (ctx.smeR0 * ctx.smoR0) S) S) S +
         cdiv (ctx.wtR1 * cdiv ((fc1 - fn1) * cdiv (ctx.smeR1 * ctx.smoR1) S) S) S) fun B_cross =>
  bindZ (cdiv (ctx.wtR0 * (fc0 + fn0)) S) fun cf0 =>
  bindZ (cdiv (ctx.wtR1 * (fc1 + fn1)) S) fun cf1 =>
  let q00 : ℤ × ℤ := (fdiv (cf0 * ctx.m0_00.1) S + fdiv (cf1 * ctx.m1_00.1) S,
                       cdiv (cf0 * ctx.m0_00.2) S + cdiv (cf1 * ctx.m1_00.2) S)
  let q01 : ℤ × ℤ := (fdiv (cf0 * ctx.m0_01.1) S + fdiv (cf1 * ctx.m1_01.1) S,
                       cdiv (cf0 * ctx.m0_01.2) S + cdiv (cf1 * ctx.m1_01.2) S)
  let q11 : ℤ × ℤ := (fdiv (cf0 * ctx.m0_11.1) S + fdiv (cf1 * ctx.m1_11.1) S,
                       cdiv (cf0 * ctx.m0_11.2) S + cdiv (cf1 * ctx.m1_11.2) S)
  bindZ (quadIvMaxHi q00 q01 q11) fun C_ro2 =>
  bindZ (quadIvMaxHi (A_re2, A_re2) (B_cross, B_cross) (C_ro2, C_ro2)) fun lhs_hi =>
  bindZ (fdiv ((S + fdiv (cL * cL) S) * S) (S + cdiv (ctx.bR * cdiv (cL * cL) S) S)) fun rhs_lo =>
  decide (lhs_hi < rhs_lo)

private theorem quadIvMaxHi_sound_eq {m00 m01 m11 : ℤ × ℤ} {Q : ℤ}
    (hQ : quadIvMaxHi m00 m01 m11 = Q) :
    ∀ {p00 p01 p11 u0 u1 : ℝ},
      IvMem m00 p00 → IvMem m01 p01 → IvMem m11 p11 →
      u0 ^ 2 + u1 ^ 2 = 1 →
      p00 * u0 ^ 2 + 2 * p01 * u0 * u1 + p11 * u1 ^ 2 ≤ (Q : ℝ) / S := by
  intro p00 p01 p11 u0 u1 h00 h01 h11 hu; rw [← hQ]; exact quadIvMaxHi_sound h00 h01 h11 hu

set_option maxHeartbeats 800000 in
theorem checkTailSliceCtx_sound {ctx : TailCtx} {nL nR : ℤ} {v : Param}
    (hb : v.b ≤ 11 / 50) (hctx : ctx.Valid v) (hnL0 : 0 ≤ nL)
    (hok : checkTailSliceCtx ctx nL nR = true)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hcL : (((nL * S) / 32 : ℤ) : ℝ) / S ≤ c)
    (hcR : 0 < (nR * S) / 32 → c ≤ (((nR * S) / 32 : ℤ) : ℝ) / S) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  unfold checkTailSliceCtx at hok
  have hS := S_real_pos
  have hSi := S_int_pos
  obtain ⟨hbL0, hb_mem, hwt0, hwt1, hwt2, hme0, hme1, hme2,
    hsme0, hsme1, hsmo0, hsmo1,
    hX0_0, hX0, hXe0_0, hXe0, hX1_0, hX1, hXe1_0, hXe1, hX2_0, hX2,
    hm0_00, hm0_01, hm0_11, hm1_00, hm1_01, hm1_11⟩ := hctx
  obtain ⟨cL, hcL_eq, hok⟩ := peelBindZ hok
  obtain ⟨cR, hcR_eq, hok⟩ := peelBindZ hok
  rw [hcL_eq] at hcL
  rw [hcR_eq] at hcR
  have hcL0 : 0 ≤ cL := by rw [← hcL_eq]; exact Int.ediv_nonneg (mul_nonneg hnL0 hSi.le) (by norm_num)
  have hc0 : 0 ≤ c := (div_nonneg (by exact_mod_cast hcL0) hS.le).trans hcL
  obtain ⟨fc0, hfc0, hok⟩ := peelBindOptBool hok
  obtain ⟨fde0, hfde0, hok⟩ := peelBindOptBool hok
  obtain ⟨fn0_raw, hfn0, hok⟩ := peelBindOptBool hok
  obtain ⟨fc1, hfc1, hok⟩ := peelBindOptBool hok
  obtain ⟨fde1, hfde1, hok⟩ := peelBindOptBool hok
  obtain ⟨fn1_raw, hfn1, hok⟩ := peelBindOptBool hok
  obtain ⟨f2, hf2, hok⟩ := peelBindOptBool hok
  obtain ⟨fn0, hfn0_eq, hok⟩ := peelBindZ hok
  obtain ⟨fn1, hfn1_eq, hok⟩ := peelBindZ hok
  obtain ⟨ce0, hce0_eq, hok⟩ := peelBindZ hok
  obtain ⟨ce1, hce1_eq, hok⟩ := peelBindZ hok
  obtain ⟨A_re2, hA_eq_z, hok⟩ := peelBindZ hok
  obtain ⟨B_cross, hB_eq_z, hok⟩ := peelBindZ hok
  obtain ⟨cf0, hcf0_eq, hok⟩ := peelBindZ hok
  obtain ⟨cf1, hcf1_eq, hok⟩ := peelBindZ hok
  obtain ⟨C_ro2, hCro2_eq, hok⟩ := peelBindZ hok
  obtain ⟨lhs_hi, hlhs_hi_eq, hok⟩ := peelBindZ hok
  obtain ⟨rhs_lo, hrhs_lo_eq, hok⟩ := peelBindZ hok
  rw [decide_eq_true_eq] at hok
  have hCro2_bound := @quadIvMaxHi_sound_eq _ _ _ _ hCro2_eq
  have hlhs_hi_bound := @quadIvMaxHi_sound_eq _ _ _ _ hlhs_hi_eq
  clear hCro2_eq hlhs_hi_eq hcL_eq hcR_eq
  -- Helper: pointwise factor bound from `tailGetDHi` + `tailPowDHi`:
  set R := Real.sqrt (1 + v.b * c ^ 2)
  have hden_pos : 0 < 1 + v.b * c ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg v.hb0.le (sq_nonneg c))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hden_pos
  let phi (x : ℝ) : ℝ := (|1 + v.b * c * x| / R) ^ ((1 - v.b) / v.b)
  have hphi_bound : ∀ {X_hi f_hi : ℤ} {x : ℝ}, 0 ≤ X_hi → |x| ≤ (X_hi : ℝ) / S →
      tailPowDHi (tailGetDHi X_hi cL cR ctx.bR) ctx.bL ctx.bR = some f_hi →
      0 ≤ f_hi ∧ phi x ≤ (f_hi : ℝ) / S := by
    intro X_hi f_hi x hX0 hx hpow
    refine tailPowDHi_sound v.hb0 hb hbL0 hb_mem (div_nonneg (abs_nonneg _) hR_pos.le) ?_
      (tailGetDHi_sound v.hb0 hb_mem.2 hX0 hcL0 hcL hcR hx) hpow
    calc (|1 + v.b * c * x| / R) ^ 2
        = (1 + v.b * c * x) ^ 2 / (1 + v.b * c ^ 2) := by
          rw [div_pow, sq_abs, Real.sq_sqrt hden_pos.le]
      _ = 1 + v.b * ((((1 + v.b * c * x) ^ 2 / (1 + v.b * c ^ 2)) - 1) / v.b) := by
          field_simp [v.hb0.ne', hden_pos.ne']; ring
  have hphi_neg : ∀ {X_hi fn_raw : ℤ} {x : ℝ}, 0 ≤ X_hi → -((X_hi : ℝ) / S) ≤ x → x ≤ 0 →
      tailNegHi X_hi cL cR ctx.bL ctx.bR = some fn_raw →
      0 ≤ fn_raw ∧ phi x ≤ (fn_raw : ℝ) / S := fun hX0 hxL hxR hneg ↦
    tailNegHi_sound v.hb0 hb hbL0 hb_mem hX0 hcL0 hcL hcR hxL hxR hneg
  -- Bound each pair (0, 4), (1, 3), and midpoint 2:
  set re2 := w 0 ^ 2 + w 1 ^ 2
  set ro2 := w 2 ^ 2 + w 3 ^ 2
  have hre2_nn : 0 ≤ re2 := by positivity
  have hro2_nn : 0 ≤ ro2 := by positivity
  set re := Real.sqrt re2
  set ro := Real.sqrt ro2
  have hre_ro_unit : re ^ 2 + ro ^ 2 = 1 := by
    rw [Real.sq_sqrt hre2_nn, Real.sq_sqrt hro2_nn]
    have := hw; rw [Fin.sum_univ_four] at this; linarith
  have he_abs : ∀ k : Count 4, |eVec v.b w k| ≤ Real.sqrt (meVal v.b k) * re := by
    intro k
    have h1 := eVec_sq_le v.hb0.le w k
    have hme_nn : 0 ≤ meVal v.b k := by fin_cases k <;> simp [meVal] <;> linarith [v.hb0]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (eVec v.b w k ^ 2) ≤ Real.sqrt (meVal v.b k * re2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (meVal v.b k) * re := Real.sqrt_mul hme_nn re2
  have ho_abs : ∀ k : Count 4, |oVec v.b w k| ≤ Real.sqrt (moVal v.b k) * ro := by
    intro k
    have h1 := oVec_sq_le v.hb0.le hb w k
    have hmo_nn : 0 ≤ moVal v.b k := by fin_cases k <;> simp [moVal] <;> linarith [hb]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (oVec v.b w k ^ 2) ≤ Real.sqrt (moVal v.b k * ro2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (moVal v.b k) * ro := Real.sqrt_mul hmo_nn ro2
  -- Pair helper for k ∈ {0, 1}:
  have hpair : ∀ (k : Count 4) {X_hi Xe_hi fc fde fn_raw : ℤ},
      0 ≤ X_hi → Real.sqrt (meVal v.b k + moVal v.b k) / v.g k ≤ (X_hi : ℝ) / S →
      0 ≤ Xe_hi → Real.sqrt (meVal v.b k) / v.g k ≤ (Xe_hi : ℝ) / S →
      tailPowDHi (tailGetDHi X_hi cL cR ctx.bR) ctx.bL ctx.bR = some fc →
      tailPowDHi (tailGetDHi Xe_hi cL cR ctx.bR) ctx.bL ctx.bR = some fde →
      tailNegHi X_hi cL cR ctx.bL ctx.bR = some fn_raw →
      0 ≤ min fc fn_raw ∧
      (eVec v.b w k + oVec v.b w k) ^ 2 * phi ((eVec v.b w k + oVec v.b w k) / v.g k) +
      (eVec v.b w k - oVec v.b w k) ^ 2 * phi ((eVec v.b w k - oVec v.b w k) / v.g k) ≤
        (((fc + min fc fn_raw + max 0 (fde - min fc fn_raw) : ℤ) : ℝ) / S) * eVec v.b w k ^ 2 +
        2 * (((fc - min fc fn_raw : ℤ) : ℝ) / S) * (|eVec v.b w k| * |oVec v.b w k|) +
        (((fc + min fc fn_raw : ℤ) : ℝ) / S) * oVec v.b w k ^ 2 := by
    intro k X_hi Xe_hi fc fde fn_raw hX0 hX hXe0 hXe hfc hfde hfn_raw
    have hgk := v.g_pos k
    have hd2 := d_sq_le_sum v.hb0.le hb hw k
    have habs_p : |(eVec v.b w k + oVec v.b w k) / v.g k| ≤ (X_hi : ℝ) / S := by
      rw [abs_div, abs_of_pos hgk, ← Real.sqrt_sq_eq_abs]
      exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd2.1) hgk.le).trans hX
    have habs_m : |(eVec v.b w k - oVec v.b w k) / v.g k| ≤ (X_hi : ℝ) / S := by
      rw [abs_div, abs_of_pos hgk, ← Real.sqrt_sq_eq_abs]
      exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd2.2) hgk.le).trans hX
    obtain ⟨hfc_nn, hphip_fc⟩ := hphi_bound hX0 habs_p hfc
    obtain ⟨_, hphim_fc⟩ := hphi_bound hX0 habs_m hfc
    obtain ⟨hfn_raw_nn, _⟩ := hphi_neg (x := 0) hX0
      (neg_nonpos.mpr (div_nonneg (by exact_mod_cast hX0) hS.le)) le_rfl hfn_raw
    have hfn_nn : 0 ≤ min fc fn_raw := le_min hfc_nn hfn_raw_nn
    have hre_le1 : re ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hre_ro_unit, sq_nonneg ro, Real.sq_sqrt hre2_nn])
    refine ⟨hfn_nn, ?_⟩
    have hmin_cast : ((min fc fn_raw : ℤ) : ℝ) / S = min ((fc : ℝ) / S) ((fn_raw : ℝ) / S) := by
      rcases le_total fc fn_raw with hle | hle
      · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le)]
      · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le)]
    have hpt := pair_tail_bound (e := eVec v.b w k) (o := oVec v.b w k)
      (fc := (fc : ℝ) / S) (fn := ((min fc fn_raw : ℤ) : ℝ) / S) (fde := (fde : ℝ) / S)
      hphip_fc hphim_fc
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left fc fn_raw) hS.le)
      (fun hnp ↦ by
        rw [hmin_cast]; refine le_min hphip_fc ?_
        exact (hphi_neg hX0 ((abs_le.mp habs_p).1) (div_nonpos_of_nonpos_of_nonneg hnp hgk.le) hfn_raw).2)
      (fun hnm ↦ by
        rw [hmin_cast]; refine le_min hphim_fc ?_
        exact (hphi_neg hX0 ((abs_le.mp habs_m).1) (div_nonpos_of_nonpos_of_nonneg hnm hgk.le) hfn_raw).2)
      (fun hpp hpe ↦ by
        have habs_e : |(eVec v.b w k + oVec v.b w k) / v.g k| ≤ (Xe_hi : ℝ) / S := by
          rw [abs_div, abs_of_pos hgk, abs_of_pos hpp]
          have he_le : |eVec v.b w k| ≤ Real.sqrt (meVal v.b k) :=
            (he_abs k).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hre_le1)
          exact (div_le_div_of_nonneg_right (hpe.trans he_le) hgk.le).trans hXe
        exact (hphi_bound hXe0 habs_e hfde).2)
      (fun hpm hme ↦ by
        have habs_e : |(eVec v.b w k - oVec v.b w k) / v.g k| ≤ (Xe_hi : ℝ) / S := by
          rw [abs_div, abs_of_pos hgk, abs_of_pos hpm]
          have he_le : |eVec v.b w k| ≤ Real.sqrt (meVal v.b k) :=
            (he_abs k).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hre_le1)
          exact (div_le_div_of_nonneg_right (hme.trans he_le) hgk.le).trans hXe
        exact (hphi_bound hXe0 habs_e hfde).2)
    refine hpt.trans_eq ?_
    have hmax_cast : max (0 : ℝ) ((fde : ℝ) / S - ((min fc fn_raw : ℤ) : ℝ) / S) =
        ((max 0 (fde - min fc fn_raw) : ℤ) : ℝ) / S := by
      rcases le_total (0 : ℤ) (fde - min fc fn_raw) with hle | hle
      · rw [max_eq_right hle, max_eq_right (by
          have : (0 : ℝ) ≤ ((fde - min fc fn_raw : ℤ) : ℝ) / S :=
            div_nonneg (by exact_mod_cast hle) hS.le
          rwa [Int.cast_sub, sub_div] at this)]
        rw [Int.cast_sub, sub_div]
      · rw [max_eq_left hle, max_eq_left (by
          have : ((fde - min fc fn_raw : ℤ) : ℝ) / S ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) hS.le
          rwa [Int.cast_sub, sub_div] at this)]
        simp
    rw [hmax_cast]; push_cast; field_simp [hS.ne']
  obtain ⟨hfn0_nn, hp0⟩ := hpair 0 hX0_0 hX0 hXe0_0 hXe0 hfc0 hfde0 hfn0
  obtain ⟨hfn1_nn, hp1⟩ := hpair 1 hX1_0 hX1 hXe1_0 hXe1 hfc1 hfde1 hfn1
  -- Midpoint k = 2:
  have habs_2 : |eVec v.b w 2 / v.g 2| ≤ (ctx.X2 : ℝ) / S := by
    rw [abs_div, abs_of_pos (v.g_pos 2)]
    have hre_le1 : re ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hre_ro_unit, sq_nonneg ro, Real.sq_sqrt hre2_nn])
    have he_le : |eVec v.b w 2| ≤ Real.sqrt (meVal v.b 2) :=
      (he_abs 2).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hre_le1)
    exact (div_le_div_of_nonneg_right he_le (v.g_pos 2).le).trans hX2
  obtain ⟨hf2_nn, hphi2⟩ := hphi_bound hX2_0 habs_2 hf2
  clear hfc0 hfde0 hfn0 hfc1 hfde1 hfn1 hf2 hpair hphi_bound hphi_neg
  -- Expand W1SecondDerivLHS into pairs (0, 4), (1, 3), and 2:
  have hlhs_expand : W1SecondDerivLHS v w c =
      (1 / (16 * v.g 0)) * ((eVec v.b w 0 + oVec v.b w 0) ^ 2 * phi ((eVec v.b w 0 + oVec v.b w 0) / v.g 0) +
        (eVec v.b w 0 - oVec v.b w 0) ^ 2 * phi ((eVec v.b w 0 - oVec v.b w 0) / v.g 0)) +
      (4 / (16 * v.g 1)) * ((eVec v.b w 1 + oVec v.b w 1) ^ 2 * phi ((eVec v.b w 1 + oVec v.b w 1) / v.g 1) +
        (eVec v.b w 1 - oVec v.b w 1) ^ 2 * phi ((eVec v.b w 1 - oVec v.b w 1) / v.g 1)) +
      (6 / (16 * v.g 2)) * (eVec v.b w 2 ^ 2 * phi (eVec v.b w 2 / v.g 2)) := by
    unfold W1SecondDerivLHS
    simp_rw [d_eq_eVec_add_oVec]
    rw [Fin.sum_univ_five]
    have hg4 : v.g 4 = v.g 0 := rfl
    have hg3 : v.g 3 = v.g 1 := rfl
    have he4 : eVec v.b w 4 = eVec v.b w 0 := eVec_rev v.b w 0
    have he3 : eVec v.b w 3 = eVec v.b w 1 := eVec_rev v.b w 1
    have ho4 : oVec v.b w 4 = -oVec v.b w 0 := oVec_rev v.b w 0
    have ho3 : oVec v.b w 3 = -oVec v.b w 1 := oVec_rev v.b w 1
    have ho2 : oVec v.b w 2 = 0 := oVec_two v.b w
    have hw0 : (ways (0 : Count 4) : ℝ) = 1 := by simp [ways, Nat.choose]
    have hw1 : (ways (1 : Count 4) : ℝ) = 4 := by simp [ways, Nat.choose]
    have hw2 : (ways (2 : Count 4) : ℝ) = 6 := by simp [ways, Nat.choose]
    have hw3 : (ways (3 : Count 4) : ℝ) = 4 := by simp [ways, Nat.choose]
    have hw4 : (ways (4 : Count 4) : ℝ) = 1 := by simp [ways, Nat.choose]
    rw [hw0, hw1, hw2, hw3, hw4, hg4, hg3, he4, he3, ho4, ho3, ho2]
    simp only [phi, R, add_zero, sub_eq_add_neg]; ring
  -- Ceil helper:
  have hcmul : ∀ {x y : ℝ} {X Y : ℤ}, 0 ≤ x → 0 ≤ y → x ≤ (X : ℝ) / S → y ≤ (Y : ℝ) / S →
      x * y ≤ ((cdiv (X * Y) S : ℤ) : ℝ) / S := by
    intro x y X Y hx0 hy0 hx hy
    have h1 := mul_le_mul hx hy hy0 (hx0.trans hx)
    have h2 := div_le_div_of_nonneg_right (le_cdiv (X * Y) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  have hfc0_ge_fn0 : fn0 ≤ fc0 := by rw [← hfn0_eq]; exact min_le_left _ _
  have hfc1_ge_fn1 : fn1 ≤ fc1 := by rw [← hfn1_eq]; exact min_le_left _ _
  rw [hfn0_eq] at hfn0_nn hp0
  rw [hfn1_eq] at hfn1_nn hp1
  rw [hce0_eq] at hp0
  rw [hce1_eq] at hp1
  have hce0_nn : 0 ≤ ce0 := by rw [← hce0_eq]; linarith [le_max_left (0 : ℤ) (fde0 - fn0)]
  have hce1_nn : 0 ≤ ce1 := by rw [← hce1_eq]; linarith [le_max_left (0 : ℤ) (fde1 - fn1)]
  have hwt0_pos : 0 ≤ 1 / (16 * v.g 0) := div_nonneg zero_le_one (mul_nonneg (by norm_num) (v.g_pos 0).le)
  have hwt1_pos : 0 ≤ 4 / (16 * v.g 1) := div_nonneg (by norm_num) (mul_nonneg (by norm_num) (v.g_pos 1).le)
  have hwt2_pos : 0 ≤ 6 / (16 * v.g 2) := div_nonneg (by norm_num) (mul_nonneg (by norm_num) (v.g_pos 2).le)
  -- Combine even terms into `A_re2 / S * re^2`, cross into `2 * (B_cross / S) * re * ro`, odd into `C_ro2 / S * ro^2`:
  have hre2_eq : re ^ 2 = re2 := Real.sq_sqrt hre2_nn
  have hro2_eq : ro ^ 2 = ro2 := Real.sq_sqrt hro2_nn
  have hev2 : (6 / (16 * v.g 2)) * (eVec v.b w 2 ^ 2 * phi (eVec v.b w 2 / v.g 2)) ≤
      (((cdiv (ctx.wtR2 * cdiv (ctx.meR2 * f2) S) S : ℤ) : ℝ) / S) * re ^ 2 := by
    have h1 : eVec v.b w 2 ^ 2 * phi (eVec v.b w 2 / v.g 2) ≤ (meVal v.b 2 * ((f2 : ℝ) / S)) * re ^ 2 := by
      calc eVec v.b w 2 ^ 2 * phi (eVec v.b w 2 / v.g 2)
          ≤ (meVal v.b 2 * re2) * ((f2 : ℝ) / S) :=
            mul_le_mul (eVec_sq_le v.hb0.le w 2) hphi2 (rpow_nonneg (div_nonneg (abs_nonneg _) hR_pos.le) _)
              (mul_nonneg (by simp [meVal]; linarith only [v.hb0]) hre2_nn)
        _ = (meVal v.b 2 * ((f2 : ℝ) / S)) * re ^ 2 := by rw [hre2_eq]; ring
    have h2 : (6 / (16 * v.g 2)) * (meVal v.b 2 * ((f2 : ℝ) / S)) ≤
        ((cdiv (ctx.wtR2 * cdiv (ctx.meR2 * f2) S) S : ℤ) : ℝ) / S :=
      hcmul hwt2_pos (mul_nonneg (by simp [meVal]; linarith [v.hb0]) (div_nonneg (by exact_mod_cast hf2_nn) hS.le))
        hwt2 (hcmul (by simp [meVal]; linarith [v.hb0]) (div_nonneg (by exact_mod_cast hf2_nn) hS.le) hme2 le_rfl)
    calc (6 / (16 * v.g 2)) * (eVec v.b w 2 ^ 2 * phi (eVec v.b w 2 / v.g 2))
        ≤ (6 / (16 * v.g 2)) * ((meVal v.b 2 * ((f2 : ℝ) / S)) * re ^ 2) := mul_le_mul_of_nonneg_left h1 hwt2_pos
      _ = ((6 / (16 * v.g 2)) * (meVal v.b 2 * ((f2 : ℝ) / S))) * re ^ 2 := by ring
      _ ≤ (((cdiv (ctx.wtR2 * cdiv (ctx.meR2 * f2) S) S : ℤ) : ℝ) / S) * re ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg re)
  have hev_k : ∀ {wt : ℝ} {wtR ce meR : ℤ} {k : Count 4},
      0 ≤ wt → wt ≤ (wtR : ℝ) / S → 0 ≤ ce → meVal v.b k ≤ (meR : ℝ) / S →
      wt * (((ce : ℝ) / S) * eVec v.b w k ^ 2) ≤ (((cdiv (wtR * cdiv (ce * meR) S) S : ℤ) : ℝ) / S) * re ^ 2 := by
    intro wt wtR ce meR k hwt_nn hwt_le hce_nn hme_le
    have hme_nn : 0 ≤ meVal v.b k := by fin_cases k <;> simp [meVal] <;> linarith [v.hb0]
    have h1 : eVec v.b w k ^ 2 ≤ meVal v.b k * re ^ 2 := by rw [hre2_eq]; exact eVec_sq_le v.hb0.le w k
    have h2 : wt * (((ce : ℝ) / S) * meVal v.b k) ≤ ((cdiv (wtR * cdiv (ce * meR) S) S : ℤ) : ℝ) / S :=
      hcmul hwt_nn (mul_nonneg (div_nonneg (by exact_mod_cast hce_nn) hS.le) hme_nn) hwt_le
        (hcmul (div_nonneg (by exact_mod_cast hce_nn) hS.le) hme_nn le_rfl hme_le)
    calc wt * (((ce : ℝ) / S) * eVec v.b w k ^ 2)
        ≤ wt * (((ce : ℝ) / S) * (meVal v.b k * re ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (div_nonneg (by exact_mod_cast hce_nn) hS.le)) hwt_nn
      _ = (wt * (((ce : ℝ) / S) * meVal v.b k)) * re ^ 2 := by ring
      _ ≤ (((cdiv (wtR * cdiv (ce * meR) S) S : ℤ) : ℝ) / S) * re ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg re)
  have hcr_k : ∀ {wt : ℝ} {wtR df smeR smoR : ℤ} {k : Count 4},
      0 ≤ wt → wt ≤ (wtR : ℝ) / S → 0 ≤ df →
      Real.sqrt (meVal v.b k) ≤ (smeR : ℝ) / S → Real.sqrt (moVal v.b k) ≤ (smoR : ℝ) / S →
      wt * (2 * ((df : ℝ) / S) * (|eVec v.b w k| * |oVec v.b w k|)) ≤
        2 * (((cdiv (wtR * cdiv (df * cdiv (smeR * smoR) S) S) S : ℤ) : ℝ) / S) * re * ro := by
    intro wt wtR df smeR smoR k hwt_nn hwt_le hdf_nn hsme_le hsmo_le
    have heo1 : |eVec v.b w k| * |oVec v.b w k| ≤ (Real.sqrt (meVal v.b k) * Real.sqrt (moVal v.b k)) * (re * ro) := by
      calc |eVec v.b w k| * |oVec v.b w k|
          ≤ (Real.sqrt (meVal v.b k) * re) * (Real.sqrt (moVal v.b k) * ro) :=
            mul_le_mul (he_abs k) (ho_abs k) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (meVal v.b k) * Real.sqrt (moVal v.b k)) * (re * ro) := by ring
    have hcoeff : wt * (((df : ℝ) / S) * (Real.sqrt (meVal v.b k) * Real.sqrt (moVal v.b k))) ≤
        ((cdiv (wtR * cdiv (df * cdiv (smeR * smoR) S) S) S : ℤ) : ℝ) / S :=
      hcmul hwt_nn (by positivity) hwt_le
        (hcmul (div_nonneg (by exact_mod_cast hdf_nn) hS.le) (by positivity) le_rfl
          (hcmul (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsme_le hsmo_le))
    calc wt * (2 * ((df : ℝ) / S) * (|eVec v.b w k| * |oVec v.b w k|))
        ≤ wt * (2 * ((df : ℝ) / S) * ((Real.sqrt (meVal v.b k) * Real.sqrt (moVal v.b k)) * (re * ro))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heo1
            (mul_nonneg zero_le_two (div_nonneg (by exact_mod_cast hdf_nn) hS.le))) hwt_nn
      _ = (2 * (re * ro)) * (wt * (((df : ℝ) / S) * (Real.sqrt (meVal v.b k) * Real.sqrt (moVal v.b k)))) := by ring
      _ ≤ (2 * (re * ro)) * (((cdiv (wtR * cdiv (df * cdiv (smeR * smoR) S) S) S : ℤ) : ℝ) / S) :=
          mul_le_mul_of_nonneg_left hcoeff
            (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = 2 * (((cdiv (wtR * cdiv (df * cdiv (smeR * smoR) S) S) S : ℤ) : ℝ) / S) * re * ro := by ring
  -- Odd 2x2 unit-circle bound:
  obtain ⟨u0, u1, hu01, ho0_eq, ho1_eq⟩ := exists_odd_unit v.b hw
  have hro2_sub : 1 - (w 0 ^ 2 + w 1 ^ 2) = ro ^ 2 := by
    rw [hro2_eq]; have := hw; rw [Fin.sum_univ_four] at this; linarith
  rw [hro2_sub] at ho0_eq ho1_eq
  have hcf0_le : (1 / (16 * v.g 0)) * (((fc0 + fn0 : ℤ) : ℝ) / S) ≤ (cf0 : ℝ) / S := by
    rw [← hcf0_eq]
    exact hcmul hwt0_pos (div_nonneg (by exact_mod_cast add_nonneg (le_trans hfn0_nn hfc0_ge_fn0) hfn0_nn) hS.le) hwt0 le_rfl
  have hcf1_le : (4 / (16 * v.g 1)) * (((fc1 + fn1 : ℤ) : ℝ) / S) ≤ (cf1 : ℝ) / S := by
    rw [← hcf1_eq]
    exact hcmul hwt1_pos (div_nonneg (by exact_mod_cast add_nonneg (le_trans hfn1_nn hfc1_ge_fn1) hfn1_nn) hS.le) hwt1 le_rfl
  have hcf0_nn : 0 ≤ cf0 := int_nonneg_of_div_S
    (le_trans (mul_nonneg hwt0_pos (div_nonneg (by exact_mod_cast add_nonneg (le_trans hfn0_nn hfc0_ge_fn0) hfn0_nn) hS.le)) hcf0_le)
  have hcf1_nn : 0 ≤ cf1 := int_nonneg_of_div_S
    (le_trans (mul_nonneg hwt1_pos (div_nonneg (by exact_mod_cast add_nonneg (le_trans hfn1_nn hfc1_ge_fn1) hfn1_nn) hS.le)) hcf1_le)
  have hlin_iv : ∀ {m0 m1 : ℤ × ℤ} {x0 x1 : ℝ}, IvMem m0 x0 → IvMem m1 x1 →
      IvMem (fdiv (cf0 * m0.1) S + fdiv (cf1 * m1.1) S,
             cdiv (cf0 * m0.2) S + cdiv (cf1 * m1.2) S)
            (((cf0 : ℝ) / S) * x0 + ((cf1 : ℝ) / S) * x1) := by
    intro m0 m1 x0 x1 hm0 hm1
    have h0R : 0 ≤ (cf0 : ℝ) / S := div_nonneg (by exact_mod_cast hcf0_nn) hS.le
    have h1R : 0 ≤ (cf1 : ℝ) / S := div_nonneg (by exact_mod_cast hcf1_nn) hS.le
    constructor
    · have hf0 : ((fdiv (cf0 * m0.1) S : ℤ) : ℝ) / S ≤ ((cf0 : ℝ) / S) * x0 := by
        have h1 := div_le_div_of_nonneg_right (fdiv_le (cf0 * m0.1) S hSi) hS.le
        have h2 : ((cf0 * m0.1 : ℤ) : ℝ) / S / S = ((cf0 : ℝ) / S) * ((m0.1 : ℝ) / S) := by push_cast; ring
        rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hm0.1 h0R)
      have hf1 : ((fdiv (cf1 * m1.1) S : ℤ) : ℝ) / S ≤ ((cf1 : ℝ) / S) * x1 := by
        have h1 := div_le_div_of_nonneg_right (fdiv_le (cf1 * m1.1) S hSi) hS.le
        have h2 : ((cf1 * m1.1 : ℤ) : ℝ) / S / S = ((cf1 : ℝ) / S) * ((m1.1 : ℝ) / S) := by push_cast; ring
        rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hm1.1 h1R)
      push_cast; rw [add_div]; linarith only [hf0, hf1]
    · have hc0' : ((cf0 : ℝ) / S) * x0 ≤ ((cdiv (cf0 * m0.2) S : ℤ) : ℝ) / S := by
        have h1 := mul_le_mul_of_nonneg_left hm0.2 h0R
        have h2 : ((cf0 : ℝ) / S) * ((m0.2 : ℝ) / S) = ((cf0 * m0.2 : ℤ) : ℝ) / S / S := by push_cast; ring
        rw [h2] at h1; exact h1.trans (div_le_div_of_nonneg_right (le_cdiv (cf0 * m0.2) S hSi) hS.le)
      have hc1' : ((cf1 : ℝ) / S) * x1 ≤ ((cdiv (cf1 * m1.2) S : ℤ) : ℝ) / S := by
        have h1 := mul_le_mul_of_nonneg_left hm1.2 h1R
        have h2 : ((cf1 : ℝ) / S) * ((m1.2 : ℝ) / S) = ((cf1 * m1.2 : ℤ) : ℝ) / S / S := by push_cast; ring
        rw [h2] at h1; exact h1.trans (div_le_div_of_nonneg_right (le_cdiv (cf1 * m1.2) S hSi) hS.le)
      push_cast; rw [add_div]; linarith only [hc0', hc1']
  have hodd_sum : (1 / (16 * v.g 0)) * (((fc0 + fn0 : ℤ) : ℝ) / S * oVec v.b w 0 ^ 2) +
      (4 / (16 * v.g 1)) * (((fc1 + fn1 : ℤ) : ℝ) / S * oVec v.b w 1 ^ 2) ≤
      ((C_ro2 : ℝ) / S) * ro ^ 2 := by
    have h1 : (1 / (16 * v.g 0)) * (((fc0 + fn0 : ℤ) : ℝ) / S * oVec v.b w 0 ^ 2) +
        (4 / (16 * v.g 1)) * (((fc1 + fn1 : ℤ) : ℝ) / S * oVec v.b w 1 ^ 2) ≤
        ((cf0 : ℝ) / S) * oVec v.b w 0 ^ 2 + ((cf1 : ℝ) / S) * oVec v.b w 1 ^ 2 := by
      have ha : ((1 / (16 * v.g 0)) * (((fc0 + fn0 : ℤ) : ℝ) / S)) * oVec v.b w 0 ^ 2 ≤
          ((cf0 : ℝ) / S) * oVec v.b w 0 ^ 2 := mul_le_mul_of_nonneg_right hcf0_le (sq_nonneg _)
      have hb' : ((4 / (16 * v.g 1)) * (((fc1 + fn1 : ℤ) : ℝ) / S)) * oVec v.b w 1 ^ 2 ≤
          ((cf1 : ℝ) / S) * oVec v.b w 1 ^ 2 := mul_le_mul_of_nonneg_right hcf1_le (sq_nonneg _)
      linarith
    have h2 : ((cf0 : ℝ) / S) * oVec v.b w 0 ^ 2 + ((cf1 : ℝ) / S) * oVec v.b w 1 ^ 2 =
        ((((cf0 : ℝ) / S) * (-4 * Lo00 v.b - 4 * Lo10 v.b) ^ 2 + ((cf1 : ℝ) / S) * (-2 * Lo00 v.b + 2 * Lo10 v.b) ^ 2) * u0 ^ 2 +
         2 * (((cf0 : ℝ) / S) * ((-4 * Lo00 v.b - 4 * Lo10 v.b) * (-4 * Lo11 v.b)) +
              ((cf1 : ℝ) / S) * ((-2 * Lo00 v.b + 2 * Lo10 v.b) * (2 * Lo11 v.b))) * u0 * u1 +
         (((cf0 : ℝ) / S) * (-4 * Lo11 v.b) ^ 2 + ((cf1 : ℝ) / S) * (2 * Lo11 v.b) ^ 2) * u1 ^ 2) * ro ^ 2 := by
      rw [ho0_eq, ho1_eq]; ring
    have hq := hCro2_bound (hlin_iv hm0_00 hm1_00) (hlin_iv hm0_01 hm1_01) (hlin_iv hm0_11 hm1_11) hu01
    refine h1.trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg ro)
  -- Put everything together via `quadIvMaxHi` on `(re, ro)`:
  have hlhs_le_quad : W1SecondDerivLHS v w c ≤
      ((A_re2 : ℝ) / S) * re ^ 2 + 2 * ((B_cross : ℝ) / S) * re * ro + ((C_ro2 : ℝ) / S) * ro ^ 2 := by
    rw [hlhs_expand]
    have hm0 := mul_le_mul_of_nonneg_left hp0 hwt0_pos
    have hm1 := mul_le_mul_of_nonneg_left hp1 hwt1_pos
    have hev0 := hev_k hwt0_pos hwt0 hce0_nn hme0
    have hev1 := hev_k hwt1_pos hwt1 hce1_nn hme1
    have hcr0 := hcr_k hwt0_pos hwt0 (sub_nonneg.mpr hfc0_ge_fn0) hsme0 hsmo0
    have hcr1 := hcr_k hwt1_pos hwt1 (sub_nonneg.mpr hfc1_ge_fn1) hsme1 hsmo1
    have hA_eq : (A_re2 : ℝ) / S =
        ((cdiv (ctx.wtR2 * cdiv (ctx.meR2 * f2) S) S : ℤ) : ℝ) / S +
        ((cdiv (ctx.wtR0 * cdiv (ce0 * ctx.meR0) S) S : ℤ) : ℝ) / S +
        ((cdiv (ctx.wtR1 * cdiv (ce1 * ctx.meR1) S) S : ℤ) : ℝ) / S := by
      rw [← hA_eq_z]; push_cast; field_simp [hS.ne']
    have hB_eq : (B_cross : ℝ) / S =
        ((cdiv (ctx.wtR0 * cdiv ((fc0 - fn0) * cdiv (ctx.smeR0 * ctx.smoR0) S) S) S : ℤ) : ℝ) / S +
        ((cdiv (ctx.wtR1 * cdiv ((fc1 - fn1) * cdiv (ctx.smeR1 * ctx.smoR1) S) S) S : ℤ) : ℝ) / S := by
      rw [← hB_eq_z]; push_cast; field_simp [hS.ne']
    rw [hA_eq, hB_eq]; linarith only [hm0, hm1, hev0, hev1, hev2, hcr0, hcr1, hodd_sum]
  have hlhs_le_hi : W1SecondDerivLHS v w c ≤ (lhs_hi : ℝ) / S :=
    hlhs_le_quad.trans (hlhs_hi_bound ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hre_ro_unit)
  -- Finally, `lhs_hi / S < rhs_lo / S ≤ (1 + (cL/S)^2) / (1 + b * (cL/S)^2) ≤ (1 + c^2) / (1 + b * c^2)`:
  have hrhs_ge : (rhs_lo : ℝ) / S ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
    have hbR_int_nn : 0 ≤ ctx.bR := int_nonneg_of_div_S (v.hb0.le.trans hb_mem.2)
    set den_hi := S + cdiv (ctx.bR * cdiv (cL * cL) S) S
    have hden_hi_pos : 0 < den_hi := by
      have hcdiv_nn : ∀ {n : ℤ}, 0 ≤ n → 0 ≤ cdiv n S := fun {n} hn ↦ by
        unfold cdiv; exact Int.ediv_nonneg (by linarith only [hn, hSi]) hSi.le
      have hc2_nn : 0 ≤ cdiv (cL * cL) S := hcdiv_nn (mul_nonneg hcL0 hcL0)
      have hbc2_nn : 0 ≤ cdiv (ctx.bR * cdiv (cL * cL) S) S := hcdiv_nn (mul_nonneg hbR_int_nn hc2_nn)
      change 0 < S + cdiv (ctx.bR * cdiv (cL * cL) S) S
      linarith only [hSi, hbc2_nn]
    have hf1 := div_le_div_of_nonneg_right (fdiv_le ((S + fdiv (cL * cL) S) * S) den_hi hden_hi_pos) hS.le
    have hf1' : (rhs_lo : ℝ) / S ≤ (((S + fdiv (cL * cL) S : ℤ) : ℝ) / S) / ((den_hi : ℝ) / S) := by
      rw [← hrhs_lo_eq]
      refine hf1.trans_eq ?_
      have hdR : (den_hi : ℝ) ≠ 0 := (Int.cast_pos.mpr hden_hi_pos).ne'
      push_cast; field_simp [hS.ne', hdR]
    have hnum_le : ((S + fdiv (cL * cL) S : ℤ) : ℝ) / S ≤ 1 + ((cL : ℝ) / S) ^ 2 := by
      have hf := div_le_div_of_nonneg_right (fdiv_le (cL * cL) S hSi) hS.le
      have hf' : ((fdiv (cL * cL) S : ℤ) : ℝ) / S ≤ ((cL : ℝ) / S) ^ 2 := by
        refine hf.trans_eq ?_; push_cast; field_simp [hS.ne']
      have hsplit : ((S + fdiv (cL * cL) S : ℤ) : ℝ) / S = 1 + ((fdiv (cL * cL) S : ℤ) : ℝ) / S := by
        push_cast; field_simp [hS.ne']
      rw [hsplit]; linarith only [hf']
    have hden_ge : 1 + v.b * ((cL : ℝ) / S) ^ 2 ≤ (den_hi : ℝ) / S := by
      have hd2 : ((cL : ℝ) / S) ^ 2 ≤ ((cdiv (cL * cL) S : ℤ) : ℝ) / S := by
        have hc := div_le_div_of_nonneg_right (le_cdiv (cL * cL) S hSi) hS.le
        refine le_trans (le_of_eq ?_) hc; push_cast; field_simp [hS.ne']
      have hbd : v.b * ((cL : ℝ) / S) ^ 2 ≤ ((cdiv (ctx.bR * cdiv (cL * cL) S) S : ℤ) : ℝ) / S := by
        have h1 := mul_le_mul hb_mem.2 hd2 (sq_nonneg _) (v.hb0.le.trans hb_mem.2)
        have h2 := div_le_div_of_nonneg_right (le_cdiv (ctx.bR * cdiv (cL * cL) S) S hSi) hS.le
        refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
      have hsplit : (den_hi : ℝ) / S = 1 + ((cdiv (ctx.bR * cdiv (cL * cL) S) S : ℤ) : ℝ) / S := by
        simp only [den_hi]; push_cast; field_simp [hS.ne']
      rw [hsplit]; linarith only [hbd]
    have hnum_nn : 0 ≤ ((S + fdiv (cL * cL) S : ℤ) : ℝ) / S := by
      have hfd : 0 ≤ fdiv (cL * cL) S := Int.ediv_nonneg (mul_nonneg hcL0 hcL0) hSi.le
      exact div_nonneg (by exact_mod_cast (by linarith only [hSi, hfd] : 0 ≤ S + fdiv (cL * cL) S)) hS.le
    have h1bcL_pos : 0 < 1 + v.b * ((cL : ℝ) / S) ^ 2 :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg v.hb0.le (sq_nonneg _))
    calc (rhs_lo : ℝ) / S
        ≤ (((S + fdiv (cL * cL) S : ℤ) : ℝ) / S) / ((den_hi : ℝ) / S) := hf1'
      _ ≤ (((S + fdiv (cL * cL) S : ℤ) : ℝ) / S) / (1 + v.b * ((cL : ℝ) / S) ^ 2) :=
          div_le_div_of_nonneg_left hnum_nn h1bcL_pos hden_ge
      _ ≤ (1 + ((cL : ℝ) / S) ^ 2) / (1 + v.b * ((cL : ℝ) / S) ^ 2) :=
          div_le_div_of_nonneg_right hnum_le h1bcL_pos.le
      _ ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) :=
          rhs_mono_c v.hb0.le (by linarith only [hb]) (div_nonneg (by exact_mod_cast hcL0) hS.le) hcL
  exact hlhs_le_hi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hok.le) hS.le).trans hrhs_ge)

def checkTailStep (kb : Nat) : Bool :=
  bindOptBool (mkTailCtx kb) fun ctx =>
  checkTailSliceCtx ctx 56 58 &&
  checkTailSliceCtx ctx 58 60 &&
  checkTailSliceCtx ctx 60 64 &&
  checkTailSliceCtx ctx 64 72 &&
  checkTailSliceCtx ctx 72 84 &&
  checkTailSliceCtx ctx 84 104 &&
  checkTailSliceCtx ctx 104 128 &&
  checkTailSliceCtx ctx 128 0

def checkTailRange (k0 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkTailStep k0 && checkTailRange (k0 + 1) k

private theorem checkTailRange_get {k0 len k : Nat} (h : checkTailRange k0 len = true)
    (hk : k0 ≤ k) (hlt : k < k0 + len) : checkTailStep k = true := by
  induction len generalizing k0 with
  | zero => omega
  | succ len ih =>
      simp only [checkTailRange, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact h.1
      · exact ih h.2 hgt (by omega)

theorem checkTailStep_sound {kb : Nat} {v : Param}
    (hb : v.b ≤ 11 / 50)
    (hb_step : (kb : ℝ) / 400 ≤ v.b ∧ v.b ≤ ((kb : ℝ) + 1) / 400)
    (hok : checkTailStep kb = true)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hc : 7 / 4 ≤ c) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  unfold checkTailStep at hok
  obtain ⟨ctx, hctx_eq, hok⟩ := peelBindOptBool hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
  have hctx := mkTailCtx_sound hb hb_step hctx_eq
  have hdiv : ∀ (n : ℤ), (n : ℝ) / 32 = (((n * S) / 32 : ℤ) : ℝ) / S := by
    intro n
    have : S = 32 * 31250000 := by unfold S iaffScale; norm_num
    rw [this]
    have hmul : (n * (32 * 31250000)) / 32 = n * 31250000 := by omega
    rw [hmul]; push_cast; ring
  have hc56 : (((56 * S) / 32 : ℤ) : ℝ) / S ≤ c := by rw [← hdiv 56]; linarith
  rcases le_or_gt c (58 / 32 : ℝ) with hc58 | hc58
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h1 hw hc56 (fun _ ↦ by rw [← hdiv 58]; exact hc58)
  rcases le_or_gt c (60 / 32 : ℝ) with hc60 | hc60
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h2 hw (by rw [← hdiv 58]; exact hc58.le)
      (fun _ ↦ by rw [← hdiv 60]; exact hc60)
  rcases le_or_gt c (64 / 32 : ℝ) with hc64 | hc64
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h3 hw (by rw [← hdiv 60]; exact hc60.le)
      (fun _ ↦ by rw [← hdiv 64]; exact hc64)
  rcases le_or_gt c (72 / 32 : ℝ) with hc72 | hc72
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h4 hw (by rw [← hdiv 64]; exact hc64.le)
      (fun _ ↦ by rw [← hdiv 72]; exact hc72)
  rcases le_or_gt c (84 / 32 : ℝ) with hc84 | hc84
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h5 hw (by rw [← hdiv 72]; exact hc72.le)
      (fun _ ↦ by rw [← hdiv 84]; exact hc84)
  rcases le_or_gt c (104 / 32 : ℝ) with hc104 | hc104
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h6 hw (by rw [← hdiv 84]; exact hc84.le)
      (fun _ ↦ by rw [← hdiv 104]; exact hc104)
  rcases le_or_gt c (128 / 32 : ℝ) with hc128 | hc128
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h7 hw (by rw [← hdiv 104]; exact hc104.le)
      (fun _ ↦ by rw [← hdiv 128]; exact hc128)
  · exact checkTailSliceCtx_sound hb hctx (by norm_num) h8 hw (by rw [← hdiv 128]; exact hc128.le)
      (fun h0 ↦ by simp at h0)

theorem checkTailRange_sound (hcert : checkTailRange 0 88 = true)
    (v : Param) (hb : v.b ≤ 11 / 50)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hc : 7 / 4 ≤ c) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  by_cases htop : v.b = 11 / 50
  · refine checkTailStep_sound hb ?_ (checkTailRange_get hcert (Nat.zero_le 87) (by omega)) hw hc
    rw [htop]; norm_num
  · have hblt : v.b < 11 / 50 := lt_of_le_of_ne hb htop
    let kb : Nat := ⌊v.b * 400⌋₊
    have hkb_lt : kb < 88 :=
      (Nat.floor_lt (mul_nonneg v.hb0.le (by norm_num))).mpr (by push_cast; linarith)
    have hlo : (kb : ℝ) / 400 ≤ v.b :=
      (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le (mul_nonneg v.hb0.le (by norm_num)))
    have hhi : v.b ≤ ((kb : ℝ) + 1) / 400 :=
      (le_div_iff₀ (by norm_num)).mpr (Nat.lt_floor_add_one (v.b * 400)).le
    exact checkTailStep_sound hb ⟨hlo, hhi⟩
      (checkTailRange_get hcert (Nat.zero_le kb) (by simpa using hkb_lt)) hw hc

end TruthMines.Results.AdderFourth.Regime1
