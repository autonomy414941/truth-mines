import TruthMines.BoussinesqPlaneBlowup.Envelope
import TruthMines.BoussinesqPlaneBlowup.StageData

/-!
# Derivatives of the envelope relative to the envelope

A translate of the envelope `1 / (cosh (a₀/ℓ) cosh (a₁/ℓ))` is the envelope times a bounded
function that depends analytically on the translation, with radius of order `ℓ`. So at every label
all derivatives of the envelope are bounded by the envelope itself. The same holds for the product
of the envelope with a profile and a function of time.
-/

set_option autoImplicit false

open MeasureTheory Set Real
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

/-- The inverse of an analytic family in a commutative Banach algebra is analytic. -/
theorem exists_orbit_inv {R₀ W : Type*} [NormedCommRing R₀] [NormedAlgebra ℝ R₀] [CompleteSpace R₀]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r : W → R₀} (hr : ContDiff ℝ ∞ r) (h0 : r 0 = 1)
    (hu : ∀ v, ∃ q, r v * q = 1) {ℓ : ℝ≥0} (hℓ : 0 < ℓ) (hb : orbitNorm ℓ r ≤ 36) :
    ∃ R : W → R₀, ContDiff ℝ ∞ R ∧ (∀ v, r v * R v = 1) ∧
      orbitNorm (ℓ / 72) R ≤ 2 * ‖(1 : R₀)‖ₑ := by
  set M := ContinuousLinearMap.mul ℝ R₀ with hM
  have cT : ContDiff ℝ ∞ fun v => M (r v) := M.contDiff.comp hr
  have h2 : ‖M‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ R₀)
  have h4 : orbitNorm ℓ (fun v => M (r v)) ≤ 36 :=
    (orbitNorm_clm_comp_le ℓ M hr).trans ((mul_le_mul' h2 hb).trans_eq (one_mul _))
  have hT0 : M (r 0) = (ContinuousLinearEquiv.refl ℝ R₀ : R₀ →L[ℝ] R₀) := by
    refine ContinuousLinearMap.ext fun f => ?_
    rw [hM, h0, ContinuousLinearMap.mul_apply', one_mul]
    rfl
  have h5 : orbitNorm (ℓ / 72) (fun v => M (r v) -
      (ContinuousLinearEquiv.refl ℝ R₀ : R₀ →L[ℝ] R₀)) ≤ 1 / 2 := by
    have h6 := orbitNorm_sub_const_le hℓ (div_le_self zero_le (by norm_num : (1 : ℝ≥0) ≤ 72)) cT
    rw [hT0] at h6
    refine h6.trans ((mul_le_mul_right h4 _).trans ?_)
    rw [div_div_cancel_left' hℓ.ne', show (36 : ℝ≥0∞) = ((36 : ℝ≥0) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_mul, show ((72 : ℝ≥0)⁻¹ * 36) = 1 / 2 by
        rw [inv_mul_eq_div]; norm_num]
    norm_num
  have h6 : ‖((ContinuousLinearEquiv.refl ℝ R₀).symm : R₀ →L[ℝ] R₀)‖₊ ≤ 1 :=
    NNReal.coe_le_coe.1 ContinuousLinearMap.norm_id_le
  have hinv : ∀ v, ∃ e : R₀ ≃L[ℝ] R₀, (e : R₀ →L[ℝ] R₀) = M (r v) := fun v => by
    obtain ⟨q, hq⟩ := hu v
    refine ⟨ContinuousLinearEquiv.equivOfInverse (M (r v)) (M q) (fun f => ?_) fun f => ?_, rfl⟩
    · change q * (r v * f) = f
      rw [← mul_assoc, mul_comm q, hq, one_mul]
    · change r v * (q * f) = f
      rw [← mul_assoc, hq, one_mul]
  obtain ⟨R, hR, hs, hb'⟩ := exists_orbit_solution (ContinuousLinearEquiv.refl ℝ R₀) h6 cT hinv
    (by rw [ENNReal.coe_one, one_mul]; exact h5) (contDiff_const (c := (1 : R₀)))
  refine ⟨R, hR, hs, hb'.trans (le_of_eq ?_)⟩
  rw [orbitNorm_const, ENNReal.coe_one, mul_one]

/-- The envelope at a label divided by the envelope at the translated label. -/
noncomputable def incRatio (ℓ : ℝ) (v : Shifts) : BCLab := ratioF 0 ℓ v * ratioF 1 ℓ v

theorem contDiff_incRatio (ℓ : ℝ) : ContDiff ℝ ∞ (incRatio ℓ) :=
  (contDiff_ratioF 0 ℓ).mul (contDiff_ratioF 1 ℓ)

theorem incRatio_zero (ℓ : ℝ) : incRatio ℓ 0 = 1 := by
  refine BoundedContinuousFunction.ext fun x => ?_
  rw [incRatio, BoundedContinuousFunction.mul_apply, ratioF_apply, ratioF_apply, map_zero, map_zero,
    add_zero, add_zero, mul_inv_cancel₀ (cosh_pos _).ne', mul_inv_cancel₀ (cosh_pos _).ne', one_mul]
  rfl

theorem incRatio_mul_shift (ℓ : ℝ) (v : Shifts) :
    incRatio ℓ v * shift v (incRatio ℓ (-v)) = 1 := by
  refine BoundedContinuousFunction.ext fun x => ?_
  simp only [BoundedContinuousFunction.mul_apply, incRatio, shift_BC_apply, ratioF_apply, labCo_add,
    map_neg, add_neg_cancel_right]
  have h0 := (cosh_pos ((labCo 0 x + shiftCo 0 v) / ℓ)).ne'
  have h1 := (cosh_pos ((labCo 1 x + shiftCo 1 v) / ℓ)).ne'
  have h2 := (cosh_pos (labCo 0 x / ℓ)).ne'
  have h3 := (cosh_pos (labCo 1 x / ℓ)).ne'
  change _ = (1 : ℝ)
  field_simp

theorem orbitNorm_incRatio_le {ℓ : ℝ≥0} (hℓ : 0 < ℓ) : orbitNorm ℓ (incRatio (ℓ : ℝ)) ≤ 36 := by
  have h2 : ‖ContinuousLinearMap.mul ℝ BCLab‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ BCLab)
  have h3 : orbitNorm ℓ (incRatio (ℓ : ℝ)) ≤ 1 * 6 * 6 := by
    refine (orbitNorm_bilin_le ℓ (ContinuousLinearMap.mul ℝ BCLab) (contDiff_ratioF 0 ℓ)
      (contDiff_ratioF 1 ℓ)).trans ?_
    gcongr
    exacts [orbitNorm_ratioF_le 0 hℓ, orbitNorm_ratioF_le 1 hℓ]
  exact h3.trans (by norm_num)

/-- The inverse of the ratio is analytic in the translation. -/
theorem exists_incRatio_inv {ℓ : ℝ≥0} (hℓ : 0 < ℓ) : ∃ R : Shifts → BCLab, ContDiff ℝ ∞ R ∧
    (∀ v, incRatio ℓ v * R v = 1) ∧ orbitNorm (ℓ / 72) R ≤ 2 := by
  obtain ⟨R, h1, h2, h3⟩ := exists_orbit_inv (contDiff_incRatio ℓ) (incRatio_zero ℓ)
    (fun v => ⟨_, incRatio_mul_shift ℓ v⟩) hℓ (orbitNorm_incRatio_le hℓ)
  refine ⟨R, h1, h2, h3.trans ?_⟩
  calc 2 * ‖(1 : BCLab)‖ₑ ≤ 2 * 1 := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal norm_one_BC_le
    _ = 2 := mul_one 2

/-- A translate of the envelope is the envelope times a bounded function. -/
theorem shift_envF_eq {ℓ : ℝ} (hℓ : 0 < ℓ) {v : Shifts} {r : BCLab} (hr : incRatio ℓ v * r = 1) :
    shift v (envF hℓ) = pmulW r (envF hℓ) := WaveField.ext fun x => by
  have h1 := congrArg (fun f => WaveField.bc f x) (envOp_shift_env hℓ v)
  simp only [envOp, bc_pmulW] at h1
  have h2 : incRatio ℓ v x * r x = 1 := by
    rw [← BoundedContinuousFunction.mul_apply, hr]; rfl
  rw [bc_pmulW, ← h1]
  change _ = r x * (incRatio ℓ v x * _)
  rw [← mul_assoc, mul_comm (r x), h2, one_mul]

/-- Derivatives of a vector whose orbit factors through a bounded linear map. -/
theorem exists_orb_dirs {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] (L : E →L[ℝ] B) {x : B} {R : Shifts → E}
    (hR : ContDiff ℝ ∞ R) (h : ∀ v, shift v x = L (R v)) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : List (Fin 3)) : ∃ R' : Shifts → E, ContDiff ℝ ∞ R' ∧ (∀ v, shift v (dirs w x) = L (R' v)) ∧
      ∀ ρ', orbitNorm ρ' R' ≤
        ((σ⁻¹ ^ w.length : ℝ≥0) : ℝ≥0∞) * orbitNorm (ρ' + w.length * σ) R := by
  induction w with
  | nil => exact ⟨R, hR, h, fun ρ' => by simp⟩
  | cons i w ih =>
    obtain ⟨R', c, e, b⟩ := ih
    have h1 : orb (dirs w x) = fun v => L (R' v) := funext e
    have hs : IsSmooth (dirs w x) := by unfold IsSmooth; rw [h1]; exact L.contDiff.comp c
    refine ⟨fun v => fderiv ℝ R' v (ax i), (ContDiff.fderiv_right c (by simp)).clm_apply
      contDiff_const, fun v => ?_, fun ρ' => ?_⟩
    · have h2 := congrFun (hs.orb_dir (ax i)) v
      change orb (dir (ax i) (dirs w x)) v = _
      have h3 : HasFDerivAt (fun v => L (R' v)) (L.comp (fderiv ℝ R' v)) v :=
        L.hasFDerivAt.comp v ((c.differentiable (by simp)) v).hasFDerivAt
      rw [h2, h1, h3.fderiv]
      rfl
    · refine (orbitNorm_fderiv_le hσ le_rfl R' c (ax i)).trans ?_
      calc _ ≤ ((σ⁻¹ : ℝ≥0) : ℝ≥0∞) * (((σ⁻¹ ^ w.length : ℝ≥0) : ℝ≥0∞) *
            orbitNorm (ρ' + σ + w.length * σ) R) := by
            gcongr
            · rw [div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (nnnorm_ax_le i)
            · exact b _
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.coe_mul, List.length_cons, pow_succ']
            congr 2
            push_cast; ring

variable {τ : ℝ}

/-- **All derivatives of a layer are bounded by its envelope.** -/
theorem abs_ev_dirs_layer_le {ℓ : ℝ≥0} (hℓ : 0 < ℓ) {p : BCLab} (hp : IsSmooth p) (A : ℝ)
    (g : C(Time τ, ℝ)) {σ M : ℝ≥0} (hσ : 0 < σ) (w : List (Fin 3)) (h1 : w.length * σ ≤ ℓ / 72)
    (hM : anorm (w.length * σ) p ≤ M) (t : Time τ) (x : Lab) :
    |ev (dirs w (A • (p ⊙ tens g (envF (NNReal.coe_pos.2 hℓ))))) t x| ≤
      (|A| * (σ⁻¹ ^ w.length * (M * 2) : ℝ≥0) * ‖g‖) *
        WaveField.bc (envF (NNReal.coe_pos.2 hℓ)) x := by
  set e := envF (NNReal.coe_pos.2 hℓ) with he
  obtain ⟨R, cR, hR, bR⟩ := exists_incRatio_inv hℓ
  set L : BCLab →L[ℝ] TF τ := A • (pmulT τ).flip (tens g e) with hL
  have hLa : ∀ q x, ev (L q) t x = A * (q x * (g t * WaveField.bc e x)) := fun q x => by
    change ev (A • (q ⊙ tens g e)) t x = _
    rw [ev_smul, ev_pmul, ev_tens]
  have horb : ∀ v, shift v (A • (p ⊙ tens g e)) = L (shift v p * R v) := fun v => by
    rw [map_smul, ← pmulT_shift, ← tens_shift, shift_envF_eq _ (hR v)]
    change _ = A • ((shift v p * R v) ⊙ tens g e)
    congr 1
    refine TF.ext fun t x => ?_
    rw [ev_pmul, ev_pmul, ev_tens, ev_tens, bc_pmulW, BoundedContinuousFunction.mul_apply]
    ring
  have cS : ContDiff ℝ ∞ fun v => shift v p * R v := ContDiff.mul hp cR
  obtain ⟨R', -, hR', bR'⟩ := exists_orb_dirs L cS horb hσ w
  have h2 : dirs w (A • (p ⊙ tens g e)) = L (R' 0) := by rw [← hR' 0, shift_zero]
  have h3 : ‖ContinuousLinearMap.mul ℝ BCLab‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ BCLab)
  have h4 : ‖R' 0‖ₑ ≤ ((σ⁻¹ ^ w.length * (M * 2) : ℝ≥0) : ℝ≥0∞) := by
    refine (enorm_le_orbitNorm 0 R').trans ((bR' 0).trans ?_)
    rw [zero_add, ENNReal.coe_mul]
    gcongr
    refine (orbitNorm_bilin_le _ (ContinuousLinearMap.mul ℝ BCLab) hp cR).trans ?_
    calc _ ≤ 1 * (M : ℝ≥0∞) * 2 := by
          gcongr
          exacts [hM, (orbitNorm_mono h1 R).trans bR]
      _ = _ := by push_cast; ring
  have h5 : |R' 0 x| ≤ (σ⁻¹ ^ w.length * (M * 2) : ℝ≥0) := by
    rw [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h4
    exact ((R' 0).norm_coe_le_norm x).trans h4
  have h6 : 0 ≤ WaveField.bc e x := by rw [he, bc_envF]; positivity
  rw [h2, hLa, abs_mul, abs_mul, abs_mul, abs_of_nonneg h6]
  calc |A| * (|R' 0 x| * (|g t| * WaveField.bc e x)) ≤
        |A| * ((σ⁻¹ ^ w.length * (M * 2) : ℝ≥0) * (‖g‖ * WaveField.bc e x)) := by
        gcongr
        exact g.norm_coe_le_norm t
    _ = _ := by ring

end TruthMines.BoussinesqPlaneBlowup
