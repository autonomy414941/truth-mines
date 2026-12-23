module

public import TruthMines.ThermalPressure.Positive

/-!
# Small thermal error of one-link smoothing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem continuous_move (e : Edge L) :
    Continuous (fun p : Spin × Slice L => move e p.1 p.2) :=
  continuous_snd.mul ((continuous_single e).comp continuous_fst)

theorem link_ae (e : Edge L) {q : LinkFn} (hq : Central q) {v : State L}
    {F : C(Slice L, ℂ)} (hv : ⇑v.1 =ᵐ[law L] ⇑F) :
    ⇑(linkOp e hq v).1 =ᵐ[law L] fun U =>
      ∫ x, q x * F (move e x U) ∂linkHaar := by
  have he : v.1 = sliceToLp F := Lp.ext (hv.trans
    (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) F).symm)
  let a : C(Spin × Slice L, ℂ) := ⟨fun p => F (move e p.1 p.2),
    F.continuous.comp (continuous_move e)⟩
  have hi : Integrable (fun x => q x • a.curry x) linkHaar :=
    compact_int (q.continuous.smul a.curry.continuous)
  have h1 : (linkOp e hq v).1 = sliceToLp (∫ x, q x • a.curry x ∂linkHaar) := by
    rw [linkOp_apply, he, convolve_apply, ← sliceToLp.integral_comp_comm hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_smul]
    rfl
  rw [h1]
  refine (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) _).trans ?_
  refine Filter.Eventually.of_forall fun U => ?_
  rw [ContinuousMap.integral_apply hi]
  rfl

theorem Regular.link_point {β δ : ℝ} {v : State L} {f : C(Slice L, ℝ)} (hv : Regular β v f)
    (e : Edge L) {q : LinkFn} (ha : Near δ q) (U : Slice L) :
    ‖(∫ x, q x * (↑(f (move e x U)) : ℂ) ∂linkHaar) - ↑(f U)‖ ≤
      ((1 + modulus β) * δ) * f U := by
  have hi : Integrable (fun x => q x * (↑(f (move e x U)) : ℂ)) linkHaar :=
    compact_int (q.continuous.mul (Complex.continuous_ofReal.comp (f.continuous.comp
      ((continuous_move e).comp (continuous_id.prodMk continuous_const)))))
  have hj : Integrable (fun x => q x * (↑(f U) : ℂ)) linkHaar :=
    (compact_int q.continuous).mul_const _
  have hk : Integrable (fun x => (‖q x‖ * chord x 1) * (modulus β * f U)) linkHaar :=
    (compact_int (q.continuous.norm.mul chord_continuous)).mul_const _
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((∫ x, q x ∂linkHaar) * ↑(f U)) _).trans
  have ht : ‖(∫ x, q x ∂linkHaar) * ↑(f U) - (↑(f U) : ℂ)‖ ≤ δ * f U := by
    rw [← sub_one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv.pos _)]
    exact mul_le_mul_of_nonneg_right ha.total (hv.pos _)
  rw [show (1 + modulus β) * δ * f U = δ * (modulus β * f U) + δ * f U by ring]
  refine add_le_add ?_ ht
  rw [← integral_mul_const, ← integral_sub hi hj]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha.localize
    (mul_nonneg (modulus_nonneg β) (hv.pos _)))
  rw [moment, ← integral_mul_const]
  refine integral_mono (hi.sub hj).norm hk fun x => ?_
  dsimp only [Pi.sub_apply]
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hv.variation e x U) (norm_nonneg _)).trans_eq (by ring)

theorem Regular.link_ae_bound {β δ : ℝ} {v : State L} {f : C(Slice L, ℝ)} (hv : Regular β v f)
    (e : Edge L) {q : LinkFn} (hq : Central q) (ha : Near δ q) :
    ∀ᵐ U ∂law L, ‖((linkOp e hq - 1) v).1 U‖ ≤ ((1 + modulus β) * δ) * f U := by
  let F : C(Slice L, ℂ) := ⟨fun U => ↑(f U), Complex.continuous_ofReal.comp f.continuous⟩
  change ∀ᵐ U ∂law L, ‖((linkOp e hq v).1 - v.1) U‖ ≤ _
  filter_upwards [Lp.coeFn_sub (linkOp e hq v).1 v.1, link_ae e hq (F := F) hv.ae,
    hv.ae] with U hu hl h
  rw [hu, Pi.sub_apply, h, hl]
  exact hv.link_point e ha U

end TruthMines.ThermalPressure
