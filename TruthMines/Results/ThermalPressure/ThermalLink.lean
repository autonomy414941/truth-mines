module

public import TruthMines.Results.ThermalPressure.Regular

/-!
# Uniform thermal approximation by single-link smoothing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## Trace comparison via regular representatives
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : ThermalTransfer H) {p : ℕ}

theorem trace_identity (p : ℕ) : T.insertTrace p 1 = ↑(T.Z p) := by
  simp only [ThermalTransfer.insertTrace, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    T.basis.orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one,
    ThermalTransfer.Z, Complex.ofReal_tsum]

theorem pair_zero_Z (hp : 0 < p) (A : H →L[ℂ] H) :
    thermalSq T p A * T.Z p = (T.insertTrace p (star A * A)).re := by
  simp only [thermalSq, ThermalTransfer.pair, pow_zero, mul_one, mul_zero, add_zero, Nat.sub_zero]
  have h : (↑(T.Z p) : ℂ) ≠ 0 := by exact_mod_cast (T.pos _ hp).ne'
  simpa using congrArg Complex.re (div_mul_cancel₀ (T.insertTrace p (star A * A)) h)

theorem pair_one_Z (hp : 0 < p) (A : H →L[ℂ] H) :
    (T.pair p 0 1 A).re * T.Z p = (T.insertTrace (p-1) (star A * T.op * A)).re := by
  simp only [ThermalTransfer.pair, pow_one, mul_zero, zero_add]
  have h : (↑(T.Z p) : ℂ) ≠ 0 := by exact_mod_cast (T.pos _ hp).ne'
  simpa using congrArg Complex.re (div_mul_cancel₀ (T.insertTrace (p-1) (star A * T.op * A)) h)

theorem trace_right (p : ℕ) (A : H →L[ℂ] H) :
    T.insertTrace p (A * T.op) = T.insertTrace (p+1) A := by
  unfold ThermalTransfer.insertTrace
  apply tsum_congr
  intro i
  have h := T.op_pow_basis 1 i
  rw [pow_one, pow_one] at h
  rw [mul_apply_eq_comp, h, map_smul, inner_smul_right, pow_succ, Complex.ofReal_mul, mul_assoc]

theorem trace_left (p : ℕ) (A : H →L[ℂ] H) :
    T.insertTrace p (T.op * A) = T.insertTrace (p+1) A := by
  unfold ThermalTransfer.insertTrace
  apply tsum_congr
  intro i
  rw [mul_apply_eq_comp, ← pow_one T.op, ← T.self_pow,
    T.op_pow_basis, pow_one, inner_smul_left, Complex.conj_ofReal, pow_succ,
    Complex.ofReal_mul, mul_assoc]

theorem trace_add (hp : 0 < p) (A B : H →L[ℂ] H) :
    T.insertTrace p (A+B) = T.insertTrace p A + T.insertTrace p B := by
  refine (T.hasSum_insertTrace p hp _).unique ?_
  exact ((T.hasSum_insertTrace p hp A).add (T.hasSum_insertTrace p hp B)).congr_fun
    fun i => by rw [add_apply, inner_add_right, mul_add]

theorem trace_sub (hp : 0 < p) (A B : H →L[ℂ] H) :
    T.insertTrace p (A-B) = T.insertTrace p A - T.insertTrace p B := by
  refine (T.hasSum_insertTrace p hp _).unique ?_
  exact ((T.hasSum_insertTrace p hp A).sub (T.hasSum_insertTrace p hp B)).congr_fun
    fun i => by rw [sub_apply, inner_sub_right, mul_sub]

end

theorem integral_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm h).symm

private theorem integral_inner_comparison {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure X} [IsFiniteMeasure μ] (w : C(X,H)) (T A B : H →L[ℂ] H) (c : ℝ)
    (h : ∀ x, (⟪w x, A (T (w x))⟫_ℂ).re ≤ c * (⟪w x, B (T (w x))⟫_ℂ).re) :
    (∫ x, ⟪w x, A (T (w x))⟫_ℂ ∂μ).re ≤ c * (∫ x, ⟪w x, B (T (w x))⟫_ℂ ∂μ).re := by
  have hi (D : H →L[ℂ] H) : Integrable (fun x => ⟪w x, D (T (w x))⟫_ℂ) μ :=
    compact_int (w.continuous.inner (D.continuous.comp (T.continuous.comp w.continuous)))
  rw [integral_real (hi A), integral_real (hi B), ← integral_const_mul]
  exact integral_mono (hi A).re ((hi B).re.const_mul c) h

set_option maxHeartbeats 650000 in
theorem trace_bound {β : ℝ} (hβ : 0 ≤ β) {p : ℕ} (hp : 3 ≤ p)
    (A B : Op L) (c : ℝ) (h : ∀ (u v : State L) (f g : C(Slice L, ℝ)),
      Regular β u f → Regular β v g → (⟪u, A v⟫_ℂ).re ≤ c * (⟪u, B v⟫_ℂ).re) :
    ((transfer 2 (cube L) hβ).insertTrace p A).re ≤
      c * ((transfer 2 (cube L) hβ).insertTrace p B).re := by
  let n := p - 2
  have hn : 0 < n := by unfold n; omega
  let T := transfer 2 (cube L) hβ
  let w := rows L β
  rw [show p = n+2 by unfold n; omega, slice_trace hβ A hn, slice_trace hβ B hn]
  refine integral_inner_comparison w (T.op^n) A B c fun U => ?_
  obtain ⟨f,hf⟩ := regular_rows hβ U
  obtain ⟨g,hg⟩ := regular_pow hβ n U
  exact h _ _ f g hf hg

end

/-!
## Small thermal error of one-link smoothing
-/

section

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

end

/-!
## An approximate identity uniform in period and volume
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem inner_real_law (u v : State L) :
    (⟪u, v⟫_ℂ).re = ∫ U, (⟪u.1 U, v.1 U⟫_ℂ).re ∂law L := by
  change (⟪u.1, v.1⟫_ℂ).re = _
  rw [L2.inner_def, integral_real (L2.integrable_inner (𝕜 := ℂ) _ _)]

theorem inner_majorant {u v : State L} {f g : C(Slice L, ℝ)} {β : ℝ}
    (hu : Regular β u f) (hv : Regular β v g) (A : Op L) (c : ℝ)
    (h1 : ∀ᵐ U ∂law L, ‖(A u).1 U‖ ≤ c * f U)
    (h2 : ∀ᵐ U ∂law L, ‖(A v).1 U‖ ≤ c * g U) :
    (⟪u, (star A * A) v⟫_ℂ).re ≤ c^2 * (⟪u,v⟫_ℂ).re := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_real_law, inner_real_law, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) (A u).1 (A v).1).re
    ((L2.integrable_inner (𝕜 := ℂ) u.1 v.1).re.const_mul _) ?_
  filter_upwards [hu.ae, hv.ae, h1, h2] with U ha hb hs ht
  change (⟪(A u).1 U, (A v).1 U⟫_ℂ).re ≤ _ * (⟪u.1 U, v.1 U⟫_ℂ).re
  change u.1 U = _ at ha
  change v.1 U = _ at hb
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul hs ht (norm_nonneg _) ((norm_nonneg _).trans hs)).trans_eq
  rw [ha, hb, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- One-link control in the thermal norm. The period does not enter
the bound, and the norm of the inverse filter does not occur. -/
theorem thermal_link {β δ : ℝ} (hβ : 0 ≤ β) {p : ℕ} (hp : 3 ≤ p)
    (e : Edge L) {q : LinkFn} (hq : Central q) (ha : Near δ q) :
    thermalSq (transfer 2 (cube L) hβ) p (linkOp e hq - 1) ≤
      ((1+modulus β)*δ)^2 := by
  let T := transfer 2 (cube L) hβ
  let A := linkOp e hq - 1
  apply le_of_mul_le_mul_right _ (T.pos p (by omega))
  rw [pair_zero_Z _ (by omega)]
  have ht := trace_bound hβ hp (star A * A) 1 (((1+modulus β)*δ)^2)
    (fun _ _ _ _ hu hv => inner_majorant hu hv A _ (hu.link_ae_bound e hq ha)
      (hv.link_ae_bound e hq ha))
  rwa [trace_identity, Complex.ofReal_re] at ht

end

end TruthMines.ThermalPressure
