module

public import TruthMines.Results.ThermalPressure.Entropy
public import TruthMines.Results.ThermalPressure.Rotation
public import TruthMines.Results.ThermalPressure.Forward

/-!
# The trace in terms of positive continuous Wilson columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Thermal traces from continuous transfer columns
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private def averageMap : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ x, F x ∂μ
      map_add' := fun F G => integral_add (compact_int F.continuous) (compact_int G.continuous)
      map_smul' := fun c F => integral_smul c F }
    1 (fun F => by
      rw [one_mul]
      apply (norm_integral_le_integral_norm _).trans
      simpa using integral_mono (μ := μ) (compact_int F.continuous.norm)
        (integrable_const ‖F‖) F.norm_coe_le_norm)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem term_bound (A : H →L[ℂ] H) (k : C(X,H)) (n : ℕ) (i : T.Index) (x : X) :
    ‖(↑(T.value i ^ n) : ℂ) * (⟪k x, A (T.basis i)⟫_ℂ * ⟪T.basis i, k x⟫_ℂ)‖ ≤
      T.value i ^ n * ((‖k‖ * ‖A‖) * ‖k‖) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (T.nonneg i) n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (T.nonneg _) _)
  have h := (A.le_opNorm (T.basis i)).trans_eq (by rw [T.basis.orthonormal.norm_eq_one, mul_one])
  have ha := (norm_inner_le_norm (𝕜 := ℂ) (k x) (A (T.basis i))).trans
    (mul_le_mul (k.norm_coe_le_norm x) h (norm_nonneg _) (norm_nonneg _))
  have hb : ‖⟪T.basis i, k x⟫_ℂ‖ ≤ ‖k‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [T.basis.orthonormal.norm_eq_one, one_mul]
    exact k.norm_coe_le_norm x
  exact mul_le_mul ha hb (norm_nonneg _) (by positivity)

private theorem column_expansion (A : H →L[ℂ] H) (n : ℕ) (v : H) :
    HasSum (fun i => (↑(T.value i ^ n) : ℂ) *
      (⟪v, A (T.basis i)⟫_ℂ * ⟪T.basis i, v⟫_ℂ)) ⟪v, A ((T.op^n) v)⟫_ℂ := by
  have h := T.basis.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint A v) ((T.op^n) v)
  rw [ContinuousLinearMap.adjoint_inner_left] at h
  refine h.congr_fun fun i => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← T.self_pow, T.op_pow_basis,
    inner_smul_left, Complex.conj_ofReal]
  ring

/-- Cutting two free time steps out of a trace gives a continuous integral
over a single slice. The middle operator need not have an integral kernel. -/
theorem trace_integral (k : C(X,H))
    (hk : ∀ u v : H, ∫ x, ⟪u, k x⟫_ℂ * ⟪k x, v⟫_ℂ ∂μ = ⟪T.op u, T.op v⟫_ℂ)
    (A : H →L[ℂ] H) {n : ℕ} (hn : 0 < n) :
    T.insertTrace (n+2) A = ∫ x, ⟪k x, A ((T.op^n) (k x))⟫_ℂ ∂μ := by
  let f (i : T.Index) : C(X,ℂ) :=
    ⟨fun x => (↑(T.value i ^ n) : ℂ) * (⟪k x, A (T.basis i)⟫_ℂ * ⟪T.basis i, k x⟫_ℂ),
      continuous_const.mul ((k.continuous.inner continuous_const).mul
        (continuous_const.inner k.continuous))⟩
  have h : Summable f := by
    apply Summable.of_norm_bounded ((T.summable n hn).mul_right ((‖k‖ * ‖A‖) * ‖k‖))
    intro i
    exact ((f i).norm_le (mul_nonneg (pow_nonneg (T.nonneg i) _) (by positivity))).mpr
      (term_bound T A k n i)
  have he (x : X) : (∑' i, f i) x = ⟪k x, A ((T.op^n) (k x))⟫_ℂ :=
    (ContinuousMap.hasSum_apply h.hasSum x).unique (column_expansion T A n (k x))
  have hi (i : T.Index) : averageMap μ (f i) =
      (↑(T.value i^(n+2)) : ℂ) * ⟪T.basis i, A (T.basis i)⟫_ℂ := by
    change ∫ x, (↑(T.value i ^ n) : ℂ) *
      (⟪k x, A (T.basis i)⟫_ℂ * ⟪T.basis i, k x⟫_ℂ) ∂μ = _
    simp_rw [mul_comm ⟪k _, A (T.basis i)⟫_ℂ]
    rw [integral_const_mul, hk, ← T.positive.inner_left_eq_inner_right
      (T.op (T.basis i)) (A (T.basis i)), T.eigen, map_smul, T.eigen,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, pow_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow]
    ring
  have hx : T.insertTrace (n+2) A = averageMap μ (∑' i, f i) :=
    (T.hasSum_insertTrace _ (by omega) _).unique
      (((averageMap μ).hasSum h.hasSum).congr_fun fun i => (hi i).symm)
  rw [hx]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

end

/-!
## Continuous physical Wilson rows representing the thermal trace
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Kernel at coupling β before projection. -/
def bareKernel (β : ℝ) (U V : Slice L) : ℝ := (bare L (Real.sqrt β)).K U V

theorem bare_positive (β : ℝ) (U V : Slice L) : 0 < bareKernel β U V :=
  (bare _ _).pos U V

theorem bare_symm (β : ℝ) (U V : Slice L) : bareKernel β U V = bareKernel β V U :=
  (bare _ _).sym U V

theorem bare_continuous (L : ℕ) [NeZero L] (β : ℝ) :
    Continuous (Function.uncurry (bareKernel (L := L) β)) :=
  (bare _ _).cont

def bareRows (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L, C(Slice L, ℂ)) :=
  ContinuousMap.curry ⟨fun p => (bareKernel β p.1 p.2 : ℂ),
    Complex.continuous_ofReal.comp (bare_continuous L β)⟩

/-- Projection is on the open end of a row, so its argument can be
any physical vector. -/
def rows (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L, State L) :=
  ⟨fun U => (gaugeFixed (S := cube L) (N := 2)).orthogonalProjectionOnto
    (sliceToLp (bareRows L β U)), (gaugeFixed (S := cube L) (N := 2)).orthogonalProjectionOnto.continuous.comp
      (sliceToLp.continuous.comp (bareRows L β).continuous)⟩

theorem rows_lp (β : ℝ) (U : Slice L) :
    (rows L β U).1 = sliceToLp (gaussContinuous (bareRows L β U)) := by
  rw [← gaussProjection_toLp, gaussProjection_eq_starProjection]
  rfl

theorem rows_inner (β : ℝ) (U : Slice L) (v : State L) :
    ⟪rows L β U, v⟫_ℂ = output (Real.sqrt β) v U := by
  unfold rows
  rw [ContinuousMap.coe_mk, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    L2.inner_def, output_eq]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
    (law L) (𝕜 := ℂ) (bareRows L β U)] with V hv
  change sliceToLp (bareRows L β U) V = (bareKernel β U V : ℂ) at hv
  rw [hv, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rfl

theorem transfer_ae {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    ⇑((transfer 2 (cube L) hβ).op v).1 =ᵐ[law L] ⇑(output (Real.sqrt β) v) := by
  rw [op_eq]
  have h := physical_output (Real.sqrt β) v
  rwa [Real.sq_sqrt hβ] at h

theorem rows_pair {β : ℝ} (hβ : 0 ≤ β) (u v : State L) :
    ∫ U, ⟪u, rows L β U⟫_ℂ * ⟪rows L β U, v⟫_ℂ ∂law L =
      ⟪(transfer 2 (cube L) hβ).op u, (transfer 2 (cube L) hβ).op v⟫_ℂ := by
  let T := transfer 2 (cube L) hβ
  change _ = ⟪(T.op u).1, (T.op v).1⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transfer_ae hβ u, transfer_ae hβ v] with U hu hv
  change (T.op u).1 U = _ at hu
  change (T.op v).1 U = _ at hv
  rw [RCLike.inner_apply, hu, hv, ← rows_inner, ← rows_inner]
  exact (congrArg (fun z : ℂ => z * ⟪rows L β U, v⟫_ℂ)
    (inner_conj_symm u (rows L β U) (𝕜 := ℂ)).symm).trans (mul_comm _ _)

theorem slice_trace {β : ℝ} (hβ : 0 ≤ β) (A : Op L) {n : ℕ} (hn : 0 < n) :
    (transfer 2 (cube L) hβ).insertTrace (n+2) A =
      ∫ U, ⟪rows L β U, A (((transfer 2 (cube L) hβ).op^n) (rows L β U))⟫_ℂ ∂law L :=
  trace_integral _ _ _ (rows_pair hβ) A hn

end

/-!
## Uniform local comparison for Wilson kernel columns
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Independent of the spatial period. The constant accounts for the
incident half weights and a single temporal term. -/
def rate (β : ℝ) : ℝ := 322 * |β|

theorem rate_nonneg (β : ℝ) : 0 ≤ rate β := by unfold rate; positivity

private theorem moving_move (e : Edge L) (x : Spin) (U V : Slice L) :
    |moving (move e x U) V - moving U V| ≤ 2 * chord x 1 := by
  rw [moving_comm, moving_comm U, moving, moving, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e]
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (trace_lip _ _).trans ?_
    rw [chord_right]
    exact mul_le_mul_of_nonneg_left (chord_move e e x U) (by norm_num)
  · intro i _ hi
    rw [fixed hi, sub_self]
  simp

theorem bare_formula {β : ℝ} (hβ : 0 ≤ β) (U V : Slice L) :
    bareKernel β U V = Real.exp (-(β * moving U V +
      spatialActionOnSlice β (sliceLift U)/2 + spatialActionOnSlice β (sliceLift V)/2)) := by
  rw [bareKernel, bare_eq, Real.sq_sqrt hβ]

theorem bare_move {β : ℝ} (hβ : 0 ≤ β) (e : Edge L) (x : Spin) (U V : Slice L) :
    bareKernel β (move e x U) V ≤
      Real.exp (rate β * chord x 1) * bareKernel β U V := by
  rw [bare_formula hβ, bare_formula hβ, ← Real.exp_add, Real.exp_le_exp, rate]
  have ha := action_move e x U β
  have hm := moving_move e x U V
  rw [abs_of_nonneg hβ] at ha ⊢
  linarith [(abs_le.mp ha).1, mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hβ]

theorem bare_move_right {β : ℝ} (hβ : 0 ≤ β) (e : Edge L) (x : Spin) (U V : Slice L) :
    bareKernel β U (move e x V) ≤
      Real.exp (rate β * chord x 1) * bareKernel β U V := by
  rw [bare_symm, bare_symm β U V]
  exact bare_move hβ e x V U

theorem move_gauge (e : Edge L) (x : Spin) (g : Gauge L) (U : Slice L) :
    sliceGauge g (move e x U) =
      move e (g (sliceGraphTarget e) * x * (g (sliceGraphTarget e))⁻¹) (sliceGauge g U) := by
  funext i
  rw [sliceGauge_apply]
  by_cases h : i = e
  · subst i
    rw [moved, moved, sliceGauge_apply]
    unfold sliceGraphTarget
    group
  rw [fixed h, fixed h, sliceGauge_apply]

omit [NeZero L] in
theorem move_inverse (e : Edge L) (x : Spin) (U : Slice L) :
    move e x⁻¹ (move e x U) = U := by
  simp only [move, Pi.mulSingle_inv, mul_inv_cancel_right]

theorem inverse_chord (x : Spin) : chord x⁻¹ 1 = chord x 1 := by
  simpa only [inv_one] using chord_inverse x 1

/-- A comparison for the nonnegative continuous representatives of all
transfer columns, including powers. -/
structure Regular (β : ℝ) (v : State L) (f : C(Slice L, ℝ)) : Prop where
  ae : ⇑v.1 =ᵐ[law L] fun U => (f U : ℂ)
  pos : ∀ U, 0 ≤ f U
  ratio : ∀ e x U, f (move e x U) ≤ Real.exp (rate β * chord x 1) * f U

def modulus (β : ℝ) : ℝ := Real.exp (2 * rate β) * rate β

theorem modulus_nonneg (β : ℝ) : 0 ≤ modulus β :=
  mul_nonneg (Real.exp_pos _).le (rate_nonneg β)

theorem Regular.variation {β : ℝ} {v : State L} {f : C(Slice L, ℝ)} (h : Regular β v f)
    (e : Edge L) (x : Spin) (U : Slice L) :
    |f (move e x U) - f U| ≤ (modulus β * chord x 1) * f U := by
  let a := rate β * chord x 1
  have ha : 0 ≤ a := mul_nonneg (rate_nonneg β) (chord_nonneg _ _)
  have h1 : Real.exp a - 1 ≤ modulus β * chord x 1 := by
    have hb := exp_difference (x := a) (y := 0) (c := 2 * rate β)
      (by unfold a; nlinarith [mul_le_mul_of_nonneg_left (chord_le_two x 1) (rate_nonneg β)])
      (mul_nonneg (by norm_num) (rate_nonneg β))
    rw [sub_zero, abs_of_nonneg ha, Real.exp_zero] at hb
    exact (le_abs_self _).trans (hb.trans_eq (by unfold a modulus; ring))
  have h2 : f U ≤ Real.exp a * f (move e x U) := by
    have hh := h.ratio e x⁻¹ (move e x U)
    rwa [move_inverse, inverse_chord] at hh
  have h3 : f (move e x U) ≤ Real.exp a * f U := h.ratio _ _ _
  rw [abs_le]
  have hu := mul_le_mul_of_nonneg_right h1 (h.pos U)
  have hl : f U - f (move e x U) ≤ (Real.exp a - 1) * f U := by
    rcases le_total (f (move e x U)) (f U) with hv|hv
    · linarith [mul_le_mul_of_nonneg_left hv
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha))]
    linarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha)) (h.pos U)]
  constructor <;> linarith

end

/-!
## Positive columns for every time separation
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

theorem regular_of_rep {β : ℝ} {v : State L} {F : C(Slice L, ℂ)}
    (ha : ⇑v.1 =ᵐ[law L] ⇑F) (f : Slice L → ℝ) (hf : ∀ U, F U = (↑(f U) : ℂ))
    (hp : ∀ U, 0 ≤ f U) (hr : ∀ e x U, f (move e x U) ≤
      Real.exp (rate β * chord x 1) * f U) :
    ∃ g, Regular β v g := by
  have hc : Continuous f := by
    have ht := Complex.continuous_re.comp F.continuous
    simpa only [Function.comp_def, hf, Complex.ofReal_re] using ht
  exact ⟨⟨f,hc⟩, ha.trans (Filter.Eventually.of_forall hf), hp, hr⟩

theorem bare_row_cont (β : ℝ) (U : Slice L) : Continuous (bareKernel β U) := by
  have hc : Continuous (fun V => (bareKernel β U V : ℂ)) := (bareRows L β U).continuous
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hc

theorem regular_rows {β : ℝ} (hβ : 0 ≤ β) (U : Slice L) :
    ∃ f, Regular β (rows L β U) f := by
  let μ := vertexHaar (cube L) 2
  let k (V : Slice L) (g : Gauge L) := bareKernel β U (sliceGauge g V)
  have hc (V : Slice L) : Continuous (k V) :=
    (bare_row_cont β U).comp (continuous_sliceGauge_pair.comp (continuous_id.prodMk continuous_const))
  refine regular_of_rep (F := gaussContinuous (bareRows L β U)) ?_
    (fun V => ∫ g, k V g ∂μ) ?_ ?_ ?_
  · rw [rows_lp]
    exact ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) _
  · intro V
    rw [gaussContinuous_apply, ← integral_complex_ofReal]
    rfl
  · exact fun V => integral_nonneg fun g => (bare_positive _ _ _).le
  intro e x V
  rw [← integral_const_mul]
  refine integral_mono (compact_int (hc _)) (compact_int (continuous_const.mul (hc _))) fun g => ?_
  dsimp only [k]
  rw [move_gauge]
  simpa only [chord_conjugate] using bare_move_right hβ e
    (g (sliceGraphTarget e) * x * (g (sliceGraphTarget e))⁻¹) U (sliceGauge g V)

theorem output_rep {β : ℝ} {v : State L} {f : Slice L → ℝ}
    (ha : ⇑v.1 =ᵐ[law L] fun U => (f U : ℂ)) (U : Slice L) :
    output (Real.sqrt β) v U =
      (↑(∫ V, bareKernel β U V * f V ∂law L) : ℂ) := by
  rw [output_eq, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ha] with V hv
  change v.1 V = _ at hv
  rw [hv, Complex.ofReal_mul]
  rfl

theorem Regular.step {β : ℝ} (hβ : 0 ≤ β) {v : State L} {f : C(Slice L, ℝ)}
    (hv : Regular β v f) : ∃ g, Regular β ((transfer 2 (cube L) hβ).op v) g := by
  have hc (U : Slice L) : Continuous (fun V => bareKernel β U V * f V) :=
    (bare_row_cont β U).mul f.continuous
  refine regular_of_rep (transfer_ae hβ _) _ (output_rep hv.ae) ?_ ?_
  · exact fun U => integral_nonneg (fun V => mul_nonneg (bare_positive _ _ _).le (hv.pos V))
  intro e x U
  rw [← integral_const_mul]
  refine integral_mono (compact_int (hc _)) (compact_int (continuous_const.mul (hc _))) fun V => ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (bare_move hβ e x U V) (hv.pos V)

theorem regular_pow {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (U : Slice L) :
    ∃ g, Regular β (((transfer 2 (cube L) hβ).op^n) (rows L β U)) g := by
  induction n with
  | zero => rw [pow_zero]; exact regular_rows hβ U
  | succ n ih =>
    obtain ⟨_, hg⟩ := ih
    rw [pow_succ', mul_apply_eq_comp]
    exact hg.step hβ

end

end TruthMines.ThermalPressure
