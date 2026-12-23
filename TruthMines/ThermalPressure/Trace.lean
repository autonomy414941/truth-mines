module

public import TruthMines.ThermalPressure.Mass
public import TruthMines.ThermalPressure.Link

/-!
# Thermal traces from continuous transfer columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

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

end TruthMines.ThermalPressure
