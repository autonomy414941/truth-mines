module

public import TruthMines.ThermalPressure.Positive

/-!
# Trace comparison via regular representatives
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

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

end TruthMines.ThermalPressure
