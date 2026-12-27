module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Complete SU(2) Wilson character expansion with a uniform spin tail

The Weyl density already proved for the actual normalized Haar measure gives
orthogonality of the Chebyshev characters. Their recurrence spans the real
polynomials; Weierstrass then makes their Haar coefficients determine a
continuous class function of the half trace. The adjacent-ratio factorial coefficient
bound yields an absolutely and uniformly convergent series and an explicit
geometric tail for nonnegative coupling. This proves the normalized form
of the classical plaquette expansion in Billò, Caselle, D’Adda and Panzeri,
Eq. (19), after cancellation of the common scalar.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open _root_.MeasureTheory Set

private theorem adjacentRatio_le_linear (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    adjacentRatio n β ≤ β / (2 * ((n+1 : ℕ) : ℝ)) := by
  rw [adjacentRatio_eq_cf n]
  exact div_le_div_of_nonneg_left hβ (by positivity)
    (le_add_of_nonneg_right (mul_nonneg hβ (adjacentRatio_nonneg (n+1) hβ)))

private theorem normalizedRatio_le_factorial (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    normalizedRatio m β ≤ (β / 2)^m / ((m+1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show normalizedRatio (m+1) β =
        normalizedRatio m β * adjacentRatio (m+1) β from Finset.prod_range_succ _ _]
      calc
        _ ≤ ((β / 2)^m / ((m+1).factorial : ℝ)) *
            (β / (2 * (((m+1)+1 : ℕ) : ℝ))) :=
          mul_le_mul ih (adjacentRatio_le_linear (m+1) hβ)
            (adjacentRatio_nonneg (m+1) hβ) (by positivity)
        _ = _ := by
          rw [pow_succ, Nat.factorial_succ (m+1), Nat.cast_mul]
          ring

private theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ)*θ)| ≤ (n : ℝ)*|Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc
        _ ≤ |Real.sin ((n : ℝ)*θ) * Real.cos θ| +
            |Real.cos ((n : ℝ)*θ) * Real.sin θ| := abs_add_le _ _
        _ ≤ |Real.sin ((n : ℝ)*θ)| + |Real.sin θ| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add ih (le_refl _)

private theorem abs_eval_spinCharacter_of_mem_Icc (m : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x| ≤ ((m+1 : ℕ) : ℝ) := by
  have hclosed : IsClosed {z : ℝ | |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval z| ≤ ((m+1 : ℕ) : ℝ)} :=
    isClosed_le (Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.abs continuous_const
  have hsub : Ioo (-1 : ℝ) 1 ⊆ {z : ℝ |
      |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval z| ≤ ((m+1 : ℕ) : ℝ)} := by
    intro z hz
    let θ := Real.arccos z
    have hθ : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hz.2) (Real.arccos_lt_pi.mpr hz.1)
    have hc : Real.cos θ = z := Real.cos_arccos hz.1.le hz.2.le
    have hs := abs_sin_nat_mul_le (m+1) θ
    rw [← spinCharacter_angle m, abs_mul, abs_of_pos hθ, hc] at hs
    exact le_of_mul_le_mul_right hs hθ
  apply closure_minimal hsub hclosed
  rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- The normalized real trace of an SU(2) matrix lies in the closed unit interval. -/
theorem halfTrace_mem_Icc (U : SUN 2) : halfTrace U ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp U.2).1)
  norm_num at h
  change -1 ≤ halfTrace U ∧ halfTrace U ≤ 1
  apply abs_le.mp
  rw [halfTrace, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ)<2)).2 (by simpa using h)

theorem abs_spinCharacter_le (m : ℕ) (U : SUN 2) :
    |spinCharacter m U| ≤ ((m+1 : ℕ) : ℝ) :=
  abs_eval_spinCharacter_of_mem_Icc m (halfTrace_mem_Icc U)



private theorem integral_cos_int_mul (n : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ)*θ)) =
      if n = 0 then Real.pi else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [ite_eq_right hn, intervalIntegral.integral_comp_mul_left _ hnr, _root_.integral_cos]
    simp [Real.sin_int_mul_pi]

theorem integral_spinCharacter_mul (m n : ℕ) :
    ∫ g : SUN 2, spinCharacter m g * spinCharacter n g ∂(sunHaar 2) =
      if m = n then 1 else 0 := by
  let p := Polynomial.Chebyshev.U ℝ (m : ℤ)
  let q := Polynomial.Chebyshev.U ℝ (n : ℤ)
  let f (x : ℝ) := p.eval x * q.eval x
  have hf : Continuous f := p.continuous.mul q.continuous
  let a : ℤ := (m : ℤ)+1
  let b : ℤ := (n : ℤ)+1
  let c (k : ℤ) (θ : ℝ) := Real.cos ((k : ℝ)*θ)
  have hC (k : ℤ) : Continuous (c k) := by dsimp [c]; fun_prop
  change (∫ g : SUN 2, f (halfTrace g) ∂(sunHaar 2)) = _
  rw [integral_halfTrace_sunHaar f hf]
  have hpoint :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * (c (a-b) θ - c (a+b) θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    have hp' : p.eval (Real.cos θ) * Real.sin θ = Real.sin ((a : ℝ)*θ) := by
      have e : (a : ℝ) = ((m+1 : ℕ) : ℝ) := by simp [a]
      rw [e]
      exact spinCharacter_angle m θ
    have hq' : q.eval (Real.cos θ) * Real.sin θ = Real.sin ((b : ℝ)*θ) := by
      have e : (b : ℝ) = ((n+1 : ℕ) : ℝ) := by simp [b]
      rw [e]
      exact spinCharacter_angle n θ
    calc
      _ = (p.eval (Real.cos θ) * Real.sin θ) * (q.eval (Real.cos θ) * Real.sin θ) := by
        dsimp [f]
        ring
      _ = Real.sin ((a : ℝ)*θ) * Real.sin ((b : ℝ)*θ) := by rw [hp', hq']
      _ = _ := by
        dsimp only [c]
        have ha : (((a-b : ℤ) : ℝ)*θ) = (a : ℝ)*θ-(b : ℝ)*θ := by push_cast; ring
        have hb : (((a+b : ℤ) : ℝ)*θ) = (a : ℝ)*θ+(b : ℝ)*θ := by push_cast; ring
        rw [ha, hb, Real.cos_sub, Real.cos_add]
        ring
  rw [hpoint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hC _).intervalIntegrable _ _) ((hC _).intervalIntegrable _ _)]
  change (2 / Real.pi) * (1/2 * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (((a-b : ℤ) : ℝ)*θ)) -
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos (((a+b : ℤ) : ℝ)*θ)))) = _
  rw [integral_cos_int_mul, integral_cos_int_mul]
  have hsum : a+b ≠ 0 := by dsimp [a,b]; omega
  by_cases h : m = n
  · have hsub : a-b = 0 := by dsimp [a,b]; omega
    simp [h, hsub, hsum]
    field_simp [Real.pi_ne_zero]
  · have hsub : a-b ≠ 0 := by dsimp [a,b]; omega
    simp [h, hsub, hsum]



/-- For nonnegative coupling, a majorant for the normalized spin `m/2`
Wilson expansion term. -/
def wilsonSpinMajorant (β : ℝ) (m : ℕ) : ℝ :=
  (((m+1 : ℕ) : ℝ) * (β/2)^m) / (m.factorial : ℝ)

private theorem wilsonSpinMajorant_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    0 ≤ wilsonSpinMajorant β m := by
  unfold wilsonSpinMajorant
  positivity

private theorem wilsonSpinMajorant_succ_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    wilsonSpinMajorant β (m+1) ≤
      wilsonSpinMajorant β m * (β / ((m+1 : ℕ) : ℝ)) := by
  have hm : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have heq : wilsonSpinMajorant β (m+1) =
      (wilsonSpinMajorant β m * (β / ((m+1 : ℕ) : ℝ))) *
        (((m+2 : ℕ) : ℝ) / (2 * ((m+1 : ℕ) : ℝ))) := by
    unfold wilsonSpinMajorant
    rw [Nat.factorial_succ m, Nat.cast_mul, pow_succ]
    push_cast at hm ⊢
    field_simp [hm, hp]
    ring
  rw [heq]
  apply mul_le_of_le_one_right (mul_nonneg (wilsonSpinMajorant_nonneg hβ m) (by positivity))
  apply (div_le_one (by positivity)).mpr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem wilsonSpinMajorant_le_geometric {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (hN : 2 * β ≤ ((N+1 : ℕ) : ℝ)) (k : ℕ) :
    wilsonSpinMajorant β (N+k) ≤ wilsonSpinMajorant β N * (1/2 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hN' : 2 * β ≤ (((N+k)+1 : ℕ) : ℝ) :=
        hN.trans (by exact_mod_cast show N+1 ≤ (N+k)+1 by omega)
      have hc : β / (((N+k)+1 : ℕ) : ℝ) ≤ (1/2 : ℝ) := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith only [hN']
      rw [show N + (k+1) = (N+k)+1 by omega, pow_succ, ← mul_assoc]
      exact (wilsonSpinMajorant_succ_le hβ (N+k)).trans
        (mul_le_mul ih hc (by positivity) (by positivity [wilsonSpinMajorant_nonneg hβ N]))

private theorem summable_wilsonSpinMajorant {β : ℝ} (hβ : 0 ≤ β) :
    Summable (wilsonSpinMajorant β) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2*β)
  have hN' : 2 * β ≤ ((N+1 : ℕ) : ℝ) :=
    hN.le.trans (by exact_mod_cast Nat.le_succ N)
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun k => wilsonSpinMajorant_nonneg hβ (k+N))
    (fun k => by simpa [Nat.add_comm] using wilsonSpinMajorant_le_geometric hβ N hN' k)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _)

private theorem tsum_wilsonSpinMajorant_tail {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (hN : 2 * β ≤ ((N+1 : ℕ) : ℝ)) :
    (∑' k : ℕ, wilsonSpinMajorant β (N+k)) ≤ 2*wilsonSpinMajorant β N := by
  have h1 : Summable (fun k : ℕ => wilsonSpinMajorant β (N+k)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff N).mpr (summable_wilsonSpinMajorant hβ)
  have hg : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    _ ≤ ∑' k : ℕ, wilsonSpinMajorant β N * (1/2 : ℝ)^k :=
      h1.tsum_le_tsum (fun k => wilsonSpinMajorant_le_geometric hβ N hN k) (hg.mul_left _)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring



open scoped Polynomial

private abbrev classInterval := Icc (-1 : ℝ) 1
private abbrev ClassFunction := C(classInterval, ℝ)

private def halfTraceClass (u : SUN 2) : classInterval :=
  ⟨halfTrace u, halfTrace_mem_Icc u⟩

private theorem continuous_halfTraceClass : Continuous halfTraceClass :=
  continuous_halfTrace.subtype_mk _

private noncomputable def spinPoly (m : ℕ) : ℝ[X] :=
  Polynomial.Chebyshev.U ℝ (m : ℤ)

private noncomputable def spinClass (m : ℕ) : ClassFunction :=
  (spinPoly m).toContinuousMapOn classInterval

private noncomputable def kernelClass (β : ℝ) : ClassFunction :=
  ⟨fun x => Real.exp (-β * (1 - x.1)), by fun_prop⟩

private noncomputable def normalizedKernelClass (β : ℝ) : ClassFunction :=
  (wilsonCharacterCoeff 0 β)⁻¹ • kernelClass β

private noncomputable def normalizedTermClass (β : ℝ) (m : ℕ) : ClassFunction :=
  (((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β) • spinClass m

private theorem norm_spinClass_le (m : ℕ) :
    ‖spinClass m‖ ≤ ((m+1 : ℕ) : ℝ) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  simpa only [spinClass, spinPoly, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using
    abs_eval_spinCharacter_of_mem_Icc m x.2

private theorem norm_normalizedTermClass_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ‖normalizedTermClass β m‖ ≤ wilsonSpinMajorant β m := by
  have hr : 0 ≤ normalizedRatio m β := normalizedRatio_nonneg m hβ
  have hm : 0 < ((m+1 : ℕ) : ℝ) := by positivity
  unfold normalizedTermClass
  rw [norm_smul, Real.norm_eq_abs, wilsonNormalizedCoeff_eq_normalizedRatio m hβ,
    abs_of_nonneg (mul_nonneg hm.le hr)]
  calc
    _ ≤ (((m+1 : ℕ) : ℝ) * normalizedRatio m β) * ((m+1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (norm_spinClass_le m) (mul_nonneg hm.le hr)
    _ ≤ (((m+1 : ℕ) : ℝ) * ((β / 2)^m / ((m+1).factorial : ℝ))) * ((m+1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (normalizedRatio_le_factorial m hβ) hm.le) hm.le
    _ = _ := by
      rw [wilsonSpinMajorant, Nat.factorial_succ m, Nat.cast_mul]
      field_simp [hm.ne', show (m.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero m]

private theorem summable_normalizedTermClass {β : ℝ} (hβ : 0 ≤ β) :
    Summable (normalizedTermClass β) :=
  Summable.of_norm_bounded (summable_wilsonSpinMajorant hβ) (norm_normalizedTermClass_le hβ)

private theorem integrable_class_mul (f g : ClassFunction) :
    Integrable (fun U : SUN 2 => f (halfTraceClass U) * g (halfTraceClass U)) (sunHaar 2) :=
  ((f.continuous.comp continuous_halfTraceClass).mul
    (g.continuous.comp continuous_halfTraceClass)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private noncomputable def classHaarPairLinear (g : ClassFunction) : ClassFunction →ₗ[ℝ] ℝ where
  toFun f := ∫ U : SUN 2, f (halfTraceClass U) * g (halfTraceClass U) ∂(sunHaar 2)
  map_add' f h := by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_class_mul f g) (integrable_class_mul h g)
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    simp only [mul_assoc]

private noncomputable def classHaarPair (g : ClassFunction) : ClassFunction →L[ℝ] ℝ :=
  (classHaarPairLinear g).mkContinuous ‖g‖ fun f => by
    have h := norm_integral_le_of_norm_le_const (μ := sunHaar 2) (C := ‖f‖*‖g‖)
      (f := fun U : SUN 2 => f (halfTraceClass U) * g (halfTraceClass U))
      (ae_of_all _ fun U : SUN 2 => by
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f (halfTraceClass U))
          (ContinuousMap.norm_coe_le_norm g (halfTraceClass U))
          (norm_nonneg _) (norm_nonneg _))
    simpa [classHaarPairLinear, Measure.real_def, mul_comm] using h

private theorem classHaarPair_apply (g f : ClassFunction) :
    classHaarPair g f =
      ∫ U : SUN 2, f (halfTraceClass U) * g (halfTraceClass U) ∂(sunHaar 2) := rfl

private theorem classHaarPair_swap (f g : ClassFunction) :
    classHaarPair g f = classHaarPair f g := by
  simp only [classHaarPair_apply, mul_comm]

private theorem classHaarPair_spin (m n : ℕ) :
    classHaarPair (spinClass n) (spinClass m) = if m = n then 1 else 0 := by
  rw [classHaarPair_apply]
  exact integral_spinCharacter_mul m n

private theorem normalizedKernelClass_coefficient (β : ℝ) (m : ℕ) :
    classHaarPair (spinClass m) (normalizedKernelClass β) =
      ((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β := by
  rw [normalizedKernelClass, map_smul, smul_eq_mul, classHaarPair_apply]
  change (wilsonCharacterCoeff 0 β)⁻¹ * wilsonCharacterCoeff m β = _
  unfold wilsonNormalizedCoeff
  have hm : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_mul_inv, mul_inv]
  field_simp [hm]

private theorem normalizedTermClass_coefficient (β : ℝ) (m n : ℕ) :
    classHaarPair (spinClass n) (normalizedTermClass β m) =
      if m = n then ((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β else 0 := by
  rw [normalizedTermClass, map_smul, classHaarPair_spin]
  split_ifs <;> simp [smul_eq_mul]



private def spinSpan : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range spinPoly)

private theorem spinPoly_mem (m : ℕ) : spinPoly m ∈ spinSpan :=
  Submodule.subset_span ⟨m, rfl⟩

private theorem X_mul_spinPoly_mem (m : ℕ) :
    Polynomial.X * spinPoly m ∈ spinSpan := by
  have h : (2 : ℝ) • (Polynomial.X * spinPoly m) ∈ spinSpan := by
    cases m with
    | zero =>
        have he : (2 : ℝ) • (Polynomial.X * spinPoly 0) = spinPoly 1 := by
          norm_num [spinPoly, Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
        rw [he]
        exact spinPoly_mem 1
    | succ m =>
        have hRec : spinPoly (m+2) = 2 * Polynomial.X * spinPoly (m+1) - spinPoly m := by
          simp [spinPoly]
        have he : (2 : ℝ) • (Polynomial.X * spinPoly (m+1)) =
            spinPoly (m+2) + spinPoly m := by
          rw [hRec, Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
          ring
        rw [he]
        exact spinSpan.add_mem (spinPoly_mem (m+2)) (spinPoly_mem m)
  have h' := spinSpan.smul_mem (1/2 : ℝ) h
  simpa [smul_smul] using h'

private theorem X_mul_mem_spinSpan {p : ℝ[X]} (hp : p ∈ spinSpan) :
    Polynomial.X * p ∈ spinSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨m, rfl⟩
    exact X_mul_spinPoly_mem m
  · simp
  · intro p q _ _ hp hq
    rw [mul_add]
    exact spinSpan.add_mem hp hq
  · intro r p _ hp
    rw [mul_smul_comm]
    exact spinSpan.smul_mem r hp

private theorem polynomial_mem_spinSpan (p : ℝ[X]) : p ∈ spinSpan := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact spinSpan.add_mem hp hq
  | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      apply spinSpan.smul_mem
      induction n with
      | zero =>
          simpa [spinPoly] using spinPoly_mem 0
      | succ n hn =>
          rw [pow_succ']
          exact X_mul_mem_spinSpan hn

private theorem denseRange_polynomial_class :
    DenseRange (fun p : ℝ[X] => p.toContinuousMapOn classInterval) := by
  intro f
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap (-1) 1 f ε hε
  refine ⟨p.toContinuousMapOn _, ⟨p,rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact hp

private theorem classHaarPair_eq_zero_of_spin (f : ClassFunction)
    (hf : ∀ m, classHaarPair f (spinClass m) = 0) :
    classHaarPair f f = 0 := by
  let L := classHaarPair f
  let T : ℝ[X] →ₗ[ℝ] ℝ := L.toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom classInterval).toLinearMap
  have hW : spinSpan ≤ LinearMap.ker T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact hf m
  have hP (p : ℝ[X]) : L (p.toContinuousMapOn classInterval) = 0 :=
    hW (polynomial_mem_spinSpan p)
  have hL : (fun x => L x) = (fun _ : ClassFunction => (0 : ℝ)) :=
    denseRange_polynomial_class.equalizer L.continuous continuous_const (funext hP)
  exact congr_fun hL f

private theorem normalizedKernelClass_eval_eq_tsum {β : ℝ} (hβ : 0 ≤ β) (U : SUN 2) :
    normalizedKernelClass β (halfTraceClass U) =
      ∑' m : ℕ, normalizedTermClass β m (halfTraceClass U) := by
  let s : ClassFunction := ∑' m, normalizedTermClass β m
  let r := normalizedKernelClass β - s
  have hSum := summable_normalizedTermClass hβ
  have hT (n : ℕ) : classHaarPair (spinClass n) s =
      ((n+1 : ℕ) : ℝ) * wilsonNormalizedCoeff n β := by
    change classHaarPair (spinClass n) (∑' m, normalizedTermClass β m) = _
    rw [ContinuousLinearMap.map_tsum _ hSum]
    simp_rw [normalizedTermClass_coefficient]
    rw [tsum_eq_single n]
    · simp
    · intro i hi
      simp [hi]
  have hrChar (m : ℕ) : classHaarPair r (spinClass m) = 0 := by
    rw [classHaarPair_swap]
    change classHaarPair (spinClass m) (normalizedKernelClass β - s) = _
    rw [map_sub, hT, normalizedKernelClass_coefficient, sub_self]
  have hr := classHaarPair_eq_zero_of_spin r hrChar
  have hR : r (halfTraceClass U) = 0 := by
    by_contra hneq
    have hcont : Continuous (fun U : SUN 2 => r (halfTraceClass U) * r (halfTraceClass U)) :=
      (r.continuous.comp continuous_halfTraceClass).mul
        (r.continuous.comp continuous_halfTraceClass)
    have hpos : 0 < ∫ U : SUN 2, r (halfTraceClass U) * r (halfTraceClass U) ∂(sunHaar 2) :=
      hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _) (fun _ => mul_self_nonneg _)
        (mul_ne_zero hneq hneq)
    rw [← classHaarPair_apply] at hpos
    linarith only [hr, hpos]
  have heval : (ContinuousMap.evalCLM (R := ℝ) (halfTraceClass U)) s =
      ∑' m : ℕ, normalizedTermClass β m (halfTraceClass U) := by
    change ContinuousMap.evalCLM (R := ℝ) (halfTraceClass U) (∑' m, normalizedTermClass β m) = _
    rw [ContinuousLinearMap.map_tsum _ hSum]
    rfl
  change normalizedKernelClass β (halfTraceClass U) - s (halfTraceClass U) = 0 at hR
  exact (sub_eq_zero.mp hR).trans heval


/-- The normalized Wilson kernel as a continuous function on the actual group. -/
def wilsonNormalizedKernelContinuous (β : ℝ) : C(SUN 2, ℝ) := by
  refine ⟨fun U => (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β U,
    continuous_const.mul ?_⟩
  unfold wilsonPlaquetteKernel
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTrace))

/-- One continuous term of the relative character expansion on actual SU(2). -/
def wilsonNormalizedCharacterTermContinuous (β : ℝ) (m : ℕ) : C(SUN 2, ℝ) := by
  refine ⟨fun U => (((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β) * spinCharacter m U,
    continuous_const.mul ?_⟩
  unfold spinCharacter
  exact (Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp continuous_halfTrace

/-- Uniform convergence on the actual compact group for nonnegative
coupling. In particular, any
continuous linear functional of the kernel can be applied term by term. -/
theorem hasSum_wilsonNormalizedCharacterExpansion_uniform {β : ℝ} (hβ : 0 ≤ β) :
    HasSum (wilsonNormalizedCharacterTermContinuous β) (wilsonNormalizedKernelContinuous β) := by
  have hs : Summable (wilsonNormalizedCharacterTermContinuous β) := by
    refine Summable.of_norm_bounded (summable_wilsonSpinMajorant hβ) (fun m => ?_)
    apply (ContinuousMap.norm_le _ (wilsonSpinMajorant_nonneg hβ m)).mpr
    intro U
    change ‖normalizedTermClass β m (halfTraceClass U)‖ ≤ _
    exact (ContinuousMap.norm_coe_le_norm (normalizedTermClass β m) (halfTraceClass U)).trans
      (norm_normalizedTermClass_le hβ m)
  have he : wilsonNormalizedKernelContinuous β = ∑' m, wilsonNormalizedCharacterTermContinuous β m := by
    ext U
    let ev : C(SUN 2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM (R := ℝ) U
    change normalizedKernelClass β (halfTraceClass U) = ev (∑' m, wilsonNormalizedCharacterTermContinuous β m)
    rw [ContinuousLinearMap.map_tsum _ hs]
    exact normalizedKernelClass_eval_eq_tsum hβ U
  rw [he]
  exact hs.hasSum

/-- Pointwise reconstruction of the normalized SU(2) Wilson plaquette kernel
from the canonical Haar/Weyl coefficients. -/
theorem hasSum_wilsonNormalizedCharacterExpansion {β : ℝ} (hβ : 0 ≤ β) (U : SUN 2) :
    HasSum (fun m : ℕ => ((m+1 : ℕ) : ℝ) *
      wilsonNormalizedCoeff m β * spinCharacter m U)
        (wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β) := by
  let ev : C(SUN 2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM (R := ℝ) U
  have hu := hasSum_wilsonNormalizedCharacterExpansion_uniform hβ
  have hs : Summable (fun m : ℕ => ev (wilsonNormalizedCharacterTermContinuous β m)) :=
    ev.summable hu.summable
  have he : (∑' m, ev (wilsonNormalizedCharacterTermContinuous β m)) = ev (wilsonNormalizedKernelContinuous β) := by
    rw [← ContinuousLinearMap.map_tsum _ hu.summable, hu.tsum_eq]
  have h := hs.hasSum
  rw [he] at h
  simpa [ev, wilsonNormalizedCharacterTermContinuous, wilsonNormalizedKernelContinuous,
    normalizedTermClass, normalizedKernelClass, spinClass, spinPoly, kernelClass,
    wilsonPlaquetteKernel, spinCharacter, halfTraceClass, div_eq_mul_inv, mul_comm, mul_left_comm,
    mul_assoc] using h

/-- Uniform spin truncation of the actual normalized Wilson plaquette factor
for `0 ≤ β` and `2*β ≤ N+1`. Taking `N ≥ 7` works uniformly for couplings
in `[0,4]`. -/
theorem wilsonNormalizedCharacterExpansion_tail_bound {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (hN : 2*β ≤ ((N+1 : ℕ) : ℝ)) (U : SUN 2) :
    |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β -
      ∑ m ∈ Finset.range N, ((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β * spinCharacter m U| ≤
      2 * wilsonSpinMajorant β N := by
  let f (m : ℕ) := ((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β * spinCharacter m U
  have hf : HasSum f (wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β) :=
    hasSum_wilsonNormalizedCharacterExpansion hβ U
  have hb (m : ℕ) : ‖f m‖ ≤ wilsonSpinMajorant β m := by
    exact (ContinuousMap.norm_coe_le_norm (normalizedTermClass β m) (halfTraceClass U)).trans
      (norm_normalizedTermClass_le hβ m)
  have hm := (summable_nat_add_iff N).mpr (summable_wilsonSpinMajorant hβ)
  have hfn : Summable (fun k : ℕ => ‖f (k+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb (k+N)) hm
  change |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β - ∑ m ∈ Finset.range N, f m| ≤ _
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  calc
    _ ≤ ∑' k : ℕ, ‖f (k+N)‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hfn
    _ ≤ ∑' k : ℕ, wilsonSpinMajorant β (k+N) := hfn.tsum_le_tsum (fun k => hb (k+N)) hm
    _ ≤ _ := by simpa [Nat.add_comm] using tsum_wilsonSpinMajorant_tail hβ N hN

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
