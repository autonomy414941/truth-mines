module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Scales
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.ShiftedMeans
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.PolynomialMean
public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.FourthMoment

/-!
# Fourth and second moments for type-II zero detection

Montgomery's near-central fourth moment is used at every height of
the polynomial cutoff. The mollifier's second moment uses the
hybrid large sieve directly. Integration against the smoothing
weight retains only the original height factor.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set
open scoped Classical

/-- The native vertical L-value; the unneeded zero-conductor branch is
totalized by zero so that finite family sums need no dependent casts. -/
noncomputable def inghamLValue {q:ℕ} (χ:DirichletCharacter ℂ q) (α t:ℝ) : ℂ :=
  if h:q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    LFunction χ ((α:ℂ)+(t:ℂ)*I)

theorem inghamLValue_eq {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (α t:ℝ) :
    inghamLValue χ α t=LFunction χ ((α:ℂ)+(t:ℂ)*I) := by
  simp [inghamLValue,NeZero.ne q]

theorem continuous_inghamLValue {q:ℕ} (χ:DirichletCharacter ℂ q) {α:ℝ} (hα:α<1) :
    Continuous (inghamLValue χ α) := by
  by_cases hq:q=0
  · rw [show inghamLValue χ α=(fun _=>0) by funext t; simp [inghamLValue,hq]]
    exact continuous_const
  · let : NeZero q := ⟨hq⟩
    rw [show inghamLValue χ α=(fun t:ℝ=>LFunction χ ((α:ℂ)+(t:ℂ)*I)) from funext (inghamLValue_eq χ α)]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : (α:ℂ)+(t:ℂ)*I≠1 := by
      intro h
      have hh:=congrArg Complex.re h
      simp at hh
      linarith
    exact ContinuousAt.comp (f:=fun t:ℝ=>(α:ℂ)+(t:ℂ)*I) (g:=LFunction χ)
      (χ.differentiableAt_LFunction _ (Or.inl hn)).continuousAt (by fun_prop)

/-- Native mollifier on a vertical line. -/
noncomputable def inghamMValue {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (α t:ℝ) : ℂ :=
  moebiusMollifier χ X ((α:ℂ)+(t:ℂ)*I)

theorem continuous_inghamMValue {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (α:ℝ) :
    Continuous (inghamMValue χ X α) :=
  (differentiable_moebiusMollifier χ X).continuous.comp (by fun_prop)

private theorem conductor_weight_ge_one {q:ℕ} (hq:1≤q) : (1:ℝ)≤(q:ℝ)/q.totient := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.zero_lt_one.trans_le hq)),one_mul]
  exact_mod_cast Nat.totient_le q

private theorem exists_ingham_fourth_mean {K:ℝ} (hK:1≤K) :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (T v:ℝ),1≤Q→1≤T→
      |v|≤K*(inghamScale Q T)^3+1→
      (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-(T+1+|v|)) (T+1+|v|),‖inghamLValue χ (inghamAlpha Q T) t‖^4)≤
        C*(Q:ℝ)^2*(T+1+|v|)*(inghamLog Q T)^4 := by
  let D:=1+Real.log (K+3)+4
  have hD:0<D := by unfold D; linarith [Real.log_nonneg (show 1≤K+3 by linarith)]
  obtain ⟨C,hC,hmean⟩:=DirichletMoments.montgomery_hybrid_fourth_moment (D/4) (by positivity)
  refine ⟨C*D^4,by positivity,?_⟩
  intro Q T v hQ hT hv
  let H:=T+1+|v|
  let L:=inghamLog Q T
  let α:=inghamAlpha Q T
  have hH:1≤H := by unfold H; linarith [abs_nonneg v]
  have hL:1≤L := inghamLog_ge_one hQ hT
  have hα:=inghamAlpha_bounds hQ hT
  have hlog := ingham_height_log_le hK hQ hT hv
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hLH : 1≤1+Real.log ((Q:ℝ)*(1+H)) := by
    linarith [Real.log_nonneg (show 1≤(Q:ℝ)*(1+H) by nlinarith)]
  have hstrip : |α-1/2|≤(D/4)/(1+Real.log ((Q:ℝ)*(1+H))) := by
    have he : α-1/2= -(1/(4*L)) := by unfold α inghamAlpha inghamDelta L; ring
    rw [he,abs_neg,abs_of_nonneg (by positivity : 0≤1/(4*L))]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    change _≤(D/4)*(4*L)
    nlinarith [hlog]
  have hweighted := hmean Q α H hQ hH hα.1 (by linarith [hα.2]) hstrip
  calc
    _ ≤ ∑ q∈Finset.Icc 1 Q,((q:ℝ)/q.totient)*DirichletMoments.primitiveFourthMoment q α H := by
      refine Finset.sum_le_sum fun q hq=>?_
      let : NeZero q := ⟨by have:=(Finset.mem_Icc.mp hq).1; omega⟩
      rw [DirichletMoments.primitiveFourthMoment_eq,DirichletMoments.primitiveMomentOn]
      simp_rw [inghamLValue_eq]
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>by positivity)
        (conductor_weight_ge_one (Finset.mem_Icc.mp hq).1)
    _ ≤ _ := hweighted
    _ ≤ C*(Q:ℝ)^2*H*(D*L)^4 := by gcongr
    _ = _ := by ring

private theorem moebiusMollifier_eq_polynomial {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (s:ℂ) :
    moebiusMollifier χ X s=inghamPolynomial χ X (fun n=>(ArithmeticFunction.moebius n:ℂ)) s := rfl

private theorem exists_ingham_mollifier_mean :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (T H:ℝ),1≤Q→1≤T→T+1≤H→
      (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-H) H,‖inghamMValue χ (inghamMollifierLength Q T) (inghamAlpha Q T) t‖^2)≤
        C*(Q:ℝ)^2*H*inghamLog Q T := by
  obtain ⟨C,hC,hmean⟩:=exists_ingham_polynomial_mean
  refine ⟨6*C*Real.exp 1,by positivity,?_⟩
  intro Q T H hQ hT hH
  let B:=inghamScale Q T
  let L:=inghamLog Q T
  let X:=inghamMollifierLength Q T
  let α:=inghamAlpha Q T
  have hB:=inghamScale_ge_two hQ hT
  have hL:1≤L := inghamLog_ge_one hQ hT
  have hX:=inghamMollifierLength_bounds hQ hT
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hB' : B≤(Q:ℝ)^2*H := by unfold B inghamScale; gcongr
  have hH0:0≤H := by linarith
  have hX' : (X:ℝ)≤2*(Q:ℝ)^2*H := hX.2.2.trans ((mul_le_mul_of_nonneg_left hB' (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  have hlogX : 1+Real.log X≤2*L := by
    have hX1 : (1:ℝ)≤X := by exact_mod_cast hX.1
    have hlog := Real.log_le_log (show 0<(X:ℝ) by linarith) hX.2.2
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog
    change _≤2*(1+Real.log B)
    linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ)),Real.log_nonneg (show 1≤B by linarith)]
  have hterm (n:ℕ) (hn:n∈Finset.Icc 1 X) :
      ((n:ℝ)+(Q:ℝ)^2*H)*‖(ArithmeticFunction.moebius n:ℂ)‖^2*(n:ℝ)^(-2*α)≤
        3*(Q:ℝ)^2*H*Real.exp 1*(n:ℝ)⁻¹ := by
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ)<n := by linarith
    have hnX : (n:ℝ)≤X := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hlogn : Real.log n≤2*L := by linarith [Real.log_le_log hn0 hnX,hlogX]
    have hp : (n:ℝ)^(1/(2*L))≤Real.exp 1 := by
      rw [Real.rpow_def_of_pos hn0]
      apply Real.exp_le_exp.mpr
      rw [mul_one_div,div_le_iff₀ (by positivity),one_mul]
      exact hlogn
    have hμ : ‖(ArithmeticFunction.moebius n:ℂ)‖≤1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
    have he : -2*α= -1+1/(2*L) := by unfold α inghamAlpha inghamDelta L; field_simp; ring
    rw [he,Real.rpow_add hn0,Real.rpow_neg_one]
    calc
      _ ≤ (3*(Q:ℝ)^2*H)*1^2*((n:ℝ)⁻¹*Real.exp 1) := by
        gcongr
        linarith
      _ = _ := by ring
  have henergy :
      (∑ n∈Finset.Icc 1 X,((n:ℝ)+(Q:ℝ)^2*H)*‖(ArithmeticFunction.moebius n:ℂ)‖^2*(n:ℝ)^(-2*α))≤
        6*(Q:ℝ)^2*H*Real.exp 1*L := by
    calc
      _ ≤ ∑ n∈Finset.Icc 1 X,3*(Q:ℝ)^2*H*Real.exp 1*(n:ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ ≤ 3*(Q:ℝ)^2*H*Real.exp 1*(1+Real.log X) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Sieve.sum_inv_le_log X (by omega : 0<X)) (by positivity)
      _ ≤ 3*(Q:ℝ)^2*H*Real.exp 1*(2*L) :=
        mul_le_mul_of_nonneg_left hlogX (by positivity)
      _ = _ := by ring
  have hm := hmean X Q hQ H (by linarith) (fun n=>(ArithmeticFunction.moebius n:ℂ)) α
  simp_rw [inghamMValue,moebiusMollifier_eq_polynomial]
  exact hm.trans ((mul_le_mul_of_nonneg_left henergy hC.le).trans_eq (by ring))

private theorem shifted_height_integral_le {F:ℝ→ℝ} (hF:Continuous F) (hF0:∀ t,0≤F t)
    {T:ℝ} (hT:0≤T) (v:ℝ) :
    (∫ t in Icc (-(T+1)) (T+1),F (t+v))≤
      ∫ t in Icc (-(T+1+|v|)) (T+1+|v|),F t := by
  simp_rw [add_comm _ v]
  rw [ingham_setIntegral_translate (by linarith : -(T+1)≤T+1)]
  apply setIntegral_mono_set hF.continuousOn.integrableOn_Icc (Filter.Eventually.of_forall hF0)
  exact Filter.Eventually.of_forall (Icc_subset_Icc (by linarith [neg_abs_le v]) (by linarith [le_abs_self v]))

private theorem ingham_weight_height_le (T:ℝ) (hT:1≤T) (v:ℝ) :
    inghamWeight v*(T+1+|v|)≤2*(T+1)*(1+v^2)⁻¹ := by
  unfold inghamWeight
  have h : T+1+|v|≤2*(T+1)*(1+v^2) := by
    nlinarith [sq_abs v,sq_nonneg (|v|-1),mul_nonneg (show 0≤T by linarith) (sq_nonneg v)]
  calc
    _ = (T+1+|v|)/(1+v^2)^2 := by ring
    _ ≤ (2*(T+1)*(1+v^2))/(1+v^2)^2 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

/-- The integrated fourth and second moments of the two factors at
the actual zeros. Their respective logarithmic powers are five
and two, with the original hybrid scale as the sole power factor. -/
theorem exists_ingham_typeII_moments {K:ℝ} (hK:1≤K) :
    ∃ C₄ C₂:ℝ,0<C₄ ∧ 0<C₂ ∧
      ∀ (Q:ℕ) (σ T:ℝ),1≤Q→1≤T→
      familyZeroWeightedSum Q σ T (fun _q χ z=>
        ∫ v in Icc (-(K*(inghamScale Q T)^3)) (K*(inghamScale Q T)^3),
          inghamWeight v*‖inghamLValue χ (inghamAlpha Q T) (z.im+v)‖^4)≤
        C₄*inghamScale Q T*(inghamLog Q T)^5 ∧
      familyZeroWeightedSum Q σ T (fun _q χ z=>
        ∫ v in Icc (-(K*(inghamScale Q T)^3)) (K*(inghamScale Q T)^3),
          inghamWeight v*‖inghamMValue χ (inghamMollifierLength Q T) (inghamAlpha Q T) (z.im+v)‖^2)≤
        C₂*inghamScale Q T*(inghamLog Q T)^2 := by
  obtain ⟨C₀,hC₀,hzeroMean⟩:=exists_ingham_weighted_zero_mean
  obtain ⟨C₄,hC₄,hLmean⟩:=exists_ingham_fourth_mean hK
  obtain ⟨C₂,hC₂,hMmean⟩:=exists_ingham_mollifier_mean
  let I₀:=1+∫ v:ℝ,(1+v^2)⁻¹
  have hI₀:0<I₀ := by
    unfold I₀
    have h:0≤∫ v:ℝ,(1+v^2)⁻¹ := integral_nonneg (fun v=>by positivity)
    linarith
  refine ⟨2*C₀*C₄*I₀,2*C₀*C₂*I₀,by positivity,by positivity,?_⟩
  intro Q σ T hQ hT
  let B:=inghamScale Q T
  let L:=inghamLog Q T
  let α:=inghamAlpha Q T
  let X:=inghamMollifierLength Q T
  let V:=K*B^3
  have hB:2≤B := inghamScale_ge_two hQ hT
  have hL:1≤L := inghamLog_ge_one hQ hT
  have hα:α<1 := by linarith [(inghamAlpha_bounds hQ hT).2]
  have hV:0≤V := by unfold V; positivity
  have hgen (F:∀ q:ℕ,DirichletCharacter ℂ q→ℝ→ℝ)
      (hFc:∀ q (χ:DirichletCharacter ℂ q),Continuous (F q χ))
      (hF0:∀ q (χ:DirichletCharacter ℂ q) t,0≤F q χ t)
      {C:ℝ} (hC:0<C) (j:ℕ)
      (hFmean:∀ v:ℝ,|v|≤V+1→
        (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-(T+1+|v|)) (T+1+|v|),F q χ t)≤C*(Q:ℝ)^2*(T+1+|v|)*L^j) :
      familyZeroWeightedSum Q σ T (fun q χ z=>∫ v in Icc (-V) V,inghamWeight v*F q χ (z.im+v))≤
        (2*C₀*C*I₀)*B*L^(j+1) := by
    let W:=Icc (-(V+1)) (V+1)
    let G (v:ℝ) := inghamWeight v*(∑ q∈Finset.Icc 1 Q,
      ∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in Icc (-(T+1)) (T+1),F q χ (t+v))
    have hGi:IntegrableOn G W := by
      unfold G
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ fun q _=>integrable_finsetSum _ fun χ _=>
        ingham_integrable_shifted_section_swap (hFc q χ) _ _ _ _
    have hp (v:ℝ) (hv:v∈W) :
        G v≤(2*C*B*L^j)*(1+v^2)⁻¹ := by
      have hv' : |v|≤V+1 := abs_le.mpr (mem_Icc.mp hv)
      have hterm := hFmean v hv'
      have hsum : (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-(T+1)) (T+1),F q χ (t+v))≤
          (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-(T+1+|v|)) (T+1+|v|),F q χ t) :=
        Finset.sum_le_sum fun q _=>Finset.sum_le_sum fun χ _=>
          shifted_height_integral_le (hFc q χ) (hF0 q χ) (by linarith) v
      calc
        _ ≤ inghamWeight v*(C*(Q:ℝ)^2*(T+1+|v|)*L^j) :=
          mul_le_mul_of_nonneg_left (hsum.trans hterm) (inghamWeight_nonneg v)
        _ = (C*(Q:ℝ)^2*L^j)*(inghamWeight v*(T+1+|v|)) := by ring
        _ ≤ (C*(Q:ℝ)^2*L^j)*(2*(T+1)*(1+v^2)⁻¹) :=
          mul_le_mul_of_nonneg_left (ingham_weight_height_le T hT v) (by positivity)
        _ = _ := by unfold B inghamScale; ring
    have hI : Integrable (fun v:ℝ=>(1+v^2)⁻¹) := integrable_inv_one_add_sq
    have hD:0≤2*C*B*L^j := by positivity
    have hG := setIntegral_mono_on hGi (hI.const_mul (2*C*B*L^j)).integrableOn measurableSet_Icc hp
    rw [integral_const_mul] at hG
    have hpart : (∫ v in W,(1+v^2)⁻¹)≤I₀ := by
      refine (setIntegral_le_integral hI (Filter.Eventually.of_forall fun _=>by positivity)).trans ?_
      unfold I₀; linarith
    have hG' := hG.trans (mul_le_mul_of_nonneg_left hpart hD)
    have hm:=hzeroMean Q σ T V hQ hT hV F (fun q _ χ _=>hFc q χ) (fun q _ χ _=>hF0 q χ)
    exact hm.trans ((mul_le_mul_of_nonneg_left hG' (by positivity : 0≤C₀*L)).trans_eq (by
      rw [pow_succ]; ring))
  refine ⟨?_,?_⟩
  · exact hgen (fun q χ t=>‖inghamLValue χ α t‖^4)
      (fun _ χ=>(continuous_inghamLValue χ hα).norm.pow 4) (fun _ _ _=>by positivity) hC₄ 4
      (fun v hv=>hLmean Q T v hQ hT hv)
  · exact hgen (fun q χ t=>‖inghamMValue χ X α t‖^2)
      (fun _ χ=>(continuous_inghamMValue χ X α).norm.pow 2) (fun _ _ _=>by positivity) hC₂ 1
      (fun v _=>by simpa only [pow_one] using hMmean Q T (T+1+|v|) hQ hT (by linarith [abs_nonneg v]))

end TruthMines.Core.NumberTheory.Analytic
