module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Contour

/-!
# Uniform estimates for the left Riesz contour

The left contour is bounded in terms of the true mollified L-value.
Outside a polynomial-height window it has an absolutely small tail.
These estimates are uniform in the primitive conductor.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set Filter
open DirichletAFE

/-- Rapidly decaying real smoothing weight for the zero detector. -/
noncomputable def inghamWeight (v:ℝ) : ℝ := ((1+v^2)^2)⁻¹

theorem inghamWeight_nonneg (v:ℝ) : 0 ≤ inghamWeight v := by unfold inghamWeight; positivity

theorem continuous_inghamWeight : Continuous inghamWeight := by
  unfold inghamWeight
  have h (v:ℝ) : (1+v^2)^2≠0 := by positivity
  fun_prop

/-- Pointwise detector estimate at a line strictly to the left of the
center. -/
theorem norm_mollifiedRiesz_left_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (X:ℕ) {D Y L:ℝ} (hD:1≤D) (hY:1≤Y) (hL:1≤L) {ρ:ℂ}
    (hd:‖mollifierPoleCorrection χ ρ‖≤D) (hρ:ρ≠1)
    {α:ℝ} (_hα:1/4≤α) (hα':α≤1/2) (hc:-3/4≤α-ρ.re)
    (hcδ:α-ρ.re≤ -(1/(4*L))) (v:ℝ) :
    ‖mollifiedRieszNumerator χ X Y ρ ((α-ρ.re:ℝ)+(v:ℂ)*I)/((α-ρ.re:ℝ)+(v:ℂ)*I)‖≤
      (8*D*inghamRieszConstant*L)*Y^(α-ρ.re)*inghamWeight v*
        ‖LFunction χ (ρ+((α-ρ.re:ℝ)+(v:ℂ)*I))*moebiusMollifier χ X
          (ρ+((α-ρ.re:ℝ)+(v:ℂ)*I))‖ := by
  let w:ℂ:=((α-ρ.re:ℝ):ℂ)+(v:ℂ)*I
  have hwre : w.re=α-ρ.re := by simp [w]
  have hwim : w.im=v := by simp [w]
  have hw0 : w.re<0 := by rw [hwre]; exact hcδ.trans_lt (neg_neg_of_pos (by positivity))
  have hwn : 1/(4*L)≤‖w‖ := by
    have h := abs_re_le_norm w
    rw [abs_of_neg hw0,hwre] at h
    linarith
  have hwB : ‖w‖≤1+|v| := by
    have h := norm_le_abs_re_add_abs_im w
    rw [abs_of_neg hw0,hwre,hwim] at h
    linarith
  have hdw : ‖1+mollifierPoleCorrection χ ρ*w‖≤2*D*(1+|v|) := by
    calc
      _ ≤ 1+‖mollifierPoleCorrection χ ρ‖*‖w‖ := by
        simpa [norm_mul] using norm_add_le (1:ℂ) (mollifierPoleCorrection χ ρ*w)
      _ ≤ 1+D*(1+|v|) := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg v]
  have hρw : ρ+w≠1 := by
    intro h
    have he := congrArg Complex.re h
    rw [add_re,hwre,one_re] at he
    linarith
  have hK := norm_rieszNumerator_le 20 (z:=w) (by rw [hwre]; exact hc)
  rw [hwim] at hK
  have hKi : ‖w‖⁻¹≤4*L := by
    have h := inv_anti₀ (show 0<1/(4*L) by positivity) hwn
    simpa [one_div] using h
  have hJ : ‖mollifiedRieszNumerator χ X Y ρ w/w‖ ≤
      Y^(α-ρ.re)*(2*D*(1+|v|))*‖LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w)‖*
        (inghamRieszConstant/(1+|v|)^20)*(4*L) := by
    rw [mollifiedRieszNumerator,poleCorrectedShift_eq χ hρ hρw,
      show (Y:ℂ)^w*((1+mollifierPoleCorrection χ ρ*w)*LFunction χ (ρ+w))*
        moebiusMollifier χ X (ρ+w)*rieszNumerator 20 w/w=
        (Y:ℂ)^w*(1+mollifierPoleCorrection χ ρ*w)*(LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w))*
        rieszNumerator 20 w*w⁻¹ by ring, norm_mul,norm_mul,norm_mul,norm_mul,
      norm_cpow_eq_rpow_re_of_pos (by linarith : 0<Y),hwre,norm_inv]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdw (by positivity)) (norm_nonneg _)) hK (norm_nonneg _) (by positivity))
      hKi (by positivity) (by positivity [inghamRieszConstant_pos])
  change _ ≤ (8*D*inghamRieszConstant*L)*Y^(α-ρ.re)*inghamWeight v*
    ‖LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w)‖
  calc
    _ ≤ _ := hJ
    _ = (8*D*inghamRieszConstant*L)*Y^(α-ρ.re)*
        (1/(1+|v|)^19)*‖LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w)‖ := by
      field_simp
      ring
    _ ≤ _ := by
      have hb : (1+v^2)^2≤(1+|v|)^19 := by
        calc
          _ ≤ ((1+|v|)^2)^2 := by gcongr; nlinarith [sq_abs v,abs_nonneg v]
          _ = (1+|v|)^4 := by ring
          _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg v]) (by norm_num)
      have hweight : 1/(1+|v|)^19 ≤ inghamWeight v := by
        unfold inghamWeight
        rw [one_div]
        exact inv_anti₀ (by positivity) hb
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight
        (by positivity [inghamRieszConstant_pos])) (norm_nonneg _)

/-- A polynomial-height cutoff suffices to bound the discarded portion
of the left vertical line, with a universal cutoff constant. -/
theorem exists_mollifiedRiesz_tail_bound {D:ℝ} (hD:1≤D) :
    ∃ K:ℝ,1≤K ∧ ∀ (B L:ℝ),2≤B→1≤L→L≤B→∀ (q:ℕ) [NeZero q],
      (q:ℝ)≤B→∀ (χ:DirichletCharacter ℂ q) (X:ℕ), (X:ℝ)≤2*B→
      ∀ Y:ℝ,1≤Y→∀ ρ:ℂ,‖ρ‖≤B+1→‖mollifierPoleCorrection χ ρ‖≤D→
      ∀ α:ℝ,1/4≤α→-3/4≤α-ρ.re→α-ρ.re≤ -(1/(4*L))→
      Integrable (fun v:ℝ=>mollifiedRieszNumerator χ X Y ρ
        ((α-ρ.re:ℝ)+(v:ℂ)*I)/((α-ρ.re:ℝ)+(v:ℂ)*I))→
      (∫ v in (Icc (-(K*B^3)) (K*B^3))ᶜ,
        ‖mollifiedRieszNumerator χ X Y ρ ((α-ρ.re:ℝ)+(v:ℂ)*I)/((α-ρ.re:ℝ)+(v:ℂ)*I)‖)≤1/8 := by
  let H (v:ℝ) : ℝ := (1+|v|)^(-(2:ℝ))
  have hH : Integrable H := by
    simpa [H,Real.norm_eq_abs] using
      (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num))
  have hH0 : 0≤∫ v,H v := integral_nonneg fun _=>by unfold H; positivity
  let M:=1536*D*inghamRieszConstant
  let K:=1+8*M*(∫ v,H v)
  have hM:0≤M := by unfold M; positivity [inghamRieszConstant_pos]
  have hK:1≤K := by unfold K; linarith [mul_nonneg hM hH0]
  refine ⟨K,hK,?_⟩
  intro B L hB hL hLB q hq hqB χ X hXB Y hY ρ hρB hd α hα hc hcδ hInt
  let J (v:ℝ) : ℂ := mollifiedRieszNumerator χ X Y ρ ((α-ρ.re:ℝ)+(v:ℂ)*I)/((α-ρ.re:ℝ)+(v:ℂ)*I)
  let V:=K*B^3
  have hpoint (v:ℝ) : ‖J v‖≤M*B^5/(1+|v|)^18 := by
    let w:ℂ:=((α-ρ.re:ℝ):ℂ)+(v:ℂ)*I
    have hwre : w.re=α-ρ.re := by simp [w]
    have hwim : w.im=v := by simp [w]
    have hw0:w.re<0 := by rw [hwre]; exact hcδ.trans_lt (neg_neg_of_pos (by positivity))
    have hwn : 1/(4*L)≤‖w‖ := by
      have h:=abs_re_le_norm w
      rw [abs_of_neg hw0,hwre] at h
      linarith
    have hKi : ‖w‖⁻¹≤4*L := by
      have h:=inv_anti₀ (show 0<1/(4*L) by positivity) hwn
      simpa [one_div] using h
    have hN := norm_mollifiedRieszNumerator_le χ X (by linarith : 0<Y) hD hd
      (by rw [hwre]; exact hc) (by linarith) (by rw [add_re,hwre]; linarith)
    rw [hwre,hwim] at hN
    have hYp : Y^(α-ρ.re)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith [hw0,hwre])
    change ‖mollifiedRieszNumerator χ X Y ρ w/w‖≤_
    rw [div_eq_mul_inv,norm_mul,norm_inv]
    calc
      _ ≤ (Y^(α-ρ.re)*(D*(4*(2*(q:ℝ)+1))*(‖ρ‖+4)^2*X*inghamRieszConstant)/(1+|v|)^18)*(4*L) :=
        mul_le_mul hN hKi (by positivity) (by positivity [inghamRieszConstant_pos])
      _ ≤ (1*(D*(12*B)*(4*B)^2*(2*B)*inghamRieszConstant)/(1+|v|)^18)*(4*B) := by
        have hq' : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
        have hq12 : 4*(2*(q:ℝ)+1)≤12*B := by linarith
        have hr4 : ‖ρ‖+4≤4*B := by linarith
        have hCp:=inghamRieszConstant_pos
        gcongr
      _ = _ := by unfold M; ring
  have htail (v:ℝ) (hv:v∈(Icc (-V) V)ᶜ) : ‖J v‖≤(M/K)*H v := by
    have hv' : V < |v| := by
      by_contra! h; exact hv (abs_le.mp h)
    have hpow : K*B^5≤(1+|v|)^16 := by
      calc
        _ ≤ (K*B^3)^2 := by
          calc
            _ ≤ K^2*B^6 := mul_le_mul (by nlinarith : K≤K^2)
              (pow_le_pow_right₀ (by linarith) (by norm_num : 5≤(6:ℕ))) (by positivity) (by positivity)
            _ = _ := by ring
        _ ≤ (1+|v|)^2 := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg v]) (by norm_num : 2≤(16:ℕ))
    calc
      _ ≤ _ := hpoint v
      _ ≤ (M/K)*H v := by
        unfold H
        rw [Real.rpow_neg (by positivity),Real.rpow_two]
        have hKp:0<K := by linarith
        have hp : B^5/(1+|v|)^16≤1/K := by
          rw [div_le_div_iff₀ (by positivity) hKp,one_mul]
          simpa [mul_comm] using hpow
        calc
          _ = (M/(1+|v|)^2)*(B^5/(1+|v|)^16) := by field_simp
          _ ≤ (M/(1+|v|)^2)*(1/K) := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by ring
  have hInt' : IntegrableOn (fun v=>‖J v‖) ((Icc (-V) V)ᶜ) := hInt.norm.integrableOn
  have hHM : Integrable (fun v=>(M/K)*H v) := hH.const_mul _
  calc
    _ ≤ ∫ v in (Icc (-V) V)ᶜ,(M/K)*H v :=
      setIntegral_mono_on hInt' hHM.integrableOn measurableSet_Icc.compl htail
    _ ≤ ∫ v,(M/K)*H v := setIntegral_le_integral hHM (Eventually.of_forall fun _=>by positivity)
    _ = M/K*(∫ v,H v) := integral_const_mul _ _
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
      unfold K
      linarith

end TruthMines.Core.NumberTheory.Analytic
