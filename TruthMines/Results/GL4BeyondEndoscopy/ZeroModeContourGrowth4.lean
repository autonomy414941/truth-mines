-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeVerticalGrowth4

/-! # Uniform vertical and horizontal decay of the actual zero-mode integrands -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem polynomial_exp_gaussian4 (A : ℝ) (t : ℝ) :
    (1+|t|)^6*Real.exp (A*|t|)*Real.exp (-t^2)≤
      (Nat.factorial 6:ℝ)*Real.exp (1+(A+1)^2/2)*Real.exp (-(1/2:ℝ)*t^2) := by
  have hfact : 0<(Nat.factorial 6:ℝ) := by positivity
  have hp := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (1+|t|) (by positivity) 6)
  calc
    _ ≤ (Real.exp (1+|t|)*(Nat.factorial 6:ℝ))*Real.exp (A*|t|)*Real.exp (-t^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = (Nat.factorial 6:ℝ)*(Real.exp (1+|t|)*Real.exp (A*|t|)*Real.exp (-t^2)) := by ring
    _ = (Nat.factorial 6:ℝ)*Real.exp (1+(A+1)*|t|-t^2) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfact.le
      nlinarith [sq_abs t,sq_nonneg (|t|-(A+1))]

theorem gaussianMellin_verticalTail4 (a b u t : ℝ) (hu : u∈Icc a b) (ht : 1≤|t|) :
    ‖gaussianMellinTilde (vertical4 u t)‖ ≤ Real.exp ((|a|+|b|)^2)*Real.exp (-t^2) := by
  have hnorm : 1≤‖vertical4 u t‖ := ht.trans (by simpa [vertical4] using Complex.abs_im_le_norm (vertical4 u t))
  unfold gaussianMellinTilde
  rw [norm_div]
  apply (div_le_self (norm_nonneg _) hnorm).trans
  rw [Complex.norm_exp,←Real.exp_add,pow_two,Complex.mul_re]
  simp only [vertical4,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,one_mul,zero_mul,mul_zero,
    sub_zero,zero_add,add_zero]
  have huabs : |u|≤|a|+|b| := by have := le_abs_self b; have := neg_le_abs a; exact abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,abs_nonneg a,abs_nonneg b])
  apply Real.exp_le_exp.mpr
  nlinarith [sq_abs u,mul_nonneg (sub_nonneg.mpr huabs) (by positivity : 0≤|a|+|b|+|u|)]

theorem archDiscMomentTotal4_stripBound (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) (a b : ℝ)
    (ha : -(3:ℝ)/4<a) (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ w : ℂ,a≤w.re→w.re≤b→‖archDiscMomentTotal4 f w‖≤C := by
  let E : Finset ℝ := {1,-1}
  have hE (ε : E) (r : Fin 3) : ∃ C : ℝ,0<C ∧ ∀ w : ℂ,a≤w.re→w.re≤b→‖archDiscMomentBySig4 f ε r w‖≤C :=
    archDiscMomentBySig4_stripBound f hf ε (by
      have he : (ε:ℝ)∈({1,-1}:Finset ℝ) := ε.property
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with he|he
      · rw [he]; norm_num
      · rw [he]; norm_num) r a b ha hab
  let C (ε : E) (r : Fin 3) := (hE ε r).choose
  have hC (ε : E) (r : Fin 3) := (hE ε r).choose_spec
  refine ⟨1+∑ ε : E,∑ r : Fin 3,C ε r,by
    exact zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun ε _=>Finset.sum_nonneg fun r _=>(hC ε r).1.le)),?_⟩
  intro w hwa hwb
  rw [archDiscMomentTotal4_eq_signatureSum f hf w (ha.trans_le hwa),Finset.sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ ε : E,∑ r : Fin 3,C ε r)≤1+∑ ε : E,∑ r : Fin 3,C ε r from by linarith)
  rw [←Finset.sum_attach E]
  apply Finset.sum_le_sum
  intro ε hε
  apply (norm_sum_le _ _).trans
  rw [←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun r _=>(hC ε r).2 w hwa hwb

theorem integrable_of_gaussianTail4 (F : ℝ→ℂ) (hF : Continuous F) (C : ℝ) (_hC : 0≤C)
    (hB : ∀ t : ℝ,1≤|t|→‖F t‖≤C*Real.exp (-(1/2:ℝ)*t^2)) : Integrable F := by
  have h₀ : IntegrableOn F (Icc (-1:ℝ) 1) := hF.continuousOn.integrableOn_compact isCompact_Icc
  have h₁ : IntegrableOn F (Icc (-1:ℝ) 1)ᶜ := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul C).integrableOn.mono'
      hF.aestronglyMeasurable ?_
    rw [ae_restrict_iff' isClosed_Icc.measurableSet.compl]
    filter_upwards with t ht
    apply hB
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      by_contra! hh
      exact ht ⟨by linarith,hh.le⟩
    · rw [abs_of_nonpos h]
      by_contra! hh
      exact ht ⟨by linarith,by linarith⟩
  rw [←integrableOn_univ,←union_compl_self (Icc (-1:ℝ) 1)]
  exact h₀.union h₁

private theorem exists_pPower_stripBound4 (p : ℕ) (hp : p.Prime) (a b A B : ℝ)
    (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ z : ℂ,a≤z.re→z.re≤b→‖(p:ℂ)^((A:ℂ)+(B:ℂ)*z)‖≤C := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  let F : ℝ→ℝ := fun x=>Real.exp (Real.log (p:ℝ)*(A+B*x))
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hF.continuousOn
  refine ⟨F u,Real.exp_pos _,fun z hza hzb=>?_⟩
  rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hpR,Real.rpow_def_of_pos hpR]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact hmax ⟨hza,hzb⟩

private theorem exists_GammaRatio_stripBound4 (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℕ,r≤3→∀ z : ℂ,a≤z.re→z.re≤b→
      ‖quarticYunGamma r z / quarticYunGamma r (1-z)‖≤C*Real.exp ((3*Real.pi/2)*|z.im|) := by
  let F : ℝ→ℝ := fun x=>(2*Real.exp (Real.log (2*Real.pi)*(-x))*Real.Gamma x)^3
  have hF : ContinuousOn F (Icc a b) := by
    intro x hx
    have hxp : 0<x := ha.trans_le hx.1
    have hG : ContinuousAt Real.Gamma x :=
      (Real.differentiableAt_Gamma fun m=>by have := Nat.cast_nonneg (α:=ℝ) m; linarith).continuousAt
    exact (((continuousAt_const.mul (by fun_prop : ContinuousAt (fun x : ℝ=>Real.exp (Real.log (2*Real.pi)*(-x))) x)).mul hG).pow 3).continuousWithinAt
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hF
  refine ⟨F u,by unfold F; positivity [Real.Gamma_pos_of_pos (ha.trans_le hu.1)],fun r hr z hza hzb=>?_⟩
  apply (norm_quarticYunGamma_ratio_le_of_re_pos r hr (ha.trans_le hza)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [Real.rpow_def_of_pos (by positivity : 0<2*Real.pi)]
  exact hmax ⟨hza,hzb⟩

/-- Primary strip decay is uniform even across the real pole abscissae,
since the horizontal estimate uses the imaginary height instead. -/
theorem exists_zeroModeIntegrand1_stripBound4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (α a b : ℝ) (hα : 0<α) (ha : -1<a)
    (hMom : -(3:ℝ)/4<α*a) (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ u∈Icc a b,∀ t : ℝ,1≤|t|→
      ‖zeroModeIntegrand1 f p k α (vertical4 u t)‖≤C*Real.exp (-(1/2:ℝ)*t^2) := by
  obtain ⟨Z,hZ,hZb⟩ := exists_zeroFreqZeta_stripBound4 p k hp (1+a) (1+b) (by linarith) (by linarith)
  obtain ⟨P,hP,hPb⟩ := exists_pPower_stripBound4 p hp a b (3/2*(k:ℝ)) (3*(k:ℝ)*α) hab
  obtain ⟨M,hM,hMb⟩ := archDiscMomentTotal4_stripBound f hf (α*a) (α*b) hMom (mul_le_mul_of_nonneg_left hab hα.le)
  let K := Z*P*M*Real.exp ((|a|+|b|)^2)
  let B := (Nat.factorial 6:ℝ)*Real.exp (1+(0+1)^2/2)
  refine ⟨K*B,by unfold K B; positivity,fun u hu t ht=>?_⟩
  have hZ' := hZb (1+vertical4 u t) (by simpa [vertical4] using add_le_add_left hu.1 1)
    (by simpa [vertical4] using add_le_add_left hu.2 1) (by simpa [vertical4] using ht)
  have hP' := hPb (vertical4 u t) (by simpa [vertical4] using hu.1) (by simpa [vertical4] using hu.2)
  have hM' := hMb ((α:ℂ)*vertical4 u t)
    (by simpa [vertical4,Complex.mul_re] using mul_le_mul_of_nonneg_left hu.1 hα.le)
    (by simpa [vertical4,Complex.mul_re] using mul_le_mul_of_nonneg_left hu.2 hα.le)
  have hg := gaussianMellin_verticalTail4 a b u t hu ht
  unfold zeroModeIntegrand1
  simp only [norm_mul]
  calc
    _ ≤ (Z*(1+|t|)^6)*P*M*(Real.exp ((|a|+|b|)^2)*Real.exp (-t^2)) := by
      have hZ'' : ‖zeroFreqZetaSeries4 p k (1+vertical4 u t)‖≤Z*(1+|t|)^6 := by simpa [vertical4] using hZ'
      gcongr
    _ = K*((1+|t|)^6*Real.exp (0*|t|)*Real.exp (-t^2)) := by simp [K]; ring
    _ ≤ _ := by exact (mul_le_mul_of_nonneg_left (polynomial_exp_gaussian4 0 t) (by unfold K; positivity)).trans_eq (by unfold B; ring)

theorem exists_zeroModeIntegrand2_stripBound4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (α a b : ℝ) (hα : α<1) (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ u∈Icc a b,∀ t : ℝ,1≤|t|→
      ‖zeroModeIntegrand2 f p k α (vertical4 u t)‖≤C*Real.exp (-(1/2:ℝ)*t^2) := by
  let β := 1-α
  have hβ : 0<β := by unfold β; linarith
  obtain ⟨Z,hZ,hZb⟩ := exists_zeroFreqZeta_stripBound4 p k hp a b ha hab
  obtain ⟨P,hP,hPb⟩ := exists_pPower_stripBound4 p hp a b 0 (3*(k:ℝ)*β) hab
  obtain ⟨G,hG,hGb⟩ := exists_GammaRatio_stripBound4 a b ha hab
  let l := -1/2+β*a
  let u := -1/2+β*b
  have hl : -(3:ℝ)/4<l := by unfold l; nlinarith
  have hlu : l≤u := by dsimp [l,u]; gcongr
  have hSig (r : ℕ) : ∃ C : ℝ,0<C ∧ ∀ w : ℂ,l≤w.re→w.re≤u→
      ‖∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r w‖≤C := by
    obtain ⟨C₁,hC₁,h₁⟩ := archDiscMomentBySig4_stripBound f hf 1 (by norm_num) r l u hl hlu
    obtain ⟨C₂,hC₂,h₂⟩ := archDiscMomentBySig4_stripBound f hf (-1) (by norm_num) r l u hl hlu
    refine ⟨C₁+C₂,add_pos hC₁ hC₂,fun w hwl hwu=>?_⟩
    rw [Finset.sum_insert (by norm_num : (1:ℝ)∉({-1}:Finset ℝ)),Finset.sum_singleton]
    exact (norm_add_le _ _).trans (add_le_add (h₁ w hwl hwu) (h₂ w hwl hwu))
  let C (r : ℕ) := (hSig r).choose
  have hC (r : ℕ) := (hSig r).choose_spec
  let M := 1+∑ r∈Finset.range 3,C r
  have hM : 0<M := zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun r _=>(hC r).1.le))
  let A := 3*Real.pi/2
  let K := Z*P*G*M*Real.exp ((|a|+|b|)^2)
  let B := (Nat.factorial 6:ℝ)*Real.exp (1+(A+1)^2/2)
  refine ⟨K*B,by unfold K B; positivity,fun v hv t ht=>?_⟩
  let z := vertical4 v t
  have hzR : z.re=v := by simp [z,vertical4]
  have hzI : z.im=t := by simp [z,vertical4]
  let w := -(1/2:ℂ)+(β:ℂ)*z
  have hwR : w.re= -1/2+β*v := by norm_num [w,Complex.mul_re,hzR]
  have hwl : l≤w.re := by rw [hwR]; unfold l; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.1 hβ.le)
  have hwu : w.re≤u := by rw [hwR]; unfold u; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hβ.le)
  have hZ' := hZb z (hzR.symm ▸ hv.1) (hzR.symm ▸ hv.2) (hzI.symm ▸ ht)
  rw [hzI] at hZ'
  have hP' := hPb z (hzR.symm ▸ hv.1) (hzR.symm ▸ hv.2)
  simp only [Complex.ofReal_zero,zero_add] at hP'
  have hSum :
      ‖∑ r∈Finset.range 3,(quarticYunGamma r z/quarticYunGamma r (1-z))*
        (∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r w)‖≤G*Real.exp (A*|t|)*M := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ r∈Finset.range 3,(G*Real.exp (A*|t|))*C r := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul]
        have hΓ := hGb r (by have := Finset.mem_range.mp hr; omega) z
          (by rw [hzR]; exact hv.1) (by rw [hzR]; exact hv.2)
        rw [hzI] at hΓ
        exact mul_le_mul hΓ ((hC r).2 w hwl hwu) (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [←Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity); unfold M; linarith
  have hG' := gaussianMellin_verticalTail4 a b v t hv ht
  change ‖zeroFreqZetaSeries4 p k z*((p:ℂ)^(((3*(k:ℝ)*β:ℝ):ℂ)*z))*
    (∑ r∈Finset.range 3,(quarticYunGamma r z/quarticYunGamma r (1-z))*
      (∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r w))*gaussianMellinTilde z‖≤_
  simp only [norm_mul]
  calc
    _ ≤ (Z*(1+|t|)^6)*P*(G*Real.exp (A*|t|)*M)*(Real.exp ((|a|+|b|)^2)*Real.exp (-t^2)) := by gcongr
    _ = K*((1+|t|)^6*Real.exp (A*|t|)*Real.exp (-t^2)) := by unfold K; ring
    _ ≤ _ := by exact (mul_le_mul_of_nonneg_left (polynomial_exp_gaussian4 A t) (by unfold K; positivity)).trans_eq (by unfold B; ring)

end TruthMines.Results.GL4BeyondEndoscopy
