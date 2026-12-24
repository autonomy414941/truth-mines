module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.TypeIIMoments

/-!
# Hölder's inequality over the actual weighted zero family

Combining the discrete multiplicity sum and the continuous smoothing
integral into one positive functional allows Cauchy--Schwarz to be
applied twice. The resulting fourth-power estimate keeps the number
of zeros itself as a factor.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set

/-- Integral with both the zero multiplicity and the positive
ordinate smoothing weight. -/
noncomputable def familyWeightedIntegral (Q:ℕ) (σ T V:ℝ)
    (f:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ→ℝ) : ℝ :=
  familyZeroWeightedSum Q σ T
    (fun q χ z=>∫ v in Icc (-V) V,inghamWeight v*f q χ z v)

private theorem weightedIntegral_nonneg {Q:ℕ} {σ T V:ℝ}
    {f:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ→ℝ}
    (h:∀ q χ z v,0≤f q χ z v) :
    0≤familyWeightedIntegral Q σ T V f := by
  unfold familyWeightedIntegral
  exact familyZeroWeightedSum_nonneg fun q _ _inst χ _ z _=>
    integral_nonneg fun v=>mul_nonneg (inghamWeight_nonneg v) (h q χ z v)

private theorem weightedIntegral_add {Q:ℕ} {σ T V:ℝ}
    (f g:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ→ℝ)
    (hf:∀ q χ z,Continuous (f q χ z)) (hg:∀ q χ z,Continuous (g q χ z)) :
    familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v+g q χ z v)=
      familyWeightedIntegral Q σ T V f+familyWeightedIntegral Q σ T V g := by
  unfold familyWeightedIntegral
  rw [← familyZeroWeightedSum_add]
  congr 1
  funext q χ z
  simp_rw [mul_add]
  exact integral_add ((continuous_inghamWeight.mul (hf q χ z)).continuousOn.integrableOn_Icc)
    ((continuous_inghamWeight.mul (hg q χ z)).continuousOn.integrableOn_Icc)

private theorem weightedIntegral_const_mul {Q:ℕ} {σ T V:ℝ} (c:ℝ)
    (f:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ→ℝ) :
    familyWeightedIntegral Q σ T V (fun q χ z v=>c*f q χ z v)=
      c*familyWeightedIntegral Q σ T V f := by
  unfold familyWeightedIntegral
  rw [← familyZeroWeightedSum_const_mul]
  congr 1
  funext q χ z
  simp_rw [show ∀ v:ℝ,inghamWeight v*(c*f q χ z v)=c*(inghamWeight v*f q χ z v) from fun v=>by ring,
    integral_const_mul]

/-- Cauchy--Schwarz in the positive weighted zero functional. -/
private theorem familyWeightedIntegral_cauchy {Q:ℕ} {σ T V:ℝ}
    (f g:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ→ℝ)
    (hf:∀ q χ z,Continuous (f q χ z)) (hg:∀ q χ z,Continuous (g q χ z)) :
    (familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v*g q χ z v))^2≤
      familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v^2)*
        familyWeightedIntegral Q σ T V (fun q χ z v=>g q χ z v^2) := by
  let A:=familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v^2)
  let B:=familyWeightedIntegral Q σ T V (fun q χ z v=>g q χ z v^2)
  let C:=familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v*g q χ z v)
  have hA:0≤A := weightedIntegral_nonneg fun _ _ _ _=>sq_nonneg _
  have hB:0≤B := weightedIntegral_nonneg fun _ _ _ _=>sq_nonneg _
  have hquad (t:ℝ) : 0≤A-2*t*C+t^2*B := by
    have h := weightedIntegral_nonneg (Q:=Q) (σ:=σ) (T:=T) (V:=V)
      (f:=fun q χ z v=>(f q χ z v-t*g q χ z v)^2) (fun _ _ _ _=>sq_nonneg _)
    have he : (fun q χ z v=>(f q χ z v-t*g q χ z v)^2)=
        (fun q χ z v=>f q χ z v^2+(-2*t)*(f q χ z v*g q χ z v)+t^2*(g q χ z v^2)) := by
      funext q χ z v
      ring
    have hfc (q:ℕ) (χ:DirichletCharacter ℂ q) (z:ℂ) :
        Continuous (fun v=>f q χ z v^2+(-2*t)*(f q χ z v*g q χ z v)) :=
      ((hf q χ z).pow 2).add (continuous_const.mul ((hf q χ z).mul (hg q χ z)))
    have hgc (q:ℕ) (χ:DirichletCharacter ℂ q) (z:ℂ) :
        Continuous (fun v=>t^2*(g q χ z v^2)) :=
      continuous_const.mul ((hg q χ z).pow 2)
    rw [he,weightedIntegral_add (fun q χ z v=>f q χ z v^2+(-2*t)*(f q χ z v*g q χ z v))
      (fun q χ z v=>t^2*(g q χ z v^2)) hfc hgc,
      weightedIntegral_add (fun q χ z v=>f q χ z v^2)
        (fun q χ z v=>(-2*t)*(f q χ z v*g q χ z v)) (fun q χ z=>(hf q χ z).pow 2)
        (fun q χ z=>continuous_const.mul ((hf q χ z).mul (hg q χ z))),
      weightedIntegral_const_mul,weightedIntegral_const_mul] at h
    change 0≤A+(-2*t)*C+t^2*B at h
    linarith
  change C^2≤A*B
  by_cases hB0:B=0
  · have hC:C=0 := by
      by_contra hn
      have h:=hquad ((A+1)/(2*C))
      rw [hB0,mul_zero,add_zero] at h
      have he : 2*((A+1)/(2*C))*C=A+1 := by field_simp
      rw [he] at h
      linarith
    simp [hB0,hC]
  · have h:=hquad (C/B)
    have he : B*(A-2*(C/B)*C+(C/B)^2*B)=A*B-C^2 := by field_simp; ring
    have hh:=mul_nonneg hB h
    rw [he] at hh
    linarith

/-- The weighted measure of the whole ordinate window is at most the
total zero count times an absolute constant. -/
theorem exists_familyWeightedIntegral_one_bound :
    ∃ I:ℝ,0<I ∧ ∀ (Q:ℕ) (σ T V:ℝ),
      familyWeightedIntegral Q σ T V (fun _ _ _ _=>1)≤I*dirichletFamilyZeroCount Q σ T := by
  let I:=1+∫ v:ℝ,(1+v^2)⁻¹
  have hI:0<I := by
    unfold I
    have h:0≤∫ v:ℝ,(1+v^2)⁻¹ := integral_nonneg fun v=>by positivity
    linarith
  refine ⟨I,hI,?_⟩
  intro Q σ T V
  have hi : Integrable (fun v:ℝ=>(1+v^2)⁻¹) := integrable_inv_one_add_sq
  have hw (v:ℝ) : inghamWeight v≤(1+v^2)⁻¹ := by
    unfold inghamWeight
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (v^2)])
  have hW : (∫ v in Icc (-V) V,inghamWeight v)≤I := by
    calc
      _ ≤ ∫ v in Icc (-V) V,(1+v^2)⁻¹ := setIntegral_mono_on
        continuous_inghamWeight.continuousOn.integrableOn_Icc hi.integrableOn measurableSet_Icc (fun v _=>hw v)
      _ ≤ ∫ v:ℝ,(1+v^2)⁻¹ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun _=>by positivity)
      _ ≤ I := by unfold I; linarith
  unfold familyWeightedIntegral
  simp only [mul_one]
  rw [← familyZeroWeightedSum_one,← familyZeroWeightedSum_const_mul]
  exact familyZeroWeightedSum_mono fun _q _ _inst _χ _ _z _=>by rw [mul_one]; exact hW

/-- The fourth power of the mollified ordinate average is controlled
by the actual zero count, the hybrid scale cubed and nine powers of
its logarithm. -/
theorem exists_ingham_typeII_holder {K:ℝ} (hK:1≤K) :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (σ T:ℝ),1≤Q→1≤T→
      (familyWeightedIntegral Q σ T (K*(inghamScale Q T)^3)
        (fun _q χ z v=>‖inghamLValue χ (inghamAlpha Q T) (z.im+v)*
          inghamMValue χ (inghamMollifierLength Q T) (inghamAlpha Q T) (z.im+v)‖))^4≤
        C*dirichletFamilyZeroCount Q σ T*(inghamScale Q T)^3*(inghamLog Q T)^9 := by
  obtain ⟨C₄,C₂,hC₄,hC₂,hmom⟩:=exists_ingham_typeII_moments hK
  obtain ⟨I,hI,hIbound⟩:=exists_familyWeightedIntegral_one_bound
  refine ⟨I*C₄*C₂^2,by positivity,?_⟩
  intro Q σ T hQ hT
  let B:=inghamScale Q T
  let L:=inghamLog Q T
  let V:=K*B^3
  let α:=inghamAlpha Q T
  let X:=inghamMollifierLength Q T
  let f (q:ℕ) (χ:DirichletCharacter ℂ q) (z:ℂ) (v:ℝ):ℝ:=‖inghamLValue χ α (z.im+v)‖
  let g (q:ℕ) (χ:DirichletCharacter ℂ q) (z:ℂ) (v:ℝ):ℝ:=‖inghamMValue χ X α (z.im+v)‖
  have hα:α<1 := by linarith [(inghamAlpha_bounds hQ hT).2]
  have hf (q:ℕ) (χ:DirichletCharacter ℂ q) (z:ℂ) : Continuous (f q χ z) :=
    (continuous_inghamLValue χ hα).norm.comp (continuous_const.add continuous_id)
  have hg (q:ℕ) (χ:DirichletCharacter ℂ q) (z:ℂ) : Continuous (g q χ z) :=
    (continuous_inghamMValue χ X α).norm.comp (continuous_const.add continuous_id)
  let U:=familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v*g q χ z v)
  let F₂:=familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v^2)
  let F₄:=familyWeightedIntegral Q σ T V (fun q χ z v=>f q χ z v^4)
  let M₂:=familyWeightedIntegral Q σ T V (fun q χ z v=>g q χ z v^2)
  let W:=familyWeightedIntegral Q σ T V (fun _ _ _ _=>1)
  have hF₂:0≤F₂ := weightedIntegral_nonneg fun _ _ _ _=>sq_nonneg _
  have hM₂:0≤M₂ := weightedIntegral_nonneg fun _ _ _ _=>sq_nonneg _
  have hW:0≤W := weightedIntegral_nonneg fun _ _ _ _=>zero_le_one
  have hU2 : U^2≤F₂*M₂ := familyWeightedIntegral_cauchy f g hf hg
  have hF24 : F₂^2≤F₄*W := by
    have h:=familyWeightedIntegral_cauchy (Q:=Q) (σ:=σ) (T:=T) (V:=V)
      (fun q χ z v=>f q χ z v^2) (fun _ _ _ _=>1)
      (fun q χ z=>(hf q χ z).pow 2) (fun _ _ _=>continuous_const)
    simpa only [mul_one,one_pow,← pow_mul,Nat.reduceMul] using h
  obtain ⟨hF₄b,hM₂b⟩ := hmom Q σ T hQ hT
  have hWb : W≤I*dirichletFamilyZeroCount Q σ T := hIbound Q σ T V
  have hWb0 : 0≤I*dirichletFamilyZeroCount Q σ T := hW.trans hWb
  have hF₄b' : F₄≤C₄*B*L^5 := hF₄b
  have hM₂b' : M₂≤C₂*B*L^2 := hM₂b
  have hFb:0≤F₄ := weightedIntegral_nonneg fun _ _ _ _=>by positivity
  have hB:0≤B := by linarith [inghamScale_ge_two hQ hT]
  have hL:0≤L := by linarith [inghamLog_ge_one hQ hT]
  simp only [norm_mul]
  change U^4≤_
  calc
    _ = (U^2)^2 := by ring
    _ ≤ (F₂*M₂)^2 := pow_le_pow_left₀ (sq_nonneg _) hU2 2
    _ = F₂^2*M₂^2 := by ring
    _ ≤ (F₄*W)*M₂^2 := mul_le_mul_of_nonneg_right hF24 (sq_nonneg _)
    _ ≤ ((C₄*B*L^5)*(I*dirichletFamilyZeroCount Q σ T))*(C₂*B*L^2)^2 :=
      mul_le_mul (mul_le_mul hF₄b' hWb hW (by positivity))
        (pow_le_pow_left₀ hM₂ hM₂b' 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
