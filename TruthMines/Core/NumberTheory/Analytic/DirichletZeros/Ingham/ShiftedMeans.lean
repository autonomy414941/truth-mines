module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.DetectionBounds
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.FamilyWeights
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Overlap

/-!
# Smoothing a short-zero weighted ordinate mean

The rapid-decay kernel is stable under bounded translations. Averaging
each zero's translated integral over its unit neighborhood and
applying the local count permits use of ordinary continuous ordinate
moments, at the cost of one hybrid logarithm.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set Filter
open scoped Classical

/-- The weight is stable under displacements of at most one unit. -/
theorem inghamWeight_translate_le {v u:ℝ} (h:|v-u|≤1) :
    inghamWeight v≤9*inghamWeight u := by
  have habs:=abs_le.mp h
  have hs : 1+u^2≤3*(1+v^2) := by
    have hdiff : (v-u)^2≤1 := by
      rw [← sq_abs (v-u)]; simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (2*v-u)]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+u^2) hs 2
  unfold inghamWeight
  calc
    _ = 1/(1+v^2)^2 := by rw [one_div]
    _ ≤ 9/(1+u^2)^2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    _ = _ := by rw [div_eq_mul_inv]

theorem ingham_setIntegral_translate {f:ℝ→ℝ} {a b:ℝ} (hab:a≤b) (c:ℝ) :
    (∫ x in Icc a b,f (c+x))=∫ x in Icc (c+a) (c+b),f x := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le (by linarith : c+a≤c+b),
    intervalIntegral.integral_comp_add_left]

/-- A bounded displacement enlarges the integration interval by one
and costs only a fixed factor in the smoothing weight. -/
theorem ingham_shifted_integral_le {F:ℝ→ℝ} (hF:Continuous F) (hF0:∀ x,0≤F x)
    {V:ℝ} (hV:0≤V) {γ t:ℝ} (ht:|γ-t|≤1) :
    (∫ v in Icc (-V) V,inghamWeight v*F (γ+v))≤
      9*(∫ v in Icc (-(V+1)) (V+1),inghamWeight v*F (t+v)) := by
  have hi (a:ℝ) : Continuous (fun u:ℝ=>inghamWeight (u-a)*F u) :=
    (continuous_inghamWeight.comp (continuous_id.sub continuous_const)).mul hF
  have he (a R:ℝ) (hR:0≤R) :
      (∫ v in Icc (-R) R,inghamWeight v*F (a+v)) =
        ∫ u in Icc (a-R) (a+R),inghamWeight (u-a)*F u := by
    rw [sub_eq_add_neg a R,← ingham_setIntegral_translate (f:=fun u=>inghamWeight (u-a)*F u) (by linarith : -R≤R) a]
    simp only [add_sub_cancel_left]
  rw [he γ V hV,he t (V+1) (by linarith)]
  have hs : Icc (γ-V) (γ+V)⊆Icc (t-(V+1)) (t+(V+1)) := by
    obtain ⟨h1,h2⟩:=abs_le.mp ht
    exact Icc_subset_Icc (by linarith) (by linarith)
  calc
    _ ≤ ∫ u in Icc (γ-V) (γ+V),9*(inghamWeight (u-t)*F u) := by
      refine setIntegral_mono_on (hi γ).continuousOn.integrableOn_Icc
        ((hi t).continuousOn.integrableOn_Icc.const_mul 9) measurableSet_Icc fun u _=>?_
      have hh := inghamWeight_translate_le (v:=u-γ) (u:=u-t) (by
        rw [show u-γ-(u-t)=-(γ-t) by ring,abs_neg]; exact ht)
      nlinarith only [mul_le_mul_of_nonneg_right hh (hF0 u)]
    _ ≤ ∫ u in Icc (t-(V+1)) (t+(V+1)),9*(inghamWeight (u-t)*F u) :=
      setIntegral_mono_set ((hi t).continuousOn.integrableOn_Icc.const_mul 9)
        (Eventually.of_forall fun u=>by positivity [inghamWeight_nonneg (u-t),hF0 u]) hs.eventuallySubset
    _ = _ := integral_const_mul _ _

private theorem integrable_shifted_section {F:ℝ→ℝ} (hF:Continuous F) (a b c d:ℝ) :
    IntegrableOn (fun t:ℝ=>∫ v in Icc c d,inghamWeight v*F (t+v)) (Icc a b) := by
  have hc : Continuous (fun p:ℝ×ℝ=>inghamWeight p.2*F (p.1+p.2)) :=
    (continuous_inghamWeight.comp continuous_snd).mul (hF.comp (continuous_fst.add continuous_snd))
  have hi : IntegrableOn (fun p:ℝ×ℝ=>inghamWeight p.2*F (p.1+p.2))
      (Icc a b ×ˢ Icc c d) (volume.prod volume:Measure (ℝ×ℝ)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

private theorem integral_shifted_swap {F:ℝ→ℝ} (hF:Continuous F) (a b c d:ℝ) :
    (∫ t in Icc a b,∫ v in Icc c d,inghamWeight v*F (t+v)) =
      ∫ v in Icc c d,inghamWeight v*(∫ t in Icc a b,F (t+v)) := by
  have hc : Continuous (fun p:ℝ×ℝ=>inghamWeight p.2*F (p.1+p.2)) :=
    (continuous_inghamWeight.comp continuous_snd).mul (hF.comp (continuous_fst.add continuous_snd))
  have hi : IntegrableOn (fun p:ℝ×ℝ=>inghamWeight p.2*F (p.1+p.2))
      (Icc a b ×ˢ Icc c d) (volume.prod volume:Measure (ℝ×ℝ)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul]

theorem ingham_integrable_shifted_section_swap {F:ℝ→ℝ} (hF:Continuous F) (a b c d:ℝ) :
    IntegrableOn (fun v:ℝ=>inghamWeight v*(∫ t in Icc a b,F (t+v))) (Icc c d) := by
  have hc : Continuous (fun p:ℝ×ℝ=>inghamWeight p.2*F (p.1+p.2)) :=
    (continuous_inghamWeight.comp continuous_snd).mul (hF.comp (continuous_fst.add continuous_snd))
  have hi : IntegrableOn (fun p:ℝ×ℝ=>inghamWeight p.2*F (p.1+p.2))
      (Icc a b ×ˢ Icc c d) (volume.prod volume:Measure (ℝ×ℝ)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  have hh:=hi.integral_prod_right
  simp_rw [integral_const_mul] at hh
  exact hh

private theorem weighted_shifted_mean_char {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {σ T V C:ℝ} (hV:0≤V) (_hC:0≤C) (_hT:0≤T)
    (hW:∀ t:ℝ,|t|≤T+1→
      (∑ z∈dirichletZeroBox χ σ T with |z.im-t|≤1,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ))≤C)
    (F:ℝ→ℝ) (hF:Continuous F) (hF0:∀ x,0≤F x) :
    zeroWeightedSum χ σ T (fun z=>∫ v in Icc (-V) V,inghamWeight v*F (z.im+v)) ≤
      9*C*(∫ v in Icc (-(V+1)) (V+1),inghamWeight v*
        (∫ t in Icc (-(T+1)) (T+1),F (t+v))) := by
  let S:=dirichletZeroBox χ σ T
  let m (z:ℂ):ℝ:=analyticOrderNatAt (poleFreeLFunction χ) z
  let R (z:ℂ) := Icc (z.im-1) (z.im+1)
  let D := Icc (-(T+1)) (T+1)
  let G (t:ℝ) := ∫ v in Icc (-(V+1)) (V+1),inghamWeight v*F (t+v)
  have hG0 (t:ℝ) : 0≤G t := integral_nonneg fun v=>
    mul_nonneg (inghamWeight_nonneg v) (hF0 _)
  have hGi : IntegrableOn G D := integrable_shifted_section hF _ _ _ _
  have hRD (z:ℂ) (hz:z∈S) : R z⊆D := by
    have ht := ((mem_dirichletZeroBox χ).mp hz).2.2.2.1
    exact Icc_subset_Icc (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])
  have hww (t:ℝ) (ht:t∈D) : (∑ z∈S with t∈R z,m z)≤C := by
    have ht' := mem_Icc.mp ht
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by unfold m; positivity))
      (hW t (abs_le.mpr ht'))
    intro z hz
    obtain ⟨hzS,hzt⟩:=Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩:=mem_Icc.mp hzt
    exact Finset.mem_filter.mpr ⟨hzS,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hsingle (z:ℂ) : (∫ v in Icc (-V) V,inghamWeight v*F (z.im+v))≤
      9*(∫ t in R z,G t) := by
    let J:=∫ v in Icc (-V) V,inghamWeight v*F (z.im+v)
    have hJ0:0≤J := integral_nonneg fun v=>mul_nonneg (inghamWeight_nonneg v) (hF0 _)
    have hpt (t:ℝ) (ht:t∈R z) : J≤9*G t := by
      have h:=mem_Icc.mp ht
      exact ingham_shifted_integral_le hF hF0 hV (abs_le.mpr ⟨by linarith,by linarith⟩)
    have hi : IntegrableOn G (R z) := integrable_shifted_section hF _ _ _ _
    have hmono := setIntegral_mono_on (integrableOn_const (by unfold R; simp : volume (R z)≠⊤))
      (hi.const_mul 9) measurableSet_Icc hpt
    have hconst : (∫ _t in R z,J)=2*J := by
      unfold R
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : z.im-1≤z.im+1),
        intervalIntegral.integral_const,smul_eq_mul]
      ring
    rw [hconst,integral_const_mul] at hmono
    linarith
  have hover := ingham_weighted_setIntegral_le (C:=C) S m R D measurableSet_Icc hGi
    (fun t _=>hG0 t) (fun _ _=>measurableSet_Icc) hRD (fun t ht=>by
      convert! hww t ht using 1
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases htz:t∈R z <;> simp [htz])
  rw [zeroWeightedSum_eq]
  calc
    _ ≤ ∑ z∈S,m z*(9*(∫ t in R z,G t)) :=
      Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (hsingle z) (by unfold m; positivity)
    _ = 9*(∑ z∈S,m z*(∫ t in R z,G t)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    _ ≤ 9*(C*(∫ t in D,G t)) := mul_le_mul_of_nonneg_left hover (by norm_num)
    _ = _ := by rw [show (∫ t in D,G t)=_ from integral_shifted_swap hF _ _ _ _]; ring

/-- Family-wide shifted-height bound with one logarithmic cost from the
local zero count. -/
theorem exists_ingham_weighted_zero_mean :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (σ T V:ℝ),1≤Q→1≤T→0≤V→
      ∀ F:∀ q:ℕ,DirichletCharacter ℂ q→ℝ→ℝ,
      (∀ q∈Finset.Icc 1 Q,∀ χ:DirichletCharacter ℂ q,χ.IsPrimitive→Continuous (F q χ))→
      (∀ q∈Finset.Icc 1 Q,∀ χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀ t,0≤F q χ t)→
      familyZeroWeightedSum Q σ T
        (fun q χ z=>∫ v in Icc (-V) V,inghamWeight v*F q χ (z.im+v))≤
      C*(1+Real.log ((Q:ℝ)^2*(T+1)))*
        (∫ v in Icc (-(V+1)) (V+1),inghamWeight v*
          (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
            ∫ t in Icc (-(T+1)) (T+1),F q χ (t+v))) := by
  obtain ⟨C,hC,hlocal⟩:=exists_ingham_local_count
  refine ⟨9*C,by positivity,?_⟩
  intro Q σ T V hQ hT hV F hFc hF0
  let L:=1+Real.log ((Q:ℝ)^2*(T+1))
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hL:1≤L := by unfold L; linarith [Real.log_nonneg (by nlinarith : 1≤(Q:ℝ)^2*(T+1))]
  let W := Icc (-(V+1)) (V+1)
  let G (q:ℕ) (χ:DirichletCharacter ℂ q) (v:ℝ) :=
    inghamWeight v*(∫ t in Icc (-(T+1)) (T+1),F q χ (t+v))
  have hGi (q:ℕ) (hq:q∈Finset.Icc 1 Q) (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) :
      IntegrableOn (G q χ) W := ingham_integrable_shifted_section_swap (hFc q hq χ hχ) _ _ _ _
  have hchar (q:ℕ) (hq:q∈Finset.Icc 1 Q) (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) :
      zeroWeightedSum χ σ T (fun z=>∫ v in Icc (-V) V,inghamWeight v*F q χ (z.im+v))≤
        9*(C*L)*(∫ v in W,G q χ v) := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact weighted_shifted_mean_char χ hV (by positivity) (by linarith)
      (fun t ht=>hlocal Q T hQ hT q (Finset.mem_Icc.mp hq).2 χ hχ σ t ht _ Finset.Subset.rfl)
      _ (hFc q hq χ hχ) (hF0 q hq χ hχ)
  have he := Finset.sum_le_sum (s:=Finset.Icc 1 Q) (fun q hq=>
    Finset.sum_le_sum (s:=Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive))
      (fun χ hχ=>hchar q hq χ (Finset.mem_filter.mp hχ).2))
  refine he.trans_eq ?_
  simp_rw [← Finset.mul_sum]
  rw [show 9*C*L=9*(C*L) by ring]
  congr 1
  have hfun : (fun v:ℝ=>inghamWeight v*(∑ q∈Finset.Icc 1 Q,
      ∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in Icc (-(T+1)) (T+1),F q χ (t+v))) =
      fun v=>∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,G q χ v := by
    funext v
    unfold G
    simp_rw [Finset.mul_sum]
  rw [hfun,integral_finsetSum _ (fun q hq=>integrable_finsetSum _ fun χ hχ=>hGi q hq χ (Finset.mem_filter.mp hχ).2)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [integral_finsetSum _ (fun χ hχ=>hGi q hq χ (Finset.mem_filter.mp hχ).2)]

end TruthMines.Core.NumberTheory.Analytic
