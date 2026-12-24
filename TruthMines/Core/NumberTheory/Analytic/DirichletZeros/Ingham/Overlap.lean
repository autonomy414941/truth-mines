module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroBoxes
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LocalCount
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RectangularMean

/-!
# Weighted short-window and rectangular overlap

A bounded local zero mass controls the sum of integrals over
overlapping neighborhoods. Analytic multiplicity is retained in all
sums, which makes selection of a separated subfamily unnecessary.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Set Filter MeasureTheory Complex DirichletCharacter
open scoped Classical

/-- Finite weighted overlap inequality for measurable subsets of a
common integration domain. -/
theorem ingham_weighted_setIntegral_le {ι E:Type*} [MeasurableSpace E]
    {μ:Measure E} (S:Finset ι) (w:ι→ℝ) (R:ι→Set E) (D:Set E) (hDm:MeasurableSet D)
    {f:E→ℝ} (hf:IntegrableOn f D μ) (hf0:∀ x∈D,0≤f x)
    (hRm:∀ i∈S,MeasurableSet (R i)) (hRD:∀ i∈S,R i⊆D)
    {C:ℝ} (hW:∀ x∈D,∑ i∈S with x∈R i,w i≤C) :
    (∑ i∈S,w i*∫ x in R i,f x ∂μ)≤C*(∫ x in D,f x ∂μ) := by
    let g (i:ι) := (R i).indicator (fun x=>w i*f x)
    have hgi (i:ι) (hi:i∈S) : IntegrableOn (g i) D μ := by
      apply Integrable.integrableOn
      unfold g
      exact IntegrableOn.integrable_indicator ((hf.mono_set (hRD i hi)).const_mul _) (hRm i hi)
    have hG : IntegrableOn (fun x=>∑ i∈S,g i x) D μ := integrable_finsetSum _ hgi
    have hp (x:E) (hx:x∈D) : (∑ i∈S,g i x)≤C*f x := by
      calc
        _ = (∑ i∈S with x∈R i,w i)*f x := by
          rw [Finset.sum_mul,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h:x∈R i <;> simp [g,h,Set.indicator_of_notMem]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hW x hx) (hf0 x hx)
    have hmono := setIntegral_mono_on hG (hf.const_mul C) hDm hp
    have he (i:ι) (hi:i∈S) : (∫ x in D,g i x ∂μ)=w i*(∫ x in R i,f x ∂μ) := by
      unfold g
      rw [setIntegral_indicator (hRm i hi),inter_eq_right.mpr (hRD i hi),integral_const_mul]
    rw [integral_finsetSum _ hgi,integral_const_mul] at hmono
    exact (Finset.sum_congr rfl he).ge.trans hmono

/-- In a unit-height window the total multiplicity of the actual zeros
is bounded by a universal multiple of the single hybrid logarithm. -/
theorem exists_ingham_local_count :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (T:ℝ),1≤Q→1≤T→∀ (q:ℕ) [NeZero q],
      q≤Q→∀ (χ:DirichletCharacter ℂ q),χ.IsPrimitive→∀ σ t:ℝ, |t|≤T+1→
      ∀ S:Finset ℂ,S⊆dirichletZeroBox χ σ T→
      (∑ z∈S with |z.im-t|≤1,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ))≤
        C*(1+Real.log ((Q:ℝ)^2*(T+1))) := by
  let C:=2*(Real.log 2352+3)/Real.log (30/29)
  have hlog : 0<Real.log (30/29:ℝ) := Real.log_pos (by norm_num)
  refine ⟨C,by positivity,?_⟩
  intro Q T hQ hT q hq hqQ χ hχ σ t ht S hS
  let B:ℝ:=(Q:ℝ)^2*(T+1)
  have hQ' : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hq' : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hqQ' : (q:ℝ)≤Q := by exact_mod_cast hqQ
  have hQ2 : (Q:ℝ)≤(Q:ℝ)^2 := by nlinarith
  have hB : 1≤B := by unfold B; nlinarith
  have hQb : (Q:ℝ)≤B := by unfold B; nlinarith
  have hTb : T+1≤B := by unfold B; nlinarith
  have hW : |t|+5≤7*B := by linarith
  have hh : 48*(q:ℝ)*(|t|+5)^2≤2352*B^3 := by
    calc
      _ ≤ 48*B*(7*B)^2 := by gcongr; linarith [abs_nonneg t]
      _ = _ := by ring
  have hl : Real.log (48*(q:ℝ)*(|t|+5)^2)≤(Real.log 2352+3)*(1+Real.log B) := by
    calc
      _ ≤ Real.log (2352*B^3) := Real.log_le_log (by positivity) hh
      _ = Real.log 2352+3*Real.log B := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
      _ ≤ _ := by nlinarith [Real.log_nonneg hB,Real.log_nonneg (by norm_num:1≤(2352:ℝ))]
  have hc := dirichlet_local_zero_count_explicit hχ t (S.filter (fun z=>|z.im-t|≤1))
    (fun z hz=>by
      obtain ⟨hzS,hzt⟩:=Finset.mem_filter.mp hz
      obtain ⟨h0,h1,_,_,_⟩:=(mem_dirichletZeroBox χ).mp (hS hzS)
      exact ⟨h0,h1,hzt⟩)
  exact hc.trans (by
    change _ ≤ C*(1+Real.log B)
    unfold C
    have hp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hlog.le) (by norm_num : (0:ℝ)≤2)
    convert hp using 1; ring)

private theorem integral_rect (f:ℂ→ℂ) (hf:Continuous f) (a b c d:ℝ) :
    (∫ p in Icc a b ×ˢ Icc c d,‖f ((p.1:ℂ)+(p.2:ℂ)*I)‖^2 ∂
      (volume.prod volume:Measure (ℝ×ℝ))) =
      ∫ x in Icc a b,∫ y in Icc c d,‖f ((x:ℂ)+(y:ℂ)*I)‖^2 := by
  have hc : Continuous (fun p:ℝ×ℝ=>‖f ((p.1:ℂ)+(p.2:ℂ)*I)‖^2) := by fun_prop
  have hi : IntegrableOn (fun p:ℝ×ℝ=>‖f ((p.1:ℂ)+(p.2:ℂ)*I)‖^2)
      (Icc a b ×ˢ Icc c d) (volume.prod volume:Measure (ℝ×ℝ)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict]
  exact integral_prod _ hi

/-- Summing the rectangle means at a finite set of zeros costs only the
multiplicity-weighted short-window bound. -/
theorem weighted_rectangle_means_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {σ T δ C:ℝ} (_hδ:0<δ) (hδ1:δ≤1) (S:Finset ℂ) (hS:S⊆dirichletZeroBox χ σ T)
    (hW:∀ t:ℝ,|t|≤T+1→
      (∑ z∈S with |z.im-t|≤1,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ))≤C)
    (f:ℂ→ℂ) (hf:Continuous f) :
    (∑ z∈S,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ)*inghamRectangleNormSquare f z.re z.im δ)≤
      C*(∫ x in Icc σ (1+δ),∫ y in Icc (-T) (T+δ),‖f ((x:ℂ)+(y:ℂ)*I)‖^2) := by
  let R (z:ℂ) := Icc z.re (z.re+δ) ×ˢ Icc z.im (z.im+δ)
  let D := Icc σ (1+δ) ×ˢ Icc (-T) (T+δ)
  let w (z:ℂ) : ℝ := analyticOrderNatAt (poleFreeLFunction χ) z
  let F (p:ℝ×ℝ) := ‖f ((p.1:ℂ)+(p.2:ℂ)*I)‖^2
  have hF : Continuous F := by unfold F; fun_prop
  have hi : IntegrableOn F D (volume.prod volume:Measure (ℝ×ℝ)) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hRD (z:ℂ) (hz:z∈S) : R z⊆D := by
    obtain ⟨h0,h1,hs,ht,_⟩ := (mem_dirichletZeroBox χ).mp (hS hz)
    apply Set.prod_mono
    · exact Icc_subset_Icc hs (by linarith)
    · exact Icc_subset_Icc (by have := (abs_le.mp ht).1; linarith)
        (by have := (abs_le.mp ht).2; linarith)
  have hww (p:ℝ×ℝ) (hp:p∈D) : (∑ z∈S with p∈R z,w z)≤C := by
    have htp := mem_Icc.mp hp.2
    have htp' : |p.2|≤T+1 := abs_le.mpr ⟨by linarith [htp.1],by linarith [htp.2]⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by unfold w; positivity)) (hW p.2 htp')
    intro z hz
    obtain ⟨hzS,hzp⟩:=Finset.mem_filter.mp hz
    have hin := mem_Icc.mp hzp.2
    exact Finset.mem_filter.mpr ⟨hzS,abs_le.mpr ⟨by linarith [hin.2],by linarith [hin.1]⟩⟩
  have he := ingham_weighted_setIntegral_le (C:=C) S w R D (measurableSet_Icc.prod measurableSet_Icc)
    hi (fun p _=>by unfold F; positivity)
    (fun _ _=>measurableSet_Icc.prod measurableSet_Icc) hRD (fun p hp=>by
      convert! hww p hp using 1
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hz':p∈R z <;> simp [hz'])
  have hrect (z:ℂ) : (∫ p in R z,F p ∂(volume.prod volume:Measure (ℝ×ℝ))) =
      inghamRectangleNormSquare f z.re z.im δ := integral_rect f hf _ _ _ _
  simp_rw [hrect] at he
  rw [show (∫ p in D,F p ∂(volume.prod volume:Measure (ℝ×ℝ)))=
      ∫ x in Icc σ (1+δ),∫ y in Icc (-T) (T+δ),‖f ((x:ℂ)+(y:ℂ)*I)‖^2 from
    integral_rect f hf _ _ _ _] at he
  exact he

end TruthMines.Core.NumberTheory.Analytic
