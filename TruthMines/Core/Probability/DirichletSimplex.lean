/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Probability.Distributions.Beta
public import TruthMines.Core.Analysis.BetaIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Dirichlet simplex normalization

The usual positive-parameter Dirichlet density, in the independent
first n real coordinates with the last coordinate recovered by the
unit-sum constraint. Iterated integration of the existing Beta integral
gives its exact Gamma product normalizing constant for every rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal

namespace TruthMines.Core.Probability.DirichletSimplex

private theorem betaWeight_lintegral (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫⁻ t in Ioo (0:ℝ) 1,ENNReal.ofReal (t^(a-1)*(1-t)^(b-1)))=ENNReal.ofReal (ProbabilityTheory.beta a b) := by
  have hn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioo 0 1),0≤t^(a-1)*(1-t)^(b-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal (TruthMines.Core.Analysis.BetaIntegral.integrableOn_beta_Ioo ha hb) hn,
    TruthMines.Core.Analysis.BetaIntegral.real_betaIntegral_eq ha hb,ProbabilityTheory.beta]

/-- The beta mass in an interval of arbitrary positive length. -/
theorem betaWeight_scaled_lintegral (a b R : ℝ) (ha : 0<a) (hb : 0<b) (hR : 0<R) :
    (∫⁻ t in Ioo (0:ℝ) R,ENNReal.ofReal (t^(a-1)*(R-t)^(b-1)))=
       ENNReal.ofReal (R^(a+b-1)*ProbabilityTheory.beta a b) := by
  have hB := ProbabilityTheory.beta_pos ha hb
  let f : ℝ→ℝ := fun t=>R*t
  let g : ℝ→ℝ≥0∞ := fun t=>ENNReal.ofReal (t^(a-1)*(R-t)^(b-1))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hm : Measure.map f volume=ENNReal.ofReal R⁻¹ • (volume : Measure ℝ) := by
    change Measure.map (fun t : ℝ=>R • t) volume=_
    rw [map_addHaar_smul volume hR.ne',Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hR)]
  have hpre : f⁻¹' Set.Ioo 0 R=Set.Ioo 0 1 := by
    ext t
    change (0<R*t ∧ R*t<R) ↔ (0<t ∧ t<1)
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · by_contra! hn
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hR.le hn]
      · by_contra! hn
        nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hn)]
    · intro h
      refine ⟨mul_pos hR h.1,?_⟩
      nlinarith [mul_pos hR (sub_pos.mpr h.2)]
  have h := setLIntegral_map (μ:=(volume : Measure ℝ)) (s:=Ioo 0 R) measurableSet_Ioo hg hf
  rw [hm,Measure.restrict_smul,lintegral_smul_measure,hpre] at h
  have hfac : (∫⁻ t in Ioo (0:ℝ) 1,g (f t))=
      ENNReal.ofReal (R^(a+b-2))*ENNReal.ofReal (ProbabilityTheory.beta a b) := by
    have he (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
        g (f t)=ENNReal.ofReal (R^(a+b-2))*ENNReal.ofReal (t^(a-1)*(1-t)^(b-1)) := by
      unfold g f
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),show R-R*t=R*(1-t) by ring,
        Real.mul_rpow hR.le ht.1.le,Real.mul_rpow hR.le (by linarith [ht.2] : 0≤1-t)]
      congr 1
      calc
        _=(R^(a-1)*R^(b-1))*(t^(a-1)*(1-t)^(b-1)) := by ring
        _=_ := by rw [← Real.rpow_add hR]; congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo he,lintegral_const_mul'' _ (by fun_prop),
      betaWeight_lintegral a b ha hb]
  rw [hfac] at h
  change (∫⁻ t in Ioo (0:ℝ) R,g t)=_
  have hR' : ENNReal.ofReal R*ENNReal.ofReal R⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one]
  calc
    _=ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*(∫⁻ t in Ioo (0:ℝ) R,g t)) := by
      rw [← mul_assoc,hR',one_mul]
    _=ENNReal.ofReal R*(ENNReal.ofReal (R^(a+b-2))*ENNReal.ofReal (ProbabilityTheory.beta a b)) := by
      exact congrArg (ENNReal.ofReal R * ·) h
    _=_ := by
      have he : R*R^(a+b-2)=R^(a+b-1) := by
        calc
          _=R^(1:ℝ)*R^(a+b-2) := by rw [Real.rpow_one]
          _=_ := by rw [← Real.rpow_add hR]; congr 1; ring
      rw [← mul_assoc,← ENNReal.ofReal_mul hR.le,← ENNReal.ofReal_mul (by positivity),he]


/-- Open simplex in the independent first n coordinates. -/
def openDirichletSimplex (n : ℕ) : Set (Fin n→ℝ) :=
  {u | (∀ i,0<u i) ∧ ∑ i,u i<1}

theorem measurableSet_openDirichletSimplex (n : ℕ) : MeasurableSet (openDirichletSimplex n) := by
  unfold openDirichletSimplex
  change MeasurableSet ({u : Fin n→ℝ | ∀ i,0<u i} ∩ {u | ∑ i,u i<1})
  apply MeasurableSet.inter
  · rw [show {u : Fin n→ℝ | ∀ i,0<u i}=⋂ i,{u | 0<u i} by ext u; simp]
    exact MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact measurableSet_lt (by fun_prop) measurable_const

def dirichletWeight {n : ℕ} (s : Fin (n+1)→ℝ) (u : Fin n→ℝ) : ℝ :=
  (∏ i,u i^(s i.castSucc-1))*(1-∑ i,u i)^(s (Fin.last n)-1)

theorem measurable_dirichletWeight {n : ℕ} (s : Fin (n+1)→ℝ) :
    Measurable (dirichletWeight s) := by unfold dirichletWeight; fun_prop

def simplexSplit (n : ℕ) : (Fin (n+1)→ℝ) ≃ᵐ ((Fin n→ℝ)×ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)).trans MeasurableEquiv.prodComm

theorem simplexSplit_preserving (n : ℕ) :
    MeasurePreserving (simplexSplit n) volume volume :=
  measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ _)

theorem simplexSplit_symm (n : ℕ) (p : (Fin n→ℝ)×ℝ) :
    (simplexSplit n).symm p=Fin.snoc p.1 p.2 := by
  ext i
  induction i using Fin.lastCases
  · simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm]
  · simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm]

private theorem simplex_snoc_mem {n : ℕ} (u : Fin n→ℝ) (t : ℝ) :
    Fin.snoc u t∈openDirichletSimplex (n+1) ↔
      u∈openDirichletSimplex n ∧ t∈Set.Ioo 0 (1-∑ i,u i) := by
  unfold openDirichletSimplex
  simp only [Set.mem_ofPred_eq,Set.mem_Ioo,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  have he : (∀ i : Fin (n+1),0<(Fin.snoc u t : Fin (n+1)→ℝ) i)↔(∀ i,0<u i)∧0<t := by
    constructor
    · intro h
      exact ⟨fun i=>by simpa using h i.castSucc,by simpa using h (Fin.last n)⟩
    · rintro ⟨h,ht⟩ i
      induction i using Fin.lastCases
      · simpa using ht
      · simpa using h _
  rw [he]
  constructor
  · rintro ⟨⟨hu,ht⟩,hs⟩
    exact ⟨⟨hu,by linarith⟩,ht,by linarith⟩
  · rintro ⟨⟨hu,hs⟩,ht,hR⟩
    exact ⟨⟨hu,ht⟩,by linarith⟩

private def mergedLastShape {n : ℕ} (s : Fin (n+2)→ℝ) : Fin (n+1)→ℝ :=
  Fin.snoc (fun i : Fin n=>s i.castSucc.castSucc)
    (s (Fin.last n).castSucc+s (Fin.last (n+1)))

private theorem mergedLastShape_pos {n : ℕ} (s : Fin (n+2)→ℝ) (hs : ∀ i,0<s i) :
    ∀ i,0<mergedLastShape s i := by
  intro i
  induction i using Fin.lastCases
  · simp only [mergedLastShape,Fin.snoc_last]; exact add_pos (hs _) (hs _)
  · simp [mergedLastShape,hs]

private theorem dirichletWeight_snoc {n : ℕ} (u : Fin n→ℝ) (t : ℝ) (s : Fin (n+2)→ℝ) :
    dirichletWeight s (Fin.snoc u t)=
      (∏ i : Fin n,u i^(s i.castSucc.castSucc-1))*
        (t^(s (Fin.last n).castSucc-1)*(1-(∑ i,u i)-t)^(s (Fin.last (n+1))-1)) := by
  unfold dirichletWeight
  rw [Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rw [show 1-((∑ i,u i)+t)=1-(∑ i,u i)-t by ring,mul_assoc]


private theorem dirichletWeight_merged {n : ℕ} (u : Fin n→ℝ) (s : Fin (n+2)→ℝ) :
    dirichletWeight (mergedLastShape s) u=
      (∏ i : Fin n,u i^(s i.castSucc.castSucc-1))*
        (1-∑ i,u i)^(s (Fin.last n).castSucc+s (Fin.last (n+1))-1) := by
  simp [dirichletWeight,mergedLastShape]

private theorem dirichletIntegral_rec (n : ℕ) (s : Fin (n+2)→ℝ) (hs : ∀ i,0<s i) :
    (∫⁻ u in openDirichletSimplex (n+1),ENNReal.ofReal (dirichletWeight s u))=
      ENNReal.ofReal (ProbabilityTheory.beta (s (Fin.last n).castSucc) (s (Fin.last (n+1))))*
        (∫⁻ u in openDirichletSimplex n,ENNReal.ofReal (dirichletWeight (mergedLastShape s) u)) := by
  classical
  let a := s (Fin.last n).castSucc
  let b := s (Fin.last (n+1))
  have ha : 0<a := hs _
  have hb : 0<b := hs _
  have hB := ProbabilityTheory.beta_pos ha hb
  let F : (Fin (n+1)→ℝ)→ℝ≥0∞ :=
    (openDirichletSimplex (n+1)).indicator (fun u=>ENNReal.ofReal (dirichletWeight s u))
  have hF : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_dirichletWeight s)).indicator (measurableSet_openDirichletSimplex _)
  have hmp := (simplexSplit_preserving n).symm (simplexSplit n)
  rw [← lintegral_indicator (measurableSet_openDirichletSimplex _)]
  change (∫⁻ u,F u)=_
  rw [← hmp.map_eq,lintegral_map hF hmp.measurable]
  have hmeas : Measurable (fun p : (Fin n→ℝ)×ℝ=>F ((simplexSplit n).symm p)) :=
    hF.comp (simplexSplit n).symm.measurable
  change (∫⁻ p : (Fin n→ℝ)×ℝ,F ((simplexSplit n).symm p)
    ∂((volume : Measure (Fin n→ℝ)).prod (volume : Measure ℝ)))=_
  rw [lintegral_prod _ hmeas.aemeasurable]
  simp_rw [simplexSplit_symm]
  have hInner (u : Fin n→ℝ) :
      (∫⁻ t : ℝ,F (Fin.snoc u t))=
        (openDirichletSimplex n).indicator (fun u=>ENNReal.ofReal (ProbabilityTheory.beta a b)*
          ENNReal.ofReal (dirichletWeight (mergedLastShape s) u)) u := by
    by_cases hu : u∈openDirichletSimplex n
    · let R := 1-∑ i,u i
      let A := ∏ i : Fin n,u i^(s i.castSucc.castSucc-1)
      have hR : 0<R := sub_pos.mpr hu.2
      have hA : 0<A := Finset.prod_pos fun i _=>Real.rpow_pos_of_pos (hu.1 i) _
      have he (t : ℝ) : F (Fin.snoc u t)=
          (Set.Ioo (0:ℝ) R).indicator (fun t=>ENNReal.ofReal (A*(t^(a-1)*(R-t)^(b-1)))) t := by
        unfold F
        by_cases ht : t∈Set.Ioo (0:ℝ) R
        · have hh := (simplex_snoc_mem u t).mpr ⟨hu,ht⟩
          rw [Set.indicator_of_mem hh,Set.indicator_of_mem ht,dirichletWeight_snoc]
        · have hh : Fin.snoc u t∉openDirichletSimplex (n+1) := fun h=>ht ((simplex_snoc_mem u t).mp h).2
          rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem ht]
      simp_rw [he]
      rw [lintegral_indicator measurableSet_Ioo,Set.indicator_of_mem hu]
      simp_rw [ENNReal.ofReal_mul hA.le]
      rw [lintegral_const_mul'' _ (by fun_prop),betaWeight_scaled_lintegral a b R ha hb hR,
        dirichletWeight_merged]
      change ENNReal.ofReal A*ENNReal.ofReal (R^(a+b-1)*ProbabilityTheory.beta a b)=
        ENNReal.ofReal (ProbabilityTheory.beta a b)*ENNReal.ofReal (A*R^(a+b-1))
      rw [← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul hB.le]
      congr 1
      ring
    · have hzero (t : ℝ) : F (Fin.snoc u t)=0 := by
        unfold F
        exact Set.indicator_of_notMem (fun h=>hu ((simplex_snoc_mem u t).mp h).1) _
      simp_rw [hzero,lintegral_zero,Set.indicator_of_notMem hu]
  simp_rw [hInner]
  have hm : Measurable (fun u : Fin n→ℝ=>ENNReal.ofReal (dirichletWeight (mergedLastShape s) u)) :=
    ENNReal.measurable_ofReal.comp (measurable_dirichletWeight _)
  rw [lintegral_indicator (measurableSet_openDirichletSimplex _),lintegral_const_mul'' _ hm.aemeasurable]


/-- Exact normalization of the general positive-parameter Dirichlet density
on the open simplex in independent coordinates. -/
theorem dirichletSimplex_lintegral (n : ℕ) (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    (∫⁻ u in openDirichletSimplex n,ENNReal.ofReal (dirichletWeight s u))=
      ENNReal.ofReal ((∏ i,Real.Gamma (s i))/Real.Gamma (∑ i,s i)) := by
  induction n with
  | zero =>
    have hU : openDirichletSimplex 0=Set.univ := by
      ext u
      simp [openDirichletSimplex]
    have hW (u : Fin 0→ℝ) : dirichletWeight s u=1 := by simp [dirichletWeight]
    rw [hU,setLIntegral_univ]
    simp_rw [hW,ENNReal.ofReal_one,lintegral_const,one_mul,volume_pi,Measure.pi_univ]
    rw [Fin.prod_univ_one,Fin.sum_univ_one,div_self (Real.Gamma_pos_of_pos (hs 0)).ne',ENNReal.ofReal_one]
    simp
  | succ n ih =>
    let a := s (Fin.last n).castSucc
    let b := s (Fin.last (n+1))
    have ha : 0<a := hs _
    have hb : 0<b := hs _
    have hsum : ∑ i,mergedLastShape s i=∑ i,s i := by
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      simp only [mergedLastShape,Fin.snoc_castSucc,Fin.snoc_last]
      ring
    have hprod : (∏ i,Real.Gamma (mergedLastShape s i))=
        (∏ i : Fin n,Real.Gamma (s i.castSucc.castSucc))*Real.Gamma (a+b) := by
      rw [Fin.prod_univ_castSucc]
      simp [mergedLastShape,a,b]
    have hprod' : (∏ i,Real.Gamma (s i))=
        (∏ i : Fin n,Real.Gamma (s i.castSucc.castSucc))*Real.Gamma a*Real.Gamma b := by
      rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
    have hsumPos : 0<∑ i,s i := by
      exact Finset.sum_pos (fun i _=>hs i) Finset.univ_nonempty
    rw [dirichletIntegral_rec n s hs,ih (mergedLastShape s) (mergedLastShape_pos s hs),
      ← ENNReal.ofReal_mul (ProbabilityTheory.beta_pos ha hb).le,hprod,hsum,hprod']
    change ENNReal.ofReal (ProbabilityTheory.beta a b*
      ((∏ i : Fin n,Real.Gamma (s i.castSucc.castSucc))*Real.Gamma (a+b)/
        Real.Gamma (∑ i,s i)))=_
    congr 1
    unfold ProbabilityTheory.beta
    field_simp [(Real.Gamma_pos_of_pos (add_pos ha hb)).ne',(Real.Gamma_pos_of_pos hsumPos).ne']


end TruthMines.Core.Probability.DirichletSimplex
