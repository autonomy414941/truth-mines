/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.ExceptionalMellin
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PeterssonResidue

/-! # The actual Petersson residue of the compact row-dependent integral -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator InnerProductSpace
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G₁" => normOneGL (n+1) K
local notation "G" => AdelicGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K
local notation "A" => archVectorMeasure (Fin (n+1)) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S₂)
local notation "B₁" => boundedConstituent χ μ S₁
local notation "B₂" => boundedConstituent χ μ S₂
local notation "σ₁" => boundedArchAction μ χ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ S₂ hS₂
variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ μ S₁} {f₂ : boundedConstituent χ μ S₂}
variable (D : CompactCuspRowFamily μ χ χ S₁ S₂ hS₁ hS₂ F f₁ f₂)
local notation "ν" => Measure.restrict μ (exactDomain (MonoidHom.range (rationalNormOneGL (n+1) K)))

/-- The finite component of the actual Fourier transform at zero is
strictly nonzero: every compact row factor is nonnegative and equals
one at the identity row. -/
private theorem finiteFourierProduct_ne :
    (∏ᶠ v : FinPlace K,localVecFourier (.fin v) (D.finiteTensor.fin v) 0)≠0 := by
  apply finprod_ne_zero
  intro v
  let f := D.finiteTensor.fin v
  have hval (x) : f x=0∨f x=1 := by
    by_cases hv : v∈F
    · exact (D.finite_bad v hv).2.1 x
    · rw [show f=basicVec (Fin (n+1)) v from D.finite_good v hv]
      by_cases hx : x∈integerVec (Fin (n+1)) K (.fin v)
      · exact Or.inr (indicator_of_mem hx _)
      · exact Or.inl (indicator_of_notMem hx _)
  have hfs : f (lastMatrixRow (1:FinitePlaceGL (n+1) v))=1 := by
    by_cases hv : v∈F
    · exact (D.finite_bad v hv).1
    · rw [show f=basicVec (Fin (n+1)) v from D.finite_good v hv,basicVec,indicator_of_mem]
      apply (AddSubgroup.mem_pi _).mpr
      intro i _
      by_cases hi : i=Fin.last n <;> simp [lastMatrixRow,hi,Matrix.one_apply,eq_comm]
  have hreal (x) : f x=((f x).re:ℂ) ∧ 0≤(f x).re := by
    rcases hval x with h|h <;> simp [h]
  let r (x : FiniteVector (Fin (n+1)) v) := (f x).re
  have hr : Continuous r := Complex.continuous_re.comp (D.finiteTensor.finite_test v).1.continuous
  have hs : HasCompactSupport r := (D.finiteTensor.finite_test v).2.comp_left Complex.zero_re
  have hp := hr.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ:=localVectorMeasure (Fin (n+1)) K (.fin v)) hs (fun x=>(hreal x).2)
    (show r (lastMatrixRow (1:FinitePlaceGL (n+1) v))≠0 by simp [r,hfs])
  unfold localVecFourier
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,neg_zero,AddChar.map_zero_eq_one,mul_one]
  have he : (fun x=>f x) = fun x=>(r x:ℂ) := funext fun x=>(hreal x).1
  change (∫ x,f x ∂localVectorMeasure (Fin (n+1)) K (.fin v))≠0
  rw [he]
  have hcast : (∫ x,(r x:ℂ) ∂localVectorMeasure (Fin (n+1)) K (.fin v)) =
      ((∫ x,r x ∂localVectorMeasure (Fin (n+1)) K (.fin v):ℝ):ℂ) := integral_ofReal
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

private theorem weighted_zero_pair (x : Rows) (g : G₁) :
    D.weighted 0 x g=(‖D.bump x‖^2:ℝ) *
      (σ₁ (archMirabolicRowSection x)⁻¹ f₁).val.val g.val*
      star ((σ₂ (archMirabolicRowSection x)⁻¹ f₂).val.val g.val) := by
  rw [D.weighted_values]
  simp only [weightedCuspEval,pow_zero,one_smul,smul_eq_mul,star_mul]
  have hnorm (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*star z :=
    (Complex.ofReal_pow _ _).trans (Complex.mul_conj' z).symm
  simp only [hnorm]
  ring

private theorem unitary_inner_preserved {Γ E : Type*} [Group Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Γ→*(E→L[ℂ]E)) (hρ : ∀ g,(ρ g).adjoint=ρ g⁻¹) (g : Γ) (x y : E) :
    ⟪ρ g x,ρ g y⟫_ℂ=⟪x,y⟫_ℂ := by
  calc _ = ⟪(ρ g).adjoint (ρ g x),y⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (ρ g) y (ρ g x)).symm
       _ = _ := by
         rw [hρ,←ContinuousLinearMap.mul_apply,←map_mul,inv_mul_cancel,map_one]
         rfl

set_option maxHeartbeats 1500000 in
private theorem archPair_integral (x : Rows) :
    (∫ g,D.weighted 0 x g ∂ν)=
      (‖D.bump x‖^2:ℝ) * ⟪boundedCuspToPetersson μ f₂.val,boundedCuspToPetersson μ f₁.val⟫_ℂ := by
  let t := (archMirabolicRowSection x)⁻¹
  let u := σ₁ t f₁
  let v := σ₂ t f₂
  let a := archUnitEmbed t
  let ρ := cuspHilbertAction μ (Nat.succ_pos n) χ
  let P := boundedCuspToPetersson μ
  have hu : P u.val=ρ a (P f₁.val) :=
    boundedCuspToPetersson_intertwines_fixed χ μ (Nat.succ_pos n) f₁.val f₁.property.1.1 a
  have hv : P v.val=ρ a (P f₂.val) :=
    boundedCuspToPetersson_intertwines_fixed χ μ (Nat.succ_pos n) f₂.val f₂.property.1.1 a
  have hinner : ⟪P v.val,P u.val⟫_ℂ=⟪P f₂.val,P f₁.val⟫_ℂ := by
    exact (congrArg₂ (fun x y : cuspHilbert μ=>⟪x,y⟫_ℂ) hv hu).trans
      (unitary_inner_preserved ρ (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ) a _ _)
  simp_rw [weighted_zero_pair μ χ S₁ S₂ hS₁ hS₂ D x, mul_assoc]
  rw [integral_const_mul]
  change _ * (∫ g in exactDomain (rationalNormOneGL (n+1) K).range,
    (boundedCuspToSquareCusp μ u.val).val.val g.val *
      star ((boundedCuspToSquareCusp μ v.val).val.val g.val) ∂μ)=_
  rw [integral_exactDomain_cuspPair]
  change ((‖D.bump x‖^2:ℝ):ℂ)*⟪P v.val,P u.val⟫_ℂ=
      ((‖D.bump x‖^2:ℝ):ℂ)*⟪P f₂.val,P f₁.val⟫_ℂ
  exact congrArg (fun z : ℂ=>((‖D.bump x‖^2:ℝ):ℂ)*z) hinner

private theorem weighted_zero_support : HasCompactSupport (D.weighted 0 : Rows→_) := by
  apply D.bump_compact.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  by_contra hn
  apply hx
  ext g
  simp [D.weighted_values,show D.bump x=0 from Function.notMem_support.mp hn]

private theorem integrable_archPair_joint :
    Integrable (fun q : Rows×G₁=>D.weighted 0 q.1 q.2) (Measure.prod A ν) := by
  letI : IsFiniteMeasureOnCompacts A := by
    unfold archVectorMeasure
    infer_instance
  letI : IsFiniteMeasure ν := by
    have h := Reduction.normOneAutomorphicMeasure_finite (n+1) μ
    rw [normOneAutomorphicMeasure,leftQuotientMeasure,
      Measure.map_apply (measurable_inverseCoset _) MeasurableSet.univ,Set.preimage_univ] at h
    exact ⟨h⟩
  have hnorm : Integrable (fun x=>‖D.weighted 0 x‖) A :=
    (D.weighted 0).continuous.norm.integrable_of_hasCompactSupport
      ((weighted_zero_support μ χ S₁ S₂ hS₁ hS₂ D).comp_left norm_zero)
  let Φ : Rows×G₁→ℂ := fun q=>
    (compactArchCuspFamily μ χ S₁ hS₁ D.bump f₁ q.1).val.val q.2.val
  let Ψ : Rows×G₁→ℂ := fun q=>
    (compactArchCuspFamily μ χ S₂ hS₂ D.bump f₂ q.1).val.val q.2.val
  have hc₁ : Continuous Φ := (continuous_compactArchCuspFamily_eval μ χ S₁ hS₁ D.bump D.bump_smooth D.bump_domain f₁).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hc₂ : Continuous Ψ := (continuous_compactArchCuspFamily_eval μ χ S₂ hS₂ D.bump D.bump_smooth D.bump_domain f₂).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hj : Continuous (fun q : Rows×G₁=>D.weighted 0 q.1 q.2) := by
    convert hc₁.mul (continuous_star.comp hc₂) using 1
    funext q
    simp [Φ,Ψ,D.weighted_values,compactArchCuspFamily,weightedCuspEval,pow_zero,one_smul]
  exact (hnorm.comp_fst ν).mono' hj.aestronglyMeasurable
    (.of_forall fun q=>lp.norm_apply_le_norm ENNReal.top_ne_zero (D.weighted 0 q.1) q.2)

private theorem archBump_integral_pos : 0<∫ x,‖D.bump x‖^2 ∂A := by
  letI : IsFiniteMeasureOnCompacts A := by
    unfold archVectorMeasure
    infer_instance
  letI : Measure.IsOpenPosMeasure A := by
    unfold archVectorMeasure
    infer_instance
  have hc : HasCompactSupport (fun x=>‖D.bump x‖^2) :=
    D.bump_compact.comp_left (g:=fun z : ℂ=>‖z‖^2) (by simp)
  exact (D.bump_smooth.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc (fun _=>sq_nonneg _)
    (show ‖D.bump (fun w=>lastMatrixRow (1:PlaceGL (n+1) (.inf w)))‖^2≠0 by rw [D.bump_one]; simp)

private theorem integral_fourier_zero :
    (∫ g,vecFourier (Fin (n+1)) K (D.testAtWeight μ χ χ S₁ S₂ hS₁ hS₂ 0 g).eval 0 ∂ν)=
      ((∫ x,‖D.bump x‖^2 ∂A:ℝ):ℂ) *
        (∏ᶠ v : FinPlace K,localVecFourier (.fin v) (D.finiteTensor.fin v) 0) *
        ⟪boundedCuspToPetersson μ f₂.val,boundedCuspToPetersson μ f₁.val⟫_ℂ := by
  let B := ∏ᶠ v : FinPlace K,localVecFourier (.fin v) (D.finiteTensor.fin v) 0
  have he (g : G₁) : vecFourier (Fin (n+1)) K (D.testAtWeight μ χ χ S₁ S₂ hS₁ hS₂ 0 g).eval 0=
    (∫ x,D.weighted 0 x g ∂A)*B := by
    rw [(D.testAtWeight μ χ χ S₁ S₂ hS₁ hS₂ 0 g).fourier_eval]
    congr 1
    · unfold archVectorFourier
      simp [CompactCuspRowFamily.testAtWeight,RestrictedTest.withArch]
      rfl
  simp_rw [he]
  rw [integral_mul_const,←integral_integral_swap (integrable_archPair_joint μ χ S₁ S₂ hS₁ hS₂ D)]
  simp_rw [archPair_integral μ χ S₁ S₂ hS₁ hS₂ D]
  rw [integral_mul_const]
  have hcast : (∫ x,((‖D.bump x‖^2:ℝ):ℂ) ∂A)=((∫ x,‖D.bump x‖^2 ∂A:ℝ):ℂ) :=
    integral_ofReal
  rw [hcast]
  ring

/-- At one the entire numerator is a nonzero scalar times the genuine
Petersson pairing of the original vectors. The compact row correction
has not replaced the automorphic integral by a formal test label. -/
theorem CompactCuspRowFamily.globalNum_one_eq_petersson :
    ∃ c : ℂ,c≠0 ∧ D.globalNum μ χ χ S₁ S₂ hS₁ hS₂ 1 (mirabolicBaseIdele K) 1=
      c*⟪boundedCuspToPetersson μ f₂.val,boundedCuspToPetersson μ f₁.val⟫_ℂ := by
  let L : ℂ := (1-((Real.exp 1^(n+1):ℝ):ℂ)⁻¹)*
    ((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)):ℂ)
  let B : ℂ := ((∫ x,‖D.bump x‖^2 ∂A:ℝ):ℂ)*
    ∏ᶠ v : FinPlace K,localVecFourier (.fin v) (D.finiteTensor.fin v) 0
  refine ⟨L*B,?_,?_⟩
  · have h1 : 1<Real.exp 1^(n+1) := one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) (Nat.succ_ne_zero n)
    have h2 : (1 : ℂ)-((Real.exp 1^(n+1):ℝ):ℂ)⁻¹≠0 := by
      rw [←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h1).ne')
    have h3 := (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter K)).2.2.ne'
    exact mul_ne_zero (mul_ne_zero h2 (Complex.ofReal_ne_zero.mpr h3))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (archBump_integral_pos μ χ S₁ S₂ hS₁ hS₂ D).ne')
        (finiteFourierProduct_ne μ χ S₁ S₂ hS₁ hS₂ D))
  · unfold CompactCuspRowFamily.globalNum
    change (∫ g,mirabolicCompletedNum (D.testAtWeight μ χ χ S₁ S₂ hS₁ hS₂ 0 g).eval 1 g.val
      (mirabolicBaseIdele K) 1 ∂ν)=_
    simp_rw [mirabolicCompletedNum_one_at_one (D.testAtWeight_mem μ χ χ S₁ S₂ hS₁ hS₂ 0 _)]
    change (∫ g,L*vecFourier (Fin (n+1)) K (D.testAtWeight μ χ χ S₁ S₂ hS₁ hS₂ 0 g).eval 0 ∂ν)=_
    rw [integral_const_mul,integral_fourier_zero]
    ring

end TruthMines.Core.NumberTheory.Automorphic.Global
end
