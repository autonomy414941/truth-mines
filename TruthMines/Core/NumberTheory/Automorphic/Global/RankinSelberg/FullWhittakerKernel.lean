/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralLineTransport

/-! # The actual full-group Whittaker kernel of the global zeta integral -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K
local notation "U" => Pattern.grp (Pattern.full (n+1)) (Adele K)
local notation "Q" => (G₁ ⧸ adelicUnipotentNormOne (n+1) K)

theorem rowScaleRight_one_lastRow (g : G) :
    rowScaleRight 1 g (diagVec (Fin (n+1)) K (lastMatrixRow 1)) =
      fun j=>g.val (Fin.last n) j := by
  have he (i : Fin (n+1)) :
      diagVec (Fin (n+1)) K (lastMatrixRow 1) i=if i=Fin.last n then 1 else 0 := by
    by_cases hi : i=Fin.last n <;> simp [diagVec,lastMatrixRow,hi,eq_comm]
  funext j
  simp only [rowScaleRight,map_one,one_mul,Matrix.vecMul,dotProduct,he,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (Fin.last n) _]
  simp

/-- The ordinary full-group Rankin--Selberg Whittaker integrand,
before its invariant quotient is evaluated. -/
def fullWhittakerKernel
    (Φ : (Fin (n+1)→Adele K)→ℂ) (φ ψ : G→ℂ) (s : ℂ) (g : G) : ℂ :=
  globalWhittakerCoeff φ g * star (globalWhittakerCoeff ψ g) *
    Φ (fun j=>g.val (Fin.last n) j) * (determinantModulus (n+1) K g : ℂ)^s

theorem continuous_fullWhittakerKernel
    {Φ : (Fin (n+1)→Adele K)→ℂ} (hΦ : Continuous Φ)
    {φ ψ : G→ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (s : ℂ) :
    Continuous (fullWhittakerKernel Φ φ ψ s) := by
  have hM : Continuous (fun g : G => (g.val : Matrix (Fin (n+1)) (Fin (n+1)) (Adele K))) :=
    Units.continuous_val
  have hr : Continuous (fun g : G=>fun j=>g.val (Fin.last n) j) := by
    have hL : Continuous (fun M : Matrix (Fin (n+1)) (Fin (n+1)) (Adele K)=>M (Fin.last n)) :=
      continuous_apply _
    exact hL.comp hM
  have hd : Continuous (determinantModulus (n+1) K) := continuous_determinantModulus (n+1)
  have hz : Continuous (fun g : G=>(determinantModulus (n+1) K g:ℂ)^s) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr
      (determinantModulus_pos g).ne')).comp hd.continuousAt
  exact (((continuous_globalWhittakerCoeff hφ).mul
    (continuous_star.comp (continuous_globalWhittakerCoeff hψ))).mul (hΦ.comp hr)).mul hz

theorem fullWhittakerKernel_unipotent {Φ : (Fin (n+1)→Adele K)→ℂ}
    {φ ψ : G→ℂ} (hφ : IsLeftRationalGLInvariant φ) (hψ : IsLeftRationalGLInvariant ψ)
    (s : ℂ) (u : U) (g : G) :
    fullWhittakerKernel Φ φ ψ s (u.val*g)=fullWhittakerKernel Φ φ ψ s g := by
  have hz : (globalGenericChar (n+1) K u:ℂ)*star (globalGenericChar (n+1) K u:ℂ)=1 := by
    change (globalGenericChar (n+1) K u:ℂ)* (starRingEnd ℂ)
      (globalGenericChar (n+1) K u:ℂ)=1
    rw [Complex.mul_conj',norm_globalGenericChar]
    norm_num
  have hrow : (fun j=>(u.val*g).val (Fin.last n) j) = fun j=>g.val (Fin.last n) j := by
    rw [←rowScaleRight_one_lastRow,←rowScaleRight_one_lastRow]
    exact rowScaleRight_lastMatrixRow_mirabolic 1 u.val g
      (N_le_mirabolicSubgroup _ _ u.property)
  have hd : determinantModulus (n+1) K u.val=1 := (radicalNormOne (Pattern.full (n+1)) u).property
  unfold fullWhittakerKernel
  rw [globalWhittakerCoeff_unipotent_mul (fun a g=>hφ a.val g) u g,
    globalWhittakerCoeff_unipotent_mul (fun a g=>hψ a.val g) u g,
    star_mul,hrow,map_mul,hd,one_mul]
  calc _ = ((globalGenericChar (n+1) K u:ℂ)*star (globalGenericChar (n+1) K u:ℂ)) *
      (globalWhittakerCoeff φ g * star (globalWhittakerCoeff ψ g) *
        Φ (fun j=>g.val (Fin.last n) j) * (determinantModulus (n+1) K g:ℂ)^s) := by ring
       _ = _ := by rw [hz,one_mul]

/-- Scalar covariance of the actual Whittaker functions makes the
standard global central Mellin integrand exactly the full-group kernel. -/
theorem fullWhittakerKernel_central
    {Φ : (Fin (n+1)→Adele K)→ℂ} {φ ψ : G→ℂ} (ω : CFT.Hecke K)
    (ω₁ ω₂ : Idele K→*Circle)
    (hc₁ : ∀ t g,φ (scalarAdelicGL (n+1) t*g)=(ω₁ t:ℂ)*φ g)
    (hc₂ : ∀ t g,ψ (scalarAdelicGL (n+1) t*g)=(ω₂ t:ℂ)*ψ g)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    (s : ℂ) (p : Q×Idele K) :
    fullWhittakerKernel Φ φ ψ s (scalarAdelicGL (n+1) p.2*p.1.out⁻¹.val)=
      globalRankinSelbergWhittakerIntegrand Φ ω φ ψ s p := by
  have hrow : (fun j=>(scalarAdelicGL (n+1) p.2*p.1.out⁻¹.val).val (Fin.last n) j)=
      rowScaleRight p.2 p.1.out⁻¹.val (diagVec (Fin (n+1)) K (lastMatrixRow 1)) := by
    rw [←rowScaleRight_one_lastRow,rowScaleRight_scalarAdelicGL_mul,mul_one]
  have hd : determinantModulus (n+1) K (scalarAdelicGL (n+1) p.2*p.1.out⁻¹.val)=
      Idele.moduleCharacter p.2^(n+1) := by
    rw [map_mul,show determinantModulus (n+1) K (scalarAdelicGL (n+1) p.2)=_
        from determinantModulus_scalar (n+1) p.2,
      show determinantModulus (n+1) K p.1.out⁻¹.val=1 from p.1.out⁻¹.property,mul_one]
  have hpow : ((Idele.moduleCharacter p.2:ℂ)^(n+1))^s=
      (Idele.moduleCharacter p.2:ℂ)^(((n+1:ℕ):ℂ)*s) := by
    symm
    apply Complex.cpow_nat_mul'
    · rw [Complex.arg_ofReal_of_nonneg (Idele.moduleCharacter_pos p.2).le,mul_zero]
      exact neg_lt_zero.mpr Real.pi_pos
    · rw [Complex.arg_ofReal_of_nonneg (Idele.moduleCharacter_pos p.2).le,mul_zero]
      exact Real.pi_pos.le
  unfold fullWhittakerKernel globalRankinSelbergWhittakerIntegrand
  rw [globalWhittakerCoeff_central ω₁ hc₁,globalWhittakerCoeff_central ω₂ hc₂,
    star_mul,hrow,hd,Complex.ofReal_pow,hpow,hω]
  simp only [show ∀ z : ℂ,(starRingEnd ℂ) z=star z from fun _=>rfl]
  ring

set_option maxHeartbeats 800000 in
/-- The unfolded global zeta integral equals the actual full-group
restricted-product Haar integral, with only a single positive finite
normalization constant independent of the test, forms and parameter. -/
theorem exists_globalRankinSelberg_fullWhittakerIntegral
    (μ : Measure G₁) [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C≠0 ∧ C<∞ ∧
      ∀ (Φ : (Fin (n+1)→Adele K)→ℂ), Φ∈SchwartzBruhat (Fin (n+1)) K →
      ∀ (ω : CFT.Hecke K) (φ ψ : GlobalRapidInput μ),
        IsCuspidalAutomorphicFunction φ.toFun → Continuous ψ.toFun →
      ∀ (ω₁ ω₂ : Idele K→*Circle),
        (∀ t g,φ.toFun (scalarAdelicGL (n+1) t*g)=(ω₁ t:ℂ)*φ.toFun g) →
        (∀ t g,ψ.toFun (scalarAdelicGL (n+1) t*g)=(ω₂ t:ℂ)*ψ.toFun g) →
        (∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) →
      ∀ s : ℂ,3<s.re →
        Integrable (fun g=>(adelicGLWeilCutoff (n+1) g).toReal •
          fullWhittakerKernel Φ φ.toFun ψ.toFun s g)
          (adelicGLProductHaar (n+1) μC) ∧
        globalRankinSelberg Φ ω φ ψ s =
          C.toReal • (∫ g,(adelicGLWeilCutoff (n+1) g).toReal •
            fullWhittakerKernel Φ φ.toFun ψ.toFun s g ∂adelicGLProductHaar (n+1) μC) := by
  have hn : 0<n+1 := Nat.succ_pos n
  obtain ⟨C,hC,hCf,hint⟩ := exists_fullGroup_centralIntegral hn μ
  obtain ⟨a,ha,hscale⟩ := normOneCenterHaar_scale hn μ (adelicGLProductHaar (K:=K) (n+1) μC)
  let D := C/(a:ℝ≥0∞)
  have ha0 : (a:ℝ≥0∞)≠0 := ENNReal.coe_ne_zero.mpr ha.ne'
  have hD : D≠0 := ENNReal.div_ne_zero.mpr ⟨hC,ENNReal.coe_ne_top⟩
  have hDf : D<∞ := ENNReal.div_lt_top hCf.ne ha0
  refine ⟨D,hD,hDf,?_⟩
  intro Φ hΦ ω φ ψ hφ hψ ω₁ ω₂ hc₁ hc₂ hω s hs
  let F := fullWhittakerKernel Φ φ.toFun ψ.toFun s
  have hFm : Continuous F :=
    continuous_fullWhittakerKernel (schwartzBruhat_summation hΦ).1 hφ.continuous hψ s
  have hFi : ∀ u : U,∀ g,F (u.val*g)=F g :=
    fullWhittakerKernel_unipotent φ.automorphic_left ψ.automorphic_left s
  have hg : ∀ p : Q×Idele K,F (scalarAdelicGL (n+1) p.2*p.1.out⁻¹.val)=
      globalRankinSelbergWhittakerIntegrand Φ ω φ.toFun ψ.toFun s p :=
    fullWhittakerKernel_central ω ω₁ ω₂ hc₁ hc₂ hω s
  have hi := hint F hFm hFi
  simp_rw [hg] at hi
  have hI := integrable_globalRankinSelberg_whittaker hΦ ω φ ψ hφ.continuous hψ hs
  have hEq := globalRankinSelberg_whittaker_product_integral hΦ ω φ ψ hφ hψ hs
  constructor
  · rw [hscale]
    exact (hi.1.mp hI).smul_measure (by exact ENNReal.coe_ne_top)
  · rw [hEq,hi.2,hscale,integral_smul_nnreal_measure]
    let I := ∫ g,(adelicGLWeilCutoff (n+1) g).toReal • F g ∂normOneCenterHaar hn μ
    change C.toReal • I = D.toReal • ((a:ℝ) • I)
    rw [smul_smul]
    congr 1
    change C.toReal=(C/(a:ℝ≥0∞)).toReal*(a:ℝ)
    rw [ENNReal.toReal_div,ENNReal.coe_toReal,div_mul_cancel₀ _ (by exact_mod_cast ha.ne')]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
