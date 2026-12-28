-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticTraceAFE4
public import TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley.KernelBernstein
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact arithmetic residue-coset Poisson transformation -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "Z3" => Fin 3→ℤ

def quarticFourier4 (g : V3→ℂ) (ξ : V3) : ℂ :=
  ∫ x : V3,g x*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))

def residueAffine4 (M : ℕ) (a : Fin 3→Fin M) (x : V3) : V3 :=
  fun i=>(a i:ℕ)+(M:ℝ)*x i

theorem residueAffine4_contDiff (M : ℕ) (a : Fin 3→Fin M) :
    ContDiff ℝ (⊤:ℕ∞) (residueAffine4 M a) := by
  have h : residueAffine4 M a=fun x : V3=>(fun i : Fin 3=>((a i:ℕ):ℝ))+(M:ℝ) • x := by
    funext x i; rfl
  rw [h]
  fun_prop

private theorem residueScaleMap4 (M : ℕ) (hM : 0<M) (a : Fin 3→Fin M) :
    Measure.map (residueAffine4 M a) volume=
      ENNReal.ofReal (((M:ℝ)^3)⁻¹) • (volume:Measure V3) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun _=>(M:ℝ)
  have hdet : L.det=(M:ℝ)^3 := by simp [L,Matrix.det_diagonal]
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  let S := Matrix.toLin' L
  let v : V3 := fun i=>(a i:ℕ)
  have he : residueAffine4 M a=(fun x : V3=>v+x) ∘ S := by
    funext x i
    simp [residueAffine4,S,L,v,Matrix.toLin'_apply',Matrix.mulVec_diagonal]
  rw [he]
  have hv : Measurable (fun x : V3=>v+x) := continuous_const.add continuous_id |>.measurable
  rw [←Measure.map_map hv S.continuous_on_pi.measurable]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (show L.det≠0 by rw [hdet]; exact pow_ne_zero _ hMR.ne'),
    hdet,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hMR.le _)),Measure.map_smul]
  rw [(measurePreserving_add_left (volume:Measure V3) v).map_eq]
  exact hv.aemeasurable

/-- Exact Euclidean Fourier change of variables on each arithmetic
residue coset, with the full three-dimensional Jacobian. -/
theorem residueAffine4_invFourier (g : V3→ℂ) (hg : Continuous g) (M : ℕ) (hM : 0<M)
    (a : Fin 3→Fin M) (n : Z3) :
    invFourierD (g ∘ residueAffine4 M a) (fun i=>-(n i:ℝ))=
      (((M:ℂ)^3)⁻¹)*
        Complex.exp (2*(Real.pi:ℂ)*Complex.I*
          (((∑ i,((a i:ℕ):ℝ)*(n i:ℝ):ℝ):ℂ)/(M:ℂ)))*
        quarticFourier4 g (fun i=>(n i:ℝ)/(M:ℝ)) := by
  let ξ : V3 := fun i=>(n i:ℝ)/(M:ℝ)
  let E (x : V3) := g x*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))
  let A := Complex.exp (2*(Real.pi:ℂ)*Complex.I*
          (((∑ i,((a i:ℕ):ℝ)*(n i:ℝ):ℝ):ℂ)/(M:ℂ)))
  have hE : Continuous E := by unfold E; fun_prop
  have hm : Measurable (residueAffine4 M a) := (residueAffine4_contDiff M a).continuous.measurable
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  have hMC : (M:ℂ)≠0 := by exact_mod_cast hM.ne'
  have hphase (x : V3) :
      A*E (residueAffine4 M a x)=
      (g ∘ residueAffine4 M a) x*Complex.exp (2*(Real.pi:ℂ)*Complex.I*
        ((∑ i : Fin 3,x i*(-(n i:ℝ)):ℝ):ℂ)) := by
    unfold A E
    have hsum : (∑ i, residueAffine4 M a x i*ξ i) =
        (∑ i, ((a i:ℕ):ℝ)*(n i:ℝ))/(M:ℝ)+(∑ i,x i*(n i:ℝ)) := by
      rw [Finset.sum_div,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      unfold residueAffine4 ξ
      field_simp [hMR.ne'] <;> ring
    rw [Function.comp_apply,hsum]
    rw [←mul_left_comm,←Complex.exp_add]
    congr 2
    push_cast
    simp only [mul_neg,Finset.sum_neg_distrib]
    field_simp [hMC]
    ring
  unfold invFourierD
  simp_rw [←hphase,integral_const_mul]
  have hmap := residueScaleMap4 M hM a
  rw [←integral_map hm.aemeasurable hE.aestronglyMeasurable,hmap,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  change A*(((M:ℝ)^3)⁻¹ • (∫ x,E x))=_
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  unfold quarticFourier4
  rw [mul_left_comm A,←mul_assoc]

/-- The true coset Poisson summation at every modulus and every residue. -/
theorem poissonCoset4 (g : V3→ℂ) (hg : ContDiff ℝ (⊤:ℕ∞) g)
    (R : ℝ) (hR : 0<R) (hSupp : ∀ x : V3,(∃ i,R < |x i|)→g x=0)
    (M : ℕ) (hM : 0<M) (a : Fin 3→Fin M) :
    (∑' n : Z3,g (residueAffine4 M a (fun i=>(n i:ℝ))))=
      (((M:ℂ)^3)⁻¹)*(∑' n : Z3,
        Complex.exp (2*(Real.pi:ℂ)*Complex.I*
          (((∑ i,((a i:ℕ):ℝ)*(n i:ℝ):ℝ):ℂ)/(M:ℂ)))*
        quarticFourier4 g (fun i=>(n i:ℝ)/(M:ℝ))) := by
  let S := R+(M:ℝ)+1
  have hS : 0<S := by dsimp [S]; positivity
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hGs : ContDiff ℝ (⊤:ℕ∞) (g ∘ residueAffine4 M a) := hg.comp (residueAffine4_contDiff M a)
  have hSupp' (x : V3) (hx : ∃ i,S < |x i|) : (g ∘ residueAffine4 M a) x=0 := by
    obtain ⟨i,hi⟩ := hx
    apply hSupp
    refine ⟨i,?_⟩
    have ha : ((a i:ℕ):ℝ)<M := by exact_mod_cast (a i).isLt
    have ha0 : (0:ℝ)≤(a i:ℕ) := by positivity
    have h := abs_sub_abs_le_abs_sub ((M:ℝ)*x i) (-((a i:ℕ):ℝ))
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hM1),abs_neg,abs_of_nonneg ha0,
      sub_neg_eq_add] at h
    have hmul : |x i|≤(M:ℝ)*|x i| := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (abs_nonneg (x i))]
    unfold S at hi
    change R < |((a i:ℕ):ℝ)+(M:ℝ)*x i|
    rw [add_comm]
    linarith
  have hps := poisson_sum_d hS hGs hSupp' (fun _=>0)
  simp only [mul_zero,Finset.sum_const_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    zero_mul,zero_sub,Function.comp_apply] at hps
  simp_rw [←Function.comp_apply (f:=g) (g:=residueAffine4 M a)] at hps
  rw [←tsum_mul_left]
  simpa only [Function.comp_apply,residueAffine4_invFourier g hg.continuous M hM a,mul_assoc] using hps

/-- Euclidean quotient/remainder gives exactly the original integer
coefficient lattice, including negative coefficients. -/
def arithmeticResidueEquiv4 (M : ℕ) (hM : 0<M) : ((Fin 3→Fin M)×Z3)≃Z3 :=
  letI : NeZero M := ⟨hM.ne'⟩
  { toFun := fun p i=>(Int.divModEquiv M).symm (p.2 i,p.1 i)
    invFun := fun t=>(fun i=>((Int.divModEquiv M) (t i)).2,
      fun i=>((Int.divModEquiv M) (t i)).1)
    left_inv := fun p=>by
      apply Prod.ext
      · funext i
        exact congrArg Prod.snd ((Int.divModEquiv M).apply_symm_apply (p.2 i,p.1 i))
      · funext i
        exact congrArg Prod.fst ((Int.divModEquiv M).apply_symm_apply (p.2 i,p.1 i))
    right_inv := fun t=>by funext i; exact (Int.divModEquiv M).symm_apply_apply (t i) }

theorem arithmeticResidueEquiv4_apply (M : ℕ) (hM : 0<M) (p : (Fin 3→Fin M)×Z3) (i : Fin 3) :
    arithmeticResidueEquiv4 M hM p i=(p.2 i)*(M:ℤ)+(p.1 i:ℕ) := rfl

end TruthMines.Results.GL4BeyondEndoscopy
