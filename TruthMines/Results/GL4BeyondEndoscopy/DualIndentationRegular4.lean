-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.DualPositiveZeroModeShift4
public import TruthMines.Results.GL4BeyondEndoscopy.FiniteRectangleResidue4
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Topology.MetricSpace.Thickening
public import TruthMines.Core.Combinatorics.GaussianBinomial
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds

/-! # Analytic regularization of the genuine dual integrand near its central pole -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy
open TruthMines.Core.NumberTheory.Analytic (continuous_zetaMulSubOne differentiable_zetaMulSubOne
  poleFreeLFunction_ne_zero_of_one_le_re zetaMulSubOne zetaMulSubOne_eq_of_ne zetaMulSubOne_one)

open TruthMines.Core.Combinatorics.GaussianBinomial

def dualIndentationDomain4 (α : ℝ) : Set ℂ :=
  {z | -1<z.re ∧ z.re<1/4 ∧ -(3:ℝ)/4< -1/2+(1-α)*z.re ∧
    zetaMulSubOne (1+z)≠0 ∧ zetaMulSubOne (1+2*z)≠0 ∧ zetaMulSubOne (1+3*z)≠0}

theorem dualIndentationDomain4_open (α : ℝ) : IsOpen (dualIndentationDomain4 α) := by
  unfold dualIndentationDomain4
  exact (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_re))).inter
      ((isOpen_ne_fun (continuous_zetaMulSubOne.comp (by fun_prop)) continuous_const).inter
        ((isOpen_ne_fun (continuous_zetaMulSubOne.comp (by fun_prop)) continuous_const).inter
          (isOpen_ne_fun (continuous_zetaMulSubOne.comp (by fun_prop)) continuous_const)))))

/-- For every fixed height and positive abscissa less than 1/4,
the actual zeta denominators stay nonzero on a rectangle extending a
positive distance left of zero. No zero-free strip of constant width
at arbitrarily large height is assumed. -/
theorem exists_dualIndentationWidth4 (α η T : ℝ) (hα : α<1) (hη : 0<η) (hη₁ : η<1/4) (hT : 0<T) :
    ∃ emax : ℝ,0<emax ∧ ∀ e : ℝ,0<e→e<emax→
      (Icc (-e) η ×ℂ Icc (-T) T)⊆dualIndentationDomain4 α := by
  let K := Icc 0 η ×ℂ Icc (-T) T
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K⊆dualIndentationDomain4 α := by
    intro z hz
    have hr : 0≤z.re ∧ z.re≤η := hz.1
    have hβ : 0<1-α := by linarith
    refine ⟨by linarith,by linarith,by nlinarith [mul_nonneg hβ.le hr.1],?_,?_,?_⟩
    all_goals apply poleFreeLFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1); simp [Complex.add_re,Complex.mul_re]; linarith
  obtain ⟨δ,hδ,hSub⟩ := hK.exists_cthickening_subset_open (dualIndentationDomain4_open α) hKU
  refine ⟨δ,hδ,fun e he heδ z hz=>hSub ?_⟩
  let w := vertical4 (max 0 z.re) z.im
  have hw : w∈K := by
    change w.re∈Icc 0 η ∧ w.im∈Icc (-T) T
    simp only [w,vertical4,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,sub_zero,add_zero,zero_add]
    exact ⟨⟨le_max_left _ _,max_le hη.le hz.1.2⟩,hz.2⟩
  apply Metric.mem_cthickening_of_dist_le z w δ K hw
  have heq : z-w=((z.re-max 0 z.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp [w,vertical4]
  rw [dist_eq_norm,heq,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 0 z.re with h|h
  · rw [max_eq_right h,sub_self,abs_zero]; exact hδ.le
  · rw [max_eq_left h,sub_zero,abs_of_nonpos h]
    exact (neg_le.mpr hz.1.1).trans heδ.le

def dualCentralFactor4 (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  let β := 1-α
  (p:ℂ)^(((3*(k:ℝ)*β:ℝ):ℂ)*z)*
    (∑ r∈Finset.range 3,(zeroFreqRegZero4 p k z*gammaRatioRegZero4 r z)*
      (∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r (-(1/2:ℂ)+(β:ℂ)*z)))

theorem dualCentralFactor4_differentiableOn (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (α : ℝ) :
    DifferentiableOn ℂ (dualCentralFactor4 f p k α) (dualIndentationDomain4 α) := by
  intro z hz
  have hz' : -1<z.re ∧ z.re<1/4 ∧ -(3:ℝ)/4< -1/2+(1-α)*z.re ∧
      zetaMulSubOne (1+z)≠0 ∧ zetaMulSubOne (1+2*z)≠0 ∧ zetaMulSubOne (1+3*z)≠0 := hz
  let β := 1-α
  have hZ (j : ℕ) (hj : j∈Finset.Icc 2 4) : DifferentiableAt ℂ (fun u : ℂ=>riemannZeta ((j:ℂ)*u)) z := by
    have hj' := Finset.mem_Icc.mp hj
    have hjR : (j:ℝ)≤4 := by exact_mod_cast hj'.2
    have hn : ((j:ℂ)*z)≠1 := by
      intro h
      have hh := congrArg Complex.re h
      simp [Complex.mul_re] at hh
      have hj0 : 0≤(j:ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hz'.2.1.le hj0]
    exact (differentiableAt_riemannZeta hn).comp z (by fun_prop)
  have hden (j : ℕ) : DifferentiableAt ℂ (fun u : ℂ=>zetaMulSubOne (1+(j:ℂ)*u)) z :=
    differentiable_zetaMulSubOne.differentiableAt.comp z (by fun_prop)
  have hQ : DifferentiableAt ℂ (fun u : ℂ=>qBinom k 3 ((p:ℂ)^(-u))) z := by
    simp_rw [←eval_qBinomPoly]
    apply (qBinomPoly ℂ k 3).differentiable.differentiableAt.comp z
    exact differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have h2 := hZ 2 (by decide)
  have h3 := hZ 3 (by decide)
  have h4 := hZ 4 (by decide)
  have hd1 := hden 1
  have hd2 := hden 2
  have hd3 := hden 3
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul] at h2 h3 h4 hd1 hd2 hd3
  have hReg : DifferentiableAt ℂ (zeroFreqRegZero4 p k) z :=
    (((h2.mul h3).mul h4).div ((hd1.mul hd2).mul hd3)
      (mul_ne_zero (mul_ne_zero hz'.2.2.2.1 hz'.2.2.2.2.1) hz'.2.2.2.2.2)).const_mul 6 |>.mul hQ
  have hΓ (r : ℕ) : DifferentiableAt ℂ (gammaRatioRegZero4 r) z := by
    have h₁ : DifferentiableAt ℂ gammaScaledAtZero4 z := by
      unfold gammaScaledAtZero4
      exact ((differentiableAt_Gammaℝ_of_re_pos (s:=z+2) (by simp [Complex.add_re]; linarith)).comp z
        (by fun_prop : DifferentiableAt ℂ (fun u : ℂ=>u+2) z)).const_mul _
    have h₂ : DifferentiableAt ℂ (fun u : ℂ=>Complex.Gammaℝ (u+1)) z :=
      (differentiableAt_Gammaℝ_of_re_pos (s:=z+1) (by simp [Complex.add_re]; linarith)).comp z (differentiableAt_id.add (differentiableAt_const (1:ℂ)))
    have h₃ : DifferentiableAt ℂ (fun u : ℂ=>(quarticYunGamma r (1-u))⁻¹) z :=
      (differentiable_quarticYunGamma_inv r).differentiableAt.comp z (by fun_prop : DifferentiableAt ℂ (fun u : ℂ=>1-u) z)
    unfold gammaRatioRegZero4
    simp only [div_eq_mul_inv]
    exact (((h₁.pow _).mul (differentiableAt_id.pow _)).mul (h₂.pow _)).mul h₃
  have hM (r : ℕ) (ε : ℝ) (he : ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ)) :
      DifferentiableAt ℂ (fun u : ℂ=>archDiscMomentBySig4 f ε r (-(1/2:ℂ)+(β:ℂ)*u)) z := by
    have he' : |ε|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
    apply DifferentiableAt.comp z ((archDiscMomentBySig4_differentiableOn f hf ε he' r).differentiableAt ?_) (by fun_prop)
    apply (isOpen_lt continuous_const continuous_re).mem_nhds
    change -(3:ℝ)/4< (-(1/2:ℂ)+(β:ℂ)*z).re
    norm_num [Complex.add_re,Complex.mul_re,β]
    linarith [hz'.2.2.1]
  have hP : DifferentiableAt ℂ (fun z : ℂ=>(p:ℂ)^(((3*(k:ℝ)*β:ℝ):ℂ)*z)) z :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ=>((3*(k:ℝ)*β:ℝ):ℂ)*z) z).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  apply (hP.mul _).differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro r hr
  exact ((hReg.mul (hΓ r)).mul (DifferentiableAt.fun_sum fun ε he=>hM r ε he))

theorem dualCentralFactor4_eq (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ)
    (hz : z∈dualIndentationDomain4 α) (hne : z≠0) :
    zeroModeIntegrand2 f p k α z=dualCentralFactor4 f p k α z*gaussianMellinTilde z := by
  have h (r : ℕ) (hr : r∈Finset.range 3) :=
    zeroFrequencyDual_regularZero4 p k r (by have := Finset.mem_range.mp hr; omega) z hne hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2
  let P := (p:ℂ)^(((3*(k:ℝ)*(1-α):ℝ):ℂ)*z)
  let M (r : ℕ) := ∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r (-(1/2:ℂ)+((1-α:ℝ):ℂ)*z)
  let S := ∑ r∈Finset.range 3,(quarticYunGamma r z/quarticYunGamma r (1-z))*M r
  let Z := zeroFreqZetaSeries4 p k z
  let T := ∑ r∈Finset.range 3,(zeroFreqRegZero4 p k z*gammaRatioRegZero4 r z)*M r
  have hS : Z*S=T := by
    unfold S T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [←mul_assoc,show Z=zeroFreqZetaSeries4 p k z from rfl,h r hr]
  change Z*P*S*gaussianMellinTilde z=P*T*gaussianMellinTilde z
  rw [←hS]
  ring

theorem dualCentralFactor4_zero (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (α : ℝ) :
    dualCentralFactor4 f p k α 0= -((1:ℂ)/4)*globalPrincipalSeriesTrace4 p hp k f := by
  unfold dualCentralFactor4
  simp only [mul_zero,Complex.cpow_zero,one_mul,add_zero]
  simp_rw [zeroFrequencyDual_regValue4]
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl]
    simpa [neg_div] using zeroDualCentralTrace4 p k hp f hf
  · intro r hr hn
    rw [ite_eq_right hn,zero_mul]
  · norm_num

end TruthMines.Results.GL4BeyondEndoscopy
