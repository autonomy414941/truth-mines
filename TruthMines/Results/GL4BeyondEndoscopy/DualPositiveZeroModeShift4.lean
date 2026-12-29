-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PrimaryZeroModeShift4

/-! # The true dual contour shift to the positive abscissa before indentation -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

def dualPoleFactor4 (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  let β := 1-α
  ((p:ℂ)^(((3*(k:ℝ)*β:ℝ):ℂ)*z))*
    (∑ r∈Finset.range 3,(quarticYunGamma r z/quarticYunGamma r (1-z))*
      (∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r (-(1/2:ℂ)+(β:ℂ)*z)))*
    gaussianMellinTilde z

theorem dualPoleFactor4_differentiableAt (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (α : ℝ) (hα : α<1) (z : ℂ) (hz : 0<z.re) :
    DifferentiableAt ℂ (dualPoleFactor4 f p k α) z := by
  let β := 1-α
  have hβ : 0<β := by unfold β; linarith
  have hP : DifferentiableAt ℂ (fun u : ℂ=>(p:ℂ)^(((3*(k:ℝ)*β:ℝ):ℂ)*u)) z :=
    (by fun_prop : DifferentiableAt ℂ (fun u : ℂ=>((3*(k:ℝ)*β:ℝ):ℂ)*u) z).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hΓ (r : ℕ) : DifferentiableAt ℂ (fun u : ℂ=>quarticYunGamma r u/quarticYunGamma r (1-u)) z := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_quarticYunGamma_of_re_pos r hz).mul
      ((differentiable_quarticYunGamma_inv r).differentiableAt.comp z (by fun_prop))
  have hM (r : ℕ) (ε : ℝ) (he : ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ)) :
      DifferentiableAt ℂ (fun u : ℂ=>archDiscMomentBySig4 f ε r (-(1/2:ℂ)+(β:ℂ)*u)) z := by
    have he' : |ε|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
    apply DifferentiableAt.comp z ((archDiscMomentBySig4_differentiableOn f hf ε he' r).differentiableAt ?_) (by fun_prop)
    apply (isOpen_lt continuous_const continuous_re).mem_nhds
    change -(3:ℝ)/4< (-(1/2:ℂ)+(β:ℂ)*z).re
    norm_num [Complex.add_re,Complex.mul_re]
    nlinarith [mul_pos hβ hz]
  have hS : DifferentiableAt ℂ (fun u : ℂ=>∑ r∈Finset.range 3,(quarticYunGamma r u/quarticYunGamma r (1-u))*
       (∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r (-(1/2:ℂ)+(β:ℂ)*u))) z := by
    apply DifferentiableAt.fun_sum
    intro r hr
    apply (hΓ r).mul
    exact DifferentiableAt.fun_sum fun ε he=>hM r ε he
  have hg : DifferentiableAt ℂ gaussianMellinTilde z := by
    unfold gaussianMellinTilde
    exact (differentiableAt_id.pow 2 |>.cexp).div differentiableAt_id (fun h=>by simp [h] at hz)
  exact (hP.mul hS).mul hg

def dualRegularNumerator4 (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  zetaRegularNumerator4 p k z*dualPoleFactor4 f p k α z

theorem dualRegularNumerator4_differentiableOn (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (α : ℝ) (hα : α<1) :
    DifferentiableOn ℂ (dualRegularNumerator4 f p k α) {z : ℂ|0<z.re} := by
  exact (zetaRegularNumerator4_differentiableOn p k hp).mul
    (fun z hz=>(dualPoleFactor4_differentiableAt f hf p k hp α hα z hz).differentiableWithinAt)

theorem dualRegularNumerator4_eq (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ)
    (hne : ∀ q∈intermediateAbscissae4,z≠(q:ℂ)) :
    dualRegularNumerator4 f p k α z=zeroModeIntegrand2 f p k α z*realPoleProduct4 intermediateAbscissae4 z := by
  have h2 := hne (1/2) (by simp [intermediateAbscissae4])
  have h3 := hne (1/3) (by simp [intermediateAbscissae4])
  have h4 := hne (1/4) (by simp [intermediateAbscissae4])
  push_cast at h2 h3 h4
  unfold dualRegularNumerator4 dualPoleFactor4 zeroModeIntegrand2
  rw [zetaRegularNumerator4_eq p k z h2 h3 h4]
  ring

def dualPositiveResidue4 (f : RealGL4→ℂ) (p k : ℕ) (α r : ℝ) : ℂ :=
  if r=1/2 then dualPoleResidue4 f p k 2 α else if r=1/3 then dualPoleResidue4 f p k 3 α
  else dualPoleResidue4 f p k 4 α

theorem dualPositiveResidue4_sum (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) :
    (∑ q∈intermediateAbscissae4,dualPositiveResidue4 f p k α q)=
      dualPoleResidue4 f p k 2 α+dualPoleResidue4 f p k 3 α+dualPoleResidue4 f p k 4 α := by
  unfold intermediateAbscissae4 dualPositiveResidue4
  rw [Finset.sum_insert (by norm_num : (1/2:ℝ)∉({1/3,1/4}:Finset ℝ)),
    Finset.sum_insert (by norm_num : (1/3:ℝ)∉({1/4}:Finset ℝ)),Finset.sum_singleton]
  norm_num
  ring

theorem dualRegularNumerator4_atPole (f : RealGL4→ℂ) (p k : ℕ) (α r : ℝ) (hr : r∈intermediateAbscissae4) :
    dualRegularNumerator4 f p k α r=dualPositiveResidue4 f p k α r*
      realPoleProduct4 (intermediateAbscissae4.erase r) r := by
  simp only [intermediateAbscissae4,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  all_goals
    unfold dualRegularNumerator4 dualPositiveResidue4 dualPoleResidue4 dualPoleFactor4
    first
    | have h := zetaRegularNumerator4_atPole p k 2 (by decide)
      norm_num at h ⊢
      rw [h]
    | have h := zetaRegularNumerator4_atPole p k 3 (by decide)
      norm_num at h ⊢
      rw [h]
    | have h := zetaRegularNumerator4_atPole p k 4 (by decide)
      norm_num at h ⊢
      rw [h]
  all_goals ring

theorem dualPositiveZeroModeShift4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (α x y : ℝ) (hα : α<1)
    (hx₀ : 0<x) (hx : x<1/4) (hy : 1/2<y) :
    Integrable (fun t : ℝ=>zeroModeIntegrand2 f p k α (vertical4 x t)) ∧
    Integrable (fun t : ℝ=>zeroModeIntegrand2 f p k α (vertical4 y t)) ∧
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,zeroModeIntegrand2 f p k α (vertical4 y t))=
      dualPoleResidue4 f p k 2 α+dualPoleResidue4 f p k 3 α+dualPoleResidue4 f p k 4 α+
      ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,zeroModeIntegrand2 f p k α (vertical4 x t)) := by
  let F := zeroModeIntegrand2 f p k α
  let H := dualRegularNumerator4 f p k α
  let U := {z : ℂ|0<z.re}
  have hxy : x≤y := by linarith
  have hP (r : ℝ) (hr : r∈intermediateAbscissae4) : r∈Ioo x y := by
    simp only [intermediateAbscissae4,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with h|h|h <;> rw [h] <;> constructor <;> linarith
  have hStrip : {z : ℂ|z.re∈Icc x y}⊆U := fun z hz=>hx₀.trans_le hz.1
  obtain ⟨C,hC,hB⟩ := exists_zeroModeIntegrand2_stripBound4 f hf p k hp α x y hα hx₀ hxy
  have hHol := dualRegularNumerator4_differentiableOn f hf p k hp α hα
  have he : ∀ z∈U,(∀ r∈intermediateAbscissae4,z≠(r:ℂ))→H z=F z*realPoleProduct4 intermediateAbscissae4 z :=
    fun z _=>dualRegularNumerator4_eq f p k α z
  have hI (v : ℝ) (hv : v∈Icc x y) (hne : ∀ r∈intermediateAbscissae4,v≠r) :
      Integrable (fun t : ℝ=>F (vertical4 v t)) :=
    integrable_of_gaussianTail4 _ (continuous_regularizedVertical4 intermediateAbscissae4 U F H v
      hHol.continuousOn (fun t=>hStrip (by simpa [vertical4] using hv)) hne he) C hC.le (hB v hv)
  have hIx := hI x ⟨le_rfl,hxy⟩ (fun r hr=>(hP r hr).1.ne)
  have hIy := hI y ⟨hxy,le_rfl⟩ (fun r hr=>(hP r hr).2.ne')
  refine ⟨hIx,hIy,?_⟩
  have hs := multiResidueContour4 intermediateAbscissae4 U (isOpen_lt continuous_const continuous_re)
    F H (dualPositiveResidue4 f p k α) x y hxy hStrip hP hHol he
    (dualRegularNumerator4_atPole f p k α) hIx hIy C hC.le hB
  simpa [dualPositiveResidue4_sum,F] using hs

end TruthMines.Results.GL4BeyondEndoscopy
