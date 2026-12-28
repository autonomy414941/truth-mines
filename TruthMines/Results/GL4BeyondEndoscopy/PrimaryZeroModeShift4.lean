-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeContourGrowth4
public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModePoleProducts4
public import TruthMines.Results.GL4BeyondEndoscopy.MultiResidueContour4

/-! # Exact primary zero-mode shift and all four principal residues -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

def primaryPoles4 : Finset ℝ := {0,-1/2,-2/3,-3/4}

def primaryPoleDomain4 (α : ℝ) : Set ℂ :=
  {z | -1<z.re ∧ -(3:ℝ)/4<α*z.re}

def primaryRegularNumerator4 (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  zetaRegularNumerator4 p k (1+z)*
    ((p:ℂ)^((((3:ℝ)/2*(k:ℝ):ℝ):ℂ)+((3*(k:ℝ)*α:ℝ):ℂ)*z))*
    archDiscMomentTotal4 f ((α:ℂ)*z)*Complex.exp (z^2)

theorem primaryPoleDomain4_open (α : ℝ) : IsOpen (primaryPoleDomain4 α) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_re))

theorem primaryRegularNumerator4_differentiableOn (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (α : ℝ) :
    DifferentiableOn ℂ (primaryRegularNumerator4 f p k α) (primaryPoleDomain4 α) := by
  intro z hz
  have hz' : -1<z.re ∧ -(3:ℝ)/4<α*z.re := hz
  have hZ : DifferentiableAt ℂ (fun z : ℂ=>zetaRegularNumerator4 p k (1+z)) z := by
    apply DifferentiableAt.comp z ((zetaRegularNumerator4_differentiableOn p k hp).differentiableAt ?_) (by fun_prop)
    exact isOpen_lt continuous_const continuous_re |>.mem_nhds (by simp [Complex.add_re]; linarith)
  have hM : DifferentiableAt ℂ (fun z : ℂ=>archDiscMomentTotal4 f ((α:ℂ)*z)) z := by
    apply DifferentiableAt.comp z
      ((archDiscMomentTotal4_differentiableOn f hf).differentiableAt ?_) (by fun_prop)
    exact isOpen_lt continuous_const continuous_re |>.mem_nhds (by simpa [Complex.mul_re] using hz'.2)
  have hP : DifferentiableAt ℂ (fun z : ℂ=>(p:ℂ)^((((3:ℝ)/2*(k:ℝ):ℝ):ℂ)+((3*(k:ℝ)*α:ℝ):ℂ)*z)) z :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ=>(((3:ℝ)/2*(k:ℝ):ℝ):ℂ)+((3*(k:ℝ)*α:ℝ):ℂ)*z) z).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  exact (((hZ.mul hP).mul hM).mul (differentiableAt_id.pow 2 |>.cexp)).differentiableWithinAt

theorem primaryPoleProduct4_eq (z : ℂ) :
    realPoleProduct4 primaryPoles4 z=z*realPoleProduct4 intermediateAbscissae4 (1+z) := by
  rw [intermediateAbscissae4_prod,realPoleProduct4,primaryPoles4]
  rw [Finset.prod_insert (by norm_num : (0:ℝ)∉({-1/2,-2/3,-3/4}:Finset ℝ)),
    Finset.prod_insert (by norm_num : (-1/2:ℝ)∉({-2/3,-3/4}:Finset ℝ)),
    Finset.prod_insert (by norm_num : (-2/3:ℝ)∉({-3/4}:Finset ℝ)),Finset.prod_singleton]
  push_cast
  ring

theorem primaryRegularNumerator4_eq (f : RealGL4→ℂ) (p k : ℕ) (α : ℝ) (z : ℂ)
    (hne : ∀ q∈primaryPoles4,z≠(q:ℂ)) :
    primaryRegularNumerator4 f p k α z=zeroModeIntegrand1 f p k α z*realPoleProduct4 primaryPoles4 z := by
  have h0 := hne 0 (by simp [primaryPoles4])
  have h2 := hne (-1/2) (by simp [primaryPoles4])
  have h3 := hne (-2/3) (by simp [primaryPoles4])
  have h4 := hne (-3/4) (by simp [primaryPoles4])
  simp only [Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one] at h0 h2 h3 h4
  have h₂ : 1+z≠1/2 := fun h=>h2 (by linear_combination h)
  have h₃ : 1+z≠1/3 := fun h=>h3 (by linear_combination h)
  have h₄ : 1+z≠1/4 := fun h=>h4 (by linear_combination h)
  unfold primaryRegularNumerator4 zeroModeIntegrand1 gaussianMellinTilde
  rw [zetaRegularNumerator4_eq p k _ h₂ h₃ h₄,primaryPoleProduct4_eq]
  field_simp [h0]

def primaryResidue4 (f : RealGL4→ℂ) (p : ℕ) (hp : p.Prime) (k : ℕ) (α q : ℝ) : ℂ :=
  if q=0 then globalTrivialTrace4 p hp k f
  else if q= -1/2 then primaryPoleResidue4 f p k 2 α
  else if q= -2/3 then primaryPoleResidue4 f p k 3 α
  else primaryPoleResidue4 f p k 4 α

theorem primaryResidue4_sum (f : RealGL4→ℂ) (p : ℕ) (hp : p.Prime) (k : ℕ) (α : ℝ) :
    (∑ q∈primaryPoles4,primaryResidue4 f p hp k α q)=globalTrivialTrace4 p hp k f+
      primaryPoleResidue4 f p k 2 α+primaryPoleResidue4 f p k 3 α+primaryPoleResidue4 f p k 4 α := by
  unfold primaryPoles4 primaryResidue4
  rw [Finset.sum_insert (by norm_num : (0:ℝ)∉({-1/2,-2/3,-3/4}:Finset ℝ)),
    Finset.sum_insert (by norm_num : (-1/2:ℝ)∉({-2/3,-3/4}:Finset ℝ)),
    Finset.sum_insert (by norm_num : (-2/3:ℝ)∉({-3/4}:Finset ℝ)),Finset.sum_singleton]
  norm_num
  ring

private theorem primaryPoleErase4 (q r : ℝ) (hq : q∈primaryPoles4) (hr : r∈intermediateAbscissae4)
    (hqr : r=1+q) (z : ℂ) :
    realPoleProduct4 (primaryPoles4.erase q) z=z*realPoleProduct4 (intermediateAbscissae4.erase r) (1+z) := by
  have h : (fun z : ℂ=>realPoleProduct4 (primaryPoles4.erase q) z)=
      (fun z : ℂ=>z*realPoleProduct4 (intermediateAbscissae4.erase r) (1+z)) := by
    apply Continuous.ext_on (dense_compl_singleton (q:ℂ))
    · unfold realPoleProduct4; fun_prop
    · unfold realPoleProduct4; fun_prop
    intro z hz
    have hn : z≠(q:ℂ) := hz
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    have h₁ : (z-(q:ℂ))*realPoleProduct4 (primaryPoles4.erase q) z=realPoleProduct4 primaryPoles4 z :=
      Finset.mul_prod_erase primaryPoles4 (fun u : ℝ=>z-(u:ℂ)) hq
    have h₂ : (1+z-(r:ℂ))*realPoleProduct4 (intermediateAbscissae4.erase r) (1+z)=realPoleProduct4 intermediateAbscissae4 (1+z) :=
      Finset.mul_prod_erase intermediateAbscissae4 (fun u : ℝ=>1+z-(u:ℂ)) hr
    rw [h₁,primaryPoleProduct4_eq,←h₂,hqr]
    push_cast
    ring
  exact congrFun h z

theorem primaryRegularNumerator4_atPole (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (α q : ℝ) (hq : q∈primaryPoles4) :
    primaryRegularNumerator4 f p k α q=primaryResidue4 f p hp k α q*
      realPoleProduct4 (primaryPoles4.erase q) q := by
  simp only [primaryPoles4,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with hq|hq|hq|hq
  · subst q
    unfold primaryRegularNumerator4 primaryResidue4
    simp only [Complex.ofReal_zero,add_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0),Complex.exp_zero,mul_one,ite_true]
    rw [zetaRegularNumerator4_eq p k 1 (by norm_num) (by norm_num) (by norm_num),
      ←zeroPrimaryCentralTrace4 p k hp f hf]
    have he : realPoleProduct4 (primaryPoles4.erase 0) 0=realPoleProduct4 intermediateAbscissae4 1 := by
      rw [intermediateAbscissae4_prod,show primaryPoles4.erase 0={-1/2,-2/3,-3/4} from by unfold primaryPoles4; norm_num]
      unfold realPoleProduct4
      rw [Finset.prod_insert (by norm_num : (-1/2:ℝ)∉({-2/3,-3/4}:Finset ℝ)),Finset.prod_insert (by norm_num : (-2/3:ℝ)∉({-3/4}:Finset ℝ)),Finset.prod_singleton]
      push_cast
      ring
    rw [he]
    ring
  · subst q
    have hE := primaryPoleErase4 (-1/2) (1/2) (by simp [primaryPoles4])
      (by simp [intermediateAbscissae4]) (by ring) ((-1/2:ℝ):ℂ)
    have h := zetaRegularNumerator4_atPole p k 2 (by decide)
    unfold primaryRegularNumerator4 primaryResidue4 primaryPoleResidue4 gaussianMellinTilde
    norm_num at hE h ⊢
    rw [h,hE]
    ring
  · subst q
    have hE := primaryPoleErase4 (-2/3) (1/3) (by simp [primaryPoles4])
      (by simp [intermediateAbscissae4]) (by ring) ((-2/3:ℝ):ℂ)
    have h := zetaRegularNumerator4_atPole p k 3 (by decide)
    unfold primaryRegularNumerator4 primaryResidue4 primaryPoleResidue4 gaussianMellinTilde
    norm_num at hE h ⊢
    rw [h,hE]
    ring
  · subst q
    have hE := primaryPoleErase4 (-3/4) (1/4) (by simp [primaryPoles4])
      (by simp [intermediateAbscissae4]) (by ring) ((-3/4:ℝ):ℂ)
    have h := zetaRegularNumerator4_atPole p k 4 (by decide)
    unfold primaryRegularNumerator4 primaryResidue4 primaryPoleResidue4 gaussianMellinTilde
    norm_num at hE h ⊢
    rw [h,hE]
    ring

/-- Vertical lines through nonpole abscissae of a holomorphically
regularized function are continuous. -/
theorem continuous_regularizedVertical4 (P : Finset ℝ) (U : Set ℂ) (F H : ℂ→ℂ) (x : ℝ)
    (hH : ContinuousOn H U) (hU : ∀ t : ℝ,vertical4 x t∈U)
    (hP : ∀ q∈P,x≠q)
    (he : ∀ z∈U,(∀ q∈P,z≠(q:ℂ))→H z=F z*realPoleProduct4 P z) :
    Continuous (fun t : ℝ=>F (vertical4 x t)) := by
  have hn (t : ℝ) : ∀ q∈P,vertical4 x t≠(q:ℂ) :=
    fun q hq h=>hP q hq (by simpa [vertical4] using congrArg Complex.re h)
  have hEq : (fun t : ℝ=>F (vertical4 x t))=(fun t : ℝ=> H (vertical4 x t)/realPoleProduct4 P (vertical4 x t)) := by
    funext t
    rw [he _ (hU t) (hn t),mul_div_cancel_right₀ _ (realPoleProduct4_ne_zero _ _ (hn t))]
  rw [hEq]
  apply Continuous.div (hH.comp_continuous (continuous_vertical4 x) hU)
  · unfold realPoleProduct4; fun_prop
  · exact fun t=>realPoleProduct4_ne_zero _ _ (hn t)

/-- The actual primary Mellin integral on every positive abscissa equals
the shifted integral plus the four exact arithmetic/spectral residues. -/
theorem primaryZeroModeShift4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (α x y : ℝ) (hα : 0<α) (_hα₁ : α<1)
    (hx₀ : max (-1:ℝ) (-(3:ℝ)/(4*α))<x) (hx : x< -(3:ℝ)/4) (hy : 0<y) :
    Integrable (fun t : ℝ=>zeroModeIntegrand1 f p k α (vertical4 x t)) ∧
    Integrable (fun t : ℝ=>zeroModeIntegrand1 f p k α (vertical4 y t)) ∧
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,zeroModeIntegrand1 f p k α (vertical4 y t))=
      globalTrivialTrace4 p hp k f+primaryPoleResidue4 f p k 2 α+
      primaryPoleResidue4 f p k 3 α+primaryPoleResidue4 f p k 4 α+
      shiftedContourQ1 f p k α x := by
  let F := zeroModeIntegrand1 f p k α
  let H := primaryRegularNumerator4 f p k α
  let U := primaryPoleDomain4 α
  have hx₁ : -1<x := (le_max_left _ _).trans_lt hx₀
  have hx₂ : -(3:ℝ)/4<α*x := by
    have h := (div_lt_iff₀ (by positivity : 0<4*α)).mp ((le_max_right (-1:ℝ) (-(3:ℝ)/(4*α))).trans_lt hx₀)
    nlinarith
  have hxy : x≤y := by linarith
  have hP (q : ℝ) (hq : q∈primaryPoles4) : q∈Ioo x y := by
    simp only [primaryPoles4,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with h|h|h|h <;> rw [h] <;> constructor <;> linarith
  have hStrip : {z : ℂ|z.re∈Icc x y}⊆U := by
    intro z hz
    change -1<z.re ∧ -(3:ℝ)/4<α*z.re
    exact ⟨hx₁.trans_le hz.1,hx₂.trans_le (mul_le_mul_of_nonneg_left hz.1 hα.le)⟩
  obtain ⟨C,hC,hB⟩ := exists_zeroModeIntegrand1_stripBound4 f hf p k hp α x y hα hx₁ hx₂ hxy
  have hHol := primaryRegularNumerator4_differentiableOn f hf p k hp α
  have he : ∀ z∈U,(∀ q∈primaryPoles4,z≠(q:ℂ))→H z=F z*realPoleProduct4 primaryPoles4 z :=
    fun z _=>primaryRegularNumerator4_eq f p k α z
  have hI (v : ℝ) (hv : v∈Icc x y) (hne : ∀ q∈primaryPoles4,v≠q) :
      Integrable (fun t : ℝ=>F (vertical4 v t)) :=
    integrable_of_gaussianTail4 _ (continuous_regularizedVertical4 primaryPoles4 U F H v
      hHol.continuousOn (fun t=>hStrip (by simpa [vertical4] using hv)) hne he) C hC.le (hB v hv)
  have hIx := hI x ⟨le_rfl,hxy⟩ (fun q hq=>(hP q hq).1.ne)
  have hIy := hI y ⟨hxy,le_rfl⟩ (fun q hq=>(hP q hq).2.ne')
  refine ⟨hIx,hIy,?_⟩
  have hs := multiResidueContour4 primaryPoles4 U (primaryPoleDomain4_open α)
    F H (primaryResidue4 f p hp k α) x y hxy hStrip hP hHol he
    (primaryRegularNumerator4_atPole f hf p hp k α) hIx hIy C hC.le hB
  rw [primaryResidue4_sum] at hs
  simpa [F,shiftedContourQ1,vertical4,mul_comm Complex.I] using hs

end TruthMines.Results.GL4BeyondEndoscopy
