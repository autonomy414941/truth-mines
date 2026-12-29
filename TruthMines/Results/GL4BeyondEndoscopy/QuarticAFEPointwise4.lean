-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEWeights4
public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceDeterminantSlice4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticEllipticTraceSupport4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalWeylTrace4
public import TruthMines.Results.GL4BeyondEndoscopy.CoefficientPeriodicity4

/-! # Absolute convergence of the native smoothed AFE and its arithmetic samples -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem quarticRealSignatureR2_le4 (b : Fin 3→ℝ) (c : ℝ) :
    quarticRealSignatureR2 b c ≤ 2 := by unfold quarticRealSignatureR2; split_ifs <;> decide

theorem continuous_quarticDiscriminant4 (c : ℝ) :
    Continuous (fun b : Fin 3→ℝ=>quarticDiscPoly b c) := by unfold quarticDiscPoly; fun_prop

theorem measurable_quarticRealSignature4 (c : ℝ) (hc : c≠0) :
    Measurable (fun b : Fin 3→ℝ=>quarticRealSignatureR2 b c) := by
  unfold quarticRealSignatureR2
  apply measurable_const.ite (measurableSet_splitQuarticPoint4 c hc)
  apply measurable_const.ite _ measurable_const
  exact (continuous_quarticDiscriminant4 c).measurable measurableSet_Iio

theorem measurable_smoothedAFEKernel4 (f : RealGL4→ℂ) (hf : Measurable f)
    (p k m : ℕ) (hp : p.Prime) (ε : ℤ) (he : ε≠0) (α : ℝ) :
    Measurable (smoothedAFEKernel4 f p k m ε α) := by
  let c : ℝ := (ε:ℝ)*(p:ℝ)^k
  let D (x : Fin 3→ℝ) := |quarticDiscPoly x c|
  let b := rescaleQuarticCoeff4 p k
  let R (x : Fin 3→ℝ) := quarticRealSignatureR2 (b x) (ε:ℝ)
  have hD : Measurable D := (continuous_quarticDiscriminant4 c).abs.measurable
  have hb := measurable_rescaleQuarticCoeff4 p k hp
  have hR : Measurable R := (measurable_quarticRealSignature4 (ε:ℝ) (by exact_mod_cast he)).comp hb
  have ht : Measurable (fun x=>dualArchKernel4 (R x) ((m:ℝ)/D x^(1-α))) := by
    let y (x : Fin 3→ℝ) := (m:ℝ)/D x^(1-α)
    have hy : Measurable y := measurable_const.div (hD.pow_const _)
    have h : (fun x=>dualArchKernel4 (R x) (y x)) = fun x=>if R x=0 then dualArchKernel4 0 (y x)
        else if R x=1 then dualArchKernel4 1 (y x) else dualArchKernel4 2 (y x) := by
      funext x
      have hr := quarticRealSignatureR2_le4 (b x) (ε:ℝ)
      change R x≤2 at hr
      split_ifs with h0 h1
      · rw [h0]
      · rw [h1]
      · rw [show R x=2 by omega]
    rw [h]
    exact ((measurable_dualArchKernel4 0 (by decide)).comp hy).ite
      (hR (measurableSet_singleton 0))
      (((measurable_dualArchKernel4 1 (by decide)).comp hy).ite
        (hR (measurableSet_singleton 1)) ((measurable_dualArchKernel4 2 (by decide)).comp hy))
  have hθ := (normalizedOrbital_measurable4 f hf (ε:ℝ) (by exact_mod_cast he)).comp hb
  have hG : Measurable (fun x=>(gaussianCutoffF ((m:ℝ)/D x^α):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_gaussianCutoffF4.comp (measurable_const.div (hD.pow_const _)))
  have hQ : Measurable (fun x=>((m:ℝ)/Real.sqrt (D x):ℝ)) :=
    measurable_const.div (Real.continuous_sqrt.measurable.comp hD)
  unfold smoothedAFEKernel4
  exact measurable_const.ite (hD (measurableSet_singleton 0))
    (hθ.mul (hG.add ((Complex.continuous_ofReal.measurable.comp hQ).mul ht)))

/-- Uniform bound on the full native kernel, retaining the true orbital
factor; compact support supplies a single bounded discriminant range. -/
theorem smoothedAFEKernel4_norm_decay (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1)
    (α : ℝ) (hα : 0<α) (hα' : α<1) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ x : Fin 3→ℝ,
      ‖smoothedAFEKernel4 f p k m ε α x‖ ≤
        (C*(m:ℝ)^(-(N:ℝ)))*‖archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k x)‖ := by
  obtain ⟨K,hK,hzero⟩ := normalizedOrbital_compactCoefficients4 f hf (ε:ℝ) he
  obtain ⟨B,hB⟩ := hK.bddAbove_image ((continuous_quarticDiscriminant4 (ε:ℝ)).abs.continuousOn)
  let r := (p:ℝ)^(-(k:ℝ)/4)
  have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  let B' := max 1 (B/r^12)
  obtain ⟨C,hC,hbound⟩ := quarticAFEWeight4_uniform_decay B' α (le_max_left _ _) hα hα' N
  refine ⟨C,hC,fun m hm x=>?_⟩
  let b := rescaleQuarticCoeff4 p k x
  let c : ℝ := (ε:ℝ)*(p:ℝ)^k
  let D := |quarticDiscPoly x c|
  change ‖(if D=0 then (0:ℂ) else archNormalizedOrbital4 f (ε:ℝ) b*
      quarticAFEWeight4 (quarticRealSignatureR2 b (ε:ℝ)) (m:ℝ) D α)‖≤_
  by_cases hb : b∈K
  · by_cases hD : D=0
    · rw [ite_eq_left hD,norm_zero]
      positivity
    have hpos : 0<D := abs_pos.mpr (abs_ne_zero.mp hD)
    have hdisc : |quarticDiscPoly b (ε:ℝ)| = r^12*D := by
      rw [show b=rescaleQuarticCoeff4 p k x from rfl,rescaleQuarticCoeff4_eq_dilation p k hp,
        ←quarticRootDilation4_det p k hp (ε:ℝ),quarticDiscPoly_dilate4,abs_mul,abs_of_pos (pow_pos hr _)]
    have hDB : D≤B' := by
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (pow_pos hr _)).mpr
      rw [mul_comm,←hdisc]
      exact hB ⟨b,hb,rfl⟩
    have hwt := hbound (quarticRealSignatureR2 b (ε:ℝ)) (m:ℝ) D
      (quarticRealSignatureR2_le4 _ _) (by exact_mod_cast hm) hpos hDB
    rw [ite_eq_right hD,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
  · have hθ : archNormalizedOrbital4 f (ε:ℝ) b=0 := hzero b hb
    by_cases hD : D=0 <;> simp [hD,hθ,show rescaleQuarticCoeff4 p k x=b from rfl]

/-- Integrability of every genuine Fourier integral appearing in the
statement, including at every real scaled frequency. -/
theorem smoothedAFEKernel_fourier_integrable4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k m : ℕ) (hp : p.Prime) (hm : 0<m) (ε : ℤ) (he : |(ε:ℝ)|=1)
    (α : ℝ) (hα : 0<α) (hα' : α<1) (ξ : Fin 3→ℝ) :
    Integrable (fun x : Fin 3→ℝ => smoothedAFEKernel4 f p k m ε α x *
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i : Fin 3,x i*ξ i:ℝ):ℂ))) volume := by
  have he' : ε≠0 := by intro h; rw [h,Int.cast_zero,abs_zero] at he; norm_num at he
  have hF := measurable_smoothedAFEKernel4 f (admissibleArchTest4_continuous f hf).measurable p k m hp ε he' α
  have hE : Continuous (fun x : Fin 3→ℝ => Complex.exp (-2*(Real.pi:ℂ)*Complex.I*
      ((∑ i : Fin 3,x i*ξ i:ℝ):ℂ))) := by fun_prop
  obtain ⟨C,hC,hbound⟩ := smoothedAFEKernel4_norm_decay f hf p k hp ε he α hα hα' 0
  let G (x : Fin 3→ℝ) := archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k x)
  have hG : Integrable G := normalizedOrbital_rescale_integrable4 f hf (ε:ℝ) he p k hp
  apply (hG.norm.const_mul (C*(m:ℝ)^(-(0:ℝ)))).mono' (hF.mul hE.measurable).aestronglyMeasurable
  filter_upwards with x
  change ‖smoothedAFEKernel4 f p k m ε α x*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i : Fin 3,x i*ξ i:ℝ):ℂ))‖≤_
  rw [norm_mul,Complex.norm_exp]
  have him : (-2*(Real.pi:ℂ)*Complex.I*((∑ i : Fin 3,x i*ξ i:ℝ):ℂ)).re=0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [him,Real.exp_zero,mul_one]
  simpa only [Nat.cast_zero,G] using hbound m hm x

private theorem summable_nonneg_product4 {ι κ : Type*} (u : ι→ℝ) (v : κ→ℝ)
    (hu0 : ∀ i,0≤u i) (hv0 : ∀ j,0≤v j) (hu : Summable u) (hv : Summable v) :
    Summable (fun x : ι×κ=>u x.1*v x.2) := by
  rw [summable_prod_of_nonneg (fun x=>mul_nonneg (hu0 x.1) (hv0 x.2))]
  refine ⟨fun i=>hv.mul_left (u i),?_⟩
  simp_rw [tsum_mul_left]
  exact hu.mul_right _

/-- Entire arithmetic AFE lattice sum is absolutely summable, before
restricting to the reducible or irreducible coefficient locus. -/
theorem smoothedAFEKernel_lattice_summable4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1)
    (α : ℝ) (hα : 0<α) (hα' : α<1) :
    Summable (fun ma : ℕ×(Fin 3→ℤ) =>
      ((quarticReducedCoeffZ ma.2 (ε*(p:ℤ)^k) (ma.1+1):ℂ)/((ma.1+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (ma.1+1) ε α (fun i=>(ma.2 i:ℝ))) := by
  let G (a : Fin 3→ℤ) := archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i=>(a i:ℝ)))
  obtain ⟨K,hK,hzero⟩ := normalizedOrbital_compactCoefficients4 f hf (ε:ℝ) he
  have hfG : Function.HasFiniteSupport G := (finite_rescaledIntegerSample4 p k hp K hK).subset (by
    intro a ha
    change G a≠0 at ha
    by_contra! hn
    exact ha (hzero _ hn))
  have hG : Summable (fun a=>‖G a‖) := (summable_of_hasFiniteSupport hfG).norm
  obtain ⟨C,hC,hbound⟩ := smoothedAFEKernel4_norm_decay f hf p k hp ε he α hα hα' 18
  let U (m : ℕ) := C*(((m+1:ℕ):ℝ)^2)⁻¹
  have hU : ∀ m,0≤U m := fun _=>by dsimp [U]; positivity
  have hUS : Summable U := ((summable_nat_add_iff 1).mpr
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))).mul_left C
  have hS : Summable (fun ma : ℕ×(Fin 3→ℤ)=>U ma.1*‖G ma.2‖) :=
    summable_nonneg_product4 U (fun a=>‖G a‖) hU (fun _=>norm_nonneg _) hUS hG
  let F (ma : ℕ×(Fin 3→ℤ)) := ((quarticReducedCoeffZ ma.2 (ε*(p:ℤ)^k) (ma.1+1):ℂ)/((ma.1+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (ma.1+1) ε α (fun i=>(ma.2 i:ℝ))
  change Summable F
  refine Summable.of_norm_bounded (f := F) hS ?_
  intro ma
  let M := ma.1+1
  have hM : 0<M := Nat.succ_pos _
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hCnorm := quarticReducedCoeffZ_norm_le_pow ma.2 (ε*(p:ℤ)^k) hM
  have hKnorm := hbound M hM (fun i=>(ma.2 i:ℝ))
  change ‖((quarticReducedCoeffZ ma.2 (ε*(p:ℤ)^k) M:ℂ)/(M:ℂ))*
      smoothedAFEKernel4 f p k M ε α (fun i=>(ma.2 i:ℝ))‖≤_
  rw [norm_mul,norm_div,Complex.norm_natCast]
  calc
    _ ≤ ((M:ℝ)^17/(M:ℝ))*((C*(M:ℝ)^(-(18:ℝ)))*‖G ma.2‖) :=
      mul_le_mul (div_le_div_of_nonneg_right hCnorm hM0.le) hKnorm (norm_nonneg _) (by positivity)
    _ = U ma.1*‖G ma.2‖ := by
      unfold U
      rw [Real.rpow_neg hM0.le,show (18:ℝ)=(18:ℕ) by norm_num,Real.rpow_natCast]
      change _=C*((M:ℝ)^2)⁻¹*_
      field_simp [hM0.ne'] <;> ring

private theorem summable_prod_subtype4 {ι κ : Type*} (P : κ→Prop) (F : ι×κ→ℂ)
    (hF : Summable F) : Summable (fun ma : ι×{a : κ // P a}=>F (ma.1,ma.2.val)) :=
  hF.comp_injective (Function.Injective.prodMap Function.injective_id Subtype.val_injective)

theorem boundaryCompletion_summable4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1)
    (α : ℝ) (hα : 0<α) (hα' : α<1) :
    Summable (fun ma : ℕ×{a : Fin 3→ℤ // a∉contributingQuarticLocus (ε*(p:ℤ)^k)} =>
      ((quarticReducedCoeffZ ma.2.val (ε*(p:ℤ)^k) (ma.1+1):ℂ)/((ma.1+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (ma.1+1) ε α (fun i=>(ma.2.val i:ℝ))) :=
by
  let G (ma : ℕ×(Fin 3→ℤ)) := ((quarticReducedCoeffZ ma.2 (ε*(p:ℤ)^k) (ma.1+1):ℂ)/((ma.1+1:ℕ):ℂ))*
    smoothedAFEKernel4 f p k (ma.1+1) ε α (fun i=>(ma.2 i:ℝ))
  change Summable (fun ma : ℕ×{a : Fin 3→ℤ // a∉contributingQuarticLocus (ε*(p:ℤ)^k)}=>G (ma.1,ma.2.val))
  exact summable_prod_subtype4 _ G (smoothedAFEKernel_lattice_summable4 f hf p k hp ε he α hα hα')

end TruthMines.Results.GL4BeyondEndoscopy
