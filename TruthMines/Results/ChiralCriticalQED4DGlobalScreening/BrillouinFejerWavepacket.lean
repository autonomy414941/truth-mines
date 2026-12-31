/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinFejerApproximation

/-! # Real cosine/sine wavepackets and the actual Fejér limit -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Set Filter MeasureTheory Topology
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

def brillouinDot (q : Fin 4 → ℝ) (x : SiteZ4) : ℝ := ∑ i,q i*(x i:ℝ)

def brillouinDirichlet1D (R : ℕ) (t : ℝ) : ℂ :=
  ∑ j∈Finset.Icc (-(R:ℤ)) R,Complex.exp (-((j:ℂ)*(t:ℂ))*Complex.I)

theorem brillouinDirichlet1D_normSq (R : ℕ) (t : ℝ) :
    Complex.normSq (brillouinDirichlet1D R t) = (2*(R:ℝ)+1)*Bott.fejerKernel (2*R) t := by
  have he : brillouinDirichlet1D R t =
      Complex.exp (-(R:ℂ)*(t:ℂ)*Complex.I) *
        ∑ j∈Finset.range (2*R+1),Complex.exp ((j:ℂ)*(t:ℂ)*Complex.I) := by
    unfold brillouinDirichlet1D
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_bij (fun (j : ℕ) _ => (R:ℤ)-(j:ℤ))
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j hj k hk h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨((R:ℤ)-j).toNat,?_,?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro j hj
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [he,map_mul,show Complex.normSq (Complex.exp (-(R:ℂ)*(t:ℂ)*Complex.I))=1 by
    rw [Complex.normSq_eq_norm_sq,show -(R:ℂ)*(t:ℂ)*Complex.I =
        (((-(R:ℝ)*t:ℝ):ℂ)*Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I,one_pow],one_mul]
  unfold Bott.fejerKernel
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  have h : (2*(R:ℝ)+1) ≠ 0 := by positivity
  field_simp [h]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem brillouinScalarFourier_box_normSq (R : ℕ) (q : Fin 4 → ℝ) :
    Complex.normSq (brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) q) =
      (2*(R:ℝ)+1)^4*brillouinFejerKernel (2*R) q := by
  rw [brillouinScalarFourier_box_product]
  change Complex.normSq (∏ i : Fin 4,brillouinDirichlet1D R (q i)) = _
  simp_rw [map_prod,brillouinDirichlet1D_normSq,Finset.prod_mul_distrib]
  simp [brillouinFejerKernel]

theorem brillouinFejerKernel_periodic (N : ℕ) {x y : Fin 4 → ℝ}
    (h : brillouinQuotient x=brillouinQuotient y) :
    brillouinFejerKernel N x = brillouinFejerKernel N y := by
  unfold brillouinFejerKernel Bott.fejerKernel
  apply Finset.prod_congr rfl
  intro i _
  have he (j : ℕ) : Complex.exp ((j:ℂ)*(x i:ℂ)*Complex.I) =
      Complex.exp ((j:ℂ)*(y i:ℂ)*Complex.I) := by
    simpa using brillouinChar_periodic (j:ℤ) (congrFun h i)
  simp_rw [he]

theorem brillouinMomentumSq_neg (q : Fin 4 → ℝ) : brillouinMomentumSq (-q)=brillouinMomentumSq q := by
  unfold brillouinMomentumSq
  simp only [Pi.neg_apply,neg_div,Real.sin_neg,neg_sq]

theorem brillouinWavehat_neg (q : Fin 4 → ℝ) (μ : Fin 4) :
    brillouinWavehat (-q) μ = star (brillouinWavehat q μ) := by
  unfold brillouinWavehat
  rw [← starRingEnd_apply,map_sub,← Complex.exp_conj]
  simp

theorem freeMaxwellSymbolZ4_neg (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) :
    freeMaxwellSymbolZ4 (-q) ω = freeMaxwellSymbolZ4 q ω := by
  unfold freeMaxwellSymbolZ4
  rw [brillouinMomentumSq_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro ν _
  have he : (∑ μ : Fin 4,star (brillouinWavehat (-q) μ)*((ω μ ν-ω ν μ:ℝ):ℂ)) =
      star (∑ μ : Fin 4,star (brillouinWavehat q μ)*((ω μ ν-ω ν μ:ℝ):ℂ)) := by
    simp_rw [brillouinWavehat_neg,star_star,← starRingEnd_apply,map_sum,map_mul,
      starRingEnd_apply,star_star,← starRingEnd_apply,Complex.conj_ofReal]
  rw [he,← starRingEnd_apply,Complex.normSq_conj]

theorem antisymPlaquetteFourier_scalar (supp : Finset SiteZ4) (g : SiteZ4 → ℝ)
    (ω : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) (μ ν : Fin 4) :
    antisymPlaquetteFourierZ4 supp (fun x i j => ω i j*g x) q μ ν =
      ((ω μ ν-ω ν μ:ℝ):ℂ)*brillouinScalarFourier supp g q := by
  unfold antisymPlaquetteFourierZ4 brillouinScalarFourier brillouinPhaseZ4
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  ring

theorem brillouinProjectedQuadratic_scalar (supp : Finset SiteZ4) (g : SiteZ4 → ℝ)
    (ω : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp (fun x i j => ω i j*g x) q) =
      freeMaxwellSymbolZ4 q ω * Complex.normSq (brillouinScalarFourier supp g q) := by
  unfold brillouinProjectedQuadratic freeMaxwellSymbolZ4
  simp_rw [antisymPlaquetteFourier_scalar,← mul_assoc,← Finset.sum_mul,map_mul]
  rw [← Finset.sum_mul]
  ring

theorem brillouinScalarFourier_cos_add_sin (R : ℕ) (p q : Fin 4 → ℝ) :
    brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.cos (brillouinDot q x)) p +
        Complex.I*brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.sin (brillouinDot q x)) p =
      brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) (p-q) := by
  unfold brillouinScalarFourier
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc,← add_mul]
  have he : (Real.cos (brillouinDot q x):ℂ)+Complex.I*(Real.sin (brillouinDot q x):ℂ) =
      Complex.exp ((brillouinDot q x:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I]
    simp
    ring
  rw [he]
  unfold brillouinPhaseZ4 brillouinDot
  rw [← Complex.exp_add]
  simp only [Complex.ofReal_one,one_mul,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Complex.ofReal_sub]
  congr 1
  ring

theorem brillouinScalarFourier_cos_sub_sin (R : ℕ) (p q : Fin 4 → ℝ) :
    brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.cos (brillouinDot q x)) p -
        Complex.I*brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.sin (brillouinDot q x)) p =
      brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) (p+q) := by
  have he := brillouinScalarFourier_cos_add_sin R p (-q)
  have hd (x : SiteZ4) : brillouinDot (-q) x = -brillouinDot q x := by
    simp [brillouinDot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  simp_rw [hd,Real.cos_neg,Real.sin_neg] at he
  have hc : brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => -Real.sin (brillouinDot q x)) p =
      -brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.sin (brillouinDot q x)) p := by
    unfold brillouinScalarFourier
    simp_rw [Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib]
  simpa [hc,mul_neg,sub_eq_add_neg] using he

theorem brillouinCosSin_normSq (R : ℕ) (p q : Fin 4 → ℝ) :
    Complex.normSq (brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.cos (brillouinDot q x)) p) +
    Complex.normSq (brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.sin (brillouinDot q x)) p) =
      (2*(R:ℝ)+1)^4/2 *
        (brillouinFejerKernel (2*R) (p-q)+brillouinFejerKernel (2*R) (p+q)) := by
  let a := brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.cos (brillouinDot q x)) p
  let b := brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.sin (brillouinDot q x)) p
  have hp : Complex.normSq (a+Complex.I*b)+Complex.normSq (a-Complex.I*b) =
      2*(Complex.normSq a+Complex.normSq b) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  have h₁ : a+Complex.I*b=brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) (p-q) :=
    brillouinScalarFourier_cos_add_sin R p q
  have h₂ : a-Complex.I*b=brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) (p+q) :=
    brillouinScalarFourier_cos_sub_sin R p q
  rw [h₁,h₂,brillouinScalarFourier_box_normSq,brillouinScalarFourier_box_normSq] at hp
  change Complex.normSq a+Complex.normSq b=_
  linarith

theorem brillouinFejer_shift_integral (N : ℕ) (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) :
    (∫ p in brillouinZone4D,freeMaxwellSymbolZ4 p ω*brillouinFejerKernel N (p-q)) =
      ∫ p in brillouinZone4D,brillouinFejerKernel N p*freeMaxwellSymbolZ4 (p+q) ω := by
  let f : (Fin 4 → ℝ)→ℝ := fun p => freeMaxwellSymbolZ4 p ω*brillouinFejerKernel N (p-q)
  have hf : Measurable f := (measurable_freeMaxwellSymbolZ4 ω).mul
    ((continuous_brillouinFejerKernel N).measurable.comp (measurable_id.sub measurable_const))
  have hp (x y : Fin 4 → ℝ) (h : brillouinQuotient x=brillouinQuotient y) : f x=f y := by
    dsimp [f]
    rw [freeMaxwellSymbolZ4_periodic ω h,brillouinFejerKernel_periodic N (x:=x-q) (y:=y-q)]
    rw [sub_eq_add_neg,sub_eq_add_neg,brillouinQuotient_add,brillouinQuotient_add,h]
  have he := brillouinIntegral_translate f hf hp q
  simpa [f,add_sub_cancel_right,mul_comm] using he.symm

theorem integrableOn_brillouinSymbol_mul_shiftKernel (N : ℕ) (a : Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → ℝ) :
    IntegrableOn (fun p => freeMaxwellSymbolZ4 p ω*brillouinFejerKernel N (p+a)) brillouinZone4D := by
  let C : ℝ := ∑ ν : Fin 4,∑ μ : Fin 4,(ω μ ν-ω ν μ)^2
  have hc : Continuous (fun p => brillouinFejerKernel N (p+a)) :=
    (continuous_brillouinFejerKernel N).comp (continuous_id.add continuous_const)
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) isCompact_brillouinZone4D
  apply (hi.const_mul C).mono' ((measurable_freeMaxwellSymbolZ4 ω).mul hc.measurable).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    change ‖freeMaxwellSymbolZ4 p ω*brillouinFejerKernel N (p+a)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (brillouinFejerKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (freeMaxwellSymbolZ4_bounded ω p) (brillouinFejerKernel_nonneg _ _)

theorem freeMaxwellZ4QuadraticForm_wavepacket_eq (R : ℕ) (q : Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → ℝ) :
    (freeMaxwellZ4QuadraticForm (hypercubeBoxZ4 R) (fun x μ ν => ω μ ν*Real.cos (brillouinDot q x)) +
     freeMaxwellZ4QuadraticForm (hypercubeBoxZ4 R) (fun x μ ν => ω μ ν*Real.sin (brillouinDot q x))) /
      (2*(R:ℝ)+1)^4 =
      (1/2:ℝ)*((2*Real.pi)^4)⁻¹ *
        ((∫ p in brillouinZone4D,brillouinFejerKernel (2*R) p*freeMaxwellSymbolZ4 (p+q) ω) +
         (∫ p in brillouinZone4D,brillouinFejerKernel (2*R) p*freeMaxwellSymbolZ4 (p-q) ω)) := by
  let S := hypercubeBoxZ4 R
  let g₁ : SiteZ4 → ℝ := fun x => Real.cos (brillouinDot q x)
  let g₂ : SiteZ4 → ℝ := fun x => Real.sin (brillouinDot q x)
  let V := (2*(R:ℝ)+1)^4
  have hVp : 0 < V := by dsimp [V]; positivity
  let W : (Fin 4 → ℝ)→ℝ := fun p => freeMaxwellSymbolZ4 p ω
  let K : (Fin 4 → ℝ)→ℝ := brillouinFejerKernel (2*R)
  have hi (g : SiteZ4 → ℝ) : IntegrableOn
      (fun p => W p * Complex.normSq (brillouinScalarFourier S g p)) brillouinZone4D := by
    simpa only [brillouinProjectedQuadratic_scalar,W] using
      brillouinFreeKernel_integrableOn S (fun x μ ν => ω μ ν*g x)
  unfold freeMaxwellZ4QuadraticForm
  change (((2*Real.pi)^4)⁻¹ * (∫ p in brillouinZone4D,
    brillouinProjectedQuadratic p (antisymPlaquetteFourierZ4 S (fun x μ ν => ω μ ν*g₁ x) p)) +
     ((2*Real.pi)^4)⁻¹ * (∫ p in brillouinZone4D,
    brillouinProjectedQuadratic p (antisymPlaquetteFourierZ4 S (fun x μ ν => ω μ ν*g₂ x) p)))/V = _
  simp_rw [brillouinProjectedQuadratic_scalar]
  change (((2*Real.pi)^4)⁻¹*(∫ p in brillouinZone4D,W p*Complex.normSq (brillouinScalarFourier S g₁ p)) +
    ((2*Real.pi)^4)⁻¹*(∫ p in brillouinZone4D,W p*Complex.normSq (brillouinScalarFourier S g₂ p)))/V = _
  rw [← mul_add,← integral_add (hi g₁) (hi g₂)]
  have he (p : Fin 4 → ℝ) :
      W p*Complex.normSq (brillouinScalarFourier S g₁ p)+W p*Complex.normSq (brillouinScalarFourier S g₂ p) =
      (V/2)*(W p*K (p-q)+W p*K (p+q)) := by
    rw [← mul_add]
    change W p*(Complex.normSq (brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.cos (brillouinDot q x)) p)+
      Complex.normSq (brillouinScalarFourier (hypercubeBoxZ4 R) (fun x => Real.sin (brillouinDot q x)) p)) = _
    rw [brillouinCosSin_normSq]
    dsimp [V,K]
    ring
  simp_rw [he,integral_const_mul]
  have hshift : IntegrableOn (fun p => W p*K (p-q)) brillouinZone4D := by
    simpa only [W,K,sub_eq_add_neg] using integrableOn_brillouinSymbol_mul_shiftKernel (2*R) (-q) ω
  have hshift' : IntegrableOn (fun p => W p*K (p+q)) brillouinZone4D :=
    integrableOn_brillouinSymbol_mul_shiftKernel (2*R) q ω
  rw [integral_add hshift hshift']
  change (((2*Real.pi)^4)⁻¹*((V/2)*
    ((∫ p in brillouinZone4D,freeMaxwellSymbolZ4 p ω*brillouinFejerKernel (2*R) (p-q)) +
     (∫ p in brillouinZone4D,freeMaxwellSymbolZ4 p ω*brillouinFejerKernel (2*R) (p+q)))))/V = _
  rw [brillouinFejer_shift_integral]
  have hminus := brillouinFejer_shift_integral (2*R) (-q) ω
  simp_rw [sub_neg_eq_add,← sub_eq_add_neg] at hminus
  rw [hminus]
  field_simp [hVp.ne']

/-- The normalized sum of the true real cosine and sine covariance
quadratic forms recovers the projected lattice Maxwell symbol at
every fixed nonzero-symbol momentum. -/
theorem freeMaxwellZ4QuadraticForm_wavepacket_tendsto (q : Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → ℝ) (hq : 0 < brillouinMomentumSq q) :
    Tendsto (fun R : ℕ =>
      (freeMaxwellZ4QuadraticForm (hypercubeBoxZ4 R)
        (fun x μ ν => ω μ ν*Real.cos (∑ γ,q γ*(x γ:ℝ)))+
       freeMaxwellZ4QuadraticForm (hypercubeBoxZ4 R)
        (fun x μ ν => ω μ ν*Real.sin (∑ γ,q γ*(x γ:ℝ))))/(2*(R:ℝ)+1)^4)
      atTop (𝓝 (freeMaxwellSymbolZ4 q ω)) := by
  let C : ℝ := ∑ ν : Fin 4,∑ μ : Fin 4,(ω μ ν-ω ν μ)^2
  have hseq : Tendsto (fun R : ℕ => 2*R) atTop atTop :=
    tendsto_atTop_mono (fun R => by change R≤2*R; omega) tendsto_id
  have ht (a : Fin 4 → ℝ) (ha : 0 < brillouinMomentumSq a) :
      Tendsto (fun R : ℕ => ((2*Real.pi)^4)⁻¹ *
        ∫ p in brillouinZone4D,brillouinFejerKernel (2*R) p*freeMaxwellSymbolZ4 (p+a) ω)
        atTop (𝓝 (freeMaxwellSymbolZ4 a ω)) := by
    have hc : ContinuousAt (fun p : Fin 4 → ℝ => freeMaxwellSymbolZ4 (p+a) ω) 0 := by
      have h₀ : ContinuousAt (fun p : Fin 4 → ℝ => p+a) 0 :=
        (continuous_id.add continuous_const).continuousAt
      have h₀' : Tendsto (fun p : Fin 4 → ℝ => p+a) (𝓝 0) (𝓝 a) := by
        simpa using h₀.tendsto
      change Tendsto (fun p : Fin 4 → ℝ => freeMaxwellSymbolZ4 (p+a) ω) (𝓝 0)
        (𝓝 (freeMaxwellSymbolZ4 (0+a) ω))
      rw [zero_add]
      exact (continuousAt_freeMaxwellSymbolZ4 ω ha).tendsto.comp h₀'
    have h := brillouinFejerAverage_tendsto (fun p => freeMaxwellSymbolZ4 (p+a) ω)
      ((measurable_freeMaxwellSymbolZ4 ω).comp (measurable_id.add measurable_const)) C
      (fun p => freeMaxwellSymbolZ4_bounded ω (p+a)) hc
    simpa [Function.comp_def] using h.comp hseq
  have h₁ := ht q hq
  have h₂ := ht (-q) (by rwa [brillouinMomentumSq_neg])
  rw [freeMaxwellSymbolZ4_neg] at h₂
  have h := (tendsto_const_nhds (x := (1/2:ℝ))).mul (h₁.add h₂)
  have hlim : (1/2:ℝ)*(freeMaxwellSymbolZ4 q ω+freeMaxwellSymbolZ4 q ω)=freeMaxwellSymbolZ4 q ω := by ring
  rw [hlim] at h
  apply Tendsto.congr' _ h
  apply Eventually.of_forall
  intro R
  convert (freeMaxwellZ4QuadraticForm_wavepacket_eq R q ω).symm using 1
  · simp_rw [← sub_eq_add_neg]
    ring
  · rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
