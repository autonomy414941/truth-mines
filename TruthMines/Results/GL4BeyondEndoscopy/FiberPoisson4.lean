-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.AFEChartFubini4
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Summable

/-! # Absolute Poisson exchange through the compact cyclic-frame fibres -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
open TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "Z3" => Fin 3→ℤ

def latticeFourierMajorant4 (n : Z3) : ℝ := ∏ i : Fin 3,(1+(n i:ℝ)^2)⁻¹

theorem latticeFourierMajorant4_summable : Summable latticeFourierMajorant4 := by
  have h (i : Fin 3) : Summable (fun k : ℤ=>(1+(k:ℝ)^2)⁻¹) := by
    simpa using (tsum_inv_one_add_sub_int_sq_le 0).1
  apply summable_of_sum_le (c:=∏ i : Fin 3,∑' k : ℤ,(1+(k:ℝ)^2)⁻¹) (fun _=>by unfold latticeFourierMajorant4; positivity)
  exact TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.sum_pi_le
    (fun i : Fin 3=>fun k : ℤ=>(1+(k:ℝ)^2)⁻¹) (fun _ _=>by positivity) h Function.injective_id

theorem scaledFourierMajorant4_le (M : ℕ) (hM : 0<M) (n : Z3) :
    (∏ i : Fin 3,(1+((n i:ℝ)/(M:ℝ))^2)⁻¹)≤(M:ℝ)^6*latticeFourierMajorant4 n := by
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have h (i : Fin 3) : (1+((n i:ℝ)/(M:ℝ))^2)⁻¹≤(M:ℝ)^2*(1+(n i:ℝ)^2)⁻¹ := by
    rw [←div_eq_mul_inv,inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_add,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hM0.ne')]
    nlinarith [one_le_pow₀ hM1 (n:=2)]
  calc
    _ ≤ ∏ i : Fin 3,(M:ℝ)^2*(1+(n i:ℝ)^2)⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun i _=>h i)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]; rfl

def residueFourierPhase4 (M : ℕ) (a : Fin 3→Fin M) (n : Z3) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((∑ i,((a i:ℕ):ℝ)*(n i:ℝ):ℝ):ℂ)/(M:ℂ)))

theorem residueFourierPhase4_norm (M : ℕ) (a : Fin 3→Fin M) (n : Z3) :
    ‖residueFourierPhase4 M a n‖=1 := by
  unfold residueFourierPhase4
  rw [←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem finite_residueBox4 (R : ℝ) (M : ℕ) (hM : 0<M) (a : Fin 3→Fin M) :
    Set.Finite {n : Z3|∀ i,|residueAffine4 M a (fun j=>(n j:ℝ)) i|≤R} := by
  let L : ℤ := ⌈R+(M:ℝ)⌉
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  apply (Set.Finite.pi (fun i : Fin 3=>Set.finite_Icc (-L) L)).subset
  intro n hn
  apply Set.mem_pi.mpr
  intro i _
  have hh := hn i
  change |((a i:ℕ):ℝ)+(M:ℝ)*(n i:ℝ)|≤R at hh
  have h := abs_sub_abs_le_abs_sub ((M:ℝ)*(n i:ℝ)) (-((a i:ℕ):ℝ))
  have ha0 : (0:ℝ)≤(a i:ℕ) := by positivity
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hM1),abs_neg,abs_of_nonneg ha0,sub_neg_eq_add,add_comm ((M:ℝ)*(n i:ℝ))] at h
  have ha : ((a i:ℕ):ℝ)≤M := by exact_mod_cast (a i).isLt.le
  have hmul : |(n i:ℝ)|≤(M:ℝ)*|(n i:ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hM1
  have hbound : |(n i:ℝ)|≤(L:ℝ) := (show |(n i:ℝ)|≤R+M from by linarith).trans (Int.le_ceil _)
  have hn' : |n i|≤L := by exact_mod_cast hbound
  exact abs_le.mp hn'

section Fibre

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [SigmaFinite μ]

/-- Exact Poisson summation for the true integrated kernel; the proof
performs Poisson only on smooth fibres and exchanges absolutely
summable integrals. -/
theorem fiberPoissonCoset4 (G : V3→U→ℂ) (hG : Measurable (Function.uncurry G))
    (K : Set U) (hK : MeasurableSet K) (hKfin : μ K≠∞) (R : ℝ) (hR : 0<R)
    (hsK : ∀ x u,u∉K→G x u=0) (hsX : ∀ x u,(∃ i,R < |x i|)→G x u=0)
    (hs : ∀ u,ContDiff ℝ (⊤:ℕ∞) (fun x=>G x u))
    (B : ℝ) (hB : 0≤B) (hb : ∀ i≤6,∀ x u,‖iteratedFDeriv ℝ i (fun y=>G y u) x‖≤B)
    (M : ℕ) (hM : 0<M) (a : Fin 3→Fin M) :
    (∑' n : Z3,∫ u,G (residueAffine4 M a (fun i=>(n i:ℝ))) u ∂μ)=
      (((M:ℂ)^3)⁻¹)*(∑' n : Z3,residueFourierPhase4 M a n*
        quarticFourier4 (fun x=>∫ u,G x u ∂μ) (fun i=>(n i:ℝ)/(M:ℝ))) := by
  let x (n : Z3) := residueAffine4 M a (fun i=>(n i:ℝ))
  let ξ (n : Z3) : V3 := fun i=>(n i:ℝ)/(M:ℝ)
  let P := residueFourierPhase4 M a
  let L (n : Z3) (u : U) := G (x n) u
  let F (n : Z3) (u : U) := P n*quarticFourier4 (fun y=>G y u) (ξ n)
  have h0 : ∀ y u,‖G y u‖≤B := fun y u=>by simpa only [norm_iteratedFDeriv_zero] using hb 0 (by omega) y u
  have hL₀ (n : Z3) (u : U) (hu : u∉K) : L n u=0 := hsK _ _ hu
  have hLI (n : Z3) : Integrable (L n) μ := by
    have hm : Measurable (L n) := hG.comp (measurable_const.prodMk measurable_id)
    have hI : Integrable (K.indicator (fun _ : U=>B)) μ := (integrableOn_const hKfin).integrable_indicator hK
    refine hI.mono' hm.aestronglyMeasurable (Eventually.of_forall fun u=>?_)
    by_cases hu : u∈K
    · rw [indicator_of_mem hu]; exact h0 _ _
    · rw [indicator_of_notMem hu,hL₀ n u hu,norm_zero]
  have hLS : Summable (fun n : Z3=>∫ u,‖L n u‖ ∂μ) := by
    apply summable_of_hasFiniteSupport
    apply (finite_residueBox4 R M hM a).subset
    intro n hn
    by_contra hh
    have hh' : ∃ i,R < |x n i| := by by_contra! h; exact hh h
    have hz : ∀ u,L n u=0 := fun u=>hsX _ _ hh'
    exact hn (by simp [hz])
  obtain ⟨C,hC,hCb⟩ := quarticFourier_uniformJetBound4 R hR
  let D := C*B*(M:ℝ)^6
  have hD : 0≤D := by unfold D; positivity
  have hFb (n : Z3) (u : U) : ‖F n u‖≤D*latticeFourierMajorant4 n := by
    unfold F
    rw [norm_mul,residueFourierPhase4_norm,one_mul]
    apply (hCb (fun y=>G y u) (hs u) (fun y hy=>hsX y u hy) B hB (fun i hi y=>hb i hi y u) (ξ n)).trans
    unfold D ξ
    calc
      _ ≤ C*B*((M:ℝ)^6*latticeFourierMajorant4 n) := mul_le_mul_of_nonneg_left (scaledFourierMajorant4_le M hM n) (mul_nonneg hC hB)
      _ = _ := by ring
  have hFz (n : Z3) (u : U) (hu : u∉K) : F n u=0 := by
    unfold F quarticFourier4
    simp [hsK _ _ hu]
  have hFI (n : Z3) : Integrable (F n) μ := by
    have hM₀ : Measurable (fun z : V3×U=>G z.1 z.2*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,z.1 i*ξ n i:ℝ):ℂ))) :=
      hG.mul ((show Continuous (fun y : V3=>Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,y i*ξ n i:ℝ):ℂ))) by fun_prop).measurable.comp measurable_fst)
    have hm : Measurable (F n) := measurable_const.mul hM₀.stronglyMeasurable.integral_prod_left.measurable
    have hI : Integrable (K.indicator (fun _ : U=>D*latticeFourierMajorant4 n)) μ :=
      (integrableOn_const hKfin).integrable_indicator hK
    refine hI.mono' hm.aestronglyMeasurable (Eventually.of_forall fun u=>?_)
    by_cases hu : u∈K
    · rw [indicator_of_mem hu]; exact hFb n u
    · rw [indicator_of_notMem hu,hFz n u hu,norm_zero]
  have hFS : Summable (fun n : Z3=>∫ u,‖F n u‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (f:=fun n=>μ.real K*D*latticeFourierMajorant4 n) (fun _=>integral_nonneg fun _=>norm_nonneg _)
    · intro n
      calc
        _ = ∫ u in K,‖F n u‖ ∂μ := by
          apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
          filter_upwards with u hu
          rw [hFz n u hu,norm_zero]
        _ ≤ ∫ _ : U in K,D*latticeFourierMajorant4 n ∂μ := setIntegral_mono_on (hFI n).norm.integrableOn
          (integrableOn_const hKfin) hK (fun u _=>hFb n u)
        _ = _ := by rw [setIntegral_const,smul_eq_mul]; ring
    · exact latticeFourierMajorant4_summable.mul_left _
  have hLeft := (hasSum_integral_of_summable_integral_norm hLI hLS).tsum_eq
  have hRight := (hasSum_integral_of_summable_integral_norm hFI hFS).tsum_eq
  have hPoint (u : U) : (∑' n : Z3,L n u)=((M:ℂ)^3)⁻¹*(∑' n : Z3,F n u) :=
    poissonCoset4 (fun y=>G y u) (hs u) R hR (fun y hy=>hsX y u hy) M hM a
  change (∑' n : Z3,∫ u,L n u ∂μ)=_
  rw [hLeft]
  simp_rw [hPoint,integral_const_mul,←hRight]
  congr 1
  apply tsum_congr
  intro n
  unfold F
  rw [integral_const_mul,←(fiberIntegral_Fourier4 G hG K hK hKfin R hR hsK hsX B hB h0 (ξ n)).2]

end Fibre

end TruthMines.Results.GL4BeyondEndoscopy
