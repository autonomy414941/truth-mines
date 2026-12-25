module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.BoundaryTheorem
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.DistributionGluing

/-! Fourier test multiplication for a translated family along a linear
subspace. Independent classical ingredient for the genuine full-cone
Fourier--Laplace representation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Complex FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace ComplexConjugate Real
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {E A : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

private theorem adjointMultiplier_growth (L : A→L[ℝ]E) (g : 𝓢(A,ℂ)) :
    (fun p : E=>g (L.adjoint p)).HasTemperateGrowth :=
  g.hasTemperateGrowth.comp L.adjoint.hasTemperateGrowth

def adjointMultiplier (L : A→L[ℝ]E) (g : 𝓢(A,ℂ)) : 𝓢(E,ℂ)→L[ℂ]𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : E=>g (L.adjoint p))

theorem adjointMultiplier_apply (L : A→L[ℝ]E) (g : 𝓢(A,ℂ)) (f : 𝓢(E,ℂ)) (p : E) :
    adjointMultiplier L g f p=g (L.adjoint p)*f p := by
  rw [adjointMultiplier,SchwartzMap.smulLeftCLM_apply_apply (adjointMultiplier_growth L g),smul_eq_mul]

/-- Exact test multiplication by a smooth Fourier multiplier along a
linear translation. Both integrations are ordinary absolutely
convergent Bochner integrals. -/
theorem fourier_shift_multiplier (L : A→L[ℝ]E) (G : 𝓢(E,ℂ)) (g : 𝓢(A,ℂ)) (x : E) :
    (∫ a : A,(𝓕 G) (x-L a)*(𝓕 g) a) = (𝓕 (adjointMultiplier L g G)) x := by
  let K (p : E×A) : ℂ :=
    Complex.exp ((↑(-2*Real.pi*inner ℝ p.1 (x-L p.2)))*I)*G p.1*(𝓕 g) p.2
  have hK : Integrable K (volume.prod volume) := by
    apply (G.integrable.norm.mul_prod ((𝓕 g : 𝓢(A,ℂ)).integrable.norm)).mono'
    · have hc : Continuous K := by dsimp [K]; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      simp [K,Complex.norm_exp,Complex.mul_re]
  calc
    _ = ∫ a : A, ∫ p : E,K (p,a) := by
      apply integral_congr_ae
      filter_upwards with a
      rw [SchwartzMap.fourier_coe,Real.fourier_eq',←integral_mul_const]
      rfl
    _ = ∫ p : E×A,K p ∂(volume.prod volume) := (integral_prod_symm K hK).symm
    _ = ∫ p : E,∫ a : A,K (p,a) := integral_prod K hK
    _ = _ := by
      rw [SchwartzMap.fourier_coe,Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards with p
      have hIntegrand (a : A) :
          K (p,a)=Complex.exp ((↑(-2*Real.pi*inner ℝ p x))*I)*G p*
            (Complex.exp ((↑(2*Real.pi*inner ℝ a (L.adjoint p)))*I)*(𝓕 g) a) := by
        unfold K
        have hIp : inner ℝ p (L a)=inner ℝ a (L.adjoint p) := by
          rw [L.adjoint_inner_right,real_inner_comm]
        rw [inner_sub_right,hIp]
        rw [show ((↑(-2*Real.pi*(inner ℝ p x-inner ℝ a (L.adjoint p)))):ℂ)*I =
          ((↑(-2*Real.pi*inner ℝ p x)):ℂ)*I+((↑(2*Real.pi*inner ℝ a (L.adjoint p))):ℂ)*I by push_cast; ring,
          Complex.exp_add]
        ring
      simp_rw [hIntegrand]
      rw [integral_const_mul]
      have hI : ∫ a : A,Complex.exp ((↑(2*Real.pi*inner ℝ a (L.adjoint p)))*I)*(𝓕 g) a=g (L.adjoint p) := by
        have he₀ : (𝓕⁻ (𝓕 g : 𝓢(A,ℂ)) : 𝓢(A,ℂ))=g := fourierInv_fourier_eq g
        have he := congrArg (fun f : 𝓢(A,ℂ)=>f (L.adjoint p)) he₀
        simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',smul_eq_mul] using he
      rw [hI,adjointMultiplier_apply,smul_eq_mul]
      ring

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

/-- The Fourier multiplier identity remains exact after testing against
any continuous polynomially bounded function, by actual product
integrability. No integration into Schwartz space is assumed. -/
theorem weighted_fourier_shift_multiplier (L : A→L[ℝ]E) (G : 𝓢(E,ℂ)) (g : 𝓢(A,ℂ))
    (K : E→ℂ) (hK : Continuous K) {C : ℝ} (hC : 0≤C) (N : ℕ)
    (hBound : ∀ x,‖K x‖≤C*(1+‖x‖)^N) :
    (∫ a : A,(∫ x : E,K x*(𝓕 G) (x-L a))*(𝓕 g) a)=
      ∫ x : E,K x*(𝓕 (adjointMultiplier L g G)) x := by
  let f : 𝓢(E,ℂ) := 𝓕 G
  let ψ : 𝓢(A,ℂ) := 𝓕 g
  let Q (x : E) : ℝ := (1+‖x‖)^N*‖f x‖
  let B (a : A) : ℝ := (C*(1+‖L‖)^N)*((1+‖a‖)^N*‖ψ a‖)
  have hQ : Integrable Q := weightedSchwartz_integrable N f
  have hB : Integrable B := (weightedSchwartz_integrable N ψ).const_mul (C*(1+‖L‖)^N)
  have hQ0 (x : E) : 0≤Q x := by dsimp [Q]; positivity
  have hB0 (a : A) : 0≤B a := by dsimp [B]; positivity
  let J (p : A×E) := B p.1 * Q (p.2-L p.1)
  have hJc : Continuous J := by dsimp [J,B,Q]; fun_prop
  have hJ : Integrable J ((volume:Measure A).prod (volume:Measure E)) := by
    rw [integrable_prod_iff hJc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun a=>?_,?_⟩
    · simpa [J,sub_eq_add_neg] using (hQ.comp_add_right (-L a)).const_mul (B a)
    · have hI (a : A) : (∫ x : E,‖J (a,x)‖)=B a*(∫ x : E,Q x) := by
        have hE : (fun x=>‖J (a,x)‖)=(fun x=>B a*Q (x-L a)) := by
          funext x
          exact Real.norm_eq_abs _ |>.trans (abs_of_nonneg (mul_nonneg (hB0 a) (hQ0 _)))
        rw [hE,integral_const_mul]
        simp_rw [sub_eq_add_neg]
        -- Use the measure-preserving translation of E.
        rw [integral_add_right_eq_self Q (-L a)]
      simp_rw [hI]
      exact hB.mul_const _
  let P (p : A×E) := K p.2*f (p.2-L p.1)*ψ p.1
  have hP : Integrable P (volume.prod volume) := by
    apply hJ.mono'
    · have hc : Continuous P := by dsimp [P]; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      let a := p.1
      let x := p.2
      have ha : ‖L a‖≤‖L‖*‖a‖ := L.le_opNorm a
      have hx : ‖x‖≤‖x-L a‖+‖L a‖ := by
        calc
          _ = ‖x-L a+L a‖ := by rw [sub_add_cancel]
          _≤_ := norm_add_le _ _
      have hb : 1+‖x‖ ≤ (1+‖x-L a‖)*((1+‖L‖)*(1+‖a‖)) := by
        calc
          _≤1+‖x-L a‖+‖L a‖ := by linarith
          _≤(1+‖x-L a‖)*(1+‖L a‖) := by nlinarith [norm_nonneg (x-L a),norm_nonneg (L a)]
          _≤(1+‖x-L a‖)*((1+‖L‖)*(1+‖a‖)) := by gcongr; nlinarith [norm_nonneg L,norm_nonneg a]
      have hP' : ‖K x‖≤C*((1+‖x-L a‖)*((1+‖L‖)*(1+‖a‖)))^N :=
        (hBound x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hC)
      change ‖K x*f (x-L a)*ψ a‖≤B a*Q (x-L a)
      rw [norm_mul,norm_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP' (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
      dsimp [B,Q]
      simp only [mul_pow]
      ring
  calc
    _ = ∫ a : A, ∫ x : E,P (a,x) := by
      apply integral_congr_ae
      filter_upwards with a
      rw [←integral_mul_const]
    _ = ∫ p : A×E,P p ∂(volume.prod volume) := (integral_prod P hP).symm
    _ = ∫ x : E,∫ a : A,P (a,x) := integral_prod_symm P hP
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have he : (fun a=>P (a,x))=fun a=>K x*(f (x-L a)*ψ a) := by
        funext a
        dsimp [P]
        ring
      rw [he,integral_const_mul,show (∫ a : A,f (x-L a)*ψ a)=
        (𝓕 (adjointMultiplier L g G)) x from fourier_shift_multiplier L G g x]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

attribute [local instance] absolute_volume_haar

/-- The true absolute Schwartz test corresponding to flattened coordinates. -/
def unflattenTest (n : ℕ) : 𝓢(Flat n,ℂ)→L[ℂ]Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n)

/-- The actual absolute Wightman tempered distribution on the flattened
Hilbert-coordinate space. -/
def flatWightman (U : DistributionFamily) (n : ℕ) : 𝓢'(Flat n,ℂ) :=
  (U n).comp (unflattenTest n)

def flatShift {n : ℕ} (L : A→L[ℝ]Flat n) (a : A) (f : Test n) : Test n :=
  f.compSubConstCLM ℂ ((flat n).symm (L a))

theorem flatShift_test {n : ℕ} (L : A→L[ℝ]Flat n) (a : A) (f : 𝓢(Flat n,ℂ)) :
    flatShift L a (unflattenTest n f)=unflattenTest n (f.compSubConstCLM ℂ (L a)) := by
  ext x
  simp [flatShift,unflattenTest,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.compSubConstCLM_apply,map_sub]

def flatKernel (T : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ) (x : Flat (k+1)) : ℂ :=
  absoluteValue T k (realVectorCutoff s) ((flat (k+1)).symm x)

theorem flatKernel_continuous (T : TimeTubeFamily) (k : ℕ)
    {s : Fin k→ℝ} (hs : ∀ i,0<s i) : Continuous (flatKernel T k s) :=
  ((absoluteRegulator T k).value_continuous (realVectorCutoff_mem hs)).comp (flat (k+1)).symm.continuous

theorem flatKernel_bound (T : TimeTubeFamily) (k : ℕ)
    {s : Fin k→ℝ} (hs : ∀ i,0<s i) :
    ∃ C : ℝ,0≤C ∧ ∃ N : ℕ,∀ x,‖flatKernel T k s x‖≤C*(1+‖x‖)^N := by
  let z := realVectorCutoff s
  let Q := T.order*k
  let D := ((T.amplitude*Real.exp (T.rate*(k:ℝ)^2)*(2*(1+2*(k:ℝ)))^Q)*
    (1+‖z‖)^Q*(1+∑ i,(z i).re⁻¹)^Q)
  let M := (flat (k+1)).symm.toContinuousLinearMap
  have hz : z∈positiveProductTube k := realVectorCutoff_mem hs
  have hD : 0≤D := by
    have hR : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
    dsimp [D]
    positivity [T.amplitude_pos]
  refine ⟨D*(1+‖M‖)^(2*Q),by positivity,2*Q,fun x=>?_⟩
  have h := absoluteValue_bound T k z hz (M x)
  change ‖flatKernel T k s x‖≤D*(1+‖M x‖)^(2*Q) at h
  have hb : 1+‖M x‖≤(1+‖M‖)*(1+‖x‖) := by
    nlinarith [M.le_opNorm x,norm_nonneg M,norm_nonneg x]
  exact (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hD)).trans_eq
    (by rw [mul_pow]; ring)

theorem absolutePair_flatten (T : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ)
    (f : 𝓢(Flat (k+1),ℂ)) :
    absolutePair T k s (unflattenTest (k+1) f)=∫ x,flatKernel T k s x*f x := by
  rw [absolutePair_eq,testedPair]
  have he := (flat_measurePreserving (k+1)).integral_comp (flat (k+1)).toHomeomorph.measurableEmbedding
    (fun x=>flatKernel T k s x*f x)
  simpa only [flatKernel,ContinuousLinearEquiv.symm_apply_apply,unflattenTest,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,absoluteRegulator] using he

/-- Exact Fourier test multiplication at every actual positive cutoff,
for any linear translation of the physical tuple. -/
theorem actual_cutoff_shift_multiplier (T : TimeTubeFamily) (k : ℕ)
    {s : Fin k→ℝ} (hs : ∀ i,0<s i)
    (L : A→L[ℝ]Flat (k+1)) (G : 𝓢(Flat (k+1),ℂ)) (g : 𝓢(A,ℂ)) :
    (∫ a : A,absolutePair T k s (flatShift L a (unflattenTest (k+1) (𝓕 G)))*(𝓕 g) a)=
      absolutePair T k s (unflattenTest (k+1) (𝓕 (adjointMultiplier L g G))) := by
  obtain ⟨C,hC,N,hBound⟩ := flatKernel_bound T k hs
  simp_rw [flatShift_test,absolutePair_flatten,SchwartzMap.compSubConstCLM_apply]
  exact weighted_fourier_shift_multiplier L G g (flatKernel T k s)
    (flatKernel_continuous T k hs) hC N hBound

private theorem actualPair_continuous_in_test (T : TimeTubeFamily) (k : ℕ)
    {s : Fin k→ℝ} (hs : s∈smallCutoffCube k) :
    Continuous (fun f : Test (k+1)=>absolutePair T k s f) := by
  let K := absoluteRegulator T k
  let z := realVectorCutoff s
  have hz : z∈positiveProductTube k := realVectorCutoff_mem fun i=>(hs i).1
  obtain ⟨B,hBc,hB0,hB⟩ := cube_uniform_bound K
  let L := testedLinear K z
  have hD (f : Test (k+1)) : ‖L f‖≤B f := by
    rw [testedLinear_apply K hz]
    exact hB f s hs
  have hLim : Tendsto (fun f=>‖L f‖) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) hD (by simpa only [hB0] using (hBc.continuousAt (x:=0)).tendsto)
  have hL : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,L.map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact hLim
  have hEq : (fun f : Test (k+1)=>absolutePair T k s f)=L := by
    funext f
    rw [absolutePair_eq]
    exact (testedLinear_apply K hz f).symm
  rw [hEq]
  exact hL

/-- Pass the exact Fourier multiplier through the genuine joint
independent cutoff limit, using its already proved uniform all-test
growth estimate. -/
theorem actual_boundary_shift_multiplier {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (k : ℕ)
    (L : A→L[ℝ]Flat (k+1)) (G : 𝓢(Flat (k+1),ℂ)) (g : 𝓢(A,ℂ)) :
    (∫ a : A,U (k+1) (flatShift L a (unflattenTest (k+1) (𝓕 G)))*(𝓕 g) a)=
      (𝓕 (flatWightman U (k+1))) (adjointMultiplier L g G) := by
  obtain ⟨A₀,B₀,hA,hB,hG⟩ := absolute_uniform_growth T
  let r := (k+1)*(2*T.order+5)
  let f := unflattenTest (k+1) (𝓕 G)
  let D : A→L[ℝ]AbsoluteTuple (k+1) := (flat (k+1)).symm.toContinuousLinearMap.comp L
  let M := A₀*Real.exp (B₀*((k+1:ℕ):ℝ)^2)
  let C := M*(1+((k+1:ℕ):ℝ))^r*(1+‖D‖)^r*osGrowthNorm r f
  have hM : 0≤M := by dsimp [M]; positivity [zero_le_one.trans hA]
  have hC : 0≤C := by dsimp [C]; positivity [hM,osGrowthNorm_nonneg r f]
  let P (s : Fin k→ℝ) (a : A) := absolutePair T k s (flatShift L a f)*(𝓕 g) a
  let l := 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)
  have hGint : Integrable (fun a : A=>C*((1+‖a‖)^r*‖(𝓕 g) a‖)) :=
    (weightedSchwartz_integrable r (𝓕 g)).const_mul C
  have hShift : Continuous (fun a : A=>flatShift L a f) :=
    (translation_parameter_continuous f).comp D.continuous
  have hMeas : ∀ᶠ s in l, AEStronglyMeasurable (P s) volume := by
    filter_upwards [smallCutoff_eventually k] with s hs
    exact (((actualPair_continuous_in_test T k hs).comp hShift).mul
      (𝓕 g : 𝓢(A,ℂ)).continuous).aestronglyMeasurable
  have hBd : ∀ᶠ s in l, ∀ᵐ a : A ∂volume, ‖P s a‖≤C*((1+‖a‖)^r*‖(𝓕 g) a‖) := by
    filter_upwards [smallCutoff_eventually k] with s hs
    apply Eventually.of_forall
    intro a
    have hD : 1+‖D a‖≤(1+‖D‖)*(1+‖a‖) :=
      by nlinarith [D.le_opNorm a,norm_nonneg D,norm_nonneg a]
    have hS := osGrowthNorm_translate_le r f (D a)
    change osGrowthNorm r (flatShift L a f) ≤ _ at hS
    have hK := hG k (flatShift L a f) s hs
    rw [←absolutePair_eq] at hK
    have hP : ‖absolutePair T k s (flatShift L a f)‖≤C*(1+‖a‖)^r := by
      refine hK.trans ((mul_le_mul_of_nonneg_left hS hM).trans ?_)
      have hPow := pow_le_pow_left₀ (by positivity) hD r
      rw [mul_pow] at hPow
      calc
        _ = (M*(1+((k+1:ℕ):ℝ))^r*osGrowthNorm r f)*(1+‖D a‖)^r := by ring
        _ ≤ (M*(1+((k+1:ℕ):ℝ))^r*osGrowthNorm r f)*
            ((1+‖D‖)^r*(1+‖a‖)^r) :=
          mul_le_mul_of_nonneg_left hPow (by positivity [hM,osGrowthNorm_nonneg r f])
        _ = C*(1+‖a‖)^r := by dsimp [C]; ring
    change ‖absolutePair T k s (flatShift L a f)*(𝓕 g) a‖≤_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (by ring)
  have hLim : ∀ᵐ a : A ∂volume,Tendsto (fun s=>P s a) l
      (𝓝 (U (k+1) (flatShift L a f)*(𝓕 g) a)) :=
    Eventually.of_forall fun a=>(hU.cutoff_limit k (flatShift L a f)).mul_const ((𝓕 g) a)
  have hT := tendsto_integral_filter_of_dominated_convergence _ hMeas hBd hGint hLim
  have hEq : (fun s=>∫ a,P s a) =ᶠ[l]
      (fun s=>absolutePair T k s (unflattenTest (k+1) (𝓕 (adjointMultiplier L g G)))) := by
    filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k)] with s hs
    exact actual_cutoff_shift_multiplier T k hs L G g
  change _ = U (k+1) (unflattenTest (k+1) (𝓕 (adjointMultiplier L g G)))
  haveI : l.NeBot := positiveCutoffs_neBot k
  exact tendsto_nhds_unique hT ((hU.cutoff_limit k
    (unflattenTest (k+1) (𝓕 (adjointMultiplier L g G)))).congr' hEq.symm)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
