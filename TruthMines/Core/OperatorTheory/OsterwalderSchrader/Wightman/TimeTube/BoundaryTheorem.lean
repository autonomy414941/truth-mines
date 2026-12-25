module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Orthant

/-!
# The multitime tempered Fourier--Laplace boundary theorem

The standard polynomial bound of Osterwalder--Schrader II (4.6)
implies a unique full absolute Schwartz distributional boundary with
linear arity order as in (4.7). Its actual joint time-advance
distribution has nonnegative time momenta and the exact
Fourier--Laplace identity.

This is the analytic boundary step (Vladimirov) of the corrected
Osterwalder--Schrader reconstruction. It does not assert the preceding
Euclidean-to-holomorphic continuation or the subsequent positivity,
locality, relativistic forward-cone and field reconstruction axioms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap FourierTransform

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

attribute [local instance] absolute_volume_haar

def absolutePair (F : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ) (f : Test (k+1)) : ℂ :=
  ∫ x : AbsoluteTuple (k+1), F.eval k (fun i=>(s i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x

theorem absolutePair_eq (F : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ) (f : Test (k+1)) :
    absolutePair F k s f=testedPair (absoluteRegulator F k) f (realVectorCutoff s) := by
  unfold absolutePair testedPair
  simp only [absoluteRegulatedValue_apply,realVectorCutoff]

private theorem absolutePair_integrable (F : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ)
    (hs : s∈positiveRealCutoffs k) (f : Test (k+1)) :
    Integrable (fun x : AbsoluteTuple (k+1) =>
      F.eval k (fun i=>(s i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x) := by
  simpa only [absoluteRegulatedValue_apply,realVectorCutoff] using
    testedPair_integrable (absoluteRegulator F k) f (realVectorCutoff_mem hs)

private theorem joint_shift_growth {k : ℕ} (a : TemporalMomentum k) (f : Test (k+1)) (r : ℕ) :
    osGrowthNorm r (jointTemporalShift k a f) ≤
      (1+((k+1:ℕ):ℝ))^r*(1+‖absoluteTimeLift k‖)^r*
        osGrowthNorm r f*(1+‖a‖)^r := by
  let v := (EuclideanSpace.equiv (Fin k) ℝ) a
  have hv : ‖v‖≤‖a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro i
    change ‖a i‖≤‖a‖
    exact PiLp.norm_apply_le a i
  have hb : ‖-absoluteTimeLift k v‖≤‖absoluteTimeLift k‖*‖a‖ := by
    rw [norm_neg]
    exact ((absoluteTimeLift k).le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hpow : (1+‖-absoluteTimeLift k v‖)^r≤(1+‖absoluteTimeLift k‖)^r*(1+‖a‖)^r := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [hb,norm_nonneg (absoluteTimeLift k),norm_nonneg a]
  have hNorm := osGrowthNorm_nonneg r f
  have hF := osGrowthNorm_translate_le r f (-absoluteTimeLift k v)
  change osGrowthNorm r (f.compSubConstCLM ℂ (-absoluteTimeLift k v))≤_
  refine hF.trans ?_
  calc
    _ ≤ ((1+((k+1:ℕ):ℝ))^r*((1+‖absoluteTimeLift k‖)^r*(1+‖a‖)^r))*osGrowthNorm r f := by
      gcongr
    _ = _ := by ring

private theorem joint_boundary_pairing (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (W : 𝓢'(AbsoluteTuple (k+1),ℂ)) (U : 𝓢'(TemporalMomentum k,ℂ))
    (hW : ∀ h, Tendsto (fun s : Fin k→ℝ => testedPair (absoluteRegulator F k) h (realVectorCutoff s))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W h)))
    (hU : ∀ h, Tendsto (fun s : Fin k→ℝ => testedPair (jointTimeRegulator F k f) h (realVectorCutoff s))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (U h)))
    (g : 𝓢(TemporalMomentum k,ℂ)) :
    Integrable (fun a=>W (jointTemporalShift k a f)*g a) ∧
      U g=∫ a, W (jointTemporalShift k a f)*g a := by
  obtain ⟨A,B,hA,hB,hG⟩ := absolute_uniform_growth F
  let r := (k+1)*(2*F.order+5)
  let M := A*Real.exp (B*((k+1:ℕ):ℝ)^2)
  let C := M*(1+((k+1:ℕ):ℝ))^r*(1+‖absoluteTimeLift k‖)^r*osGrowthNorm r f
  have hA0 : 0≤A := zero_le_one.trans hA
  have hM : 0≤M := by dsimp [M]; positivity
  have hNorm := osGrowthNorm_nonneg r f
  have hC : 0≤C := by dsimp [C]; positivity
  let K := jointTimeRegulator F k f
  haveI := positiveCutoffs_neBot k
  have hWbound (h : Test (k+1)) : ‖W h‖ ≤ M*osGrowthNorm r h := by
    apply le_of_tendsto (hW h).norm
    filter_upwards [smallCutoff_eventually k] with s hs
    exact hG k h s hs
  have hShift (a : TemporalMomentum k) :
      M*osGrowthNorm r (jointTemporalShift k a f) ≤ C*(1+‖a‖)^r :=
    (mul_le_mul_of_nonneg_left (joint_shift_growth a f r) hM).trans_eq (by dsimp [C]; ring)
  have hW' (a : TemporalMomentum k) : ‖W (jointTemporalShift k a f)‖≤C*(1+‖a‖)^r :=
    (hWbound _).trans (hShift a)
  let G (a : TemporalMomentum k) := C*((1+‖a‖)^r*‖g a‖)
  have hGI : Integrable G := (weightedSchwartz_integrable r g).const_mul C
  have hShiftCont : Continuous (fun a : TemporalMomentum k =>
      -(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a))) :=
    ((absoluteTimeLift k).continuous.comp (EuclideanSpace.equiv (Fin k) ℝ).continuous).neg
  have hWCont : Continuous (fun a : TemporalMomentum k => W (jointTemporalShift k a f)) :=
    W.continuous.comp ((translation_parameter_continuous f).comp hShiftCont)
  have hWI : Integrable (fun a=>W (jointTemporalShift k a f)*g a) := by
    apply hGI.mono' ((hWCont.mul g.continuous).aestronglyMeasurable)
    filter_upwards with a
    change ‖W (jointTemporalShift k a f)*g a‖ ≤ G a
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hW' a) (norm_nonneg _)).trans_eq (by dsimp [G]; ring)
  refine ⟨hWI,?_⟩
  let l := 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)
  let P (s : Fin k→ℝ) (a : TemporalMomentum k) := K.value (realVectorCutoff s) a*g a
  have hMeas : ∀ᶠ s in l, AEStronglyMeasurable (P s) volume := by
    filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k)] with s hs
    exact ((K.value_continuous (realVectorCutoff_mem hs)).mul g.continuous).aestronglyMeasurable
  have hBd : ∀ᶠ s in l, ∀ᵐ a ∂(volume : Measure (TemporalMomentum k)), ‖P s a‖≤G a := by
    filter_upwards [smallCutoff_eventually k] with s hs
    apply Eventually.of_forall
    intro a
    change ‖jointValue F k f (realVectorCutoff s) a * g a‖ ≤ _
    rw [jointValue_shift,norm_mul]
    have h := (hG k (jointTemporalShift k a f) s hs).trans (hShift a)
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by dsimp [G]; ring)
  have hLim : ∀ᵐ a ∂(volume : Measure (TemporalMomentum k)),
      Tendsto (fun s=>P s a) l (𝓝 (W (jointTemporalShift k a f)*g a)) := by
    apply Eventually.of_forall
    intro a
    have he (s : Fin k→ℝ) : P s a=testedPair (absoluteRegulator F k) (jointTemporalShift k a f)
      (realVectorCutoff s)*g a := by
      change jointValue F k f (realVectorCutoff s) a*g a=_
      rw [jointValue_shift]
    simpa only [he] using (hW (jointTemporalShift k a f)).mul_const (g a)
  have h := tendsto_integral_filter_of_dominated_convergence G hMeas hBd hGI hLim
  exact tendsto_nhds_unique (hU g) h

/-- Actual joint temporal momentum pairings of the full absolute
boundary, together with their exact compact-test Fourier--Laplace
identification. -/
structure JointTemporalBoundary (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (W : 𝓢'(AbsoluteTuple (k+1),ℂ)) : Prop where
  integrable : ∀ g : 𝓢(TemporalMomentum k,ℂ), Integrable (fun a=>W (jointTemporalShift k a f)*g a)
  regulated_integrable : ∀ s : Fin k→ℝ, (∀ i,0<s i) → ∀ g : 𝓢(TemporalMomentum k,ℂ),
    Integrable (fun a=>absolutePair F k s (jointTemporalShift k a f)*g a)
  spectrum : ∀ g : 𝓢(TemporalMomentum k,ℂ),
    tsupport (g:TemporalMomentum k→ℂ)⊆(positiveTimeOrthant k)ᶜ →
      ∫ a, W (jointTemporalShift k a f)*(𝓕 g) a = 0
  laplace : ∀ s : Fin k→ℝ, (∀ i,0<s i) → ∀ (g : 𝓢(TemporalMomentum k,ℂ))
      (hg : HasCompactSupport (g:TemporalMomentum k→ℂ)),
    (∫ a, absolutePair F k s (jointTemporalShift k a f)*(𝓕 g) a) =
      ∫ a, W (jointTemporalShift k a f)*
        (𝓕 (compactExp g hg (transportMultiplier (jointTimeLift k s)) (-1))) a

private theorem actual_joint_temporal_boundary (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (W : 𝓢'(AbsoluteTuple (k+1),ℂ))
    (hW : ∀ h, Tendsto (fun s : Fin k→ℝ=>testedPair (absoluteRegulator F k) h (realVectorCutoff s))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W h))) :
    JointTemporalBoundary F k f W := by
  let K := jointTimeRegulator F k f
  have hEx : ∃ U : 𝓢'(TemporalMomentum k,ℂ), ∀ g,
      Tendsto (fun s : Fin k→ℝ => testedPair K g (realVectorCutoff s))
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (U g)) := joint_boundary K
  obtain ⟨U,hU⟩ := hEx
  have hPair := joint_boundary_pairing F k f W U hW hU
  let D : 𝓢'(TemporalMomentum k,ℂ) := 𝓕 U
  have hD : Distribution.IsVanishingOn D (positiveTimeOrthant k)ᶜ := by
    apply orthant_vanishing
    intro i g hg δ hδ hneg
    let v : Fin k→ℝ := Pi.single i 1
    have hv (j : Fin k) : 0≤v j := by
      classical
      by_cases h : j=i <;> simp [v,Pi.single_apply,h]
    have hmul (a : TemporalMomentum k) :
        transportMultiplier (K.lift v) a = ((2*Real.pi*a i:ℝ):ℂ) := by
      rw [jointTime_multiplier F k f v a]
      have hsum : ∑ j, v j*a j=a i := by
        classical
        rw [Finset.sum_eq_single i]
        · simp [v]
        · intro j _ hj
          simp [v,Pi.single_apply,hj]
        · simp
      rw [hsum]
    have hneg' (a : TemporalMomentum k) (ha : a∈tsupport (g:TemporalMomentum k→ℂ)) :
        (transportMultiplier (K.lift v) a).re≤-(2*Real.pi*δ) := by
      rw [hmul,Complex.ofReal_re]
      linarith [mul_le_mul_of_nonneg_left (hneg a ha) (by positivity : 0≤2*Real.pi)]
    change (𝓕 U : 𝓢'(TemporalMomentum k,ℂ)) g=0
    rw [TemperedDistribution.fourier_apply]
    exact boundary_negative_compact K U hU v hv g hg (by positivity) hneg'
  refine ⟨fun g=>(hPair g).1,?_,?_,?_⟩
  · intro s hs g
    have h := testedPair_integrable K g (realVectorCutoff_mem hs)
    change Integrable (fun a=>jointValue F k f (realVectorCutoff s) a*g a) at h
    simpa only [jointValue_shift,←absolutePair_eq] using h
  · intro g hg
    have h := hD g hg
    change (𝓕 U : 𝓢'(TemporalMomentum k,ℂ)) g=0 at h
    rw [TemperedDistribution.fourier_apply,(hPair (𝓕 g)).2] at h
    exact h
  · intro s hs g hg
    have h := boundary_fourier_laplace K U hU s hs g hg
    rw [(hPair _).2] at h
    change testedPair (jointTimeRegulator F k f) (𝓕 g) (realVectorCutoff s) = _ at h
    unfold testedPair at h
    -- Only the left outer integral is the joint time pairing.
    change (∫ a, jointValue F k f (realVectorCutoff s) a * (𝓕 g) a) = _ at h
    have hL : K.lift s = jointTimeLift k s := rfl
    rw [hL] at h
    simpa only [jointValue_shift,←absolutePair_eq] using h

/-- The complete multitime boundary theorem for the standard
polynomially controlled holomorphic time tube. -/
structure FourierLaplaceBoundary (F : TimeTubeFamily) (W : DistributionFamily) : Prop where
  normalized : ∀ f : Test 0, W 0 f=f 0
  cutoff_integrable : ∀ k s, s∈positiveRealCutoffs k → ∀ f : Test (k+1),
    Integrable (fun x : AbsoluteTuple (k+1) =>
      F.eval k (fun i=>(s i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
  cutoff_limit : ∀ k (f : Test (k+1)),
    Tendsto (fun s : Fin k→ℝ => absolutePair F k s f)
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) f))
  linear_order : ∃ (m : ℕ) (A B : ℝ), 0<m ∧ 0<A ∧ 0<B ∧
    ∀ n (f : Test n), ‖W n f‖≤A*Real.exp (B*(n:ℝ)^2)*osGrowthNorm (n*m) f
  joint : ∀ k (f : Test (k+1)), JointTemporalBoundary F k f (W (k+1))

/-- Vladimirov's tempered Fourier--Laplace boundary step in OS II,
with the full independent cutoff limit and the original quantitative
growth order. The tuple consists of genuine absolute spacetime
coordinates, and the joint spectrum is on every time momentum. -/
theorem tempered_time_tube_boundary (F : TimeTubeFamily) :
    ∃! W : DistributionFamily, FourierLaplaceBoundary F W := by
  have hEx (k : ℕ) : ∃ U : 𝓢'(AbsoluteTuple (k+1),ℂ), ∀ f,
      Tendsto (fun e : Fin k→ℝ => testedPair (absoluteRegulator F k) f (realVectorCutoff e))
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (U f)) := joint_boundary (absoluteRegulator F k)
  choose Wk hWk using hEx
  let W : DistributionFamily
    | 0 => TemperedDistribution.delta (0:AbsoluteTuple 0)
    | k+1 => Wk k
  have hW0 (f : Test 0) : W 0 f=f 0 := TemperedDistribution.delta_apply _ _
  have hW (k : ℕ) (f : Test (k+1)) : Tendsto (fun s : Fin k→ℝ=>absolutePair F k s f)
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) f)) := by
    simpa only [absolutePair_eq,W] using hWk k f
  obtain ⟨A,B,hA,hB,hGrowth⟩ := absolute_uniform_growth F
  refine ⟨W,⟨hW0,absolutePair_integrable F,hW,?_,fun k f=>actual_joint_temporal_boundary F k f (Wk k) (hWk k)⟩,?_⟩
  · refine ⟨2*F.order+5,A,B,by omega,zero_lt_one.trans_le hA,hB,?_⟩
    intro n f
    cases n with
    | zero =>
      rw [hW0]
      simp only [Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,Real.exp_zero,mul_one,zero_mul]
      have h0 := osGrowthNorm_ge_weightedDerivative f (le_rfl : 0≤0) (0:AbsoluteTuple 0) Fin.elim0
      have h1 : ‖f 0‖≤osGrowthNorm 0 f := by simpa [osWeight,iteratedFDeriv_zero_apply] using h0
      exact h1.trans (le_mul_of_one_le_left (osGrowthNorm_nonneg _ _) hA)
    | succ k =>
      haveI := positiveCutoffs_neBot k
      apply le_of_tendsto (hWk k f).norm
      filter_upwards [smallCutoff_eventually k] with s hs
      exact hGrowth k f s hs
  · intro W' hW'
    funext n
    apply DFunLike.ext
    intro f
    cases n with
    | zero => rw [hW'.normalized,hW0]
    | succ k =>
      haveI := positiveCutoffs_neBot k
      exact tendsto_nhds_unique (hW'.cutoff_limit k f) (hW k f)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
