import OSWCorrectedScalarRprimeBundleProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.VacuumSpectrum

noncomputable section
open Set Complex MeasureTheory Filter
open scoped ComplexOrder NNReal Topology SchwartzMap FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

namespace OSWActualWightmanGap

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real exponential decay of the same transfer on the orthogonal
vacuum complement shifts its entire intrinsic holomorphic evolution.
There is no identification of the vacuum complement with the entire
Hilbert space, and no surjectivity is needed later on the Wick image. -/
theorem scaled_vacuum_evolution (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (Ω : H) (hΩ : T Ω=Ω) {m : ℝ} (hm : 0≤m)
    (hgap : ‖vacuumRestriction T Ω‖ ≤ Real.exp (-m)) :
    ∃ (S : vacuumOrthogonal Ω →L[ℂ] vacuumOrthogonal Ω) (hS : S.IsPositive) (hSn : ‖S‖ ≤ 1),
      ∀ z∈closedHalf, ∀ x : vacuumOrthogonal Ω,
        evolution T hT hn z (x:H) =
          Complex.exp (-(m:ℂ)*z) • ((evolution S hS hSn z x : vacuumOrthogonal Ω) : H) := by
  let R := vacuumRestriction T Ω
  let a : ℂ := Real.exp m
  let S := a • R
  have hp : R.IsPositive := hT.orthogonalProjectionOnto_comp (vacuumOrthogonal Ω)
  have ha : 0 ≤ a := Complex.zero_le_real.mpr (Real.exp_nonneg _)
  have hS : S.IsPositive := hp.smul_of_nonneg ha
  have hSn : ‖S‖ ≤ 1 := by
    calc
      ‖S‖ ≤ Real.exp m * ‖R‖ := by
        simpa [S,a] using (ContinuousLinearMap.opNorm_smul_le a R)
      _ ≤ Real.exp m * Real.exp (-m) :=
        mul_le_mul_of_nonneg_left hgap (Real.exp_nonneg _)
      _ = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  refine ⟨S,hS,hSn,fun z hz x=>?_⟩
  let j := (vacuumOrthogonal Ω).subtypeL
  let f (w : ℂ) := evolution T hT hn w (x:H)
  let g (w : ℂ) := Complex.exp (-(m:ℂ)*w) • j (evolution S hS hSn w x)
  have he : Differentiable ℂ (fun w : ℂ => Complex.exp (-(m:ℂ)*w)) := by fun_prop
  have hf := evolution_orbit_hol T hT hn (x:H)
  have hg : DifferentiableOn ℂ g openHalf := he.differentiableOn.smul
    (j.differentiable.comp_differentiableOn (evolution_orbit_hol S hS hSn x))
  have hfc := evolution_strong T hT hn (x:H)
  have hgc : ContinuousOn g closedHalf := he.continuous.continuousOn.smul
    (j.continuous.comp_continuousOn (evolution_strong S hS hSn x))
  have hB {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (B : K→L[ℂ]K) (hB : B.IsPositive) (hBn : ‖B‖≤1) (v : K) {w : ℂ} (hw : w∈closedHalf) :
      ‖evolution B hB hBn w v‖≤‖v‖ :=
    ((evolution B hB hBn w).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (evolution_contracts B hB hBn hw))
  have hF (w : ℂ) (hw : w∈openHalf) : ‖f w‖≤‖x‖ := by
    change ‖evolution T hT hn w (x:H)‖≤‖(x:H)‖
    exact hB T hT hn (x:H) (show 0≤w.re from (show 0<w.re from hw).le)
  have hG (w : ℂ) (hw : w∈openHalf) : ‖g w‖≤‖x‖ := by
    have hwr : 0 < w.re := hw
    have hE : ‖Complex.exp (-(m:ℂ)*w)‖≤1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      simpa [Complex.mul_re] using (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hwr.le)
    change ‖Complex.exp (-(m:ℂ)*w) • ((evolution S hS hSn w x : vacuumOrthogonal Ω) : H)‖≤‖x‖
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hE).trans
    exact hB S hS hSn x (show 0≤w.re from (show 0<w.re from hw).le)
  have hN (n : ℕ) (hn0 : 0<n) : f n=g n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    change evolution T hT hn ((k+1:ℕ):ℂ) (x:H) =
      Complex.exp (-(m:ℂ)*((k+1:ℕ):ℂ)) •
        ((evolution S hS hSn ((k+1:ℕ):ℂ) x : vacuumOrthogonal Ω) : H)
    rw [evolution_sample T hT hn,evolution_sample S hS hSn,show S=a • R from rfl,smul_pow]
    change (T^(k+1)) (x:H) =
      Complex.exp (-(m:ℂ)*((k+1:ℕ):ℂ)) • (a^(k+1) • (((R^(k+1)) x : vacuumOrthogonal Ω) : H))
    rw [vacuumRestriction_pow_coe T hT.isSelfAdjoint Ω hΩ,smul_smul]
    have hs : Complex.exp (-(m:ℂ)*((k+1:ℕ):ℂ))*a^(k+1)=1 := by
      rw [show a=Complex.exp (m:ℂ) by simp [a],←Complex.exp_nat_mul,←Complex.exp_add]
      rw [show -(m:ℂ)*((k+1:ℕ):ℂ)+((k+1:ℕ):ℂ)*(m:ℂ)=0 by ring,Complex.exp_zero]
    rw [hs,one_smul]
  exact vectors_eq_on_closed hf hg hfc hgc hF hG hN hz

open Schwinger Schwinger.Cut.Wick OSWPointJetsComplex
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum

private abbrev OneTime := EuclideanSpace ℝ (Fin 1)

private theorem finOneZero (i : Fin 1) : i=0 := by
  apply Fin.ext
  simp

private def oneTimeEquiv : ℝ ≃ₗᵢ[ℝ] OneTime :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun t => EuclideanSpace.single 0 t
          map_add' := by
            intro s t
            ext i
            rw [finOneZero i]
            simp [EuclideanSpace.single]
          map_smul' := by
            intro c t
            ext i
            rw [finOneZero i]
            simp [EuclideanSpace.single] }
      norm_map' := by intro t; simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs] }
    (by
      intro z
      refine ⟨z 0,?_⟩
      ext i
      rw [finOneZero i]
      simp [EuclideanSpace.single])

private theorem oneTimeEquiv_coord (t : ℝ) : oneTimeEquiv t 0=t := by
  change (EuclideanSpace.single (0 : Fin 1) t) 0=t
  simp [EuclideanSpace.single]

private theorem oneTimeEquiv_symm (z : OneTime) : oneTimeEquiv.symm z=z 0 := by
  have e := congrArg (fun w : OneTime => w 0) (oneTimeEquiv.apply_symm_apply z)
  simpa only [oneTimeEquiv_coord] using e

private def oneTimeTest (g : 𝓢(ℝ,ℂ)) : 𝓢(OneTime,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneTimeEquiv.symm.toContinuousLinearEquiv g

private theorem oneTimeTest_apply (g : 𝓢(ℝ,ℂ)) (z : OneTime) :
    oneTimeTest g z=g (z 0) := by
  change g (oneTimeEquiv.symm z)=_
  rw [oneTimeEquiv_symm]

private theorem oneTimeTest_fourier (g : 𝓢(ℝ,ℂ)) (t : ℝ) :
    (𝓕 (oneTimeTest g)) (oneTimeEquiv t)=(𝓕 g) t := by
  change 𝓕 (oneTimeTest g : OneTime→ℂ) (oneTimeEquiv t)=𝓕 (g : ℝ→ℂ) t
  rw [Real.fourier_eq',Real.fourier_eq']
  let P (z : OneTime) := Complex.exp (↑(-2*Real.pi*inner ℝ z (oneTimeEquiv t))*I) • oneTimeTest g z
  change (∫ z,P z)=_
  rw [←oneTimeEquiv.measurePreserving.integral_comp oneTimeEquiv.toHomeomorph.measurableEmbedding P]
  simp only [P,oneTimeEquiv.inner_map_map,oneTimeTest_apply,oneTimeEquiv_coord]

private theorem oneTimeTest_inv_fourier_neg (g : 𝓢(ℝ,ℂ)) (t : ℝ) :
    (𝓕⁻ (oneTimeTest g)) (oneTimeEquiv (-t))=(𝓕 g) t := by
  rw [SchwartzMap.fourierInv_apply_eq]
  change (𝓕 (oneTimeTest g)) (-(oneTimeEquiv (-t)))=(𝓕 g) t
  have e : -(oneTimeEquiv (-t))=oneTimeEquiv t :=
    (congrArg (fun x : OneTime => -x) (oneTimeEquiv.toLinearEquiv.map_neg t)).trans (neg_neg _)
  rw [e,oneTimeTest_fourier]

private theorem evolution_nonnegative_timePairing (T : H→L[ℂ]H)
    (hT : T.IsPositive) (hn : ‖T‖≤1) (u v : H)
    (g : 𝓢(ℝ,ℂ)) (hg : ∀ p≥0,g p=0) :
    (∫ t : ℝ,(𝓕 g) t*inner ℂ u (evolution T hT hn (-I*(t:ℂ)) v))=0 := by
  let A : Fin 1→ H →L[ℂ]H := fun _ => 1
  let C (z : OneTime) := coefficient T hT hn 0 u v 1 A z
  have hC (t : ℝ) : C (oneTimeEquiv (-t))=inner ℂ u (evolution T hT hn (-I*(t:ℂ)) v) := by
    have e : (0:ℂ)+(((-t):ℝ):ℂ)*I=-I*(t:ℂ) := by push_cast; ring
    change inner ℂ u (evolution T hT hn ((0:ℂ)+((oneTimeEquiv (-t) 0 : ℝ):ℂ)*I) ((1 : H→L[ℂ]H) v))=_
    rw [oneTimeEquiv_coord,e] <;> rfl
  have hv : ∀ p : Fin 1→ℝ,(∀ i,0≤p i) → oneTimeTest g (WithLp.toLp 2 p)=0 := by
    intro p hp
    rw [oneTimeTest_apply]
    exact hg _ (hp 0)
  have hzero := boundary_vanish T hT hn u v 1 A (oneTimeTest g) hv
  let E := (LinearIsometryEquiv.neg ℝ (E:=ℝ)).trans oneTimeEquiv
  let J (z : OneTime) := (𝓕⁻ (oneTimeTest g)) z*C z
  calc
    _ = ∫ t : ℝ,J (E t) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change (𝓕 g) t * inner ℂ u (evolution T hT hn (-I*(t:ℂ)) v)=
          (𝓕⁻ (oneTimeTest g)) (oneTimeEquiv (-t))*C (oneTimeEquiv (-t))
        rw [oneTimeTest_inv_fourier_neg,hC]
    _ = ∫ z,J z := E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding J
    _ = 0 := hzero

private theorem fourier_shifted_test (g : 𝓢(ℝ,ℂ)) (c t : ℝ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-c) g)) t =
      (𝓕 g) t*Complex.exp (((2*Real.pi*c*t:ℝ):ℂ)*I) := by
  change 𝓕 ((SchwartzMap.compSubConstCLM ℂ (-c) g):ℝ→ℂ) t =
    (𝓕 (g:ℝ→ℂ)) t*Complex.exp (((2*Real.pi*c*t:ℝ):ℂ)*I)
  simp only [Real.fourier_eq']
  let P (p : ℝ) := Complex.exp (((-2*Real.pi*(p-c)*t:ℝ):ℂ)*I)*g p
  have hin (p : ℝ) : inner ℝ p t=p*t := by simp [Real.inner_apply,mul_comm]
  calc
    _ = ∫ p : ℝ,P (p+c) := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [P,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,hin,add_sub_cancel_right,smul_eq_mul]
      congr 2
      push_cast
      ring
    _ = ∫ p : ℝ,P p := integral_add_right_eq_self P c
    _ = _ := by
      rw [←integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [P,hin,smul_eq_mul]
      have e : (((-2*Real.pi*(p-c)*t:ℝ):ℂ)*I) =
          (((-2*Real.pi*(p*t):ℝ):ℂ)*I)+(((2*Real.pi*c*t:ℝ):ℂ)*I) := by
        push_cast
        ring
      rw [e,Complex.exp_add]
      ring

/-- For the genuine scalar OS physical time translations, every
vacuum-orthogonal matrix coefficient has temporal angular-frequency
support above the same physical gap as the limiting lattice estimate.
The factor 2π only converts the Fourier convention to energy. -/
theorem physical_time_nonvacuum_energy {F : Schwinger.ScalarFamily}
    {h : Schwinger.ScalarOsterwalderSchrader F} {m : ℝ} (hm : 0≤m)
    (hGap : TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WilsonIntrinsicOSResult h m)
    (u v : vacuumOrthogonal (Schwinger.intrinsicVacuum h.reflectedTimeData))
    (g : 𝓢(ℝ,ℂ)) (hg : ∀ p : ℝ,m≤2*Real.pi*p → g p=0) :
    (∫ t : ℝ,(𝓕 g) t*inner ℂ (u:Hilb h.reflectedTimeData)
      (intrinsicPhysicalTime h.reflectedTimeData t v))=0 := by
  let d := h.reflectedTimeData
  let Ω := Schwinger.intrinsicVacuum d
  let T := Schwinger.intrinsicT d 1
  let hT := Schwinger.intrinsicT_isPositive d 1
  let hn := Schwinger.intrinsicT_norm d 1
  have hΩ := Schwinger.intrinsicT_vacuum d 1
  have hGap' : ‖vacuumRestriction T Ω‖≤Real.exp (-m) := by
    apply (real_spectrum_subset_iff_norm_le (vacuumRestriction T Ω)
      (hT.orthogonalProjectionOnto_comp (vacuumOrthogonal Ω)) (Real.exp_nonneg _)).mp
    simpa [T,Ω,d] using hGap.physical_gap 1
  obtain ⟨S,hS,hSn,hZ⟩ := scaled_vacuum_evolution T hT hn Ω hΩ hm hGap'
  let c := m/(2*Real.pi)
  have hc : 2*Real.pi*c=m := by dsimp [c]; field_simp [Real.pi_ne_zero]
  let G := SchwartzMap.compSubConstCLM ℂ (-c) g
  have hG (p : ℝ) (hp : 0≤p) : G p=0 := by
    rw [show G p=g (p+c) by simp [G,SchwartzMap.compSubConstCLM_apply]]
    apply hg
    rw [mul_add,hc]
    exact le_add_of_nonneg_left (by positivity)
  have hz (t : ℝ) : -I*(t:ℂ)∈closedHalf := by
    change 0≤(-I*(t:ℂ)).re
    simp [Complex.mul_re]
  have hCoeff (t : ℝ) :
      inner ℂ (u:Hilb d) (intrinsicPhysicalTime d t v)=
        Complex.exp (((2*Real.pi*c*t:ℝ):ℂ)*I)*inner ℂ u (evolution S hS hSn (-I*(t:ℂ)) v) := by
    unfold intrinsicPhysicalTime Schwinger.Cut.Wick.intrinsicHol
    rw [hZ _ (hz t) v,inner_smul_right]
    have he : Complex.exp (-(m:ℂ)*(-I*(t:ℂ))) =
        Complex.exp (((2*Real.pi*c*t:ℝ):ℂ)*I) := by
      congr 1
      rw [hc]
      push_cast
      ring
    rw [he]
    rfl
  calc
    _ = ∫ t : ℝ,(𝓕 G) t*inner ℂ u (evolution S hS hSn (-I*(t:ℂ)) v) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [hCoeff, fourier_shifted_test]
      ring
    _ = 0 := evolution_nonnegative_timePairing S hS hSn u v G hG

open BorchersSchwartzProbe

/-- The nonvacuum gap belongs to the actual Wightman GNS translation
coefficients for the same Wilson scaling, not to a substitute time
group or to a larger chosen subspace. The isometry need not be onto. -/
theorem wick_GNS_nonvacuum_energy {F : ScalarFamily}
    {h : ScalarOsterwalderSchrader F} {m : ℝ} (hm : 0≤m)
    (hGap : TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WilsonIntrinsicOSResult h m)
    {W : ScalarFamily} (hPos : PositiveWightman W) (hInv : WInvariant W)
    (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hT : G.timeAction=intrinsicPhysicalTime h.reflectedTimeData)
    (hVac : G.q 0 vacuumTest=intrinsicVacuum h.reflectedTimeData)
    (u v : vacuumOrthogonal (Omega hPos : BorchersSchwartzProbe.H hPos))
    (g : 𝓢(ℝ,ℂ)) (hg : ∀ p : ℝ,m≤2*Real.pi*p → g p=0) :
    (∫ t : ℝ,(𝓕 g) t*inner ℂ (u:BorchersSchwartzProbe.H hPos) (poincareU hPos hInv (realTranslation (timeVector t)) v))=0 := by
  let Ω := intrinsicVacuum h.reflectedTimeData
  obtain ⟨J,eΩ,hJT⟩ := actualWick_timeEmbedding_vacuum G hPos hInv Ω hVac
  let j (x : vacuumOrthogonal (Omega hPos : BorchersSchwartzProbe.H hPos)) : vacuumOrthogonal Ω :=
    ⟨J (x:BorchersSchwartzProbe.H hPos),Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [←eΩ,J.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)⟩
  have e (t : ℝ) :
      inner ℂ (u:BorchersSchwartzProbe.H hPos) (poincareU hPos hInv (realTranslation (timeVector t)) v)=
        inner ℂ (j u:Hilb h.reflectedTimeData) (intrinsicPhysicalTime h.reflectedTimeData t (j v)) := by
    rw [←J.inner_map_map, hJT, hT]
  simp_rw [e]
  exact physical_time_nonvacuum_energy hm hGap (j u) (j v) g hg

#print axioms scaled_vacuum_evolution
#print axioms physical_time_nonvacuum_energy
#print axioms wick_GNS_nonvacuum_energy
end OSWActualWightmanGap
