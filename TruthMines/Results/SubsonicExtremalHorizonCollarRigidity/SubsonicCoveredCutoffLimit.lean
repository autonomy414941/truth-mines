/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCoveredCutoffEstimate
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPartitionTailLimit
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCollarFromTailAE
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailMomentMeasure

/-!
# Removal of the cutoffs on the true finite logarithmic cover

The real compact-band estimates are transferred to nonnegative
Lebesgue integrals. The upper strip is enlarged only after that
transfer. The fixed small positive phase coefficient and a common
large logarithmic radius guarantee the slope floor for the full
tail, uniformly in the outer cutoff and all sufficiently large
regularizer indices. The already-proved ordered limit then gives
pointwise vanishing and the metric time derivative on a genuine
two-sided collar.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField}
    (A:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i)

theorem covered_cutoff_to_lintegral {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {α β ε T C:ℝ} {N:ℕ}
    (hε:0<ε) (hC:0≤C) (hN:T+1≤(N:ℝ)-1)
    (hd:∀ i:Fin p.n,(A i).tailRegion T⊆(A i).P.logDomain Γ)
    (hreal:(∑ i:Fin p.n,(A i).fullTailMass Γ sgn T (cutoffPhaseWeight α β ε T N))≤
        C*(∑ i:Fin p.n,(A i).tailBoundaryEnergy Γ sgn α β ε T N)):
    let F:=p.tailPhaseEnergy A Γ sgn α β ε
    (∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T,ENNReal.ofReal ((tailCutoff T N (z 1))^2)*F i z)≤
      ENNReal.ofReal C*((∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩{z:E|z 1≤T+1}),F i z)+
        (∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩{z:E|(N:ℝ)-1≤z 1}),F i z)):=by
  intro F
  let w:=cutoffPhaseWeight α β ε T N
  let Ephase:=fun z:E=>Real.exp (subsonicLogPhase α β ε (z 1))^2
  let G:=fun i=>(A i).P.logFieldEnergy Γ sgn
  let L:=fun i=>(A i).tailRegion T∩{z:E|z 1≤T+1}
  let U:=fun i=>(A i).tailRegion T∩{z:E|z 1∈Icc ((N:ℝ)-1) N}
  let Up:=fun i=>(A i).tailRegion T∩{z:E|(N:ℝ)-1≤z 1}
  let X:=fun i=>(A i).fullTailMass Γ sgn T w
  let Rl:=fun i=>(A i).lowerTailBoundary Γ sgn α β ε T
  let Ru:=fun i=>(A i).upperTailBoundary Γ sgn α β ε T N
  have hw0:∀ t,0≤w t:=cutoffPhaseWeight_nonneg _ _ _ _ _
  have hwc:Continuous w:=(cutoffPhaseWeight_smooth _ _ _ _ _ hε).continuous
  have hE:Continuous Ephase:=
    (((cylLogPhase_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε).smooth.exp).pow 2).continuous
  have hG0(i:Fin p.n)(z:E):0≤G i z:=(A i).P.logFieldEnergy_nonneg Γ sgn z
  have hGc(i:Fin p.n):ContinuousOn (G i) ((A i).tailRegion T):=
    ((A i).logFieldEnergy_continuousOn hg hΩ hs).mono (hd i)
  have hX0(i:Fin p.n):0≤X i:=integral_nonneg fun z=>mul_nonneg (hw0 _) (hG0 i z)
  have hRl0(i:Fin p.n):0≤Rl i:=integral_nonneg fun z=>mul_nonneg (sq_nonneg _) (hG0 i z)
  have hRu0(i:Fin p.n):0≤Ru i:=integral_nonneg fun z=>mul_nonneg (sq_nonneg _) (hG0 i z)
  have hXeq(i:Fin p.n):
      (∫⁻ z in (A i).tailRegion T,ENNReal.ofReal ((tailCutoff T N (z 1))^2)*F i z)=ENNReal.ofReal (X i):=by
    have h:(∫⁻ z in (A i).tailRegion T,ENNReal.ofReal (w (z 1)*G i z))=
        ENNReal.ofReal (X i):=(A i).finiteBand_lintegral_ofReal
      (((hwc.comp (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous).continuousOn).mul
        ((hGc i).mono inter_subset_left))
      (fun z hz hb=>by
        have ht:(N:ℝ)<z 1:=lt_of_not_ge (fun hh=>hb ⟨hz,hh⟩)
        rw [cutoffPhaseWeight_zero_upper α β ε T N ht,mul_zero])
      (fun z _=>mul_nonneg (hw0 _) (hG0 i z))
    refine (lintegral_congr fun z=>?_).trans h
    unfold F tailPhaseEnergy w cutoffPhaseWeight
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1;ring
  have hL(i:Fin p.n):IsCompact (L i):=(A i).bandRegion_compact T (T+1)
  have hU(i:Fin p.n):IsCompact (U i):=by
    have he:U i=(A i).bandRegion T N∩{z:E|(N:ℝ)-1≤z 1}:=by
      ext z;simp only [U,PreparedPiece.bandRegion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_Icc]
      tauto
    rw [he]
    exact ((A i).bandRegion_compact T N).inter_right
      (isClosed_le continuous_const (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hLeq(i:Fin p.n):(∫⁻ z in L i,F i z)=ENNReal.ofReal (Rl i):=by
    have hi:=((hE.continuousOn).mul ((hGc i).mono (show L i⊆(A i).tailRegion T from inter_subset_left))).integrableOn_compact (hL i)
    have hn:0≤ᵐ[volume.restrict (L i)] (fun z=>Ephase z*G i z):=
      ae_of_all _ fun z=>mul_nonneg (sq_nonneg _) (hG0 i z)
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  have hUeq(i:Fin p.n):(∫⁻ z in U i,F i z)=ENNReal.ofReal (Ru i):=by
    have hi:=((hE.continuousOn).mul ((hGc i).mono (show U i⊆(A i).tailRegion T from inter_subset_left))).integrableOn_compact (hU i)
    have hn:0≤ᵐ[volume.restrict (U i)] (fun z=>Ephase z*G i z):=
      ae_of_all _ fun z=>mul_nonneg (sq_nonneg _) (hG0 i z)
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  have hR(i:Fin p.n):Rl i+Ru i=(A i).tailBoundaryEnergy Γ sgn α β ε T N:=rfl
  have hRN:0≤∑ i:Fin p.n,Rl i+Ru i:=Finset.sum_nonneg fun i _=>add_nonneg (hRl0 i) (hRu0 i)
  have h:=ENNReal.ofReal_le_ofReal hreal
  change ENNReal.ofReal (∑ i:Fin p.n,X i)≤ENNReal.ofReal (C*(∑ i:Fin p.n,(Rl i+Ru i))) at h
  rw [ENNReal.ofReal_mul hC,Finset.sum_add_distrib,
    ENNReal.ofReal_add (Finset.sum_nonneg fun i _=>hRl0 i) (Finset.sum_nonneg fun i _=>hRu0 i),
    ENNReal.ofReal_sum_of_nonneg (fun i _=>hX0 i),
    ENNReal.ofReal_sum_of_nonneg (fun i _=>hRl0 i),
    ENNReal.ofReal_sum_of_nonneg (fun i _=>hRu0 i)] at h
  simp_rw [hXeq]
  rw [←show (∑ i:Fin p.n,∫⁻ z in L i,F i z)=(∑ i:Fin p.n,ENNReal.ofReal (Rl i)) from Finset.sum_congr rfl fun i _=>hLeq i,
    ←show (∑ i:Fin p.n,∫⁻ z in U i,F i z)=(∑ i:Fin p.n,ENNReal.ofReal (Ru i)) from Finset.sum_congr rfl fun i _=>hUeq i] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun i _=>
    lintegral_mono_measure (Measure.restrict_mono (show U i⊆Up i from fun _ hz=>⟨hz.1,hz.2.1⟩) le_rfl)) _) zero_le)

theorem prepared_cover_time_zero {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ ε:ℝ,0<ε∧ε≤S.r₀∧∀ x∈S.collar ε,∀ a b:I,D 0 (fun y=>g y a b) x=0:=by
  classical
  let η:=min (δ/8) (1/8)
  have hη:0<η:=lt_min (by linarith [hg.margin_pos]) (by norm_num)
  choose B using fun i:Fin p.n=>(A i).exists_positiveCylinder hg hΩ
  let A':=fun i=>(B i).asPreparedPiece
  obtain ⟨T₀,hT₀,L,hL,C,hC,he⟩:=p.covered_cutoff_estimate B hg hΩ hη (min_le_left _ _) (min_le_right _ _)
  choose Td hTd hdom using fun i:Fin p.n=>(A' i).tailRegion_logTail hg hΩ
  choose Tm hTm hmom using fun i:Fin p.n=>(A' i).tailRegion_polynomial_moments hg hΩ
  let P:=HorizonShell4.period Ω
  have hP:0<P:=HorizonShell4.period_pos hΩ
  let β:=1/(4*(1+P))
  have hβ:0<β:=by positivity
  have hβP:4*β^2*P^2≤1/2:=by
    have hh:β*P≤1/4:=by
      unfold β
      rw [div_mul_eq_mul_div,one_mul]
      apply (div_le_iff₀ (by positivity:0<4*(1+P))).2
      linarith
    nlinarith [mul_nonneg hβ.le hP.le,mul_nonneg (mul_nonneg hβ.le hP.le) (sub_nonneg.mpr hh)]
  obtain ⟨Ts,hTs,hslope⟩:=subsonicLogSlope_sequence_floor hβ hL
  let T:=T₀+Ts+(∑ i:Fin p.n,Td i)+(∑ i:Fin p.n,Tm i)
  have hsd:0≤∑ i:Fin p.n,Td i:=Finset.sum_nonneg fun i _=>hTd i
  have hsm:0≤∑ i:Fin p.n,Tm i:=Finset.sum_nonneg fun i _=>hTm i
  have hT₀':T₀≤T:=by unfold T;linarith
  have hTs':Ts≤T:=by unfold T;linarith
  have hTd'(i:Fin p.n):Td i≤T:=
    (Finset.single_le_sum (fun j _=>hTd j) (Finset.mem_univ i)).trans (by unfold T;linarith)
  have hTm'(i:Fin p.n):Tm i≤T:=
    (Finset.single_le_sum (fun j _=>hTm j) (Finset.mem_univ i)).trans (by unfold T;linarith)
  have hae:∀ sgn:ℝ,sgn=1∨sgn= -1→∀ i:Fin p.n,
      ∀ᵐ z∂(volume.restrict ((A' i).tailRegion T)),T+1<z 1→(A' i).P.logFieldEnergy Γ sgn z=0:=by
    intro sgn hs
    have hd(i:Fin p.n):(A' i).tailRegion T⊆(A' i).P.logDomain Γ:=
      fun z hz=>(hdom i z ⟨hz.1,hz.2.1,(hTd' i).trans hz.2.2⟩ sgn hs).1
    apply p.partition_tail_limit_ae A' hg hΩ hs hβ hC hd
      (fun i n=>hmom i T (hTm' i) sgn hs n)
    intro α hα
    filter_upwards [hslope α hα] with n hn
    have hε:0<β/(n:ℝ):=div_pos hβ (Nat.cast_pos.mpr hn.1)
    obtain ⟨N₀,hN₀⟩:=exists_nat_gt (T+2)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN':T+1≤(N:ℝ)-1:=by
      have h: (N₀:ℝ)≤(N:ℝ):=by exact_mod_cast hN
      linarith
    apply p.covered_cutoff_to_lintegral A' hg hΩ hs hε hC hN' hd
    exact he T hT₀' α β (β/(n:ℝ)) hα hβ hε hβP
      (fun t ht=>hn.2 t (hTs'.trans ht)) N hN' sgn hs
  exact p.collar_time_zero_of_tail_ae A' hg hΩ T hae

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
