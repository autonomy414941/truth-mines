/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailIntegral
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPartitionTailEnergy

/-!
# Finite weighted integrals of the actual tail fields

The uniform comparison of nonnegative energies on the actual
overlaps becomes the real-valued energy comparison for compact
radial weights. All real integrals are genuinely integrable,
including the angular-support indicator and both signed collars.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField}
    (A:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i)

theorem finite_tail_integral_compare {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (Energy:Fin p.n→ℝ→E→ℝ)
    (hE0:∀ i sgn z,0≤Energy i sgn z)
    (hEC:∀ i sgn,sgn=1∨sgn= -1→ContinuousOn (Energy i sgn) ((A i).P.logDomain Γ))
    (hEcmp:∃ T≥0,∃ C:ℝ≥0∞,C≠(⊤:ℝ≥0∞)∧∀ T'≥T,∀ w:ℝ→ℝ,Continuous w→(∀ t,0≤w t)→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      (∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',ENNReal.ofReal (w (z 1)*Energy i sgn z))≤
      C*(∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*((A i).angularWeight z)^2*Energy i sgn z))):
    ∃ T≥0,∃ C≥0,∀ T'≥T,∀ N:ℝ,∀ w:ℝ→ℝ,Continuous w→(∀ t,0≤w t)→
      (∀ t>N,w t=0)→∀ sgn:ℝ,sgn=1∨sgn= -1→
      (∑ i:Fin p.n,∫ z in (A i).tailRegion T',w (z 1)*Energy i sgn z)≤
      C*(∑ i:Fin p.n,∫ z in (A i).tailRegion T',
        w (z 1)*((A i).angularWeight z)^2*Energy i sgn z):=by
  obtain ⟨T,hT,C,hC,hcmp⟩:=hEcmp
  choose T₀ hT₀ htail using fun i:Fin p.n=>(A i).tailRegion_logTail hg hΩ
  let T':ℝ:=T+∑ i:Fin p.n,T₀ i
  have hT':T≤T':=le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>hT₀ i)
  have hTi(i:Fin p.n):T₀ i≤T':=
    (Finset.single_le_sum (fun j _=>hT₀ j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hT)
  refine ⟨T',hT.trans hT',C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro t ht N w hw hwp hw0 sgn hs
  let K:=fun i=>(A i).tailRegion t
  let Band:=fun i=>(A i).bandRegion t N
  let F:=fun i z=>w (z 1)*Energy i sgn z
  let G:=fun i z=>w (z 1)*((A i).angularWeight z)^2*Energy i sgn z
  have hsub(i:Fin p.n):Band i⊆(A i).P.logDomain Γ:=
    fun z hz=>(htail i z ⟨hz.1.1,hz.1.2.1,((hTi i).trans ht).trans hz.1.2.2⟩ sgn hs).1
  have hFcon(i:Fin p.n):ContinuousOn (F i) (Band i):=
    (hw.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)).continuousOn.mul
      ((hEC i sgn hs).mono (hsub i))
  have hGcon(i:Fin p.n):ContinuousOn (G i) (Band i):=
    (((hw.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)).continuousOn.mul
      ((((A i).angularWeight_smooth Γ).continuousOn.mono (hsub i)).pow 2)).mul
        ((hEC i sgn hs).mono (hsub i)))
  have hzero(i:Fin p.n)(z:E)(hz:z∈K i)(hB:z∉Band i):w (z 1)=0:=
    hw0 _ (lt_of_not_ge (fun h=>hB ⟨hz,h⟩))
  have hFzero(i:Fin p.n)(z:E)(hz:z∈K i)(hB:z∉Band i):F i z=0:=by
    unfold F;rw [hzero i z hz hB,zero_mul]
  have hGzero(i:Fin p.n)(z:E)(hz:z∈K i)(hB:z∉Band i):G i z=0:=by
    unfold G;rw [hzero i z hz hB,zero_mul,zero_mul]
  have hFn(i:Fin p.n)(z:E):0≤F i z:=mul_nonneg (hwp _) (hE0 _ _ _)
  have hGn(i:Fin p.n)(z:E):0≤G i z:=mul_nonneg (mul_nonneg (hwp _) (sq_nonneg _)) (hE0 _ _ _)
  have hF(i:Fin p.n):(∫⁻ z in K i,ENNReal.ofReal (F i z))=ENNReal.ofReal (∫ z in K i,F i z):=
    (A i).finiteBand_lintegral_ofReal (hFcon i) (hFzero i) (fun z _=>hFn i z)
  have hG(i:Fin p.n):(∫⁻ z in K i,ENNReal.ofReal (G i z))=ENNReal.ofReal (∫ z in K i,G i z):=
    (A i).finiteBand_lintegral_ofReal (hGcon i) (hGzero i) (fun z _=>hGn i z)
  let f:=fun i=>∫ z in K i,F i z
  let g' :=fun i=>∫ z in K i,G i z
  have hf(i:Fin p.n):0≤f i:=integral_nonneg (hFn i)
  have hg'(i:Fin p.n):0≤g' i:=integral_nonneg (hGn i)
  have h:=hcmp t (hT'.trans ht) w hw hwp sgn hs
  change (∑ i:Fin p.n,∫⁻ z in K i,ENNReal.ofReal (F i z))≤
    C*(∑ i:Fin p.n,∫⁻ z in K i,ENNReal.ofReal (G i z)) at h
  simp_rw [hF,hG] at h
  change (∑ i:Fin p.n,ENNReal.ofReal (f i))≤C*∑ i:Fin p.n,ENNReal.ofReal (g' i) at h
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hf i),
    ←ENNReal.ofReal_sum_of_nonneg (fun i _=>hg' i),←ENNReal.ofReal_toReal hC,
    ←ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun i _=>hg' i))).mp h

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
