/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogOverlapEnergy
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFiniteOverlapIntegral

/-!
# The true finite angular partition controls the unweighted tail energy

On each support, the actual section partition sums to one.
The radius-zero overlap maps carry both signs of the same physical
logarithmic collar and preserve the logarithmic coordinate.
The uniform finite-component overlap comparison and the exact
Jacobian estimate then control the sum of the unweighted energies
by the sum of the squared-partition-weighted energies.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i j:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

lemma horizonSectionPoint_base (z:E):
    (p.chart i).horizonSectionPoint z=(p.chart i).horizonSectionPoint (A.logBase z):=by
  unfold horizonSectionPoint
  rw [proj4_radialScale_zero,proj4_radialScale_zero,A.angularProjection_base]

lemma tailRegion_point {T:ℝ} {z:E} (hz:z∈A.tailRegion T):
    (p.chart i).horizonSectionPoint z∈p.supportSection i∧
    A.logBase z=embed4 0 ((p.chart i).coord ((p.chart i).horizonSectionPoint z)):=by
  rcases hz.1 with ⟨v,⟨q,hq,rfl⟩,he⟩
  have h:(p.chart i).horizonSectionPoint z=q:=by
    rw [A.horizonSectionPoint_base,←he,p.basePoint_horizon i hq]
  rw [h]
  exact ⟨hq,he.symm⟩

lemma tailRegion_overlap_active {T:ℝ} {z:E} (hz:z∈A.tailRegion T)
    (hj:p.weight j ((p.chart i).horizonSectionPoint z)≠0):
    z∈A.overlapRegion (j:=j) T:=by
  obtain ⟨hq,hb⟩:=A.tailRegion_point hz
  exact ⟨⟨_,⟨hq,⟨hq.1,subset_closure hj⟩⟩,hb.symm⟩,hz.2⟩

lemma logFieldEnergy_continuousOn {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ}(hs:sgn=1∨sgn= -1):
    ContinuousOn (A.P.logFieldEnergy Γ sgn) (A.P.logDomain Γ):=by
  unfold PreparedRadialFrame.logFieldEnergy
  exact continuousOn_finsetSum _ fun s _=>(A.P.logVariation_smooth hg hΩ A.periodic hs s).continuousOn.pow 2

end HorizonShell4.AngularPartition.PreparedPiece

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField}
    (A:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i)

theorem partition_tail_lintegral_compare_of_component_energy {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (Energy:Fin p.n→ℝ→E→ℝ)
    (hE0:∀ i sgn z,0≤Energy i sgn z)
    (hEC:∀ i sgn,sgn=1∨sgn= -1→ContinuousOn (Energy i sgn) ((A i).P.logDomain Γ))
    (hEcmp:∀ i j:Fin p.n,∃ T≥0,∃ C≥0,
      ∀ z∈(A i).overlapRegion (j:=j) T,∀ sgn:ℝ,sgn=1∨sgn= -1→
        Energy i sgn z≤C*Energy j sgn ((p.chart i).helicalBlockMap (p.chart j) Ω 0 z)):
    ∃ T≥0,∃ C:ℝ≥0∞,C≠(⊤:ℝ≥0∞)∧∀ T'≥T,∀ w:ℝ→ℝ,Continuous w→(∀ t,0≤w t)→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      (∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*Energy i sgn z))≤
      C*(∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*((A i).angularWeight z)^2*Energy i sgn z)):=by
  classical
  choose T₀ hT₀ htail using fun i:Fin p.n=>(A i).tailRegion_logTail hg hΩ
  choose T₁ hT₁ C₁ hC₁ hcmp using hEcmp
  choose d hd hdet using fun i j:Fin p.n=>(A i).overlapRegion_det_lower (j:=j) hg
  let T:=∑ i:Fin p.n,(T₀ i+∑ j:Fin p.n,T₁ i j)
  let C₀:ℝ:=1+∑ i:Fin p.n,∑ j:Fin p.n,C₁ i j
  let D₀:ℝ:=1+∑ i:Fin p.n,∑ j:Fin p.n,(d i j)⁻¹
  let n:ℝ:=Fintype.card (Fin p.n)
  have hT:0≤T:=Finset.sum_nonneg fun i _=>add_nonneg (hT₀ i)
    (Finset.sum_nonneg fun j _=>hT₁ i j)
  have hC:0≤C₀:=add_nonneg zero_le_one (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>hC₁ i j)
  have hD:0≤D₀:=add_nonneg zero_le_one (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>inv_nonneg.mpr (hd i j).le)
  have hn:0≤n:=Nat.cast_nonneg _
  have hTi(i:Fin p.n):T₀ i≤T:=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>hT₁ i j)).trans
      (Finset.single_le_sum (fun x _=>add_nonneg (hT₀ x) (Finset.sum_nonneg fun j _=>hT₁ x j)) (mem_univ i))
  have hTij(i j:Fin p.n):T₁ i j≤T:=
    (Finset.single_le_sum (fun x _=>hT₁ i x) (mem_univ j)).trans
      ((le_add_of_nonneg_left (hT₀ i)).trans
        (Finset.single_le_sum (fun x _=>add_nonneg (hT₀ x) (Finset.sum_nonneg fun y _=>hT₁ x y)) (mem_univ i)))
  have hCij(i j:Fin p.n):C₁ i j≤C₀:=
    (Finset.single_le_sum (fun x _=>hC₁ i x) (mem_univ j)).trans
      ((Finset.single_le_sum (fun x _=>Finset.sum_nonneg fun y _=>hC₁ x y) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hDij(i j:Fin p.n):(d i j)⁻¹≤D₀:=
    (Finset.single_le_sum (fun x _=>inv_nonneg.mpr (hd i x).le) (mem_univ j)).trans
      ((Finset.single_le_sum (fun x _=>Finset.sum_nonneg fun y _=>inv_nonneg.mpr (hd x y).le) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  let c₀:=ENNReal.ofReal (n*C₀)
  let D:=ENNReal.ofReal D₀
  refine ⟨T,hT,(Fintype.card (Fin p.n):ℝ≥0∞)*c₀*D,ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,?_⟩
  intro T' hT' w hw hwp sgn hs
  let K:=fun i=>(A i).tailRegion T'
  let O:=fun i j=>(A i).overlapRegion (j:=j) T'
  let F:=fun i j=>(p.chart i).helicalBlockMap (p.chart j) Ω 0
  let F':=fun i j z=>(p.chart i).helicalBlockDerivative (p.chart j) Ω 0 (angularProjectionCLM z)
  let RealG:=fun i z=>w (z 1)*Energy i sgn z
  let RealH:=fun i z=>w (z 1)*((A i).angularWeight z)^2*Energy i sgn z
  let G:=fun i z=>ENNReal.ofReal (RealG i z)
  let H:=fun i z=>ENNReal.ofReal (RealH i z)
  have hKdom(i:Fin p.n):K i⊆(A i).P.logDomain Γ:=fun z hz=>
    (htail i z ⟨hz.1,hz.2.1,(hTi i |>.trans hT' |>.trans hz.2.2)⟩ sgn hs).1
  have hHC(i:Fin p.n):ContinuousOn (RealH i) (K i):=
    (((hw.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)).continuousOn.mul
      ((((A i).angularWeight_smooth Γ).continuousOn.mono (hKdom i)).pow 2)).mul
        ((hEC i sgn hs).mono (hKdom i)))
  have hmap(i j:Fin p.n):MapsTo (F i j) (O i j) (K j):=
    ((A i).overlapRegion_maps (A j) hg T').mono_right ((A j).overlapRegion_subset T')
  have hFD(i j:Fin p.n)(z:E)(hz:z∈O i j):HasFDerivAt (F i j) (F' i j z) z:=
    (A i).overlapRegion_hasFDerivAt hz
  have hmeas(i j:Fin p.n):Measurable ((O i j).indicator (H j∘F i j)):=by
    have hf:ContinuousOn (F i j) (O i j):=fun z hz=>(hFD i j z hz).continuousAt.continuousWithinAt
    have h:ContinuousOn (H j∘F i j) (O i j):=
      (ENNReal.continuous_ofReal.comp_continuousOn (hHC j)).comp hf (hmap i j)
    exact h.measurable_piecewise continuous_zero.continuousOn ((A i).overlapRegion_measurable T')
  have hpoint(i:Fin p.n)(z:E)(hz:z∈K i):
      G i z≤c₀*(∑ j:Fin p.n,(O i j).indicator (H j∘F i j) z):=by
    let q:=(p.chart i).horizonSectionPoint z
    let χ:=fun j:Fin p.n=>p.weight j q
    let E₀:=Energy i sgn z
    let E₁:=fun j=> (O i j).indicator (fun y=>RealH j (F i j y)) z
    have hq:q∈p.supportSection i:=((A i).tailRegion_point hz).1
    have hχ:∑ j:Fin p.n,χ j=1:=p.sum_one q hq.1
    have hχ0(j:Fin p.n):0≤χ j:=p.nonneg j q
    have hχsq:1≤n*(∑ j:Fin p.n,(χ j)^2):=by
      simpa only [abs_of_nonneg (hχ0 _),hχ,one_pow] using finite_abs_sum_sq_bound χ
    have hE:0≤E₀:=hE0 i sgn z
    have hE₁(j:Fin p.n):0≤E₁ j:=by
      unfold E₁
      by_cases hj:z∈O i j
      · rw [Set.indicator_of_mem hj]
        exact mul_nonneg (mul_nonneg (hwp _) (sq_nonneg _)) (hE0 j sgn _)
      · rw [Set.indicator_of_notMem hj]
    have hterm(j:Fin p.n):w (z 1)*E₀*(χ j)^2≤C₀*E₁ j:=by
      by_cases hj:χ j=0
      · rw [hj,zero_pow (by decide:2≠0),mul_zero]
        exact mul_nonneg hC (hE₁ j)
      · have ho:z∈O i j:=(A i).tailRegion_overlap_active hz hj
        have hcmp':E₀≤C₀*Energy j sgn (F i j z):=
          (hcmp i j z ⟨ho.1,ho.2.1,(hTij i j |>.trans hT' |>.trans ho.2.2)⟩ sgn hs).trans
            (mul_le_mul_of_nonneg_right (hCij i j) (hE0 j sgn _))
        have hχeq:(A j).angularWeight (F i j z)=χ j:=
          (A i).logOverlap_calibration (A j) hg ho.1 (p.weight j)
        have hF1:F i j z 1=z 1:=rfl
        rw [show E₁ j=RealH j (F i j z) from Set.indicator_of_mem ho _]
        unfold RealH
        rw [hχeq,hF1]
        calc
          _=E₀*(w (z 1)*(χ j)^2):=by ring
          _≤(C₀*Energy j sgn (F i j z))*(w (z 1)*(χ j)^2):=
            mul_le_mul_of_nonneg_right hcmp' (mul_nonneg (hwp _) (sq_nonneg _))
          _=_:=by ring
    have hsum:w (z 1)*E₀*(∑ j:Fin p.n,(χ j)^2)≤C₀*(∑ j:Fin p.n,E₁ j):=by
      rw [mul_sum,mul_sum];exact Finset.sum_le_sum fun j _=>hterm j
    have hbound:RealG i z≤(n*C₀)*(∑ j:Fin p.n,E₁ j):=by
      change w (z 1)*E₀≤_
      calc
        _≤(w (z 1)*E₀)*(n*∑ j:Fin p.n,(χ j)^2):=
          le_mul_of_one_le_right (mul_nonneg (hwp _) hE) hχsq
        _=n*(w (z 1)*E₀*(∑ j:Fin p.n,(χ j)^2)):=by ring
        _≤n*(C₀*(∑ j:Fin p.n,E₁ j)):=mul_le_mul_of_nonneg_left hsum hn
        _=_:=by ring
    have hnH:=ENNReal.ofReal_le_ofReal hbound
    rw [ENNReal.ofReal_mul (mul_nonneg hn hC),ENNReal.ofReal_sum_of_nonneg (fun j _=>hE₁ j)] at hnH
    have he(j:Fin p.n):ENNReal.ofReal (E₁ j)=(O i j).indicator (H j∘F i j) z:=by
      unfold E₁ H
      by_cases hj:z∈O i j
      · rw [Set.indicator_of_mem hj,Set.indicator_of_mem hj];rfl
      · rw [Set.indicator_of_notMem hj,Set.indicator_of_notMem hj,ENNReal.ofReal_zero]
    simpa only [G,c₀,he] using hnH
  exact finite_overlap_lintegral (volume:Measure E) K O F F' G H
    (fun i=>(A i).tailRegion_measurable T') (fun i j=>(A i).overlapRegion_measurable T')
    (fun i j z hz=>(hFD i j z hz).hasFDerivWithinAt)
    (fun i j=>(A i).overlapRegion_injective (A j) hg T') hmap d hd (fun i j z hz=>hdet i j T' z hz)
    c₀ D ENNReal.ofReal_ne_top
    (fun i j=>by rw [←ENNReal.ofReal_inv_of_pos (hd i j)];exact ENNReal.ofReal_le_ofReal (hDij i j))
    hmeas hpoint

theorem partition_tail_lintegral_compare {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ T≥0,∃ C:ℝ≥0∞,C≠(⊤:ℝ≥0∞)∧∀ T'≥T,∀ w:ℝ→ℝ,Continuous w→(∀ t,0≤w t)→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      (∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*(A i).P.logFieldEnergy Γ sgn z))≤
      C*(∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*((A i).angularWeight z)^2*(A i).P.logFieldEnergy Γ sgn z)):=by
  apply p.partition_tail_lintegral_compare_of_component_energy A hg hΩ
    (fun i=> (A i).P.logFieldEnergy Γ)
    (fun i=> (A i).P.logFieldEnergy_nonneg Γ)
    (fun i _ hs=> (A i).logFieldEnergy_continuousOn hg hΩ hs)
  intro i j
  obtain ⟨T,hT,C,hC,h⟩:=(A i).overlapRegion_energy_bound (A j) hg hΩ
  exact ⟨T,hT,C,hC,fun z hz sgn hs=>(h z hz sgn hs).1⟩

theorem partition_tail_curvature_compare {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ T≥0,∃ C:ℝ≥0∞,C≠(⊤:ℝ≥0∞)∧∀ T'≥T,∀ w:ℝ→ℝ,Continuous w→(∀ t,0≤w t)→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      (∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*(A i).P.logCurvatureEnergy Γ sgn z))≤
      C*(∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T',
        ENNReal.ofReal (w (z 1)*((A i).angularWeight z)^2*(A i).P.logCurvatureEnergy Γ sgn z)):=by
  apply p.partition_tail_lintegral_compare_of_component_energy A hg hΩ
    (fun i=> (A i).P.logCurvatureEnergy Γ)
    (fun i=> (A i).P.logCurvatureEnergy_nonneg Γ)
    (fun i _ hs=> (A i).P.logCurvatureEnergy_continuousOn hg hΩ (A i).periodic hs)
  intro i j
  obtain ⟨T,hT,C,hC,h⟩:=(A i).overlapRegion_energy_bound (A j) hg hΩ
  exact ⟨T,hT,C,hC,fun z hz sgn hs=>(h z hz sgn hs).2⟩

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
