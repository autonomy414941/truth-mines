/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapCoefficientBounds
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAngularEnergyComparison

/-!
# Uniform comparison of the actual differentiated fields on overlaps

The exact finite linear transformations of the base variations
are differentiated once in the actual scaled fields. The true
scaled-field pushforward expresses the derivative on the target
chart using its five actual first variations. On the compact
overlap all coefficients and their scaled derivatives have
uniform bounds. Every component of the transported and curvature
variation is therefore controlled by the target variation sum.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

theorem variation_overlap_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hR:0<R) (hRP:R≤P.R) (hRQ:R≤Q.R)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:MapsTo (c.helicalChartMap d Ω s) (radialCylinder U R) Q.W)
    (hov:radialCylinder U R⊆c.helicalOverlap d Ω s)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R):
    ∃ C≥1,∀ z∈K,z 1≠0→P.variationWeight Γ z≤
      C*Q.variationWeight Γ (c.helicalChartMap d Ω s z) :=by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  let F:=c.helicalChartMap d Ω s
  let J:=c.helicalJacobian d Ω s
  have hW:=radialCylinder_open hU R
  have hV:IsOpen V:=hW.inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hstrip(y:E)(hy:y∈W):c.helicalStripPoint y:=
    c.radialCylinder_is_helicalStrip hR (hWP.trans P.W_sub) hy
  have hstripQ(y:E)(hy:y∈Q.W):d.helicalStripPoint y:=
    d.radialCylinder_is_helicalStrip Q.pos_R Q.W_sub hy
  have hmap:MapsTo F V Q.V:=by
    intro y hy
    refine ⟨hWQ hy.1,?_⟩
    change F y 1≠0
    rw [show F y=c.helicalBlockMap d Ω s y from
      c.helicalChartMap_eq_block d hg.toGaussianNullVacuumData4 s (hstrip y hy.1)]
    exact hy.2
  have hUP:V⊆P.V:=fun y hy=>⟨hWP hy.1,hy.2⟩
  have hF:ContDiffOn ℝ ∞ F V:=(c.helicalChartMap_smooth d Ω s).mono (fun _ hy=>hov hy.1)
  have hframe:∀ y∈V,J y*P.boost Γ y=Q.boost Γ (F y)*J y:=fun y hy=>
    P.preparedBoost_helical Q hg s hU hR hRP hRQ hWP hWQ hov hstrip
      (fun y hy=>hstripQ _ (hWQ hy)) hy.1
  have hjBound(a b:I):ContDiffOn ℝ ∞ (fun y=>J y a b) W:=
    (c.helicalJacobian_smooth d Ω s a b).mono hov
  obtain ⟨B,hB,hBb⟩:=finite_continuous_uniform_bound hK
    (f:=fun q:I×I=>fun y=>J y q.1 q.2)
    (fun q=>(hjBound q.1 q.2).continuousOn.mono hKW)
  obtain ⟨A,hA,hAb⟩:=c.baseOverlapCoeff_compact_bounds d hg s hR hU (hWP.trans P.W_sub) hov hK hKW
  let M:=A+5*B
  have hM:1≤M:=by unfold M;linarith
  have hbaseCoeff(a b:BaseVariationIndex):ContDiffOn ℝ ∞ (fun y=>baseOverlapCoeff (J y) a b) V:=
    (c.baseOverlapCoeff_smooth d hg.toGaussianNullVacuumData4 s a b).mono fun _ hy=>hov hy.1
  have hrel(a:BaseVariationIndex)(y:E)(hy:y∈V):
      P.baseVariation Γ a y=∑ j:BaseVariationIndex,
        baseOverlapCoeff (J y) a j*Q.baseVariation Γ j (F y):=
    P.baseOverlap_linear_relation Q hg hΩ s hV hUP hmap (fun _ hy=>hov hy.1) hframe hy a
  have hE(y:E)(hy:y∈V):J y*c.scaledFrameMatrix Γ y=
      d.scaledFrameMatrix Γ (F y)*J y:=
    c.scaledFrame_helical_cross d hg s hV Q.V_open (fun _ ho=>hov ho.1) hmap
      (fun _ ho=>hstrip _ ho.1) (fun _ ho=>hstripQ _ ho.1)
      ((c.chartCalibration_smooth hg.smooth_Γ P.W_sub).mono (fun _ ho=>(hUP ho).1))
      ((d.chartCalibration_smooth hg.smooth_Γ Q.W_sub).mono inter_subset_left) hy
  have hpush(y:E)(hy:y∈V)(i:I):
      fderiv ℝ F y (c.chartScaledFrame Γ y i)=
        ∑ l:I,J y l i • d.chartScaledFrame Γ (F y) l:=by
    let X:=c.chartScaledFrame Γ y i
    have hh:fderiv ℝ F y X=J y *ᵥ X:=by
      rw [←sum_e X,map_sum,Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun a _=>by
        rw [map_smul,Matrix.mulVec_smul]
        congr 1
        funext b
        rw [←c.helicalJacobian_entry d Ω s (hov hy.1) b a]
        simp [Matrix.mulVec,dotProduct,e,Pi.single_apply]
        rfl
    rw [hh]
    funext a
    have he:=congrFun (congrFun (hE y hy) a) i
    change (∑ b:I,J y a b*c.chartScaledFrame Γ y i b)=
      ∑ b:I,d.chartScaledFrame Γ (F y) b a*J y b i at he
    unfold X
    rw [Matrix.mulVec,dotProduct,he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun l _=>mul_comm _ _
  let n:ℝ:=Fintype.card BaseVariationIndex
  let m:ℝ:=Fintype.card SubsonicVariationIndex
  let C:=1+m*n*(M+M^2)
  have hn:0≤n:=Nat.cast_nonneg _
  have hm':0≤m:=Nat.cast_nonneg _
  have hC:1≤C:=by
    unfold C
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hm' hn)
      (add_nonneg (by linarith) (sq_nonneg M)))
  refine ⟨C,hC,?_⟩
  intro z hz hr
  have hv:z∈V:=⟨hKW hz,hr⟩
  let w:=Q.variationWeight Γ (F z)
  have hw:0≤w:=Q.variationWeight_nonneg Γ (F z)
  have hD(a:BaseVariationIndex)(i:I):
      |cylDirection (fun _=>fderiv ℝ F z (c.chartScaledFrame Γ z i))
          (Q.baseVariation Γ a) (F z)|≤M*w:=by
    rw [hpush z hv i,cylDirection_linear_direction (F z) (fun l=>J z l i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ l:I,B*w:=Finset.sum_le_sum fun l _=>by
        rw [abs_mul]
        have he:cylDirection (fun _=>d.chartScaledFrame Γ (F z) l)
          (Q.baseVariation Γ a) (F z)=
          cylDirection (fun y=>d.chartScaledFrame Γ y l) (Q.baseVariation Γ a) (F z):=rfl
        rw [he,Q.baseVariation_direction hg hΩ (hmap hv) l a]
        exact mul_le_mul (hBb (l,i) z hz) (Q.variation_abs_le Γ (F z) _) (abs_nonneg _) (by linarith)
      _=5*B*w:=by simp;ring
      _≤M*w:=mul_le_mul_of_nonneg_right (by unfold M;linarith) hw
  have hcmp(a:BaseVariationIndex)(i:I):
      |P.baseVariation Γ a z|≤n*M*w ∧
      |cylDirection (fun y=>c.chartScaledFrame Γ y i) (P.baseVariation Γ a) z|≤n*(M+M^2)*w:=by
    exact linearOverlap_value_derivative_bound hV Q.V_open hF hmap
      (hbaseCoeff a) (Q.baseVariation_smooth hg hΩ) (hrel a)
      (fun y=>c.chartScaledFrame Γ y i) hv hM
      (fun j=>(hAb a j z hz).1.trans (by unfold M;linarith))
      (fun j=>((hAb a j z hz).2 i hr).trans (by unfold M;linarith))
      (fun j=>Q.baseVariation_abs_le Γ j (F z)) (fun j=>hD j i)
  have hbase(a:BaseVariationIndex):|P.baseVariation Γ a z|≤n*(M+M^2)*w:=
    (hcmp a 0).1.trans (by nlinarith only [mul_nonneg (mul_nonneg hn (sq_nonneg M)) hw])
  have hder(a:BaseVariationIndex)(i:I):|P.variation Γ z (baseDerivativeIndex i a)|≤n*(M+M^2)*w:=by
    rw [←P.baseVariation_direction hg hΩ (hUP hv) i a]
    exact (hcmp a i).2
  have hterm(a:SubsonicVariationIndex):|P.variation Γ z a|≤n*(M+M^2)*w:=by
    cases a with
    | invBasis i j=>exact hbase (.inl (i,j))
    | conn a i j=>exact hbase (.inr (.inl (a,i,j)))
    | curv i j=>exact hbase (.inr (.inr (i,j)))
    | invBasisD a i j=>exact hder (.inl (i,j)) a
    | connD a b i j=>exact hder (.inr (.inl (b,i,j))) a
    | curvD a i j=>exact hder (.inr (.inr (i,j))) a
  unfold variationWeight SubsonicVariation.l1
  change ∑ a:SubsonicVariationIndex,|P.variation Γ z a|≤C*w
  calc
    _≤∑ a:SubsonicVariationIndex,n*(M+M^2)*w:=Finset.sum_le_sum fun a _=>hterm a
    _=m*n*(M+M^2)*w:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];unfold m;ring
    _≤C*w:=by unfold C;nlinarith only [hw]

def affineVariationEnergy (Γ:E4→ℝ) (z:E):ℝ :=
  ∑ a:SubsonicVariationIndex,(P.variation Γ z a)^2

lemma affineVariationEnergy_le_weight_sq (Γ:E4→ℝ) (z:E):
    P.affineVariationEnergy Γ z≤(P.variationWeight Γ z)^2 :=by
  simpa only [affineVariationEnergy,variationWeight,SubsonicVariation.l1,sq_abs]
    using (Finset.sum_sq_le_sq_sum_of_nonneg
      (s:=Finset.univ) (f:=fun a:SubsonicVariationIndex=>|P.variation Γ z a|)
      (fun _ _=>abs_nonneg _))

lemma weight_sq_le_affineVariationEnergy (Γ:E4→ℝ) (z:E):
    (P.variationWeight Γ z)^2≤(Fintype.card SubsonicVariationIndex:ℝ)*
      P.affineVariationEnergy Γ z :=
  finite_abs_sum_sq_bound (P.variation Γ z)

theorem variation_overlap_energy_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hR:0<R) (hRP:R≤P.R) (hRQ:R≤Q.R)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:MapsTo (c.helicalChartMap d Ω s) (radialCylinder U R) Q.W)
    (hov:radialCylinder U R⊆c.helicalOverlap d Ω s)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R):
    ∃ C≥0,∀ z∈K,z 1≠0→P.affineVariationEnergy Γ z≤
      C*Q.affineVariationEnergy Γ (c.helicalChartMap d Ω s z) :=by
  obtain ⟨C,hC,h⟩:=P.variation_overlap_bound Q hg hΩ s hU hR hRP hRQ hWP hWQ hov hK hKW
  refine ⟨C^2*(Fintype.card SubsonicVariationIndex:ℝ),by positivity,?_⟩
  intro z hz hr
  calc
    _≤(P.variationWeight Γ z)^2:=P.affineVariationEnergy_le_weight_sq Γ z
    _≤(C*Q.variationWeight Γ (c.helicalChartMap d Ω s z))^2:=
      pow_le_pow_left₀ (P.variationWeight_nonneg Γ z) (h z hz hr) _
    _≤_:=by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (Q.weight_sq_le_affineVariationEnergy Γ _) (sq_nonneg C)

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
