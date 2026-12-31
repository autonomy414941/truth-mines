/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularBoostConnection
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameTensor
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveAlgebra5

/-!
# Smooth true curvature of the boosted parallel frame

Curvature is computed from the regular actual connection matrices,
their first scaled derivatives, and the true frame brackets. This
regularizes the whole curvature tensor, not just its generator
derivative. The last two curvature slots are transformed by the same
matrix P as the actual boosted frame; the acted-on and output slots
are already in that frame.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- A full mixed Riemann tensor transformation expressed in the
matrix-curvature order. -/
lemma frameTensor_curvature_matrices (B:Matrix I I ℝ) (C:I→I→Matrix I I ℝ)
    (k:I) (j:Fin 3→I) :
    frameTensor B (fun p l=>C (l 1) (l 2) p (l 0)) k j =
      ∑ a:I,∑ b:I,B a (j 1)*B b (j 2)*((B⁻¹)*C a b*B) k (j 0) := by
  have he(p:I):lowerPull (fun i l=>B i l)
      (fun (p:I) (l:Fin 3→I)=>C (l 1) (l 2) p (l 0)) p j =
        ∑ l:I,∑ a:I,∑ b:I,B l (j 0)*B a (j 1)*B b (j 2)*C a b p l := by
    unfold lowerPull
    rw [sum_fin_cons]
    apply Finset.sum_congr rfl
    intro l _
    rw [sum_fin_cons]
    apply Finset.sum_congr rfl
    intro a _
    rw [sum_fin_cons]
    apply Finset.sum_congr rfl
    intro b _
    simp [lowerWeight,Fin.prod_univ_three,Fin.cons_zero,Fin.cons_succ]
    rfl
  unfold frameTensor mixedPull vectorPush
  simp only [he]
  change (∑ p:I,B⁻¹ k p*(∑ l:I,∑ a:I,∑ b:I,
      B l (j 0)*B a (j 1)*B b (j 2)*C a b p l))=
    ∑ a:I,∑ b:I,B a (j 1)*B b (j 2)*(∑ l:I,(∑ p:I,B⁻¹ k p*C a b p l)*B l (j 0))
  simp only [Finset.mul_sum,Finset.sum_mul]
  let t (p l a b:I):ℝ:=B⁻¹ k p*(B l (j 0)*B a (j 1)*B b (j 2)*C a b p l)
  change (∑ p:I,∑ l:I,∑ a:I,∑ b:I,t p l a b)=_
  calc
    _=∑ l:I,∑ p:I,∑ a:I,∑ b:I,t p l a b:=Finset.sum_comm
    _=∑ l:I,∑ a:I,∑ p:I,∑ b:I,t p l a b:=
      Finset.sum_congr rfl fun l _=>Finset.sum_comm
    _=∑ a:I,∑ l:I,∑ p:I,∑ b:I,t p l a b:=Finset.sum_comm
    _=∑ a:I,∑ l:I,∑ b:I,∑ p:I,t p l a b:=
      Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun l _=>Finset.sum_comm
    _=∑ a:I,∑ b:I,∑ l:I,∑ p:I,t p l a b:=
      Finset.sum_congr rfl fun a _=>Finset.sum_comm
    _=_:=Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>
      Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun p _=>by unfold t;ring

lemma connectionAlong_scaledSum (C:I→MetricField) (E0:I→E→E) (v:I→ℝ) (z:E) :
    connectionAlong C (fun y=>∑ l:I,v l • E0 l y) z=
      ∑ l:I,v l • connectionAlong C (E0 l) z := by
  ext a b
  change (∑ i:I,(∑ l:I,v l*E0 l z i)*C i z a b)=
    ∑ l:I,v l*(∑ i:I,E0 l z i*C i z a b)
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun i _=>by ring

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def regularScaledCurvature (g:MetricField) (Γ:E4→ℝ) (F:E→FrameColumns) (i j:I) (z:E) :
    Matrix I I ℝ :=
  let A:=c.regularBoostConnection g Γ F
  let DA:Matrix I I ℝ:=fun a b=>c.regularScaledDerivative Γ i (fun y=>A j y a b) z
  let DB:Matrix I I ℝ:=fun a b=>c.regularScaledDerivative Γ j (fun y=>A i y a b) z
  DA-DB+A i z*A j z-A j z*A i z-∑ l:I,scaledStructure i j l • A l z

def regularBoostedCurvature (g:MetricField) (Γ:E4→ℝ) (F:E→FrameColumns) (z:E)
    (k:I) (j:Fin 3→I) : ℝ :=
  let P:=c.regularParallelBasis Γ F z
  ∑ a:I,∑ b:I,P a (j 1)*P b (j 2)*c.regularScaledCurvature g Γ F a b z k (j 0)

theorem regularScaledCurvature_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0) (i j a b:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularScaledCurvature g Γ F i j z a b) := by
  have ho:=radialCylinder_open hU R
  have hA:=c.regularBoostConnection_allGeneratorFlat hg hΩ hU hsub hF h0 h1 hdP
  have hD(i j a b:I):AllGeneratorFlat (radialCylinder U R)
      (c.regularScaledDerivative Γ i (fun y=>c.regularBoostConnection g Γ F j y a b)) :=
    c.regularScaledDerivative_flat hg hU hsub (hA j a b) i
  unfold regularScaledCurvature
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact (((hD i j a b).sub ho (hD j i a b)).add ho
    (AllGeneratorFlat.sum ho univ fun l _=>(hA i a l).mul ho (hA j l b))).sub ho
      (AllGeneratorFlat.sum ho univ fun l _=>(hA j a l).mul ho (hA i l b)) |>.sub ho
        (AllGeneratorFlat.sum ho univ fun l _=>(AllGeneratorFlat.const ho (scaledStructure i j l)).mul ho (hA l a b))

theorem regularBoostedCurvature_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0) (i:I) (j:Fin 3→I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularBoostedCurvature g Γ F z i j) := by
  have ho:=radialCylinder_open hU R
  have hP(a b:I):AllGeneratorFlat (radialCylinder U R) (fun y=>c.regularParallelBasis Γ F y a b) :=
    c.regularParallelBasis_allGeneratorFlat hg hU hsub hF h0 h1 b a
  unfold regularBoostedCurvature
  exact AllGeneratorFlat.sum ho univ fun a _=>AllGeneratorFlat.sum ho univ fun b _=>
    ((hP a (j 1)).mul ho (hP b (j 2))).mul ho
      (c.regularScaledCurvature_allGeneratorFlat hg hΩ hU hsub hF h0 h1 hdP a b i (j 0))

theorem regularScaledCurvature_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i j:I) :
    c.regularScaledCurvature g Γ F i j z=
      ∑ a:I,∑ b:I,(c.chartScaledFrame Γ z i a*c.chartScaledFrame Γ z j b) •
        ((c.boostedParallelFrame Γ F z)⁻¹*
          connectionMatrixCurvature (coordinateLCMatrix (c.metric g)) a b z*c.boostedParallelFrame Γ F z) := by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  let P:=c.regularParallelBasis Γ F
  let B:=c.boostedParallelFrame Γ F
  let G:=coordinateLCMatrix (c.metric g)
  let E0:=fun i y=>c.chartScaledFrame Γ y i
  let CA:=coordinateMovingConnection G B
  let A:=c.regularBoostConnection g Γ F
  have ho:=radialCylinder_open hU R
  have hv:IsOpen V:=ho.inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hzv:z∈V:=⟨hz,hr⟩
  have hS(a b:I):ContDiffOn ℝ ∞ (fun y=>E0 b y a) V:=c.scaledFrameMatrix_smooth hg hsub hU a b
  have hFs:ContDiffOn ℝ ∞ F W:=
    contDiffOn_pi.mpr fun a=>contDiffOn_pi.mpr fun b=>((allGeneratorFlat_iff ho).mp (hF a b)).1
  have hP(a b:I):ContDiffOn ℝ ∞ (fun y=>P y a b) V:=
    (((allGeneratorFlat_iff ho).mp
      (c.regularParallelBasis_allGeneratorFlat hg hU hsub hF h0 h1 b a)).1).mono inter_subset_left
  have hfac(y:E)(hy:y∈V):B y=c.scaledFrameMatrix Γ y*P y:=
    c.boostedParallelFrame_factor hg hU hsub hFs h0 h1 hy.1 hy.2
  have hB(a b:I):ContDiffOn ℝ ∞ (fun y=>B y a b) V := by
    refine (show ContDiffOn ℝ ∞ (fun y=>∑ l:I,E0 l y a*P y l b) V from
      ContDiffOn.sum fun l _=>(hS a l).mul (hP l b)).congr ?_
    intro y hy
    rw [hfac y hy]
    rfl
  have hdB(y:E)(hy:y∈V):(B y).det≠0 := by
    rw [hfac y hy,Matrix.det_mul]
    exact mul_ne_zero (c.scaledFrameMatrix_det_ne_zero hy.2 (c.chartCalibration_pos hg hsub hy.1).ne')
      (hdP y hy.1)
  have hG(a b d:I):ContDiffOn ℝ ∞ (fun y=>G a y b d) V :=
    (((allGeneratorFlat_iff c.spacetimeDomain_open).mp
      (c.chartConnection_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ b a d)).1).mono fun _ hy=>hsub hy.1
  have hCA(a b d:I):ContDiffOn ℝ ∞ (fun y=>CA a y b d) V :=
    coordinateMovingConnection_smooth hv hG hB hdB a b d
  have hAeq(l:I)(y:E)(hy:y∈V):connectionAlong CA (E0 l) y=A l y :=
    c.regularBoostConnection_eq hg hΩ hU hsub hF h0 h1 hdP hy.1 hy.2 l
  have hDA(l m:I):matrixDirection (E0 l) (connectionAlong CA (E0 m)) z=
      (fun a b=>c.regularScaledDerivative Γ l (fun y=>A m y a b) z : Matrix I I ℝ) := by
    rw [matrixDirection_congr hv (hAeq m) hzv]
    ext a b
    exact (c.regularScaledDerivative_eq hU
      (c.regularBoostConnection_allGeneratorFlat hg hΩ hU hsub hF h0 h1 hdP m a b) hz hr l).symm
  have hbr:connectionAlong CA (cylBracket (E0 i) (E0 j)) z=
      ∑ l:I,scaledStructure i j l • A l z := by
    have he:=c.chartScaledFrame_bracket hg hU hsub hz hr i j
    change cylBracket (E0 i) (E0 j) z=∑ l:I,scaledStructure i j l • E0 l z at he
    have hb:connectionAlong CA (cylBracket (E0 i) (E0 j)) z=
        connectionAlong CA (fun y=>∑ l:I,scaledStructure i j l • E0 l y) z := by
      unfold connectionAlong
      rw [he]
    rw [hb,connectionAlong_scaledSum]
    exact Finset.sum_congr rfl fun l _=>by rw [hAeq l z hzv]
  have h:=connectionAlong_curvature hv hCA (fun a=>hS a i) (fun a=>hS a j) hzv
  rw [hDA,hDA,hAeq _ z hzv,hAeq _ z hzv,hbr] at h
  change _=∑ a:I,∑ b:I,(E0 i z a*E0 j z b) •
    connectionMatrixCurvature (coordinateMovingConnection G B) a b z at h
  simp_rw [coordinateMovingConnection_curvature hv hG hB hdB hzv] at h
  exact h

/-- The actual full boosted tensor agrees with the smooth expression
off both signed horizons. -/
theorem regularBoostedCurvature_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i:I) (j:Fin 3→I) :
    c.regularBoostedCurvature g Γ F z i j=
      c.affineFrameRiemann g (c.boostedParallelFrame Γ F z) z i j := by
  let P:=c.regularParallelBasis Γ F z
  let B:=c.boostedParallelFrame Γ F z
  let A:=c.scaledFrameMatrix Γ z
  let C:=fun a b=>connectionMatrixCurvature (coordinateLCMatrix (c.metric g)) a b z
  have hFs:ContDiffOn ℝ ∞ F (radialCylinder U R):=
    contDiffOn_pi.mpr fun a=>contDiffOn_pi.mpr fun b=>
      ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp (hF a b)).1
  have hB:B=A*P:=c.boostedParallelFrame_factor hg hU hsub hFs h0 h1 hz hr
  have hC(p:I)(l:Fin 3→I):
      c.affineRiemann g z p l=C (l 1) (l 2) p (l 0) := by
    unfold affineRiemann C connectionMatrixCurvature coordinateLCMatrix matrixPartial Coordinate.riemann Γc
    change _=(D (l 1) (fun y=>Coordinate.christoffel D (c.metric g) y p (l 2) (l 0)) z-
      D (l 2) (fun y=>Coordinate.christoffel D (c.metric g) y p (l 1) (l 0)) z)+
      (∑ x:I,Coordinate.christoffel D (c.metric g) z p (l 1) x*Coordinate.christoffel D (c.metric g) z x (l 2) (l 0))-
      ∑ x:I,Coordinate.christoffel D (c.metric g) z p (l 2) x*Coordinate.christoffel D (c.metric g) z x (l 1) (l 0)
    rw [Finset.sum_sub_distrib]
    ring
  unfold affineFrameRiemann
  rw [show c.affineRiemann g z=(fun p l=>C (l 1) (l 2) p (l 0)) from funext fun p=>funext fun l=>hC p l,
    frameTensor_curvature_matrices]
  change _=∑ a:I,∑ b:I,B a (j 1)*B b (j 2)*(B⁻¹*C a b*B) i (j 0)
  unfold regularBoostedCurvature
  simp_rw [c.regularScaledCurvature_eq hg hΩ hU hsub hF h0 h1 hdP hz hr,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  let N:Matrix I I ℝ:=fun a b=>P a (j 1)*P b (j 2)
  let X:Matrix I I ℝ:=fun a b=>(B⁻¹*C a b*B) i (j 0)
  change (∑ a:I,∑ b:I,N a b*(∑ p:I,∑ q:I,A p a*A q b*X p q))=
    ∑ a:I,∑ b:I,B a (j 1)*B b (j 2)*X a b
  rw [TruthMines.Results.FiveDimDegenerateHawkingRigidity.frame_contraction5]
  have hN(a b:I):(A*N*Aᵀ) a b=B a (j 1)*B b (j 2) := by
    rw [hB]
    change (∑ q:I,(∑ p:I,A a p*(P p (j 1)*P q (j 2)))*A b q)=
      (∑ p:I,A a p*P p (j 1))*(∑ q:I,A b q*P q (j 2))
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>by ring
  simp only [hN]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
