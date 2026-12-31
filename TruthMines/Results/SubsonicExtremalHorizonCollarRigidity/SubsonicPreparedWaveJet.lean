/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedRadialFrame
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveAlgebra5

/-!
# The actual finite jet of the regular frame

All fields used in the polynomial wave source are the previously
derived smooth geometric fields. In particular the inverse
reference Gram has zero generator derivative at every affine
radius. The inverse-basis derivative is used to express generator
derivatives of the forward basis, so the differentiated wave
equation has exactly the transported unknowns, with no loss of
derivatives.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open NormalChart4
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma D0_invariant_line {f:E→ℝ} {z:E} (hf:DifferentiableAt ℝ f z)
    (h:∀ s:ℝ,f (z+s • e 0)=f z) : D 0 f z=0 := by
  have hd:HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • e 0):=by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have hl:HasDerivAt (fun s:ℝ=>f (z+s • e 0)) (D 0 f z) 0 :=
    hd.comp_hasDerivAt 0 (affineLine_hasDerivAt z (e 0) 0)
  have he:HasDerivAt (fun s:ℝ=>f (z+s • e 0)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (f z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall h)
  exact hl.unique he

lemma radialScale_zero_time_add (z:E) (s:ℝ) :
    radialScale 0 (z+s • e 0)=radialScale 0 z+s • e 0 := by
  funext i
  by_cases hi:i=1
  · subst i;simp [e]
  · rw [Pi.add_apply,radialScale_other 0 _ hi,radialScale_other 0 _ hi]
    rfl

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma refGram_time {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈P.W) (s:ℝ) :
    P.refGram Γ (z+s • e 0)=P.refGram Γ z := by
  have hcal:c.chartCalibration Γ (z+s • e 0)=c.chartCalibration Γ z:=by
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) z,c.chartCalibration_timeShift]
  have hG:c.angularMetric g (radialScale 0 (z+s • e 0))=c.angularMetric g (radialScale 0 z) := by
    rw [radialScale_zero_time_add,←congrFun (HorizonShell4.vTranslationFlow_eq_add s) (radialScale 0 z)]
    ext a b
    exact c.horizon_angularMetric_invariant hg.toGaussianNullVacuumData4 hΩ a b s _ (P.W_sub
      (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩)) (by simp)
  unfold refGram regularReferenceGram
  rw [hcal,hG]

lemma refInv_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (i j:I):
    ContDiffOn ℝ ∞ (fun y=>P.refInv Γ y i j) P.W := by
  intro y hy
  exact (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
    (fun a b=>(c.regularReferenceGram_smooth hg P.W_sub a b).contDiffAt
      (P.W_open.mem_nhds hy)) (c.regularReferenceGram_det hg P.W_sub hy) i j).contDiffWithinAt

lemma refInv_D0_zero {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.W) (i j:I) :
    D 0 (fun y=>P.refInv Γ y i j) z=0 := by
  apply D0_invariant_line (((P.refInv_smooth hg i j).contDiffAt
    (P.W_open.mem_nhds hz)).differentiableAt (by simp))
  intro s
  change (P.refGram Γ (z+s • e 0))⁻¹ i j=(P.refGram Γ z)⁻¹ i j
  rw [P.refGram_time hg hΩ hz s]

lemma refInv_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (i j:I) :
    AllGeneratorFlat P.W (fun y=>P.refInv Γ y i j) :=
  allGeneratorFlat_of_stationary P.W_open (P.refInv_smooth hg i j)
    (fun _ hy=>P.refInv_D0_zero hg hΩ hy i j)

def jet (Γ:E4→ℝ) (z:E) : SubsonicWaveJet
  | .gramInv i j => P.refInv Γ z i j
  | .basis i j => P.basis Γ z i j
  | .inverseBasis i j => P.invBasis Γ z i j
  | .conn a i j => P.conn Γ a z i j
  | .basisD a i j => c.regularScaledDerivative Γ a (fun y=>P.basis Γ y i j) z
  | .connD a b i j => c.regularScaledDerivative Γ a (fun y=>P.conn Γ b y i j) z
  | .curvature i j => P.curv Γ z i j
  | .curvatureD a i j => c.regularScaledDerivative Γ a (fun y=>P.curv Γ y i j) z

lemma jet_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:SubsonicWaveJetIndex) :
    AllGeneratorFlat P.W (fun y=>P.jet Γ y s) := by
  cases s
  · exact P.refInv_flat hg hΩ _ _
  · exact P.basis_flat hg hΩ _ _
  · exact P.invBasis_flat hg hΩ _ _
  · exact P.conn_flat hg hΩ _ _ _
  · exact c.regularScaledDerivative_flat hg P.open_U P.W_sub (P.basis_flat hg hΩ _ _) _
  · exact c.regularScaledDerivative_flat hg P.open_U P.W_sub (P.conn_flat hg hΩ _ _ _) _
  · exact P.curv_flat hg hΩ _ _
  · exact c.regularScaledDerivative_flat hg P.open_U P.W_sub (P.curv_flat hg hΩ _ _) _

lemma jet_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) :
    ContDiffOn ℝ ∞ (P.jet Γ) P.W :=
  contDiffOn_pi.mpr fun s=>((allGeneratorFlat_iff P.W_open).mp (P.jet_flat hg hΩ s)).1

lemma jet_principal {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈P.V) :
    (P.jet Γ z).Q=(c.chartScaledBlock g Γ z)⁻¹ := by
  let B:=P.basis Γ z
  let G:=c.chartScaledBlock g Γ z
  have hm:Bᵀ*G*B=P.refGram Γ z := by
    have h:=P.gram_eq hg z hz
    unfold movingGram at h
    rw [P.boost_factor hg z hz,Matrix.transpose_mul] at h
    change Bᵀ*(c.chartScaledBlock g Γ z)*B=_
    rw [←c.scaledFrameMatrix_gram hg P.open_U P.W_sub hz.1 hz.2]
    calc
      _=Bᵀ*(c.scaledFrameMatrix Γ z)ᵀ*c.metric g z*(c.scaledFrameMatrix Γ z*B):=by noncomm_ring
      _=_:=h
  change B*(P.refGram Γ z)⁻¹*Bᵀ=G⁻¹
  rw [←hm]
  exact nativeFrameInverse_congruence5 _
    _ (c.chartScaledBlock_det_neg hg P.W_sub hz.1).ne (P.basis_det hg z hz.1)

lemma basis_D0_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.W) :
    matrixPartial 0 (P.basis Γ) z=
      -(P.basis Γ z*matrixPartial 0 (P.invBasis Γ) z*P.basis Γ z) := by
  let B:=P.basis Γ
  let L:=P.invBasis Γ
  have hBL(y:E)(hy:y∈P.W):B y*L y=1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (P.basis_det hg y hy))
  have hLB(y:E)(hy:y∈P.W):L y*B y=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (P.basis_det hg y hy))
  have hB:=P.basis_smooth hg hΩ
  have hL(a b:I):ContDiffOn ℝ ∞ (fun y=>L y a b) P.W:=
    ((allGeneratorFlat_iff P.W_open).mp (P.invBasis_flat hg hΩ a b)).1
  have h:=matrixPartial_congr P.W_open hBL hz 0
  rw [matrixPartial_mul P.W_open hB hL hz] at h
  have hzero:matrixPartial 0 (fun _ :E=>(1:Matrix I I ℝ)) z=0:=by
    ext a b
    exact Coordinate.partialAlong_const e 0 _ _
  rw [hzero] at h
  change matrixPartial 0 B z= -(B z*matrixPartial 0 L z*B z)
  have h':matrixPartial 0 B z*L z= -(B z*matrixPartial 0 L z):=eq_neg_of_add_eq_zero_left h
  calc
    _=matrixPartial 0 B z*(L z*B z):=by rw [hLB z hz,mul_one]
    _=_:=by rw [←mul_assoc,h',neg_mul]

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
