/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicCurvatureFlatness
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryTensorRotation5

/-!
# Smooth zero jets of curvature in the periodic affine frame
All generator derivatives are taken before the singular boost. A
finite signed radial division then extends the actual differentiated
boosted curvature, without discarding any radial jet information.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Matrix
open scoped ContDiff Topology BigOperators

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- Full-order jets of the actual chart curvature from the connection
jets and the native Riemann formula, before changing the frame. -/
lemma affineRiemann_generatorFlat {g : MetricField} {W : Set E} (hW : IsOpen W)
    (hΓ : ∀ a i b:I, AllGeneratorFlat W (fun z => c.Γc g z a i b))
    (k:I) (j:Fin 3→I) : AllGeneratorFlat W (fun z=>c.affineRiemann g z k j) := by
  let V := euclideanCoordinates5 ⁻¹' W
  have hV : IsOpen V := hW.preimage euclideanCoordinates5.continuous
  intro m
  unfold affineRiemann Coordinate.riemann
  exact (((hΓ k (j 2) (j 0)).D hW (j 1) m).sub hV
      ((hΓ k (j 1) (j 0)).D hW (j 2) m)).add hV
    (IsUFlatUpTo.sum Finset.univ hV fun b _ =>
      ((hΓ k (j 1) b m).mul hV (hΓ b (j 2) (j 0) m)).sub hV
        ((hΓ k (j 2) b m).mul hV (hΓ b (j 1) (j 0) m)))

/-- All-order generator-flatness is preserved by the actual
nonsingular affine frame acting on mixed curvature components. -/
theorem affineFrameRiemann_generatorFlat {g : MetricField} {W : Set E} (hW : IsOpen W)
    (hΓ : ∀ a i b:I, AllGeneratorFlat W (fun z => c.Γc g z a i b))
    {B : E→Matrix I I ℝ}
    (hB : ∀ a i:I, AllGeneratorFlat W (fun z=>B z a i))
    (hdet : ∀ z∈W,(B z).det≠0) (k:I) (j:Fin 3→I) :
    AllGeneratorFlat W (fun z=>c.affineFrameRiemann g (B z) z k j) := by
  let V := euclideanCoordinates5 ⁻¹' W
  have hV : IsOpen V := hW.preimage euclideanCoordinates5.continuous
  intro m
  have hInv (k s:I) : IsUFlatUpTo V m (fun x=>(B (euclideanCoordinates5 x))⁻¹ k s) :=
    isUFlatUpTo_matrix_inv_entry hV (fun x hx=>hdet _ hx) (fun a i=>hB a i m) k s
  have hLower (i:Fin 3→I) : IsUFlatUpTo V m (fun x=>lowerWeight (B (euclideanCoordinates5 x)) j i) := by
    unfold lowerWeight
    simp only [Fin.prod_univ_three]
    exact ((hB (i 0) (j 0) m).mul hV (hB (i 1) (j 1) m)).mul hV (hB (i 2) (j 2) m)
  unfold affineFrameRiemann frameTensor mixedPull vectorPush lowerPull
  exact IsUFlatUpTo.sum Finset.univ hV fun s _=>
    (hInv k s).mul hV (IsUFlatUpTo.sum Finset.univ hV fun i _=>
      (hLower i).mul hV (c.affineRiemann_generatorFlat hW hΓ s i m))

/-- Nonsingular column matrix of the actual solution. Gram preservation
is used directly, rather than postulating invertibility. -/
lemma liftedRadialFrame_det {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    {F:ℝ→E→FrameColumns} {U:Set E} {R:ℝ} (hR:0<R)
    (hinit:∀ z∈U,F 0 z=e)
    (hdom:∀ r∈Ioo (-R) R,∀ z∈U,z+r • e 1∈c.spacetimeDomain)
    (hODE:∀ r∈Ioo (-R) R,∀ z∈U,∀ i a:I,
      HasDerivAt (fun t=>F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    {z:E} (hz:z∈radialCylinder U R) :
    (show Matrix I I ℝ from liftedRadialFrame F z).transpose.det≠0 := by
  rw [Matrix.det_transpose]
  have hz0:radialScale 0 z∈c.spacetimeDomain := by
    simpa using hdom 0 ⟨by linarith,hR⟩ _ hz.1
  exact c.radialParallel_frame_det hg hz0 _ (c.radialParallel_gram hg hR
    (fun r hr=>hdom r hr _ hz.1)
    (fun r hr i a=>hODE r hr _ hz.1 i a) (hinit _ hz.1) (abs_lt.mp hz.2))

/-- Evaluating the signed boost's calibration via the actual normal
projection, not a coordinate surrogate. -/
def projectedCalibration (Γ:E4→ℝ) (z:E) : ℝ :=
  Γ (S.normalProjection (proj4 (c.spacetimeInverse z)))

lemma projectedCalibration_smooth {Γ:E4→ℝ}
    (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell) : ContDiffOn ℝ ∞ (c.projectedCalibration Γ) c.spacetimeDomain := by
  have hP : ContDiffOn ℝ ∞ (fun z=>S.normalProjection (proj4 (c.spacetimeInverse z)))
      c.spacetimeDomain :=
    S.normalProjection_smooth.comp (contDiff_proj4.comp_contDiffOn c.spacetimeInverse_smooth)
      (fun z hz=>by simpa [spacetimeInverse] using c.inverse_mem_shell hz)
  exact hΓ.comp hP (fun z hz=>(S.normalProjection_mem
    (show proj4 (c.spacetimeInverse z)∈S.U_shell from by
      simpa [spacetimeInverse] using c.inverse_mem_shell hz)).1)

lemma projectedCalibration_pos {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈c.spacetimeDomain) :
    0<c.projectedCalibration Γ z :=
  hg.pos_Γ _ (S.normalProjection_mem (by simpa [spacetimeInverse] using c.inverse_mem_shell hz))

lemma projectedCalibration_translate (Γ:E4→ℝ) (t:ℝ) (z:E) :
    c.projectedCalibration Γ (HorizonShell4.vTranslationFlow t z)=c.projectedCalibration Γ z := by
  simp [projectedCalibration,spacetimeInverse,HorizonShell4.vTranslationFlow]

def signedBoostScale (Γ:E4→ℝ) (z:E) (i:I) : ℝ :=
  if i=0 then c.projectedCalibration Γ z/z 1 else if i=1 then z 1 else 1

lemma calibratedBoost_eq_diagonal (Γ:E4→ℝ) (z:E) :
    c.calibratedBoost Γ z=Matrix.diagonal (c.signedBoostScale Γ z) := rfl

lemma signedBoostScale_ne_zero {Γ:E4→ℝ} {z:E}
    (hG:c.projectedCalibration Γ z≠0) (hr:z 1≠0) (i:I) :
    c.signedBoostScale Γ z i≠0 := by
  simp only [signedBoostScale]
  split
  · exact div_ne_zero hG hr
  · split
    · exact hr
    · exact one_ne_zero

private lemma frameTensor_diagonal (d:I→ℝ) (hd:∀ i,d i≠0) (T:I→(Fin 3→I)→ℝ) (k:I) (j:Fin 3→I) :
    frameTensor (Matrix.diagonal d) T k j = (d k)⁻¹ * (∏ t,d (j t)) * T k j := by
  classical
  unfold frameTensor mixedPull vectorPush lowerPull
  have hInv:(Matrix.diagonal d)⁻¹=Matrix.diagonal (fun i=>(d i)⁻¹):=by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij:i=j
    · subst j
      simp [hd]
    · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  rw [hInv]
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single j]
    · simp [lowerWeight,mul_assoc]
    · intro i _ hi
      have he:∃ t:Fin 3,i t≠j t:=Function.ne_iff.mp hi
      obtain ⟨t,ht⟩:=he
      have hzero:lowerWeight (Matrix.diagonal d) j i=0 := by
        unfold lowerWeight
        exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)
      rw [hzero,zero_mul]
    · simp
  · intro s _ hs
    change Matrix.diagonal (fun i=>(d i)⁻¹) k s * _ = 0
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hs),zero_mul]
  · simp

/-- Exact scaling of every mixed curvature component under the signed
boost, including the inverse upper slot. -/
lemma affineFrameRiemann_signedBoost (g:MetricField) (Γ:E4→ℝ)
    (B:Matrix I I ℝ) (z:E) (hG:c.projectedCalibration Γ z≠0) (hr:z 1≠0) (k:I) (j:Fin 3→I) :
    c.affineFrameRiemann g (B*c.calibratedBoost Γ z) z k j =
      (c.signedBoostScale Γ z k)⁻¹*(∏ t,c.signedBoostScale Γ z (j t))*
        c.affineFrameRiemann g B z k j := by
  rw [affineFrameRiemann,frameTensor_mul5,c.calibratedBoost_eq_diagonal,
    frameTensor_diagonal _ (fun i=>c.signedBoostScale_ne_zero hG hr i)]
  rfl

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
