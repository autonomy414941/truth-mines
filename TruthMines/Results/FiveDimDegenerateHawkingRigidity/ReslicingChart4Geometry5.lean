/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientTensor5
public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def proj4CLM (i : Fin 4) : Vec4→L[ℝ] ℝ := EuclideanSpace.proj (𝕜:=ℝ) i

def embed04CLM : Vec4→L[ℝ] Vec5 :=
  ∑ i : Fin 4, (proj4CLM i).smulRight (basisVec5 i.succ)

lemma embed04CLM_apply (x : Vec4) : embed04CLM x=embed4_5 0 x := by
  ext i
  fin_cases i <;> simp [embed04CLM,proj4CLM,basisVec5,EuclideanSpace.single,Fin.sum_univ_four,embed4_5,mkVec5]

def spatialProj45CLM : Vec5→L[ℝ] Vec4 :=
  ∑ i : Fin 4, (proj5CLM i.succ).smulRight (basisVec4 i)

lemma spatialProj45CLM_apply (x : Vec5) : spatialProj45CLM x=proj4 x := by
  ext i
  fin_cases i <;> simp [spatialProj45CLM,proj5CLM,basisVec4,EuclideanSpace.single,Fin.sum_univ_four,proj4,mkVec4]

def embedBelt3_4CLM : Vec3→L[ℝ] Vec4 :=
  ∑ i : Fin 3, (proj3CLM i).smulRight (basisVec4 i.succ)

lemma embedBelt3_4CLM_apply (x : Vec3) : embedBelt3_4CLM x=mkVec4 0 (x 0) (x 1) (x 2) := by
  ext i
  fin_cases i <;> simp [embedBelt3_4CLM,proj3CLM,basisVec4,EuclideanSpace.single,Fin.sum_univ_three,mkVec4]

lemma embedBelt3_4CLM_basis (a : Fin 3) : embedBelt3_4CLM (basisVec3 a)=basisVec4 a.succ := by
  rw [embedBelt3_4CLM_apply]
  ext i
  fin_cases a <;> fin_cases i <;> simp [mkVec4,basisVec3,basisVec4,EuclideanSpace.single]

lemma embed04_basis (a : Fin 4) : embed04CLM (basisVec4 a)=basisVec5 a.succ := by
  rw [embed04CLM_apply]
  ext i
  fin_cases a <;> fin_cases i <;> simp [embed4_5,mkVec5,basisVec4,basisVec5,EuclideanSpace.single]

lemma embed04_embedBelt3_4 (x : Vec3) : embed04CLM (embedBelt3_4CLM x)=embedBelt3_5CLM x := by
  rw [embed04CLM_apply,embedBelt3_4CLM_apply,embedBelt3_5CLM_eq_mkVec5]
  simp [embed4_5,mkVec4]

def collarBelt4Box (S : CompactT2HorizonShell3) : Set Vec4 :=
  embed04CLM ⁻¹' collarBeltBox5 S

lemma isOpen_collarBelt4Box (S : CompactT2HorizonShell3) : IsOpen (collarBelt4Box S) :=
  (isOpen_collarBeltBox5 S).preimage embed04CLM.continuous

def collarBeltChart4 (S : CompactT2HorizonShell3) (w : Vec4) : Vec4 :=
  spatialProj45CLM (collarBeltChart5 S (embed04CLM w))

lemma collarBeltChart4_smooth (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collarBeltChart4 S) (collarBelt4Box S) :=
  spatialProj45CLM.contDiff.comp_contDiffOn ((contDiffOn_collarBeltChart5 S).comp
    embed04CLM.contDiff.contDiffOn (fun _ h => h))

lemma collarBeltChart4_maps (S : CompactT2HorizonShell3) :
    MapsTo (collarBeltChart4 S) (collarBelt4Box S) S.U_shell := by
  intro x hx
  unfold collarBeltChart4
  rw [spatialProj45CLM_apply]
  exact mapsTo_collarBeltChart5 S hx

lemma embedBelt3_4_mem (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3) :
    embedBelt3_4CLM x∈collarBelt4Box S := by
  change embed04CLM (embedBelt3_4CLM x)∈collarBeltBox5 S
  rw [embed04_embedBelt3_4,embedBelt3_5CLM_eq_mkVec5]
  exact ⟨by simpa [mkVec5] using (show (0:ℝ)∈Ioo (-S.r₀) S.r₀ from ⟨neg_lt_zero.mpr S.hr₀,S.hr₀⟩),
    by simpa [mkVec5,beltDomain3] using hx⟩

lemma collarBeltChart4_section (S : CompactT2HorizonShell3) (x : Vec3) :
    collarBeltChart4 S (embedBelt3_4CLM x)=sectionChartPoint S x := by
  unfold collarBeltChart4 sectionChartPoint
  rw [embed04_embedBelt3_4,collarBeltChart5_embedSection,spatialProj45CLM_apply,proj4_embed4_5]

def chart4Jac (S : CompactT2HorizonShell3) (w : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Coordinate.jacobian basisVec4 proj4CLM (collarBeltChart4 S) w

def chart4Col (S : CompactT2HorizonShell3) (w : Vec4) (a : Fin 4) : Vec4 :=
  fderiv ℝ (collarBeltChart4 S) w (basisVec4 a)

lemma chart4Col_coord (S : CompactT2HorizonShell3) {w : Vec4} (hw : w∈collarBelt4Box S) (a i : Fin 4) :
    chart4Col S w a i=chart4Jac S w i a := by
  have hd := ((collarBeltChart4_smooth S).contDiffAt ((isOpen_collarBelt4Box S).mem_nhds hw)).differentiableAt (by simp)
  have hh := (proj4CLM i).hasFDerivAt.comp w hd.hasFDerivAt
  change HasFDerivAt (fun x => proj4CLM i (collarBeltChart4 S x)) _ w at hh
  unfold chart4Col chart4Jac Coordinate.jacobian Coordinate.partialAlong
  rw [hh.fderiv]
  rfl

lemma chart5Col_fderiv (S : CompactT2HorizonShell3) {w : Vec5} (hw : w∈collarBeltBox5 S) (a : Fin 5) :
    fderiv ℝ (collarBeltChart5 S) w (basisVec5 a)=colJ5 (collarBeltChart5 S) w a := by
  ext i
  have hd := ((contDiffOn_collarBeltChart5 S).contDiffAt ((isOpen_collarBeltBox5 S).mem_nhds hw)).differentiableAt (by simp)
  have hh := (proj5CLM i).hasFDerivAt.comp w hd.hasFDerivAt
  change HasFDerivAt (fun x => proj5CLM i (collarBeltChart5 S x)) _ w at hh
  unfold colJ5 jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
  change ((fderiv ℝ (collarBeltChart5 S) w) (basisVec5 a)) i=
    fderiv ℝ (fun x => proj5CLM i (collarBeltChart5 S x)) w (basisVec5 a)
  rw [hh.fderiv]
  rfl

lemma chart4Col_from5 (S : CompactT2HorizonShell3) {w : Vec4} (hw : w∈collarBelt4Box S) (a : Fin 4) :
    chart4Col S w a=proj4 (colJ5 (collarBeltChart5 S) (embed04CLM w) a.succ) := by
  have hd := ((contDiffOn_collarBeltChart5 S).contDiffAt ((isOpen_collarBeltBox5 S).mem_nhds hw)).differentiableAt (by simp)
  have hh := spatialProj45CLM.hasFDerivAt.comp w (hd.hasFDerivAt.comp w embed04CLM.hasFDerivAt)
  change HasFDerivAt (collarBeltChart4 S) _ w at hh
  unfold chart4Col
  rw [hh.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,embed04_basis,
    chart5Col_fderiv S hw,spatialProj45CLM_apply]

lemma chart4Col_zero (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3) :
    chart4Col S (embedBelt3_4CLM x) 0=S.gradR4 (sectionChartPoint S x) := by
  have hm := embedBelt3_4_mem S hx
  rw [chart4Col_from5 S hm,embed04_embedBelt3_4]
  change proj4 (colJ5 (collarBeltChart5 S) (embedBelt3_5CLM x) 1)=_
  rw [colJ5_collarBeltChart5_one S (by
    change embed04CLM (embedBelt3_4CLM x)∈collarBeltBox5 S at hm
    rwa [embed04_embedBelt3_4] at hm),
    collarBeltChart5_embedSection]
  simp [CompactT2HorizonShell3.radialDir5,sectionChartPoint]

lemma chart4Col_tangent (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    chart4Col S (embedBelt3_4CLM x) a.succ=sectionChartTangent S x a := by
  have hm := embedBelt3_4_mem S hx
  rw [chart4Col_from5 S hm,embed04_embedBelt3_4]
  have hs : a.succ.succ=spatialIdx5 a := by fin_cases a <;> rfl
  rw [hs,colJ5_collarBeltChart5_ray_spatial S (by
    change embed04CLM (embedBelt3_4CLM x)∈collarBeltBox5 S at hm
    rwa [embed04_embedBelt3_4] at hm) a,projBelt5_3_embedBelt3_5,proj4_embed4_5]
  simp [radialRayTangent,embedBelt3_5CLM_eq_mkVec5,mkVec5]

def ambientSectionMetric (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  S.sectionGramMat4 g (embed4_5 0 q)

lemma ambientSectionMetric_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ambientSectionMetric S g q i j) S.U_shell :=
  (contDiffOn_sectionGramMat4_entry S hg.smooth i j).comp embedSection_smooth.contDiffOn (embedSection_maps S)

lemma ambientSectionMetric_symm {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {q : Vec4} (hq : q∈S.U_shell) :
    (ambientSectionMetric S g q).IsSymm := by
  ext i j
  change ambientSectionMetric S g q j i=ambientSectionMetric S g q i j
  unfold ambientSectionMetric CompactT2HorizonShell3.sectionGramMat4
  rw [mul_comm (S.gradR4 (proj4 (embed4_5 0 q)) j),bilinForm5_symm (hg.lorentzian _ (embedSection_maps S hq)).isSymm]

def chart4PullbackMetric (S : CompactT2HorizonShell3) (g : Sym2Field5) (w : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (chart4Jac S w).transpose * ambientSectionMetric S g (collarBeltChart4 S w) * chart4Jac S w

lemma chart4PullbackMetric_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => chart4PullbackMetric S g w i j) (collarBelt4Box S) := by
  have hJ (i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => chart4Jac S w i j) (collarBelt4Box S) :=
    smooth_jacobian_entry basisVec4 proj4CLM (isOpen_collarBelt4Box S) (collarBeltChart4_smooth S) i j
  have hG (i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w => ambientSectionMetric S g (collarBeltChart4 S w) i j) (collarBelt4Box S) :=
    (ambientSectionMetric_smooth hg i j).comp (collarBeltChart4_smooth S) (collarBeltChart4_maps S)
  unfold chart4PullbackMetric
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hJ l i).mul (hG l k)).mul (hJ k j)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
