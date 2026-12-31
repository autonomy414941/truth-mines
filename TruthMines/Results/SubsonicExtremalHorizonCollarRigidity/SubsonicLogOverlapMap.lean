/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLocalizedTest
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCrossChartTube

/-!
# Actual overlap map on the signed logarithmic collar

The angular map is the normal-coordinate transition at radius zero.
The same map acts on both signed logarithmic collars, with the time
and logarithmic coordinate unchanged. Its derivative at a logarithmic
point equals the true regular Jacobian at the corresponding radius-zero
point. This uses only the normal-ray chart construction.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition)

def commonBase (i j:Fin p.n):Set E :=
  (fun q:E4=>embed4 0 ((p.chart i).coord q)) '' (p.supportSection i∩p.supportSection j)

lemma commonBase_sub (i j:Fin p.n):p.commonBase i j⊆p.baseSpacetime i:=by
  rintro z ⟨q,hq,rfl⟩
  exact ⟨(p.chart i).coord q,⟨q,hq.1,rfl⟩,rfl⟩

lemma commonBase_compact (i j:Fin p.n):IsCompact (p.commonBase i j):=
  ((p.supportSection_compact i).inter_right (p.supportSection_compact j).isClosed).image_of_continuousOn
    ((contDiff_embed4.continuous.comp_continuousOn
      (continuousOn_const.prodMk (p.chart i).smooth.continuousOn)).mono
        (fun _ h=>p.supportSection_in_source i h.1))

lemma basePoint_horizon (i:Fin p.n) {q:E4} (hq:q∈p.supportSection i):
    (p.chart i).horizonSectionPoint (embed4 0 ((p.chart i).coord q))=q:=by
  have hr:((p.chart i).coord q) 0=0:=p.baseCoordinates_radial_zero i ⟨q,hq,rfl⟩
  have he:radialScale 0 (embed4 0 ((p.chart i).coord q))=embed4 0 ((p.chart i).coord q):=by
    simp [radialScale,hr]
  rw [horizonSectionPoint,he,proj4_embed4,(p.chart i).coord.left_inv (p.supportSection_in_source i hq)]

lemma commonBase_overlap (i j:Fin p.n) (Ω:ℝ):
    p.commonBase i j⊆(p.chart i).helicalOverlap (p.chart j) Ω 0:=by
  rintro z ⟨q,hq,rfl⟩
  have hq1:=p.supportSection_in_source i hq.1
  refine ⟨?_,?_⟩
  · change proj4 (embed4 0 ((p.chart i).coord q))∈(p.chart i).coord.target
    rw [proj4_embed4];exact (p.chart i).coord.map_source hq1
  · change S.rotFlow (0*Ω) ((p.chart i).coord.symm (proj4 (embed4 0 ((p.chart i).coord q))))∈
        (p.chart j).coord.source
    rw [zero_mul,proj4_embed4,(p.chart i).coord.left_inv hq1,S.rot_zero q hq.1.1.1]
    exact p.supportSection_in_source j hq.2

lemma basePoint_chartMap (i j:Fin p.n) (Ω:ℝ) {q:E4}
    (hq:q∈p.supportSection i∩p.supportSection j):
    (p.chart i).helicalChartMap (p.chart j) Ω 0 (embed4 0 ((p.chart i).coord q))=
      embed4 0 ((p.chart j).coord q):=by
  simp only [helicalChartMap,embed4_zero_coord,zero_add,helicalSpatial,zero_mul,proj4_embed4,
    (p.chart i).coord.left_inv (p.supportSection_in_source i hq.1),S.rot_zero q hq.1.1.1]

lemma commonBase_chartMap (i j:Fin p.n) (Ω:ℝ):
    MapsTo ((p.chart i).helicalChartMap (p.chart j) Ω 0) (p.commonBase i j) (p.commonBase j i):=by
  rintro z ⟨q,hq,rfl⟩
  rw [p.basePoint_chartMap i j Ω hq]
  exact ⟨q,⟨hq.2,hq.1⟩,rfl⟩

namespace PreparedPiece
variable {p} {Ω:ℝ} {g:MetricField} {i j:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i) (B:p.PreparedPiece (g:=g) Ω j)

lemma base_in_regular {b:E} (hb:b∈p.baseSpacetime i):b∈A.P.W:=by
  have hrad:radialScale 0 b=b:=by simp [radialScale,(p.baseSpacetime_zero i hb).2]
  apply A.sub
  change radialScale 0 b∈A.U∧|b 1|<A.R
  rw [hrad,(p.baseSpacetime_zero i hb).2,abs_zero]
  exact ⟨A.contains_base hb,A.R_pos⟩

lemma angularProjection_base (z:E):angularProjectionCLM (A.logBase z)=angularProjectionCLM z:=by
  funext a
  change radialScale 0 z (angularIndex a)=z (angularIndex a)
  exact radialScale_other 0 _ (by fin_cases a <;> decide)

lemma calibration_base (Γ:E4→ℝ) (z:E):
    (p.chart i).chartCalibration Γ z=(p.chart i).chartCalibration Γ (A.logBase z):=by
  conv_lhs => rw [←A.logBase_reconstruct z]
  rw [(p.chart i).chartCalibration_add_radial,(p.chart i).chartCalibration_add_time]

lemma blockMap_base {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E}
    (hb:A.logBase z∈p.commonBase i j):
    (p.chart i).helicalBlockMap (p.chart j) Ω 0 z=
       (p.chart i).helicalChartMap (p.chart j) Ω 0 (A.logBase z)+z 0 • e 0+z 1 • e 1:=by
  let c:=p.chart i
  let d:=p.chart j
  let b:=A.logBase z
  have hb':b∈p.baseSpacetime i:=p.commonBase_sub i j hb
  have hstrip:=c.radialCylinder_is_helicalStrip A.P.pos_R A.P.W_sub (A.base_in_regular hb')
  rw [c.helicalChartMap_eq_block d hg.toGaussianNullVacuumData4 0 hstrip]
  have h0:=p.baseSpacetime_zero i hb'
  have hangle:=A.angularProjection_base z
  funext a
  refine Fin.cases ?_ (fun b' =>?_) a
  · simp [helicalBlockMap,h0.1,e]
  · refine Fin.cases ?_ (fun j'=>?_) b'
    · change (Fin.cases (z 1) (c.helicalAngularMap d Ω 0 (angularProjectionCLM z))) 0=_
      simp [helicalBlockMap,h0.2,e]
    · change c.helicalAngularMap d Ω 0 (angularProjectionCLM z) j'=_
      rw [←hangle]
      simp [helicalBlockMap,e,show (angularIndex j')≠(0:I) by fin_cases j' <;> decide,
        show (angularIndex j')≠(1:I) by fin_cases j' <;> decide]

lemma logBase_reconstruct_coordinates {b:E} (hb:b∈p.baseSpacetime i) (v t:ℝ):
    A.logBase (b+v • e 0+t • e 1)=b:=by
  have hzero:=p.baseSpacetime_zero i hb
  funext a
  refine Fin.cases ?_ (fun b'=>?_) a
  · exact hzero.1.symm
  · refine Fin.cases ?_ (fun j'=>?_) b'
    · change radialScale 0 (b+v • e 0+t • e 1) 1=b 1
      simp [hzero.2]
    · change radialScale 0 (b+v • e 0+t • e 1) j'.succ.succ=b j'.succ.succ
      rw [radialScale_other 0 _ (by fin_cases j' <;> decide)]
      simp [e,show j'.succ.succ≠(0:I) by fin_cases j' <;> decide,
        show j'.succ.succ≠(1:I) by fin_cases j' <;> decide]

lemma logOverlap_base {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E}
    (hb:A.logBase z∈p.commonBase i j):
    B.logBase ((p.chart i).helicalBlockMap (p.chart j) Ω 0 z)=
      (p.chart i).helicalChartMap (p.chart j) Ω 0 (A.logBase z):=by
  rw [A.blockMap_base hg hb]
  exact B.logBase_reconstruct_coordinates
    (p.commonBase_sub j i (p.commonBase_chartMap i j Ω hb)) _ _

lemma logOverlap_calibration {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E}
    (hb:A.logBase z∈p.commonBase i j) (γ:E4→ℝ):
    (p.chart j).chartCalibration γ ((p.chart i).helicalBlockMap (p.chart j) Ω 0 z)=
      (p.chart i).chartCalibration γ z:=by
  rw [B.calibration_base,A.logOverlap_base B hg hb,A.calibration_base]
  rcases hb with ⟨q,hq,he⟩
  rw [←he,p.basePoint_chartMap i j Ω hq]
  unfold chartCalibration
  rw [p.basePoint_horizon i hq.1,p.basePoint_horizon j hq.2]

theorem logOverlap_affine {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E}
    (hb:A.logBase z∈p.commonBase i j) (sgn:ℝ)
    (hstrip:(p.chart i).helicalStripPoint ((p.chart i).chartAffineFromLog Γ sgn z)):
    (p.chart i).helicalChartMap (p.chart j) Ω 0 ((p.chart i).chartAffineFromLog Γ sgn z)=
      (p.chart j).chartAffineFromLog Γ sgn ((p.chart i).helicalBlockMap (p.chart j) Ω 0 z):=by
  let c:=p.chart i
  let d:=p.chart j
  have hangle:angularProjectionCLM (c.chartAffineFromLog Γ sgn z)=angularProjectionCLM z:=by
    funext a
    exact c.chartAffineFromLog_angular Γ sgn z (by fin_cases a <;> decide) (by fin_cases a <;> decide)
  rw [c.helicalChartMap_eq_block d hg.toGaussianNullVacuumData4 0 hstrip]
  funext a
  refine Fin.cases ?_ (fun b'=>?_) a
  · simp [helicalBlockMap]
  · refine Fin.cases ?_ (fun j'=>?_) b'
    · change c.chartAffineFromLog Γ sgn z 1=d.chartAffineFromLog Γ sgn
        (c.helicalBlockMap d Ω 0 z) 1
      rw [c.chartAffineFromLog_radial,d.chartAffineFromLog_radial,A.logOverlap_calibration B hg hb]
      rfl
    · rw [d.chartAffineFromLog_angular Γ sgn _ (by fin_cases j' <;> decide) (by fin_cases j' <;> decide)]
      change c.helicalAngularMap d Ω 0 (angularProjectionCLM (c.chartAffineFromLog Γ sgn z)) j'=
        c.helicalAngularMap d Ω 0 (angularProjectionCLM z) j'
      rw [hangle]

end PreparedPiece
end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
