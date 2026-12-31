/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalTube
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAngularPartition

/-!
# Actual prepared data on every member of the finite angular partition

The support of a partition function intersects the compact
section in a compact set. Its genuine radius-zero normal
coordinate image is compact and lies in the chart. The prepared
periodic radial frame and the compact helical tube are constructed
from this support. No global chart or frame is presumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition)

def supportSection (i:Fin p.n):Set E4 :=
  S.crossSection∩tsupport (p.weight i)

lemma supportSection_compact (i:Fin p.n):IsCompact (p.supportSection i) :=
  S.compact_section.inter_right isClosed_closure

lemma supportSection_in_source (i:Fin p.n):p.supportSection i⊆(p.chart i).coord.source:=by
  intro q hq
  have h:=p.subordinate_strip i q hq.1 hq.2 0 (by simpa using p.rad_pos)
  simpa [HorizonShell4.normalRay] using h

def baseCoordinates (i:Fin p.n):Set E4 := (p.chart i).coord '' p.supportSection i

lemma baseCoordinates_compact (i:Fin p.n):IsCompact (p.baseCoordinates i) :=
  (p.supportSection_compact i).image_of_continuousOn
    ((p.chart i).smooth.continuousOn.mono (p.supportSection_in_source i))

lemma baseCoordinates_in_target (i:Fin p.n):p.baseCoordinates i⊆(p.chart i).coord.target:=by
  rintro _ ⟨q,hq,rfl⟩
  exact (p.chart i).coord.map_source (p.supportSection_in_source i hq)

lemma baseCoordinates_radial_zero (i:Fin p.n) {y:E4} (hy:y∈p.baseCoordinates i):y 0=0:=by
  rcases hy with ⟨q,hq,rfl⟩
  rw [(p.chart i).fromNormal,S.normalCoordinates_zero,hq.1.2]

def baseSpacetime (i:Fin p.n):Set E := embed4 0 '' p.baseCoordinates i

lemma baseSpacetime_compact (i:Fin p.n):IsCompact (p.baseSpacetime i) :=
  (p.baseCoordinates_compact i).image
    (contDiff_embed4.continuous.comp (continuous_const.prodMk continuous_id))

lemma baseSpacetime_zero (i:Fin p.n) {z:E} (hz:z∈p.baseSpacetime i):
    z 0=0∧z 1=0:=by
  rcases hz with ⟨y,hy,rfl⟩
  exact ⟨rfl,p.baseCoordinates_radial_zero i hy⟩

structure PreparedPiece {g:MetricField} (Ω:ℝ) (i:Fin p.n) where
  P : PreparedRadialFrame (p.chart i) g
  periodic : P.Periodic Ω
  U : Set E
  open_U : IsOpen U
  contains_base : p.baseSpacetime i⊆U
  R : ℝ
  eta : ℝ
  R_pos : 0<R
  R_le : R≤P.R
  eta_pos : 0<eta
  sub : radialCylinder U R⊆P.W
  overlap : ∀ s∈Ioo (-eta) eta,radialCylinder U R⊆(p.chart i).helicalOverlap (p.chart i) Ω s
  maps : ∀ s∈Ioo (-eta) eta,MapsTo ((p.chart i).helicalChartMap (p.chart i) Ω s)
    (radialCylinder U R) P.W
  time_invariant : ∀ z:E,∀ v:ℝ,z∈U↔z+v • e 0∈U

theorem exists_preparedPiece {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0) (i:Fin p.n):
    Nonempty (p.PreparedPiece (g:=g) Ω i) :=by
  let c:=p.chart i
  obtain ⟨P,hP,hbase,_⟩:=PreparedRadialFrame.exists_periodic (c:=c) hg hΩ
    (p.baseCoordinates_compact i) (p.baseCoordinates_in_target i)
  have hKW:p.baseSpacetime i⊆P.W:=by
    intro z hz
    have hrad:radialScale 0 z=z:=by
      simp [radialScale,(p.baseSpacetime_zero i hz).2]
    have hp:proj4 z∈p.baseCoordinates i:=by
      rcases hz with ⟨y,hy,rfl⟩
      simpa only [proj4_embed4] using hy
    refine ⟨hbase z (by rwa [hrad]),?_⟩
    rw [(p.baseSpacetime_zero i hz).2,abs_zero]
    exact P.pos_R
  obtain ⟨U,hU,hKU,R,η,hR,hRP,hη,hsub,hov,hm,hU_time⟩:=
    P.exists_compact_helical_tube hP (p.baseSpacetime_compact i) hKW
      (fun z hz=>(p.baseSpacetime_zero i hz).1)
  exact ⟨{
    P:=P
    periodic:=hP
    U:=U
    open_U:=hU
    contains_base:=hKU
    R:=R
    eta:=η
    R_pos:=hR
    R_le:=hRP
    eta_pos:=hη
    sub:=hsub
    overlap:=hov
    maps:=hm
    time_invariant:=hU_time }⟩


end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
