/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedRadialFrame
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicFrame
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicGeneratorDerivativeCommutation

/-!
# A genuine periodic regular frame on each compact chart piece

The local smooth parallel transport theorem is applied on the
complete compact generator overlap strip. The tube lemma gives
a spatial open neighborhood on which the periodic extension
theorem applies. This constructs the actual prepared geometric
fields uniformly near the compact chart piece, rather than
assuming a globally smooth frame up to the singular boost.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

open TruthMines.Core.Geometry.Lorentzian

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField}

def Periodic (P:PreparedRadialFrame c g) (Ω:ℝ) : Prop :=
  (∀ z:E,∀ v:ℝ,z∈P.U↔z+v • e 0∈P.U) ∧
  (∀ r:ℝ,∀ z:E,P.F r (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z)=P.F r z)

theorem exists_periodic {Ω:ℝ} (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0)
    {K:Set E4} (hK:IsCompact K) (hKc:K⊆c.coord.target):
    ∃ P:PreparedRadialFrame c g,P.Periodic Ω ∧
      (∀ z:E,proj4 (radialScale 0 z)∈K → radialScale 0 z∈P.U) ∧
      ∃ F:ℝ→E→FrameColumns,P.F=periodicRadialFrame (HorizonShell4.period_pos hΩ) F := by
  let T:=HorizonShell4.period Ω
  let L:=Icc (-T) (2*T)
  let C:=(fun q:ℝ×E4=>embed4 q.1 q.2) '' (L×ˢ K)
  have hC:IsCompact C:=(isCompact_Icc.prod hK).image contDiff_embed4.continuous
  have hCc:C⊆c.spacetimeDomain:=by
    rintro _ ⟨⟨v,y⟩,hy,rfl⟩
    simpa only [NormalChart4.spacetimeDomain,Set.mem_preimage,proj4_embed4] using hKc hy.2
  obtain ⟨R,hR,W,hW,hCW,_,F,hF,hinit,hdom,hode⟩:=c.exists_radial_parallel_frame hg hC hCc
  let W':=(fun q:ℝ×E4=>embed4 q.1 q.2) ⁻¹' W
  have hW':IsOpen W':=hW.preimage contDiff_embed4.continuous
  have hsub:L×ˢ K⊆W':=fun q hq=>hCW ⟨q,hq,rfl⟩
  obtain ⟨B,A,_,hA,hLB,hKA,hBA⟩:=generalized_tube_lemma isCompact_Icc hK hW' hsub
  have hcover:∀ z:E,proj4 z∈A→z 0∈Ioo (-T) (2*T)→z∈W :=by
    intro z hz ht
    have h:=hBA (show (z 0,proj4 z)∈B×ˢ A from
      ⟨hLB ⟨ht.1.le,ht.2.le⟩,hz⟩)
    change embed4 (z 0) (proj4 z)∈W at h
    simpa only [embed4_proj4] using h
  let G:=periodicRadialFrame (HorizonShell4.period_pos hΩ) F
  have ⟨hG,hiG,hdG⟩:=c.periodicRadialFrame_spec hg hΩ hR hW hA hcover hF hinit hdom hode
  let P:PreparedRadialFrame c g:=
    { U:=proj4 ⁻¹' A
      R:=R
      open_U:=hA.preimage continuous_proj4
      pos_R:=hR
      F:=G
      smooth_F:=hG
      init_F:=hiG
      domain_F:=fun r hr z hz=>(hdG r hr z hz).1
      ode_F:=fun r hr z hz i a=>(hdG r hr z hz).2 i a }
  refine ⟨P,⟨?_,?_⟩,?_,F,rfl⟩
  · intro z v
    change proj4 z∈A↔proj4 (z+v • e 0)∈A
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add v) z]
    simp [HorizonShell4.vTranslationFlow]
  · intro r z
    exact (by simpa only [one_zsmul] using
      periodicRadialFrame_translate (HorizonShell4.period_pos hΩ) F r 1 z)
  · intro z hz
    exact hKA hz

variable (P:PreparedRadialFrame c g)

lemma W_time {Ω:ℝ} (hP:P.Periodic Ω) (z:E) (v:ℝ):
    z∈P.W↔z+v • e 0∈P.W := by
  change radialScale 0 z∈P.U ∧ |z 1|<P.R ↔
    radialScale 0 (z+v • e 0)∈P.U ∧ |(z+v • e 0) 1|<P.R
  rw [radialScale_zero_time_add,←hP.1 (radialScale 0 z) v]
  simp [e]

lemma V_time {Ω:ℝ} (hP:P.Periodic Ω) (z:E) (v:ℝ):
    z∈P.V↔z+v • e 0∈P.V := by
  change z∈P.W ∧ z 1≠0 ↔ z+v • e 0∈P.W ∧ (z+v • e 0) 1≠0
  rw [←P.W_time hP z v]
  simp [e]

lemma frame_time {Ω:ℝ} (hP:P.Periodic Ω) (z:E):
    P.frame (z+HorizonShell4.period Ω • e 0)=P.frame z := by
  unfold frame liftedRadialFrame
  rw [radialScale_zero_time_add,show (z+HorizonShell4.period Ω • e 0) 1=z 1 by simp [e],
    ←congrFun (HorizonShell4.vTranslationFlow_eq_add (HorizonShell4.period Ω)) (radialScale 0 z)]
  exact hP.2 _ _

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
