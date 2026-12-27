module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BLNativeSetup
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpandingDecomposition

/-! A uniform strictly expanding native collar on each angular disk. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL

open Superposition Optics TruthMines.BlackHoleUniqueness

variable {M a r v vK : ℝ} (B : NativeBL M a r v vK)
    (hM : 0≤M) (ha : |a|≤M) (hr : kerrOuterHorizonRadius M a<r)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def radius (c : Bool) : Field X := metricRadius (B.field c 1) (B.field c 2) (B.field c 3)

def shape (c : Bool) (i : Fin 3) : Field X :=
  metricShape (B.field c 1) (B.field c 2) (B.field c 3) (B.field c (Fin.castLE (by decide) i+1))

lemma radius_native (c : Bool) (x : X) :
    B.radius c x=metricConformalPhi
      (collarG22 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r))
      (collarG23 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r))
      (collarG33 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r)) := by
  funext z
  simp [radius,metricRadius,metricConformalPhi,field,jetComponent,incoming,freezeIncomingJet,
    jet,nativeZeroJet,doubleNullCubicCollarJet4,collarG22,collarG23,collarG33,projH4_idem]

lemma radius_speed_lower (c : Bool) : Lower (B.patch c) (partialField 1 (B.radius (X:=X) c)) := by
  refine ⟨B.expansion,B.expansion_pos,near_iff.mpr (Eventually.of_forall ?_)⟩
  intro x z hz
  change _≤pderiv4 1 (B.radius c x) z
  rw [B.radius_native]
  exact B.expanding c z (B.patch_sub c hz.1)

include hM ha hr in
theorem exists_expanding (c : Bool) :
    ∃ e>0,e≤B.width/8 ∧ ExpandingGeometry (X:=X) (⟨c,v-e,v+e⟩:Patch) s
      (B.field c 0) (B.radius c) (B.shape c 0) (B.shape c 1) (B.shape c 2) := by
  let P:=B.patch c
  let L:=B.field (X:=X) c 1
  let A:=area (B.field (X:=X) c 1) (B.field c 2) (B.field c 3)
  have hL : Rep P s L := B.field_rep hM ha hr c 1
  have hA : Rep P s A := ((B.field_rep hM ha hr c 1).mul (B.field_rep hM ha hr c 3)).sub
    (B.field_rep hM ha hr c 2).squared
  obtain ⟨dL,hdL,hlL,huL,gL,hgL,hgl⟩ := hL.positiveNearCut (B.center_mem c) (B.field_xx_cut hM ha hr c)
  obtain ⟨dD,hdD,hlD,huD,gD,hgD,hgd⟩ := hA.positiveNearCut (B.center_mem c) (B.field_det_cut hM ha hr c)
  let e:=min (B.width/8) (min dL dD)
  have he : 0<e := lt_min (by linarith [B.width_pos]) (lt_min hdL hdD)
  have heW : e≤B.width/8 := min_le_left _ _
  have heL : e≤dL := (min_le_right _ _).trans (min_le_left _ _)
  have heD : e≤dD := (min_le_right _ _).trans (min_le_right _ _)
  let Q : Patch := ⟨c,v-e,v+e⟩
  have hQ : Q.lo<Q.hi := by change v-e<v+e; linarith
  have hsub : Q.face⊆P.face := by
    intro z hz
    exact ⟨⟨⟨by change v-B.width/4<z 1; linarith [hz.1.1.1,B.width_pos],
      by change z 1<v+B.width/4; linarith [hz.1.1.2,B.width_pos]⟩,hz.1.2⟩,hz.2⟩
  have hlp : Lower Q L := by
    refine ⟨gL,hgL,near_iff.mpr ?_⟩
    filter_upwards [hgl] with x hx z hz
    exact hx z (hsub hz) (abs_le.mpr ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩)
  have hdp : Lower Q A := by
    refine ⟨gD,hgD,near_iff.mpr ?_⟩
    filter_upwards [hgd] with x hx z hz
    exact hx z (hsub hz) (abs_le.mpr ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩)
  have hrp (i : Fin 19) : Rep (X:=X) Q s (B.field c i) := (B.field_rep (X:=X) (s:=s) hM ha hr c i).restrictPatch rfl hsub
  have hΩ : Lower (X:=X) Q (B.field c 0) := by
    apply (Lower.const (P:=Q) (X:=X) zero_lt_one).congr
    exact Eventually.of_forall fun q=>(B.field_lapse c q.1 q.2).symm
  have hP : OpticalPiece (X:=X) Q s (B.field c 0) (B.field c 1) (B.field c 2) (B.field c 3) :=
    ⟨⟨Order.of_rep (hrp 0) le_rfl (by omega),Order.of_rep (hrp 1) le_rfl (by omega),
       Order.of_rep (hrp 2) le_rfl (by omega),Order.of_rep (hrp 3) le_rfl (by omega),hΩ,hlp,hdp⟩,
      B.field_fixed c 0,B.field_fixed c 1,B.field_fixed c 2,B.field_fixed c 3,
      (B.field_ray c).mono fun x hx z hz=>hx z (hsub hz)⟩
  have he' := hP.expanding hQ ((B.radius_speed_lower c).restrictPatch hsub)
  exact ⟨e,he,heW,he'⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL

