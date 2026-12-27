module

public import TruthMines.Results.SubextremalKerrHorizonGluing.QuietGeometry
public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundTail

/-! Strictly expanding entrance collar of the actual sacrificial tail. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
  {pack : WindowPack ℝ s 2} {b κ ε : ℝ} {R S : Bool → Data X}

def projectedTailRadius (pack : WindowPack ℝ s 2) (b κ ε : ℝ) (R S : Bool → Data X) (c : Bool) : Collar.Field X :=
  fun x z=>roundTailRadius pack b κ ε R S c x (projH4 z)

def projectedTailSpeed (pack : WindowPack ℝ s 2) (b κ ε : ℝ) (R S : Bool → Data X) (c : Bool) : Collar.Field X :=
  fun x z=>roundTailSpeed pack b κ ε R S c x (projH4 z)

variable (h : FixedTail pack b κ ε R S)

include h in
lemma projectedTailRadius_rep (c : Bool) : Rep (sacPatch c) s (projectedTailRadius pack b κ ε R S c) := by
  apply (roundTailRadius_rep h c).congr
  filter_upwards [near_face (P:=sacPatch c) (X:=X)] with q hq
  simp [projectedTailRadius,projH4_eq_self hq.2]

include h in
lemma projectedTailSpeed_rep (c : Bool) : Rep (sacPatch c) s (projectedTailSpeed pack b κ ε R S c) := by
  apply (roundTailSpeed_rep h c).congr
  filter_upwards [near_face (P:=sacPatch c) (X:=X)] with q hq
  simp [projectedTailSpeed,projH4_eq_self hq.2]

include h in
lemma projectedTailRadius_lower (c : Bool) : Lower (sacPatch c) (projectedTailRadius pack b κ ε R S c) := by
  apply (roundTailRadius_lower h c).congr
  filter_upwards [near_face (P:=sacPatch c) (X:=X)] with q hq
  simp [projectedTailRadius,projH4_eq_self hq.2]

include h in
lemma projectedTailSpeed_cut_lower (c : Bool) :
    CutLower c (onCut (fun _=>35/2) (projectedTailSpeed pack b κ ε R S c)) := by
  obtain ⟨d,hd,he⟩ := roundTailSpeed_lower h c
  refine ⟨d,hd,he.mono ?_⟩
  intro x hx p hp
  let z:=mkVec4 0 (35/2) p.1 p.2
  have h0 : projH4 z=z := projH4_eq_self (by simp [z])
  change d≤roundTailSpeed pack b κ ε R S c x (projH4 z)
  rw [h0]
  exact hx p hp

lemma projectedTailRadius_fixed (c : Bool) : Fixed (projectedTailRadius pack b κ ε R S c) := by
  intro x z; simp [projectedTailRadius,projH4_idem]

include h in
theorem projectedTailSpeed_eq (c : Bool) :
    ∀ᶠ x in 𝓝 0,∀ z∈(sacPatch c).face,
      partialField 1 (projectedTailRadius pack b κ ε R S c) x z=projectedTailSpeed pack b κ ε R S c x z := by
  filter_upwards [h.solution,roundTailRadius_first h c] with x hx hy z hz
  have h0 := projH4_eq_self hz.2
  have hz' : z∈cylH4 17 21 := hz.1
  have hcd := (contDiffOn_const.mul (contDiffOn_pi.mp (hx c).regular 0) :
    ContDiffOn ℝ _ (roundTailRadius pack b κ ε R S c x) (cylH4 17 21)).contDiffAt
    ((isOpen_cylH4 _ _).mem_nhds hz')
  have hd : DifferentiableAt ℝ (roundTailRadius pack b κ ε R S c x) z := hcd.differentiableAt (by norm_cast)
  have he := pderiv4_comp_projH4_ne_zero (show DifferentiableAt ℝ (roundTailRadius pack b κ ε R S c x) (projH4 z) by rwa [h0]) (by decide:(1:Fin 4)≠0)
  change pderiv4 1 (fun w=>roundTailRadius pack b κ ε R S c x (projH4 w)) z=
    roundTailSpeed pack b κ ε R S c x (projH4 z)
  rw [he,h0,hy z hz']

include h in
theorem exists_tail_entrance (hs : 1≤s) (c : Bool) :
    ∃ e>0,e≤1/4 ∧ ExpandingGeometry (⟨c,35/2-e,35/2+e⟩:Patch) s
      (fun _=>sacLapse κ) (projectedTailRadius pack b κ ε R S c)
      (fun _=>roundTailShape pack b ε c 0) (fun _=>roundTailShape pack b ε c 1)
      (fun _=>roundTailShape pack b ε c 2) := by
  let P:=sacPatch c
  have hR := projectedTailRadius_rep h c
  have hU := projectedTailSpeed_rep h c
  obtain ⟨d,hd,hl,hu,m,hm,he⟩ := hU.positiveNearCut (by norm_num [sacPatch]) (projectedTailSpeed_cut_lower h c)
  let e:=min d (1/4)
  have hep : 0<e := lt_min hd (by norm_num)
  have hed : e≤d := min_le_left _ _
  let Q : Patch:=⟨c,35/2-e,35/2+e⟩
  have hsub : Q.face⊆P.face := by
    intro z hz
    have ht : 35/2-e<z 1 ∧ z 1<35/2+e := hz.1.1
    exact ⟨⟨⟨by change 17<z 1; linarith [ht.1,min_le_right d (1/4:ℝ)],by change z 1<21; linarith [ht.2,min_le_right d (1/4:ℝ)]⟩,hz.1.2⟩,hz.2⟩
  have hv : Lower Q (partialField 1 (projectedTailRadius pack b κ ε R S c)) := by
    refine ⟨m,hm,near_iff.mpr ?_⟩
    filter_upwards [he,projectedTailSpeed_eq h c] with x hx hy z hz
    have ht : 35/2-e<z 1 ∧ z 1<35/2+e := hz.1.1
    rw [hy z (hsub hz)]
    exact hx z (hsub hz) (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hdet : ∀ᶠ x in 𝓝 (0:X),∀ z∈Q.face,area (fun _=>roundTailShape pack b ε c 0)
      (fun _=>roundTailShape pack b ε c 1) (fun _=>roundTailShape pack b ε c 2) x z=(roundWeight4 z)^2 :=
    Eventually.of_forall fun x z hz=>roundTailShape_det h c (hsub hz).1
  have hdet' : ∀ᶠ q in Q.near X,area (fun _=>roundTailShape pack b ε c 0)
      (fun _=>roundTailShape pack b ε c 1) (fun _=>roundTailShape pack b ε c 2) q.1 q.2=(roundWeight4 q.2)^2 := near_iff.mpr hdet
  have hD : Lower (X:=X) Q (area (fun _=>roundTailShape pack b ε c 0)
      (fun _=>roundTailShape pack b ε c 1) (fun _=>roundTailShape pack b ε c 2)) :=
    (roundWeight_lower (X:=X) Q).sq.congr (hdet'.mono fun q hq=>hq.symm)
  have hS (i : Fin 3) : Rep (X:=X) Q s (fun _=>roundTailShape pack b ε c i) :=
    (roundTailShape_rep h c i).restrictPatch rfl hsub
  have hF (i : Fin 3) : Fixed (X:=X) (fun _=>roundTailShape pack b ε c i) :=
    fun x z=>by simp [roundTailShape,sacAngular_proj]
  have hlp : Lower Q (fun (_:X)=>roundTailShape pack b ε c 0) :=
    ((h.coeff c).elliptic.scale (roundShapeScale_pos b)).restrictPatch hsub
  refine ⟨e,hep,min_le_right _ _,⟨(h.coeff c).lapse.restrictPatch rfl hsub,
    hR.restrictPatch rfl hsub,hS 0,hS 1,hS 2,(fun _=>sacLapse_proj κ),projectedTailRadius_fixed c,
    hF 0,hF 1,hF 2,(h.coeff c).pos.restrictPatch hsub,(projectedTailRadius_lower h c).restrictPatch hsub,
    hv,hlp,hD,hdet,?_⟩⟩
  filter_upwards [h.metric_ray c hs] with x hx z hz
  let J:=stage0JetData4 (sacLapse κ)
    (fun w=>projectedTailRadius pack b κ ε R S c x w^2*roundTailShape pack b ε c 0 w)
    (fun w=>projectedTailRadius pack b κ ε R S c x w^2*roundTailShape pack b ε c 1 w)
    (fun w=>projectedTailRadius pack b κ ε R S c x w^2*roundTailShape pack b ε c 2 w)
  let K:=stage0JetData4 (sacLapse κ) (tailMetric pack b κ ε R S c x 0)
    (tailMetric pack b κ ε R S c x 1) (tailMetric pack b κ ε R S c x 2)
  have hEq : jetDoubleNullMetric4 J=jetDoubleNullMetric4 K := by
    funext w
    have hEq' (i : Fin 3) : (projectedTailRadius pack b κ ε R S c x (projH4 w))^2*
        roundTailShape pack b ε c i (projH4 w)=tailMetric pack b κ ε R S c x i (projH4 w) := by
      simpa [projectedTailRadius,projH4_idem] using roundTail_reconstruct pack b κ ε R S c x i (projH4 w)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J,K,jetDoubleNullMetric4,stage0JetData4,doubleNullMetric4,jetOmega4,jetBeta2,jetBeta3,
        jetGamma22,jetGamma23,jetGamma33,hEq']
  change ricci4 (jetDoubleNullMetric4 J) z 1 1=0
  rw [hEq]
  exact hx z (hsub hz).1 hz.2

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

