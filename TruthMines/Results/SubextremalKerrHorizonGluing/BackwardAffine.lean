module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftCutCompatible
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineTailData
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftUniqueness

/-! Backward transport of the actual affine Kerr terminal shift, including the zero cut. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar OpticalFields Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

def affineOptical (c : Bool) : OpticalFields (State X s) :=
  ⟨affineLapse b hb s c,fun i x z=>affineMetric b hb s c R x i (projH4 z)⟩

theorem affineOptical_pair :
    OpticalFields.Pair (affineOptical b hb s R) (-1) (killingTime (unitKerrKappa b) (3/2)) (s+1) := by
  let F:=affineOptical b hb s R
  have hg (c : Bool) : (F c).Piece (affinePatch b c) (s+1) := by
    let h' := (affineMetric_seed b hb s c R).projected
    have hΩ : affineLapse b hb s c (X:=X)=(fun x z=>affineLapse b hb s c x (projH4 z)) :=
      funext fun x=>funext fun z=>(affineLapse_proj b hb s c x z).symm
    change OpticalPiece (affinePatch b c) (s+1) (affineLapse b hb s c)
      (fun x z=>affineMetric b hb s c R x 0 (projH4 z))
      (fun x z=>affineMetric b hb s c R x 1 (projH4 z))
      (fun x z=>affineMetric b hb s c R x 2 (projH4 z))
    rw [hΩ]
    refine ⟨h'.seed,fun x z=>by simp [projH4_idem],fun x z=>by simp [projH4_idem],
      fun x z=>by simp [projH4_idem],fun x z=>by simp [projH4_idem],?_⟩
    filter_upwards [affineMetric_ray b hb s c R,affineMetric_proj b hb s c R] with x hx hy z hz
    simp only [affineLapse_proj,hy]
    exact hx z hz.1 hz.2
  have hproj (p : Pt2) (t : ℝ) : projH4 (rayPt p t)=rayPt p t := projH4_eq_self (by simp [rayPt])
  have hA (c : Bool) (x : State X s) (p : Pt2) (t : ℝ) : (F c).triple x (rayPt p t)=
    (affineRadius b hb s c R x (rayPt p t) 0)^2 • (fun i=>affineAngular b hb s c R x i (rayPt p t)) := by
    funext i; simp [F,affineOptical,OpticalFields.triple,hproj,affineMetric,Pi.smul_apply]
  refine ⟨hg,?_,?_⟩
  · filter_upwards [affineRadius_stereo b hb s R,affineAngular_stereo b hb s R] with x hRad hAng c p hp hP t ht
    have hNS (p : Pt2) (hp : 1/4<normSq2 p) (hP : normSq2 p<4) :
        (F true).Ω x (rayPt p t)=(F false).Ω x (rayPt (stereoTransition2 p) t) ∧
        (F true).triple x (rayPt p t)=pullAngular p ((F false).triple x (rayPt (stereoTransition2 p) t)) := by
      let z:=rayPt p t
      have hz : z∈annulusCylH4 (affinePatch b true).lo (affinePatch b true).hi (1/4) :=
        ⟨rayPt_mem hP ht,by simpa [z,rayPt,normSq2] using hp⟩
      have hp' : angle z=p := by ext <;> simp [z,rayPt,angle]
      have he:=affineLapse_stereo b hb s x (z:=z) (by simpa [hp'] using hp.le) (by simpa [hp'] using hP.le)
      have hR':=hRad z hz
      have hS':=hAng z hz
      rw [show z=rayPt p t from rfl,rayPt_stereo] at he hR'
      rw [hp',show z=rayPt p t from rfl,rayPt_stereo] at hS'
      refine ⟨he,?_⟩
      rw [hA,hA,hR',pullAngular_smul,hS']
    cases c
    · let q:=stereoTransition2 p
      have hn : normSq2 p≠0 := ne_of_gt (by linarith)
      have hq:=RayFields.stereo_disk hp
      have hq0 : 1/4<normSq2 q := by
        rw [show q=stereoTransition2 p from rfl,normSq2_stereoTransition2 hn,lt_div_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      obtain ⟨e0,e1⟩:=hNS q hq0 hq
      have hInv : stereoTransition2 q=p := stereoTransition2_involutive hn
      rw [hInv] at e0 e1
      refine ⟨e0.symm,?_⟩
      change (F false).triple x (rayPt p t)=pullAngular p ((F true).triple x (rayPt q t))
      rw [e1,pullAngular_inverse hn]
    · exact hNS p hp hP
  · filter_upwards [eventually_all.mpr (affineRadius_turn b hb s R)] with x hx c p hp t ht
    have hz : rayPt p t∈cylH4 (affinePatch b c).lo (affinePatch b c).hi := rayPt_mem hp ht
    have h0:=affineLapse_turn b hb s c x (z:=rayPt p t) (by simpa [rayPt,angle] using hp)
    have h1:=hx c (rayPt p t) hz
    have h2 (i : Fin 3) := affineAngular_turn b hb s R c x i (z:=rayPt p t) (by simpa [rayPt,angle] using hp)
    rw [rayPt_turn] at h0 h1
    refine ⟨h0.symm,?_⟩
    rw [hA,hA,h1]
    congr 1
    funext i
    simpa only [rayPt_turn] using (h2 i).symm

def referenceShift (c : Bool) : IncomingCut (State X s) :=
  IncomingCut.zeroShift
    (fun _ p=>(unitKerrKappa b)⁻¹*(unitKerrVacJet b hb c).b12 (rayPt p 1))
    (fun _ p=>(unitKerrKappa b)⁻¹*(unitKerrVacJet b hb c).b13 (rayPt p 1))

theorem referenceShift_rep (c : Bool) : (referenceShift (X:=X) b hb s c).Represented c (s+1) := by
  let P : Patch := ⟨c,7/8,9/8⟩
  have hrep (i : Fin 19) : Rep (X:=State X s) P s (fun _=>jetComponent (unitKerrVacJet b hb c) i) :=
    jetComponent_rep (P:=P) (δ:=1/8) (a:=1) (l:=1/2) (u:=3/2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
      (fun c r=>by
        have h : JetDataContDiffOn4 r 0 2 (unitKerrVacJet b hb c) :=
          (unitKerrVacJet_forall_nat_cd b hb c r).of_le (by omega)
        have hsub : cylH4 (1/2) (3/2) ⊆ cylH4 0 2 := fun z hz=>
          ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
        exact ⟨h.hΩ₀.mono hsub,h.hg22.mono hsub,h.hg23.mono hsub,h.hg33.mono hsub,h.hb12.mono hsub,h.hb13.mono hsub,h.hk22.mono hsub,h.hk23.mono hsub,h.hk33.mono hsub,h.hw1.mono hsub,h.hb22.mono hsub,h.hb23.mono hsub,h.hh22.mono hsub,h.hh23.mono hsub,h.hh33.mono hsub,h.hw2.mono hsub,h.hb32.mono hsub,h.hb33.mono hsub,h.htau3.mono hsub⟩)
      (stereoCompatibility_both (unitKerrVacJet_compat b hb).2)
      (fun c z hz=>((unitKerrVacJet_compat b hb).1 c).1 z ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩) i
  have hcut (i : Fin 19) : CutRep c s (fun (_:State X s) p=>jetComponent (unitKerrVacJet b hb c) i (rayPt p 1)) :=
    (hrep i).cut contDiff_const (by norm_num [P])
  apply IncomingCut.zeroShift_represented
  · simpa [referenceShift,jetComponent] using (hcut 4).scale (unitKerrKappa b)⁻¹
  · simpa [referenceShift,jetComponent] using (hcut 5).scale (unitKerrKappa b)⁻¹

theorem referenceShift_compatible (x : State X s) {l u a : ℝ} :
    IncomingCompatible l u
      (fun c=>(referenceShift (X:=X) b hb s c).initial (affineOptical b hb s R c).Ω
        ((affineOptical b hb s R c).G 0) ((affineOptical b hb s R c).G 1) ((affineOptical b hb s R c).G 2) x) a := by
  have hJ : Correction.Compatible (1/2) (3/2) (fun c=>unitKerrVacJet b hb c) :=
    ⟨fun c=>((unitKerrVacJet_compat b hb).1 c).2,(unitKerrVacJet_compat b hb).2⟩
  exact IncomingCut.zeroShift_compatible
    ((ShiftCutCompatible.of_compatible (J:=fun (_:State X s) c=>unitKerrVacJet b hb c) (x:=x) hJ
      (a:=1) (by norm_num)).scale (unitKerrKappa b)⁻¹)

def backwardAffine (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  Collar.flow (affinePatch b c) (affineTerminal b)
    ((referenceShift (X:=X) b hb s c).initial (affineOptical b hb s R c).Ω
      ((affineOptical b hb s R c).G 0) ((affineOptical b hb s R c).G 1) ((affineOptical b hb s R c).G 2) x)

theorem backwardAffine_spec {r : ℕ} (hr : 3≤r) (hs : r+21≤s+1) :
    (∀ c,History (affinePatch b c) (s+1) (fun x=>backwardAffine b hb s R x c)) ∧
      ∀ᶠ x in 𝓝 0,(∀ c,Realizes (affinePatch b c) r (affineTerminal b)
        ((referenceShift (X:=X) b hb s c).initial (affineOptical b hb s R c).Ω
          ((affineOptical b hb s R c).G 0) ((affineOptical b hb s R c).G 1) ((affineOptical b hb s R c).G 2) x)
        (backwardAffine b hb s R x c)) ∧
      Correction.Compatible (-1) (killingTime (unitKerrKappa b) (3/2)) (backwardAffine b hb s R x) :=
  (affineOptical_pair b hb s R).realize (referenceShift_rep (X:=X) b hb s) hr hs contDiff_const
    (affineTerminal_mem b hb true) (Eventually.of_forall (fun x=>referenceShift_compatible b hb s R x))

end TruthMines.SubextremalKerrHorizonGluing.Correction
