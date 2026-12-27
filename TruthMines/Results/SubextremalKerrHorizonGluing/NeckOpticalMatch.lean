module

public import TruthMines.Results.SubextremalKerrHorizonGluing.EarlyFullHistory
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineNeckOptics

/-!
# Optical and shift matching at the neck
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

/-! ## Exact shift matching for the full early bridge via the two physical central endpoint matches -/

lemma cylinder_subset {l u l' u' : ℝ} (hl : l≤l') (hu : u'≤u) :
    cylH4 l' u'⊆cylH4 l u :=
  fun z hz=>⟨⟨hl.trans_lt hz.1.1,hz.1.2.trans_le hu⟩,hz.2⟩

lemma central_optical_base {x : State X s} {c : Bool} {k : ℕ}
    (h : Realizes (centerPatch c) k (-1)
      ((E.centralIncoming D C c).initial (E.centralOptical D C c).Ω
        ((E.centralOptical D C c).G 0) ((E.centralOptical D C c).G 1) ((E.centralOptical D C c).G 2) x)
      (E.centralHistory D C x c)) :
    opticalBase (E.centralHistory D C x c)=
      C.pack.centralBase (TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization.centerStart (State X s)) C.C c x := by
  have hP := (C.pack.rays_pair C.represented C.pos C.stereo C.turn C.even).optical
  have H (z : Vec4) := h.optical_same (hP.geo c) z
  unfold opticalBase WindowPack.centralBase
  congr 1
  · exact funext fun z=>(H z).1
  · funext z
    have e := congrFun (H z).2 0
    simpa only [opticalView,OpticalFields.triple,centralOptical,OpticalFields.ofRay,WindowPack.rays,
      WindowPack.metricField,Fin.isValue,Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,←expRadius_sq] using e
  · funext z
    have e := congrFun (H z).2 1
    change (E.centralHistory D C x c).g23 z=(E.centralOptical D C c).G 1 x z at e
    simpa only [opticalView,OpticalFields.triple,centralOptical,OpticalFields.ofRay,WindowPack.rays,
      WindowPack.metricField,Fin.isValue,Matrix.cons_val_succ,Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,←expRadius_sq] using e
  · funext z
    have e := congrFun (H z).2 2
    change (E.centralHistory D C x c).g33 z=(E.centralOptical D C c).G 2 x z at e
    simpa only [opticalView,OpticalFields.triple,centralOptical,OpticalFields.ofRay,WindowPack.rays,
      WindowPack.metricField,Fin.isValue,Matrix.cons_val_succ,Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,←expRadius_sq] using e

theorem full_shift_at_neck {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
      (E.fullHistory D C x c).b12 (rayPt p 20)=unitKerrKappa b*(backwardAffine b hb s R x c).b12 (rayPt p (a x)) ∧
      (E.fullHistory D C x c).b13 (rayPt p 20)=unitKerrKappa b*(backwardAffine b hb s R x c).b13 (rayPt p (a x)) := by
  have hPL := D.left_pair
  have hPM := (C.pack.rays_pair C.represented C.pos C.stereo C.turn C.even).optical
  have hPR := D.right_pair (E.tail_pair ha ha0) E.tail_radius_fixed E.tail_shape_fixed
  have hPF := E.fullOptical_pair D C hM ha₁ hr₁ ha ha0 hk hs
  have hOL := E.left_lapse_cut D hM ha₁ hr₁ hk hs
  have hOR := E.right_lapse_cut D ha ha0 hk hs
  filter_upwards [(E.leftHistory_spec D hM ha₁ hr₁ hk hs).2,
    (E.centralHistory_spec D C hM ha₁ hr₁ hk hs).2,(E.rightHistory_spec D ha ha0 hk hs).2,
    (E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2,
    D.assembled_agreements C E.σpos hOL hOR,C.moment] with x hxL hxM hxR hxF hxA hxT c p hp
  let θ:=Real.exp (-C.L)
  let ν:=θ^2
  have hθ : 0<θ := Real.exp_pos _
  have hν : 0<ν := sq_pos_of_pos hθ
  let J := E.fullHistory D C x c
  let L := scaleUJetData4 ν (E.leftHistory D x c)
  let U := E.centralHistory D C x c
  let M := lengthScaleJet E.σ U
  let N := E.rightHistory D x c
  let P₁ : Patch:=⟨c,-4-D.δL/2,-1+D.δL/128⟩
  let P₂ : Patch:=⟨c,-1-D.δL/128,14+D.δR/128⟩
  let P₃ : Patch:=⟨c,14-D.δR/128,21⟩
  have hδL:=D.δLpos
  have hδR:=D.δRpos
  have hδLS:=D.δLsmall
  have hδRS:=D.δRsmall
  have eL : Einstein P₁ k L :=
    ((hxL.1 c).toEinstein.scaleU hk hν).restrict (cylinder_subset le_rfl (by dsimp [P₁];linarith))
  have eM : Einstein P₂ k M :=
    ((hxM.1 c).toEinstein.lengthScale hk E.σpos).restrict
      (cylinder_subset (by dsimp [P₂,centerPatch];linarith) (by dsimp [P₂,centerPatch];linarith))
  have eN : Einstein P₃ k N :=
    (hxR.1 c).toEinstein.restrict (cylinder_subset (by dsimp [P₃];linarith) le_rfl)
  have eJ : Einstein (⟨c,-4-D.δL/2,21⟩:Patch) k J := (hxF.1 c).toEinstein
  have hFL (z : Vec4) (hz : z∈cylH4 P₁.lo P₁.hi) :
      (opticalView J).SameAt (opticalView L) x z := by
    have hJ' := (hxF.1 c).optical_same (hPF.geo c) z
    have hL' := opticalView_scaleU hθ ((hxL.1 c).optical_same (hPL.geo c) z)
    exact (hJ'.trans (D.assembled_left C c x (by dsimp [P₁] at hz;linarith [hz.1.2]))).trans hL'.symm
  have hFM (z : Vec4) (hz : z∈cylH4 P₂.lo P₂.hi) :
      (opticalView J).SameAt (opticalView M) x z := by
    have hJ' := (hxF.1 c).optical_same (hPF.geo c) z
    have hM' := opticalView_lengthScale (σ:=E.σ) ((hxM.1 c).optical_same (hPM.geo c) z)
    exact (hJ'.trans ((hxA c).1 z hz)).trans hM'.symm
  have hFN (z : Vec4) (hz : z∈cylH4 P₃.lo P₃.hi) :
      (opticalView J).SameAt (opticalView N) x z :=
    (((hxF.1 c).optical_same (hPF.geo c) z).trans ((hxA c).2 z hz)).trans
      ((hxR.1 c).optical_same (hPR.geo c) z).symm
  have hL₀ : (-4:ℝ)∈Ioo P₁.lo P₁.hi := by dsimp [P₁];constructor <;> linarith
  have hL₁ : (-1:ℝ)∈Ioo P₁.lo P₁.hi := by dsimp [P₁];constructor <;> linarith
  have hM₀ : (-1:ℝ)∈Ioo P₂.lo P₂.hi := by dsimp [P₂];constructor <;> linarith
  have hM₁ : (14:ℝ)∈Ioo P₂.lo P₂.hi := by dsimp [P₂];constructor <;> linarith
  have hR₀ : (14:ℝ)∈Ioo P₃.lo P₃.hi := by dsimp [P₃];constructor <;> linarith
  have hR₁ : (20:ℝ)∈Ioo P₃.lo P₃.hi := by dsimp [P₃];constructor <;> linarith
  have hsubJ₁ := cylinder_subset (u:=21) (l:=-4-D.δL/2) (l':=P₁.lo) (u':=P₁.hi) le_rfl (by dsimp [P₁];linarith)
  have hsubL := cylinder_subset (l:=-4-D.δL/2) (u:=-1+D.δL/2) (l':=P₁.lo) (u':=P₁.hi) le_rfl (by dsimp [P₁];linarith)
  have hSL := (eJ.restrict hsubJ₁).shift_unique eL hk hL₀ (fun z hz=>(hFL z hz).jet_tuple) (by
    intro z hz h1
    obtain ⟨e0,e1,_⟩ := (hxF.1 c).start z ⟨hsubJ₁ hz.1,hz.2⟩ h1
    obtain ⟨f0,f1,_⟩ := (hxL.1 c).start z ⟨hsubL hz.1,hz.2⟩ h1
    change J.b12 z=ν*(E.leftHistory D x c).b12 z ∧ J.b13 z=ν*(E.leftHistory D x c).b13 z
    rw [e0,e1,f0,f1]
    exact ⟨rfl,rfl⟩)
  have hsubJ₂ := cylinder_subset (l:=-4-D.δL/2) (u:=21) (l':=P₂.lo) (u':=P₂.hi)
    (by dsimp [P₂];linarith) (by dsimp [P₂];linarith)
  have hSubM := cylinder_subset (l:=(-2:ℝ)) (u:=15) (l':=P₂.lo) (u':=P₂.hi)
    (by dsimp [P₂];linarith) (by dsimp [P₂];linarith)
  have hMstart (q : Pt2) (hq : normSq2 q<4) :
      U.b12 (rayPt q (-1))=ν*(E.leftHistory D x c).b12 (rayPt q (-1)) ∧
      U.b13 (rayPt q (-1))=ν*(E.leftHistory D x c).b13 (rayPt q (-1)) := by
    obtain ⟨e0,e1,_⟩ := (hxM.1 c).start (rayPt q (-1))
      ⟨rayPt_mem hq (by norm_num [centerPatch]),by simp [rayPt]⟩ (by simp [rayPt])
    have hAng : angle (rayPt q (-1))=q := by ext <;> simp [rayPt,angle]
    exact ⟨by simpa [U,ν,θ,centralIncoming,IncomingCut.shiftFromHistory,IncomingCut.initial,IncomingCut.zeroShift,onCut,hAng,rayPt,angle] using e0,
      by simpa [U,ν,θ,centralIncoming,IncomingCut.shiftFromHistory,IncomingCut.initial,IncomingCut.zeroShift,onCut,hAng,rayPt,angle] using e1⟩
  have hSM := (eJ.restrict hsubJ₂).shift_unique eM hk hM₀ (fun z hz=>(hFM z hz).jet_tuple) (by
    intro z hz h1
    have he : rayPt (angle z) (-1)=z := by ext i;fin_cases i <;> simp [rayPt,angle,hz.2,h1]
    have hZ : z∈cylH4 P₁.lo P₁.hi := ⟨by simpa [h1] using hL₁,hz.1.2⟩
    have hA := hSL z hZ
    have hB := hMstart (angle z) hz.1.2
    rw [he] at hB
    exact ⟨hA.1.trans hB.1.symm,hA.2.trans hB.2.symm⟩)
  have hsubJ₃ := cylinder_subset (l:=-4-D.δL/2) (u:=21) (l':=P₃.lo) (u':=P₃.hi)
    (by dsimp [P₃];linarith) le_rfl
  have hLopt (q : Pt2) (hq : normSq2 q<4) : OpticalSameAt M L (rayPt q (-1)) := by
    let W:=cylH4 P₁.lo P₁.hi ∩ cylH4 P₂.lo P₂.hi
    exact OpticalSameAt.of_open ((isOpen_cylH4 _ _).inter (isOpen_cylH4 _ _))
      (show rayPt q (-1)∈W from ⟨rayPt_mem hq hL₁,rayPt_mem hq hM₀⟩)
      (fun z hz=>((hFM z hz.2).symm.trans (hFL z hz.1)).jet_tuple)
  have hRopt (q : Pt2) (hq : normSq2 q<4) : OpticalSameAt M N (rayPt q 14) := by
    let W:=cylH4 P₂.lo P₂.hi ∩ cylH4 P₃.lo P₃.hi
    exact OpticalSameAt.of_open ((isOpen_cylH4 _ _).inter (isOpen_cylH4 _ _))
      (show rayPt q 14∈W from ⟨rayPt_mem hq hM₁,rayPt_mem hq hR₀⟩)
      (fun z hz=>((hFM z hz.1).symm.trans (hFN z hz.2)).jet_tuple)
  have hMN (q : Pt2) (hq : normSq2 q<4) : U.b12 (rayPt q 14)=N.b12 (rayPt q 14) ∧ U.b13 (rayPt q 14)=N.b13 (rayPt q 14) :=
    central_shift_transfer C.pack _ C.C c x (hxM.1 c).toEinstein (hxL.1 c).toEinstein hk
      (E.central_optical_base D C (hxM.1 c)) E.σpos hν hq
      (hsubL (rayPt_mem hq hL₁)) (hLopt q hq) (hRopt q hq) (hMstart q hq) (hxT c q hq)
  have hSN := (eJ.restrict hsubJ₃).shift_unique eN hk hR₀ (fun z hz=>(hFN z hz).jet_tuple) (by
    intro z hz h1
    have he : rayPt (angle z) 14=z := by ext i;fin_cases i <;> simp [rayPt,angle,hz.2,h1]
    have hZ : z∈cylH4 P₂.lo P₂.hi := ⟨by simpa [h1] using hM₁,hz.1.2⟩
    have hA := hSM z hZ
    have hB := hMN (angle z) hz.1.2
    rw [he] at hB
    exact ⟨hA.1.trans hB.1,hA.2.trans hB.2⟩)
  have hEnd := hSN (rayPt p 20) (rayPt_mem hp hR₁)
  have hEnd' := (hxR.1 c).start (rayPt p 20)
    ⟨rayPt_mem hp ⟨by linarith,by norm_num⟩,by simp [rayPt]⟩ (by simp [rayPt])
  obtain ⟨g0,g1,_⟩:=hEnd'
  have hAng : angle (rayPt p 20)=p := by ext <;> simp [rayPt,angle]
  exact ⟨hEnd.1.trans (by simpa [N,rightIncoming,IncomingCut.shiftFromHistory,IncomingCut.initial,IncomingCut.zeroShift,onCut,hAng,rayPt,angle] using g0),
    hEnd.2.trans (by simpa [N,rightIncoming,IncomingCut.shiftFromHistory,IncomingCut.initial,IncomingCut.zeroShift,onCut,hAng,rayPt,angle] using g1)⟩

/-! ## Exact four-coefficient optical matching of the sacrificial tail with the affine Kerr ray -/

theorem near_affine_cut (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) :
    ∀ᶠ x in 𝓝 0, |a x|<min 1 (affineClipBase (unitKerrKappa b))/(2*Real.exp (unitKerrKappa b)) := by
  have hp : 0<min 1 (affineClipBase (unitKerrKappa b))/(2*Real.exp (unitKerrKappa b)) :=
    div_pos (lt_min zero_lt_one (Real.exp_pos _)) (mul_pos (by norm_num) (Real.exp_pos _))
  have ht : Tendsto a (𝓝 0) (𝓝 0) := ha0 ▸ ha.continuous.continuousAt
  have he : ∀ᶠ y : ℝ in 𝓝 0,y∈Metric.ball 0 (min 1 (affineClipBase (unitKerrKappa b))/(2*Real.exp (unitKerrKappa b))) := Metric.ball_mem_nhds _ hp
  exact ht.eventually (he.mono fun y hy=>by simpa [Metric.mem_ball,Real.dist_eq] using hy)

theorem neck_optical_same (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 (39/2) 21,
      (D.assembled C c).Ω x z=sacLapse (unitKerrKappa b) z ∧
      (∀ i,(D.assembled C c).G i x z=
        (affineOptical b hb s R c).G i x (generatorChange (neckV (unitKerrKappa b) (a x)) z)) ∧
      (affineOptical b hb s R c).Ω x (generatorChange (neckV (unitKerrKappa b) (a x)) z)
        =1/Real.sqrt (unitKerrKappa b) := by
  filter_upwards [eventually_all.mpr (fun c=>neckRadius_matches b hb s R ha ha0 E.fixedTail E.support c),
    near_affine_cut (b:=b) ha ha0] with x hRad ha' c z hz
  let κ:=unitKerrKappa b
  let f:=neckV κ (a x)
  let w:=generatorChange f z
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hbnd := neckV_bound hκ ha' hz.1.2
  have hz' : projH4 z∈cylH4 (39/2) 21 := projH4_mem_cylH4.mpr hz
  have hP : (D.assembled C c).SameAt (D.rightOptical c) x z :=
    OpticalFields.paste_same_right (by linarith [D.δRpos]) (by linarith [hz.1.1,D.δRsmall])
  have hS : (D.rightOptical c).SameAt (OpticalFields.ofRay (E.tail c)) x z := D.right_tail c x (by linarith [hz.1.1])
  have hT := hP.trans hS
  have hq (i : Fin 3) : sacAngular E.pack b c E.ε i (projH4 z)=referenceComponent b i (angle z) := by
    rw [sacAngular_quiet (pack:=E.pack) (b:=b) c E.ε i]
    · simp [angle]
    · intro j
      rcases E.support j with hj|hj <;> rw [hj,projH4_one] <;>
        exact lt_of_lt_of_le (by linarith [hz.1.1]) (le_abs_self _)
  have hA (i : Fin 3) : affineAngular b hb s c R x i (projH4 w)=referenceComponent b i (angle z) := by
    rw [affineAngular_quiet b hb s R c x i (by simpa [w,f,κ,generatorChange] using hbnd.2.le)]
    simp [w,f,angle]
  have hR : Polarization.fixedTail E.pack b κ c (affineTailR b hb s R a c) (affineTailP b hb s R a c) E.ε x (projH4 z) 0=
      affineRadius b hb s c R x (projH4 w) 0 := by
    have he := congrFun (hRad c (projH4 z) hz') 0
    simpa [neckRadius,w,f,κ,generatorChange_proj] using he
  refine ⟨hT.1,fun i=>?_,?_⟩
  · have hG := congrFun hT.2 i
    change (D.assembled C c).G i x z=(OpticalFields.ofRay (E.tail c)).G i x z at hG
    rw [hG]
    change (projectedTailRadius E.pack b κ E.ε (affineTailR b hb s R a) (affineTailP b hb s R a) c x z)^2*
      roundTailShape E.pack b E.ε c i z=affineMetric b hb s c R x i (projH4 w)
    rw [show roundTailShape E.pack b E.ε c i z=roundTailShape E.pack b E.ε c i (projH4 z) by simp [roundTailShape,sacAngular_proj]]
    unfold projectedTailRadius
    rw [roundTail_reconstruct]
    unfold tailMetric affineMetric
    rw [hR,hq,hA]
  · exact affineLapse_quiet b hb s c x (by simpa [w,f,κ,generatorChange] using hbnd.2.le)

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
