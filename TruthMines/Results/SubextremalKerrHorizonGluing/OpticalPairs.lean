module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalConnectors

/-! The two-coordinate optical fields of a patched vacuum hypersurface. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure OpticalFields (X : Type) where
  Ω : Field X
  G : Fin 3→Field X

namespace OpticalFields

def triple (F : OpticalFields X) (x : X) (z : Vec4) : AngularTriple := fun i=>F.G i x z

def Piece (F : OpticalFields X) (P : Patch) (s : ℕ) : Prop :=
  OpticalPiece P s F.Ω (F.G 0) (F.G 1) (F.G 2)

structure Pair (F : Bool→OpticalFields X) (l u : ℝ) (s : ℕ) : Prop where
  geo : ∀ c,(F c).Piece (⟨c,l,u⟩:Patch) s
  stereo : ∀ᶠ x in 𝓝 0,∀ c p,1/4<normSq2 p→normSq2 p<4→∀ t∈Ioo l u,
    (F c).Ω x (rayPt p t)=(F (!c)).Ω x (rayPt (stereoTransition2 p) t) ∧
    (F c).triple x (rayPt p t)=pullAngular p ((F (!c)).triple x (rayPt (stereoTransition2 p) t))
  turn : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→∀ t∈Ioo l u,
    (F c).Ω x (rayPt p t)=(F c).Ω x (rayPt (halfTurn2 p) t) ∧
    (F c).triple x (rayPt p t)=(F c).triple x (rayPt (halfTurn2 p) t)

def ofRay (F : RayFields X) : OpticalFields X :=
  ⟨F.Ω,fun i x z=>F.φ x z^2*F.S i x z⟩

lemma ofRay_triple (F : RayFields X) (x : X) (z : Vec4) :
    (ofRay F).triple x z=F.φ x z^2 • F.triple x z := rfl

theorem _root_.TruthMines.SubextremalKerrHorizonGluing.Collar.RayFields.Pair.optical
    {F : Bool→RayFields X} {s : ℕ} {l u : ℝ} (h : RayFields.Pair F l u s) :
    Pair (fun c=>ofRay (F c)) l u s := by
  refine ⟨fun c=>(h.geo c).opticalPiece,?_,?_⟩
  · filter_upwards [h.stereo] with x hx c p hp hP t ht
    have h' := hx c p (ne_of_gt (by linarith)) hp hP
    refine ⟨h'.lapse t ht,?_⟩
    rw [ofRay_triple,ofRay_triple,h'.radius t ht,h'.shape t ht]
    exact (pullAngular_smul p _ _).symm
  · filter_upwards [h.turn] with x hx c p hp t ht
    have h' := hx c p hp
    exact ⟨h'.lapse t ht,by rw [ofRay_triple,ofRay_triple,h'.radius t ht,h'.shape t ht]; rfl⟩

lemma Piece.fixedG {F : OpticalFields X} {P : Patch} {s : ℕ} (h : F.Piece P s) :
    ∀ i,Fixed (F.G i) := by
  intro i; fin_cases i
  · exact h.xxFixed
  · exact h.xyFixed
  · exact h.yyFixed

theorem Pair.restrict {F : Bool→OpticalFields X} {l u l' u' : ℝ} {s : ℕ}
    (h : Pair F l u s) (hl : l≤l') (hu : u'≤u) : Pair F l' u' s := by
  refine ⟨fun c=>OpticalPiece.restrict (h.geo c) rfl (fun z hz=>⟨⟨⟨hl.trans_lt hz.1.1.1,
    hz.1.1.2.trans_le hu⟩,hz.1.2⟩,hz.2⟩),?_,?_⟩
  · exact h.stereo.mono fun x hx c p h0 h1 t ht=>hx c p h0 h1 t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩
  · exact h.turn.mono fun x hx c p hp t ht=>hx c p hp t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩

def paste (F G : OpticalFields X) (a δ : ℝ) : OpticalFields X :=
  ⟨pastedField a δ F.Ω G.Ω,fun i=>pastedField a δ (F.G i) (G.G i)⟩

lemma rayPt_generator (f : ℝ→ℝ) (p : Pt2) (t : ℝ) :
    generatorChange f (rayPt p t)=rayPt p (f t) := by
  ext i; fin_cases i <;> simp [generatorChange,rayPt]

lemma paste_triple (F G : OpticalFields X) (a δ : ℝ) (x : X) (p : Pt2) (t : ℝ) :
    (F.paste G a δ).triple x (rayPt p t)=
      leftCut a δ t • F.triple x (rayPt p (upperClamp (a+2*δ) δ t))+
      (1-leftCut a δ t) • G.triple x (rayPt p (lowerClamp a δ t)) := by
  funext i
  simp only [triple,paste,pastedField,blendAngular,rayPt_generator,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

lemma paste_lapse (F G : OpticalFields X) (a δ : ℝ) (x : X) (p : Pt2) (t : ℝ) :
    (F.paste G a δ).Ω x (rayPt p t)=
      leftCut a δ t * F.Ω x (rayPt p (upperClamp (a+2*δ) δ t))+
      (1-leftCut a δ t) * G.Ω x (rayPt p (lowerClamp a δ t)) := by
  simp only [paste,pastedField,blendAngular,rayPt_generator]
  rfl

theorem Pair.paste {F G : Bool→OpticalFields X} {l u l' u' a δ : ℝ} {s : ℕ}
    (hF : Pair F l u s) (hG : Pair G l' u' s) (hδ : 0<δ)
    (hl : l<a-2*δ) (hu : a+4*δ<u) (hl' : l'<a-2*δ) (hu' : a+4*δ<u')
    (he : ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 l' u,z 1<u'→z 1>l→
      (F c).Ω x z=(G c).Ω x z ∧ (F c).triple x z=(G c).triple x z) :
    Pair (fun c=>(F c).paste (G c) a δ) l u' s := by
  have hgeo (c : Bool) : ((F c).paste (G c) a δ).Piece (⟨c,l,u'⟩:Patch) s := by
    change OpticalPiece (⟨c,l,u'⟩:Patch) s (pastedField a δ (F c).Ω (G c).Ω)
      (pastedField a δ ((F c).G 0) ((G c).G 0)) (pastedField a δ ((F c).G 1) ((G c).G 1))
      (pastedField a δ ((F c).G 2) ((G c).G 2))
    apply OpticalPiece.paste (T:=⟨c,l,u'⟩) (hF.geo c) (hG.geo c) hδ rfl rfl rfl rfl hl hu hl' hu'
    filter_upwards [he] with x hx z hz h0 h1
    obtain ⟨hΩ,hG'⟩:=hx c z hz h0 h1
    exact ⟨hΩ,congrFun hG' 0,congrFun hG' 1,congrFun hG' 2⟩
  have htime (t : ℝ) (ht : t∈Ioo l u') :
      upperClamp (a+2*δ) δ t∈Ioo l u ∧ lowerClamp a δ t∈Ioo l' u' :=
    ⟨upperClamp_range hδ (by linarith) (by linarith) ht.1,lowerClamp_range hδ hl' (by linarith) ht.2⟩
  refine ⟨hgeo,?_,?_⟩
  · filter_upwards [hF.stereo,hG.stereo] with x hx hy c p hp hP t ht
    obtain ⟨e0,e1⟩:=hx c p hp hP _ (htime t ht).1
    obtain ⟨f0,f1⟩:=hy c p hp hP _ (htime t ht).2
    exact ⟨by rw [paste_lapse,paste_lapse,e0,f0],
      by rw [paste_triple,paste_triple,e1,f1,pullAngular_add,pullAngular_smul,pullAngular_smul]⟩
  · filter_upwards [hF.turn,hG.turn] with x hx hy c p hp t ht
    obtain ⟨e0,e1⟩:=hx c p hp _ (htime t ht).1
    obtain ⟨f0,f1⟩:=hy c p hp _ (htime t ht).2
    exact ⟨by rw [paste_lapse,paste_lapse,e0,f0],by rw [paste_triple,paste_triple,e1,f1]⟩

def fromTail {s : ℕ} (pack : WindowPack ℝ s 2) (b κ ε : ℝ) (R S : Bool→Data X) (c : Bool) : OpticalFields X :=
  ofRay (RayFields.tail pack b κ ε R S c)

theorem tail_pair {s : ℕ} {pack : WindowPack ℝ s 2} {b κ ε : ℝ} {R S : Bool→Data X}
    (h : FixedTail pack b κ ε R S) (hs : 1≤s)
    (hI : ∀ᶠ x in 𝓝 0,∀ c p,1/4<normSq2 p→normSq2 p<4→
      R c x p=R (!c) x (stereoTransition2 p) ∧ S c x p=S (!c) x (stereoTransition2 p))
    (hev : ∀ i,(pack.W i).EvenAmplitudes)
    (hT : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
      R c x (halfTurn2 p)=R c x p ∧ S c x (halfTurn2 p)=S c x p) :
    Pair (fromTail pack b κ ε R S) 17 21 s := by
  let F:=fromTail pack b κ ε R S
  have hF (c : Bool) (x : X) (i : Fin 3) (z : Vec4) :
      (F c).G i x z=tailMetric pack b κ ε R S c x i (projH4 z) := by
    change (projectedTailRadius pack b κ ε R S c x z)^2*roundTailShape pack b ε c i z=_
    rw [show roundTailShape pack b ε c i z=roundTailShape pack b ε c i (projH4 z) by simp [roundTailShape,sacAngular_proj]]
    exact roundTail_reconstruct pack b κ ε R S c x i (projH4 z)
  have hg (c : Bool) : (F c).Piece (sacPatch c) s := by
    let h' := (h.metric_seed c).projected
    have hG (i : Fin 3) : (F c).G i=fun x z=>tailMetric pack b κ ε R S c x i (projH4 z) :=
      funext fun x=>funext fun z=>hF c x i z
    change OpticalPiece (sacPatch c) s (fun _=>sacLapse κ) ((F c).G 0) ((F c).G 1) ((F c).G 2)
    rw [hG 0,hG 1,hG 2]
    have hΩ : (fun x : X=>sacLapse κ)=(fun x z=>sacLapse κ (projH4 z)) :=
      funext fun x=>funext fun z=>(sacLapse_proj κ z).symm
    rw [hΩ]
    refine ⟨h'.seed,fun x z=>by simp [projH4_idem],fun x z=>by simp [projH4_idem],
      fun x z=>by simp [projH4_idem],fun x z=>by simp [projH4_idem],?_⟩
    filter_upwards [h.metric_ray c hs] with x hx z hz
    have he : jetDoubleNullMetric4 (stage0JetData4 (fun z=>sacLapse κ (projH4 z))
      (fun z=>tailMetric pack b κ ε R S c x 0 (projH4 z))
      (fun z=>tailMetric pack b κ ε R S c x 1 (projH4 z))
      (fun z=>tailMetric pack b κ ε R S c x 2 (projH4 z)))=
        jetDoubleNullMetric4 (stage0JetData4 (sacLapse κ) (tailMetric pack b κ ε R S c x 0)
          (tailMetric pack b κ ε R S c x 1) (tailMetric pack b κ ε R S c x 2)) := by
      funext z; ext i j; fin_cases i <;> fin_cases j <;> simp [jetDoubleNullMetric4,doubleNullMetric4,
        stage0JetData4,jetOmega4,jetBeta2,jetBeta3,jetGamma22,jetGamma23,jetGamma33,projH4_idem]
    rw [he]
    exact hx z hz.1 hz.2
  refine ⟨hg,?_,?_⟩
  · filter_upwards [h.stereo hI] with x hx c p hp hP t ht
    let q:=stereoTransition2 p
    let z:=rayPt p t
    have hz : z∈annulusCylH4 17 21 (1/4) := ⟨rayPt_mem hP ht,by simpa [z,rayPt,normSq2] using hp⟩
    have he := hx c z hz
    have hs' := sacAngular_stereo pack b c ε (z:=z) (by simpa [z,rayPt,angle] using ne_of_gt (by linarith : 0<normSq2 p))
      (h.rawpos (!c) _ (stereoTransition4_mem_cylH4_of_annulus hz).1).ne'
    have hz' : angle z=p := by ext <;> simp [z,rayPt,angle]
    rw [hz'] at hs'
    have hproj (p : Pt2) : projH4 (rayPt p t)=rayPt p t := projH4_eq_self (by simp [rayPt])
    change fixedTail pack b κ c (R c) (S c) ε x (rayPt p t)=
      fixedTail pack b κ (!c) (R (!c)) (S (!c)) ε x (stereoTransition4 (rayPt p t)) at he
    rw [rayPt_stereo] at he
    change pullAngular p (fun i=>sacAngular pack b (!c) ε i (stereoTransition4 (rayPt p t)))=
      fun i=>sacAngular pack b c ε i (rayPt p t) at hs'
    rw [rayPt_stereo] at hs'
    refine ⟨by simp [F,fromTail,ofRay,RayFields.tail,sacLapse,rayPt],?_⟩
    have hT (c : Bool) (p : Pt2) : (F c).triple x (rayPt p t)=
        (fixedTail pack b κ c (R c) (S c) ε x (rayPt p t) 0)^2 • (fun i=>sacAngular pack b c ε i (rayPt p t)) := by
      funext i
      simp only [triple,hF,hproj,tailMetric,Pi.smul_apply,smul_eq_mul]
    rw [hT,hT,pullAngular_smul,hs',he]
  · filter_upwards [h.turn hev hT] with x hx c p hp t ht
    have he := hx c (rayPt p t) (rayPt_mem hp ht)
    rw [rayPt_turn] at he
    refine ⟨by simp [F,fromTail,ofRay,RayFields.tail,sacLapse,rayPt],?_⟩
    funext i
    have hs' := sacAngular_turn pack b hev c ε i (rayPt p t)
    rw [rayPt_turn] at hs'
    change (F c).G i x (rayPt p t)=(F c).G i x (rayPt (halfTurn2 p) t)
    simp only [hF,projH4_eq_self (show rayPt p t 0=0 by simp [rayPt]),
      projH4_eq_self (show rayPt (halfTurn2 p) t 0=0 by simp [rayPt]),tailMetric,he,hs']

end OpticalFields
end TruthMines.SubextremalKerrHorizonGluing.Collar
