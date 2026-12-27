module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PairedRayJoin
public import TruthMines.Results.SubextremalKerrHorizonGluing.TailEntranceGeometry
public import TruthMines.Results.SubextremalKerrHorizonGluing.BLExpanding

/-!
# Constructing the two compatible optical histories
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

/-! ## The actual BL, round, and expanding Kerr-tail endpoint ray fields -/

section NativeRayPair

open Superposition Optics Polarization Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields

def scale (F : RayFields X) (σ : ℝ) : RayFields X :=
  ⟨fun x z=>σ*F.Ω x z,fun x z=>σ*F.φ x z,F.S⟩

theorem Pair.scale {F : Bool→RayFields X} {l u : ℝ} {s : ℕ} (h : Pair F l u s)
    {σ : ℝ} (hσ : 0<σ) : Pair (fun c=>(F c).scale σ) l u s := by
  refine ⟨fun c=>ExpandingGeometry.scale (h.geo c) hσ,?_,?_⟩
  · filter_upwards [h.stereo] with x hx c p hp h0 h1
    let H:=hx c p hp h0 h1
    exact ⟨fun t ht=>congrArg (σ*·) (H.lapse t ht),fun t ht=>congrArg (σ*·) (H.radius t ht),H.shape⟩
  · filter_upwards [h.turn] with x hx c p hp
    let H:=hx c p hp
    exact ⟨fun t ht=>congrArg (σ*·) (H.lapse t ht),fun t ht=>congrArg (σ*·) (H.radius t ht),H.shape⟩

theorem Pair.restrict {F : Bool→RayFields X} {l u l' u' : ℝ} {s : ℕ}
    (h : Pair F l u s) (hl : l≤l') (hu : u'≤u) : Pair F l' u' s := by
  refine ⟨fun c=>ExpandingGeometry.restrict (h.geo c) rfl (fun z hz=>⟨⟨⟨hl.trans_lt hz.1.1.1,
    hz.1.1.2.trans_le hu⟩,hz.1.2⟩,hz.2⟩),?_,?_⟩
  · filter_upwards [h.stereo] with x hx c p hp h0 h1
    let H:=hx c p hp h0 h1
    exact ⟨fun t ht=>H.lapse t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩,
      fun t ht=>H.radius t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩,
      fun t ht=>H.shape t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩⟩
  · filter_upwards [h.turn] with x hx c p hp
    let H:=hx c p hp
    exact ⟨fun t ht=>H.lapse t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩,
      fun t ht=>H.radius t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩,
      fun t ht=>H.shape t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩⟩

def ofMetric (Ω : Field X) (G : Fin 3→Field X) : RayFields X :=
  ⟨Ω,metricRadius (G 0) (G 1) (G 2),fun i=>metricShape (G 0) (G 1) (G 2) (G i)⟩

lemma rawDet_pos_of_radius {Ω : Field X} {G : Fin 3→Field X} {x : X} {z : Vec4}
    (h : 0<(ofMetric Ω G).φ x z) : 0<angularDet (fun i=>G i x z) := by
  change 0<Real.sqrt (Real.sqrt (angularDet (fun i=>G i x z))/roundWeight4 z) at h
  have h' := Real.sqrt_pos.mp h
  exact Real.sqrt_pos.mp ((div_pos_iff.mp h').resolve_right (fun h=>not_lt_of_ge (roundWeight4_pos z).le h.2)).1

lemma ofMetric_shape (Ω : Field X) (G : Fin 3→Field X) (x : X) (z : Vec4) :
    (ofMetric Ω G).triple x z=((ofMetric Ω G).φ x z ^ 2)⁻¹ • (fun i=>G i x z) := by
  funext i; simp [triple,ofMetric,metricShape,div_eq_inv_mul,Pi.smul_apply,smul_eq_mul]

theorem ofMetric_stereo {Ω Ω' : Field X} {G K : Fin 3→Field X} {x : X} {p : Pt2}
    (hp : normSq2 p≠0) {l u : ℝ}
    (hΩ : ∀ t∈Ioo l u,Ω x (rayPt p t)=Ω' x (rayPt (stereoTransition2 p) t))
    (hG : ∀ t∈Ioo l u,(fun i=>G i x (rayPt p t))=
      pullAngular p (fun i=>K i x (rayPt (stereoTransition2 p) t)))
    (hD : ∀ t∈Ioo l u,0<angularDet (fun i=>K i x (rayPt (stereoTransition2 p) t))) :
    (ofMetric Ω G).Matches (ofMetric Ω' K) (RayAngularMap.stereo p hp) x l u := by
  have hR (t : ℝ) (ht : t∈Ioo l u) :
      (ofMetric Ω G).φ x (rayPt p t)=(ofMetric Ω' K).φ x (rayPt (stereoTransition2 p) t) := by
    have hD' : 0<angularDet (fun i=>G i x (rayPt p t)) := by
      rw [hG t ht,angularDet_pull]; exact mul_pos (transitionDet_pos hp) (hD t ht)
    change metricConformalPhi (G 0 x) (G 1 x) (G 2 x) (rayPt p t)=
      metricConformalPhi (K 0 x) (K 1 x) (K 2 x) (rayPt (stereoTransition2 p) t)
    rw [metricConformalPhi_as_angularRadius _ hD',metricConformalPhi_as_angularRadius _ (hD t ht)]
    simpa [rayPt,roundWeight4] using metricRadius_congr_pull hp (hG t ht) (hD t ht)
  refine ⟨hΩ,hR,fun t ht=>?_⟩
  rw [ofMetric_shape,ofMetric_shape,hR t ht,hG t ht]
  exact (pullAngular_smul p _ _).symm

theorem ofMetric_turn {Ω : Field X} {G : Fin 3→Field X} {x : X} {p : Pt2} {l u : ℝ}
    (hΩ : ∀ t∈Ioo l u,Ω x (rayPt p t)=Ω x (rayPt (halfTurn2 p) t))
    (hG : ∀ t∈Ioo l u,(fun i=>G i x (rayPt p t))=(fun i=>G i x (rayPt (halfTurn2 p) t))) :
    (ofMetric Ω G).Matches (ofMetric Ω G) (RayAngularMap.turn p) x l u := by
  have hR (t : ℝ) (ht : t∈Ioo l u) :
      (ofMetric Ω G).φ x (rayPt p t)=(ofMetric Ω G).φ x (rayPt (halfTurn2 p) t) := by
    change metricConformalPhi (G 0 x) (G 1 x) (G 2 x) (rayPt p t)=
      metricConformalPhi (G 0 x) (G 1 x) (G 2 x) (rayPt (halfTurn2 p) t)
    unfold metricConformalPhi
    have hw : roundWeight4 (rayPt p t)=roundWeight4 (rayPt (halfTurn2 p) t) := by
      rw [← rayPt_turn,roundWeight4_halfTurnPolar4]
    rw [hw,congrFun (hG t ht) 0,congrFun (hG t ht) 1,congrFun (hG t ht) 2]
  refine ⟨hΩ,hR,fun t ht=>?_⟩
  rw [ofMetric_shape,show (RayAngularMap.turn p).map=id from rfl,id_eq,ofMetric_shape,hR t ht,hG t ht]

end RayFields

namespace NativeBL

variable {M a r v vK : ℝ} (B : NativeBL M a r v vK)
  (hM : 0≤M) (ha : |a|≤M) (hr : kerrOuterHorizonRadius M a<r)

def rays (c : Bool) : RayFields X :=
  RayFields.ofMetric (B.field c 0) (fun i=>B.field c (Fin.castLE (by decide) i+1))

include hM ha hr in
theorem raw_turn :
    ∀ c z,z∈cylH4 (v-B.width) (v+B.width)→
      (B.incoming c).Ω₀ (halfTurnPolar4 z)=(B.incoming c).Ω₀ z ∧
      (B.incoming c).g22 (halfTurnPolar4 z)=(B.incoming c).g22 z ∧
      (B.incoming c).g23 (halfTurnPolar4 z)=(B.incoming c).g23 z ∧
      (B.incoming c).g33 (halfTurnPolar4 z)=(B.incoming c).g33 z := by
  let d:=B.width/2
  have hd : 0<d := half_pos B.width_pos
  have h := boyerLindquistCollarEnd_spec (k:=3) (by omega) hM ha hr
    (δ₁:=B.width) (δ:=d) (v_lo':=v-d) (v_hi':=v+d) hd (by unfold d; linarith [B.width_pos]) le_rfl le_rfl
    B.seed B.turn B.stereo B.cut (w1_init:=fun _ _=>0) (w2_init:=fun _ _=>0)
    (fun _=>contDiffOn_const) (fun _=>contDiffOn_const)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  intro c z hz
  exact (h.2.1 c).1 z hz

include hM ha hr in
theorem exists_ray_pair {s : ℕ} :
    ∃ e>0,e≤B.width/8 ∧ RayFields.Pair (B.rays (X:=X)) (v-e) (v+e) s := by
  obtain ⟨e₀,h₀,hW₀,g₀⟩:=B.exists_expanding (X:=X) (s:=s) hM ha hr false
  obtain ⟨e₁,h₁,hW₁,g₁⟩:=B.exists_expanding (X:=X) (s:=s) hM ha hr true
  let e:=min e₀ e₁
  have he : 0<e := lt_min h₀ h₁
  have heW : e≤B.width/8 := (min_le_left _ _).trans hW₀
  have hsub (c : Bool) (f : ℝ) (hf : e≤f) :
      (⟨c,v-e,v+e⟩:Patch).face⊆(⟨c,v-f,v+f⟩:Patch).face := by
    intro z hz
    exact ⟨⟨⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩,hz.1.2⟩,hz.2⟩
  have hg (c : Bool) : (B.rays (X:=X) c).Expanding (⟨c,v-e,v+e⟩:Patch) s := by
    cases c
    · exact g₀.restrict rfl (hsub false e₀ (min_le_left _ _))
    · exact g₁.restrict rfl (hsub true e₁ (min_le_right _ _))
  have hpos (c : Bool) : ∀ᶠ x in 𝓝 (0:X),∀ z∈(⟨c,v-e,v+e⟩:Patch).face,
      0<(B.rays (X:=X) c).φ x z := near_iff.mp (hg c).radiusPos.pos
  have hwide {p : Pt2} {t : ℝ} (hp : normSq2 p<4) (ht : t∈Ioo (v-e) (v+e)) :
      rayPt p t∈cylH4 (v-B.width) (v+B.width) :=
    rayPt_mem hp ⟨by linarith [ht.1,B.width_pos],by linarith [ht.2,B.width_pos]⟩
  refine ⟨e,he,heW,⟨hg,?_,?_⟩⟩
  · filter_upwards [hpos false,hpos true] with x h0 h1 c p hp hP hQ
    let q:=stereoTransition2 p
    have hq:=RayFields.stereo_disk hP
    have hc (t : ℝ) (ht : t∈Ioo (v-e) (v+e)) : JetDataEqOn4 (annulusCylH4 (v-B.width) (v+B.width) (1/4))
        (B.incoming c) (stereoPullbackJetData4 (B.incoming (!c))) :=
      stereoCompatibility_both (B.incoming_stereo_true hM ha hr) c
    apply RayFields.ofMetric_stereo hp
    · intro t ht
      simp [B.field_lapse]
    · intro t ht
      let z:=rayPt p t
      have hz : z∈annulusCylH4 (v-B.width) (v+B.width) (1/4) :=
        ⟨hwide hQ ht,by simpa [z,rayPt,normSq2] using hP⟩
      obtain ⟨hΩ,hx,hy,hn,_⟩:=hc t ht z hz
      have hZ : projH4 (rayPt p t)=rayPt p t := projH4_eq_self (by simp [rayPt])
      have hZ' : projH4 (rayPt q t)=rayPt q t := projH4_eq_self (by simp [rayPt])
      dsimp [z] at hx hy hn
      simp only [stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33,rayPt_stereo] at hx hy hn
      funext i
      fin_cases i
      · simp [field,jetComponent,hZ,hZ',pullAngular,q]
        simp [stereoJac22,stereoJac23,stereoJac2D11,stereoJac2D12,rayPt,normSq2] at hx ⊢
        exact hx
      · simp [field,jetComponent,hZ,hZ',pullAngular,q]
        simp [stereoJac22,stereoJac23,stereoJac33,stereoJac2D11,stereoJac2D12,rayPt,normSq2] at hy ⊢
        linear_combination hy
      · simp [field,jetComponent,hZ,hZ',pullAngular,q]
        simp [stereoJac23,stereoJac33,stereoJac2D11,stereoJac2D12,rayPt,normSq2] at hn ⊢
        linear_combination hn
    · intro t ht
      apply RayFields.rawDet_pos_of_radius (Ω:=B.field (!c) 0)
      cases c
      · exact h1 _ (rayPt_face hq ht)
      · exact h0 _ (rayPt_face hq ht)
  · apply Eventually.of_forall
    intro x c p hp
    apply RayFields.ofMetric_turn
    · intro t ht
      simp [B.field_lapse]
    · intro t ht
      obtain ⟨e0,e1,e2,e3⟩:=B.raw_turn hM ha hr c (rayPt p t) (hwide hp ht)
      have hP : projH4 (rayPt p t)=rayPt p t := projH4_eq_self (by simp [rayPt])
      have hQ : projH4 (rayPt (halfTurn2 p) t)=rayPt (halfTurn2 p) t := projH4_eq_self (by simp [rayPt])
      rw [rayPt_turn] at e1 e2 e3
      funext i
      fin_cases i
      · simpa [field,jetComponent,hP,hQ] using e1.symm
      · simpa [field,jetComponent,hP,hQ] using e2.symm
      · simpa [field,jetComponent,hP,hQ] using e3.symm

end NativeBL

end NativeRayPair

/-! ## The round quiet and genuine expanding tail endpoint pairs -/

section TailQuietPair

open Superposition Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields

def quiet (σ a : ℝ) : RayFields X :=
  ⟨algebraicLapse (fun _=>a) (fun _ _=>1) (quietRadius σ) (quietShape 0) (quietShape 1) (quietShape 2),
    quietRadius σ,quietShape⟩

theorem quiet_pair {σ a l u : ℝ} {s : ℕ} (hσ : 0<σ) (hs : 1≤s) (ha : a∈Ioo l u) :
    Pair (fun _=>(quiet (X:=X) σ a)) l u s := by
  let F:=quiet (X:=X) σ a
  have hg (c : Bool) : F.Expanding (⟨c,l,u⟩:Patch) s :=
    quietGeometry hσ hs ha (CutRep.const 1) ⟨1,zero_lt_one,Eventually.of_forall (fun _ _ _=>le_rfl)⟩
  have hf := RayFields.regular (hg false)
  have hr (p q : Pt2) (x : X) (t : ℝ) : F.φ x (rayPt p t)=F.φ x (rayPt q t) := by
    simp [F,quiet,quietRadius,expRadius,rayPt]
  have hw (p : Pt2) (x : X) (t : ℝ) : F.triple x (rayPt p t)=roundMetric p := by
    funext i; fin_cases i <;> simp [F,quiet,triple,quietShape,roundMetric,roundWeight4,rayPt,Pi.smul_apply]
  have hAll {p q : Pt2} (A : RayAngularMap p q) {x : X}
      (hP : F.Regular x p l u) (hQ : F.Regular x q l u)
      (hS : roundMetric p=A.map (roundMetric q)) : F.Matches F A x l u := by
    have hshape (t : ℝ) : F.triple x (rayPt p t)=A.map (F.triple x (rayPt q t)) := by
      rw [hw,hw,hS]
    refine ⟨?_,fun t _=>hr p q x t,fun t _=>hshape t⟩
    intro t ht
    have hV:=rayScalar_derivative ht (hP.φdiff t ht) (hQ.φdiff t ht) (fun v _=>hr p q x v)
    have hI : ∀ v∈uIcc a t,
        raychaudhuriShearIntegrand4 (F.φ x) (F.S 0 x) (F.S 1 x) (F.S 2 x) (rayPt p v)=
        raychaudhuriShearIntegrand4 (F.φ x) (F.S 0 x) (F.S 1 x) (F.S 2 x) (rayPt q v) := by
      intro v hv
      have hv' : v∈Ioo l u := by
        rcases mem_uIcc.mp hv with h|h
        · exact ⟨lt_of_lt_of_le ha.1 h.1,lt_of_le_of_lt h.2 ht.2⟩
        · exact ⟨lt_of_lt_of_le ht.1 h.1,lt_of_le_of_lt h.2 ha.2⟩
      exact integrand_match A hv' hP hQ (fun v _=>hr p q x v) (fun v _=>hshape v)
    exact algebraicLapse_ray_congr (C:=fun _ _=>1) (D:=fun _ _=>1) rfl hV hI
  refine ⟨hg,?_,?_⟩
  · filter_upwards [hf] with x hx c p hp h0 h1
    exact hAll (RayAngularMap.stereo p hp) (hx p h1) (hx _ (stereo_disk h0)) (roundMetric_pull hp).symm
  · filter_upwards [hf] with x hx c p hp
    have hq : normSq2 (halfTurn2 p)<4 := by simpa [turned_norm] using hp
    exact hAll (RayAngularMap.turn p) (hx p hp) (hx _ hq)
      (by simp [RayAngularMap.turn,roundMetric,roundAreaWeight2])

def tail {s : ℕ} (pack : WindowPack ℝ s 2) (b κ ε : ℝ) (R S : Bool→Data X) (c : Bool) : RayFields X :=
  ⟨fun _=>sacLapse κ,projectedTailRadius pack b κ ε R S c,fun i _=>roundTailShape pack b ε c i⟩

theorem exists_tail_pair {s : ℕ} {pack : WindowPack ℝ s 2} {b κ ε : ℝ} {R S : Bool→Data X}
    (h : FixedTail pack b κ ε R S) (hs : 1≤s)
    (hI : ∀ᶠ x in 𝓝 0,∀ c p,1/4<normSq2 p→normSq2 p<4→
      R c x p=R (!c) x (stereoTransition2 p) ∧ S c x p=S (!c) x (stereoTransition2 p))
    (hev : ∀ i,(pack.W i).EvenAmplitudes)
    (hT : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
      R c x (halfTurn2 p)=R c x p ∧ S c x (halfTurn2 p)=S c x p) :
    ∃ e>0,e≤1/4 ∧ Pair (tail pack b κ ε R S) (35/2-e) (35/2+e) s := by
  obtain ⟨e₀,h₀,hW₀,g₀⟩:=exists_tail_entrance h hs false
  obtain ⟨e₁,h₁,hW₁,g₁⟩:=exists_tail_entrance h hs true
  let e:=min e₀ e₁
  have he : 0<e := lt_min h₀ h₁
  have heW : e≤1/4 := (min_le_left _ _).trans hW₀
  have hsub (c : Bool) (f : ℝ) (hf : e≤f) :
    (⟨c,35/2-e,35/2+e⟩:Patch).face⊆(⟨c,35/2-f,35/2+f⟩:Patch).face := by
    intro z hz
    have ht : 35/2-e<z 1 ∧ z 1<35/2+e:=hz.1.1
    exact ⟨⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hz.1.2⟩,hz.2⟩
  have hg (c : Bool) : (tail pack b κ ε R S c).Expanding (⟨c,35/2-e,35/2+e⟩:Patch) s := by
    cases c
    · exact g₀.restrict rfl (hsub false e₀ (min_le_left _ _))
    · exact g₁.restrict rfl (hsub true e₁ (min_le_right _ _))
  have hwide {p : Pt2} {t : ℝ} (hp : normSq2 p<4) (ht : t∈Ioo (35/2-e) (35/2+e)) :
      rayPt p t∈cylH4 17 21 :=
    rayPt_mem hp ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hproj (p : Pt2) (t : ℝ) : projH4 (rayPt p t)=rayPt p t := projH4_eq_self (by simp [rayPt])
  refine ⟨e,he,heW,⟨hg,?_,?_⟩⟩
  · filter_upwards [h.stereo hI] with x hx c p hp hP hQ
    let q:=stereoTransition2 p
    have hq:=stereo_disk hP
    have hAnn (t : ℝ) (ht : t∈Ioo (35/2-e) (35/2+e)) : rayPt p t∈annulusCylH4 17 21 (1/4) :=
      ⟨hwide hQ ht,by simpa [rayPt,normSq2] using hP⟩
    refine ⟨fun t _=>by simp [tail,sacLapse,rayPt],fun t ht=>?_,fun t ht=>?_⟩
    · have he' := hx c (rayPt p t) (hAnn t ht)
      rw [rayPt_stereo] at he'
      simp only [tail,projectedTailRadius,hproj,roundTailRadius]
      exact congrArg (fun v : Fin 2→ℝ=>roundRadiusScale b*v 0) he'
    · have he' := sacAngular_stereo pack b c ε (z:=rayPt p t) (by simpa [rayPt,angle] using hp)
        (h.rawpos (!c) _ (stereoTransition4_mem_cylH4_of_annulus (hAnn t ht)).1).ne'
      rw [rayPt_stereo] at he'
      have hA : angle (rayPt p t)=p := by ext <;> simp [angle,rayPt]
      rw [hA] at he'
      change (fun i=>roundShapeScale b*sacAngular pack b c ε i (rayPt p t))=
        pullAngular p (fun i=>roundShapeScale b*sacAngular pack b (!c) ε i (rayPt q t))
      exact (by rw [show (fun i=>roundShapeScale b*sacAngular pack b (!c) ε i (rayPt q t))=
          roundShapeScale b • (fun i=>sacAngular pack b (!c) ε i (rayPt q t)) from rfl,pullAngular_smul,he']; rfl)
  · filter_upwards [h.turn hev hT] with x hx c p hp
    let q:=halfTurn2 p
    refine ⟨fun t _=>by simp [tail,sacLapse,rayPt],fun t ht=>?_,fun t ht=>?_⟩
    · have he' := hx c (rayPt p t) (hwide hp ht)
      rw [rayPt_turn] at he'
      simp only [tail,projectedTailRadius,hproj,roundTailRadius]
      exact congrArg (fun v : Fin 2→ℝ=>roundRadiusScale b*v 0) he'.symm
    · funext i
      have he' := sacAngular_turn pack b hev c ε i (rayPt p t)
      rw [rayPt_turn] at he'
      exact congrArg (roundShapeScale b*·) he'.symm

end RayFields

end TailQuietPair

/-! ## Construct the two expanding bridges, with a common round central radius scale -/

section OpticalConnectors

open Superposition Optics Polarization Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields

lemma Pair.cut_upper {F : Bool→RayFields X} {l u t : ℝ} {s : ℕ}
    (h : Pair F l u s) (ht : t∈Ioo l u) :
    ∃ C>0,∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→|onCut (fun _=>t) (F c).φ x p|≤C := by
  have h' (c : Bool) := ((h.geo c).radius.cut contDiff_const ht).uniform_bound
  obtain ⟨C₀,h₀,hA⟩:=h' false
  obtain ⟨C₁,h₁,hB⟩:=h' true
  refine ⟨max C₀ C₁,h₀.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hA,hB] with x hx hy c p hp
  cases c
  · exact (hx p hp).trans (le_max_left _ _)
  · exact (hy p hp).trans (le_max_right _ _)

lemma Pair.cut_positive {F : Bool→RayFields X} {l u t : ℝ} {s : ℕ}
    (h : Pair F l u s) (ht : t∈Ioo l u) :
    ∃ d>0,∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→d≤onCut (fun _=>t) (F c).φ x p := by
  have h' (c : Bool) := (h.geo c).radiusPos.cut ht
  obtain ⟨d₀,h₀,hA⟩:=h' false
  obtain ⟨d₁,h₁,hB⟩:=h' true
  refine ⟨min d₀ d₁,lt_min h₀ h₁,?_⟩
  filter_upwards [hA,hB] with x hx hy c p hp
  cases c
  · exact (min_le_left _ _).trans (hx p hp)
  · exact (min_le_right _ _).trans (hy p hp)

structure Connectors (F G : Bool→RayFields X) (s : ℕ) (μ σ : ℝ) where
  δL : ℝ
  δR : ℝ
  δLpos : 0<δL
  δRpos : 0<δR
  δLsmall : δL≤1/16
  δRsmall : δR≤1/16
  left : Bool→RayFields X
  right : Bool→RayFields X
  leftPair : Pair left (-4-δL/2) (-1+δL/2) s
  rightPair : Pair right (14-δR/2) (35/2+δR/2) s
  initial : ∀ c,AnchorGerm ((F c).scale μ) (left c) c (-4) δL
  centerStart : ∀ c,EndpointGerm (quiet σ (-1)) (left c) c (-1) δL
  centerEnd : ∀ c,EndpointGerm (quiet σ 14) (right c) c 14 δR
  tail : ∀ c,AnchorGerm (G c) (right c) c (35/2) δR

theorem exists_connectors {F G : Bool→RayFields X} {s : ℕ} {e f : ℝ}
    (he : 0<e) (hf : 0<f) (hs : 1≤s)
    (hF : Pair F (-4-e) (-4+e) s) (hG : Pair G (35/2-f) (35/2+f) s) :
    ∃ σ>0,∃ μ₀>0,∀ μ>0,μ≤μ₀→Nonempty (Connectors F G s μ σ) := by
  have ha : (-4:ℝ)∈Ioo (-4-e) (-4+e) := ⟨by linarith,by linarith⟩
  have hb : (35/2:ℝ)∈Ioo (35/2-f) (35/2+f) := ⟨by linarith,by linarith⟩
  obtain ⟨C,hC,hCB⟩:=hF.cut_upper ha
  obtain ⟨d,hd,hDB⟩:=hG.cut_positive hb
  let σ:=d/(4*Real.exp 7)
  have hσ : 0<σ := by dsimp [σ]; positivity
  let μ₀:=σ*Real.exp (-1/2)/(2*C)
  have hμ₀ : 0<μ₀ := by dsimp [μ₀]; positivity
  refine ⟨σ,hσ,μ₀,hμ₀,?_⟩
  intro μ hμ hμsmall
  let eL:=min (e/4) (1/16)
  let eR:=min (f/4) (1/16)
  have hEL : 0<eL := lt_min (by linarith) (by norm_num)
  have hER : 0<eR := lt_min (by linarith) (by norm_num)
  have heL : eL≤e/4 := min_le_left _ _
  have heR : eR≤f/4 := min_le_left _ _
  have hQ₁ : Pair (fun _=>quiet (X:=X) σ (-1)) (-1-1/4) (-1+1/4) s :=
    quiet_pair hσ hs (by norm_num)
  have hQ₂ : Pair (fun _=>quiet (X:=X) σ 14) (14-1/4) (14+1/4) s :=
    quiet_pair hσ hs (by norm_num)
  have hμC : μ*C≤σ*Real.exp (-1/2)/2 := by
    have hh:=mul_le_mul_of_nonneg_right hμsmall hC.le
    have hE : μ₀*C=σ*Real.exp (-1/2)/2 := by unfold μ₀; field_simp [hC.ne']
    rwa [hE] at hh
  have hGapL (c : Bool) : CutLower c (fun x p=>onCut (fun _=>(-1:ℝ)) (quiet σ (-1)).φ x p-
      onCut (fun _=>(-4:ℝ)) ((F c).scale μ).φ x p) := by
    refine ⟨σ*Real.exp (-1/2)/2,by positivity,?_⟩
    filter_upwards [hCB] with x hx p hp
    have hV := (le_abs_self _).trans (hx c p hp)
    have hW := (mul_le_mul_of_nonneg_left hV hμ.le).trans hμC
    change μ*(F c).φ x (rayPt p (-4))≤σ*Real.exp (-1/2)/2 at hW
    change _≤σ*Real.exp (-1/2)-μ*(F c).φ x (rayPt p (-4))
    linarith
  have hσD : σ*Real.exp 7=d/4 := by unfold σ; field_simp [Real.exp_ne_zero 7]
  have hGapR (c : Bool) : CutLower c (fun x p=>onCut (fun _=>35/2) (G c).φ x p-
      onCut (fun _=>(14:ℝ)) (quiet σ 14).φ x p) := by
    refine ⟨d/2,half_pos hd,?_⟩
    filter_upwards [hDB] with x hx p hp
    have hV:=hx c p hp
    change d≤(G c).φ x (rayPt p (35/2)) at hV
    change _≤(G c).φ x (rayPt p (35/2))-σ*Real.exp (14/2)
    norm_num at *
    linarith
  obtain ⟨δL,hδL,hδLe,hδQ,_,_,hJL,hAL,hQL,hAL'⟩:=
    (hF.scale hμ).join_exists hQ₁ hs (a:= -4) (b:= -1) (eL:=eL) (eR:=1/16)
      (by norm_num) hEL (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) hGapL true
  obtain ⟨δR,hδR,hδQ',hδRe,_,_,hJR,hQR,hAR,hAR'⟩:=
    hQ₂.join_exists hG hs (a:=14) (b:=35/2) (eL:=1/16) (eR:=eR)
      (by norm_num) (by norm_num) hER (by norm_num) (by norm_num) (by linarith) (by linarith) hGapR false
  exact ⟨⟨δL,δR,hδL,hδR,hδQ,hδQ',
    _,_,hJL,hJR,hAL',hQL,hQR,hAR'⟩⟩

end RayFields

end OpticalConnectors

/-! ## The two-coordinate optical fields of a patched vacuum hypersurface -/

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
    refine ⟨by simp [fromTail,ofRay,RayFields.tail,sacLapse,rayPt],?_⟩
    have hT (c : Bool) (p : Pt2) : (F c).triple x (rayPt p t)=
        (fixedTail pack b κ c (R c) (S c) ε x (rayPt p t) 0)^2 • (fun i=>sacAngular pack b c ε i (rayPt p t)) := by
      funext i
      simp only [triple,hF,hproj,tailMetric,Pi.smul_apply,smul_eq_mul]
    rw [hT,hT,pullAngular_smul,hs',he]
  · filter_upwards [h.turn hev hT] with x hx c p hp t ht
    have he := hx c (rayPt p t) (rayPt_mem hp ht)
    rw [rayPt_turn] at he
    refine ⟨by simp [fromTail,ofRay,RayFields.tail,sacLapse,rayPt],?_⟩
    funext i
    have hs' := sacAngular_turn pack b hev c ε i (rayPt p t)
    rw [rayPt_turn] at hs'
    change (F c).G i x (rayPt p t)=(F c).G i x (rayPt (halfTurn2 p) t)
    simp only [hF,projH4_eq_self (show rayPt p t 0=0 by simp [rayPt]),
      projH4_eq_self (show rayPt (halfTurn2 p) t 0=0 by simp [rayPt]),tailMetric,he,hs']

end OpticalFields

end TruthMines.SubextremalKerrHorizonGluing.Collar
