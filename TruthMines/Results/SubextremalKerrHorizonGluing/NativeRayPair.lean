module
public import TruthMines.Results.SubextremalKerrHorizonGluing.PairedRayJoin
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpandingScale
public import TruthMines.Results.SubextremalKerrHorizonGluing.TailEntranceGeometry

/-! The actual BL, round, and expanding Kerr-tail endpoint ray fields. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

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
        simp [stereoJac22,stereoJac23,stereoJac33,stereoJac2D11,stereoJac2D12,rayPt,normSq2] at hx ⊢
        exact hx
      · simp [field,jetComponent,hZ,hZ',pullAngular,q]
        simp [stereoJac22,stereoJac23,stereoJac33,stereoJac2D11,stereoJac2D12,rayPt,normSq2] at hy ⊢
        linear_combination hy
      · simp [field,jetComponent,hZ,hZ',pullAngular,q]
        simp [stereoJac22,stereoJac23,stereoJac33,stereoJac2D11,stereoJac2D12,rayPt,normSq2] at hn ⊢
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

end TruthMines.SubextremalKerrHorizonGluing.Collar
