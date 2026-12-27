module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.IncomingCut

/-!
# The angular coordinate change at a ray junction
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

/-! ## Coordinate invariance of the integrated expanding vacuum lapse -/

section AlgebraicLapseCovariance

open Filter Set Topology MeasureTheory
open Superposition Optics Correction TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem algebraicLapse_ray_congr {a t : ℝ} {C D : Data X} {φ ψ L M N l m n : Field X}
    {x : X} {p q : Pt2}
    (hc : C x p=D x q)
    (hv : pderiv4 1 (φ x) (mkVec4 0 t p.1 p.2)=pderiv4 1 (ψ x) (mkVec4 0 t q.1 q.2))
    (hi : ∀ u∈uIcc a t,
      raychaudhuriShearIntegrand4 (φ x) (L x) (M x) (N x) (mkVec4 0 u p.1 p.2)=
      raychaudhuriShearIntegrand4 (ψ x) (l x) (m x) (n x) (mkVec4 0 u q.1 q.2)) :
    algebraicLapse (fun _=>a) C φ L M N x (mkVec4 0 t p.1 p.2)=
      algebraicLapse (fun _=>a) D ψ l m n x (mkVec4 0 t q.1 q.2) := by
  unfold algebraicLapse raychaudhuriAlgebraicOmega0
  simp only [projH4_eq_self (mkVec4_zero _ _ _ _),initSlice4_eq_mkVec4,mkVec4_one,
    mkVec4_two,mkVec4_three,angle,hc,hv,Prod.mk.eta]
  rw [intervalIntegral.integral_congr hi]

end AlgebraicLapseCovariance

/-! ## The two angular-coordinate changes, expressed along the same generator -/

section RayAngularMap

open Filter Set Topology
open Superposition Optics Polarization Correction AreaJunction TruthMines.BlackHoleUniqueness

abbrev AngularTriple := Fin 3→ℝ

structure RayAngularMap (p q : Pt2) where
  map : AngularTriple→AngularTriple
  add : ∀ u v,map (u+v)=map u+map v
  smul : ∀ (a : ℝ) v,map (a•v)=a•map v
  norm : ∀ v,angularDet v≠0→
    map (normalizeAngular ((roundAreaWeight2 q)^2) (v 0) (v 1) (v 2))=
      normalizeAngular ((roundAreaWeight2 p)^2) (map v 0) (map v 1) (map v 2)
  shear : ∀ m v,angularDet m≠0→angularShearSq (map m) (map v)=angularShearSq m v
  deriv : ∀ {G : Fin 3→ℝ→ℝ} {v : AngularTriple} {t : ℝ},
    (∀ i,HasDerivAt (G i) (v i) t)→∀ i,HasDerivAt (fun u=>map (fun j=>G j u) i) (map v i) t

namespace RayAngularMap

def stereo (p : Pt2) (hp : normSq2 p≠0) : RayAngularMap p (stereoTransition2 p) where
  map := pullAngular p
  add := pullAngular_add p
  smul := pullAngular_smul p
  norm := normalizeRound_pull hp
  shear := fun _ _ h=>angularShearSq_pull p hp h
  deriv := pullAngular_deriv p

def turn (p : Pt2) : RayAngularMap p (halfTurn2 p) where
  map := id
  add := fun _ _=>rfl
  smul := fun _ _=>rfl
  norm := by intros; simp [roundAreaWeight2]
  shear := fun _ _ _=>rfl
  deriv := fun h i=>h i

end RayAngularMap

def rayPt (p : Pt2) (t : ℝ) := mkVec4 0 t p.1 p.2

lemma rayPt_mem {p : Pt2} {t l u : ℝ} (hp : normSq2 p<4) (ht : t∈Ioo l u) :
    rayPt p t∈cylH4 l u := ⟨by simpa [rayPt] using ht,by simpa [rayPt,normSq2] using hp⟩

lemma rayPt_face {p : Pt2} {t : ℝ} {P : Patch} (hp : normSq2 p<4) (ht : t∈Ioo P.lo P.hi) :
    rayPt p t∈P.face := ⟨rayPt_mem hp ht,by simp [rayPt]⟩

lemma rayPt_deriv {f : Vec4→ℝ} {p : Pt2} {t : ℝ}
    (hf : DifferentiableAt ℝ f (rayPt p t)) :
    HasDerivAt (fun u=>f (rayPt p u)) (pderiv4 1 f (rayPt p t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (timePoint_deriv p t)

lemma rayPt_stereo (p : Pt2) (t : ℝ) :
    stereoTransition4 (rayPt p t)=rayPt (stereoTransition2 p) t := by
  ext i; fin_cases i <;> simp [stereoTransition4,stereoTransition2,rayPt,normSq2]

lemma rayPt_turn (p : Pt2) (t : ℝ) :
    halfTurnPolar4 (rayPt p t)=rayPt (halfTurn2 p) t := by
  ext i; fin_cases i <;> simp [halfTurnPolar4,rayPt,halfTurn2]

lemma rayPt_clamp (a e : ℝ) (p : Pt2) (t : ℝ) :
    generatorChange (collarClamp a e) (rayPt p t)=rayPt p (collarClamp a e t) := by
  ext i; fin_cases i <;> simp [generatorChange,rayPt]

lemma rayScalar_derivative {p q : Pt2} {l u t : ℝ} {f g : Vec4→ℝ}
    (ht : t∈Ioo l u) (hf : DifferentiableAt ℝ f (rayPt p t))
    (hg : DifferentiableAt ℝ g (rayPt q t))
    (he : ∀ v∈Ioo l u,f (rayPt p v)=g (rayPt q v)) :
    pderiv4 1 f (rayPt p t)=pderiv4 1 g (rayPt q t) := by
  have hEq : (fun v=>f (rayPt p v))=ᶠ[𝓝 t] fun v=>g (rayPt q v) :=
    (((show ∀ᶠ v in 𝓝 t,v∈Ioo l u from isOpen_Ioo.mem_nhds ht)).mono he)
  exact ((rayPt_deriv hf).congr_of_eventuallyEq hEq.symm).unique (rayPt_deriv hg)

lemma RayAngularMap.derivative {p q : Pt2} (A : RayAngularMap p q) {l u t : ℝ}
    {F G : Fin 3→Vec4→ℝ} (ht : t∈Ioo l u)
    (hf : ∀ i,DifferentiableAt ℝ (F i) (rayPt p t))
    (hg : ∀ i,DifferentiableAt ℝ (G i) (rayPt q t))
    (he : ∀ v∈Ioo l u,(fun i=>F i (rayPt p v))=A.map (fun i=>G i (rayPt q v))) :
    (fun i=>pderiv4 1 (F i) (rayPt p t))=A.map (fun i=>pderiv4 1 (G i) (rayPt q t)) := by
  funext i
  have hEq : (fun v=>F i (rayPt p v))=ᶠ[𝓝 t] fun v=>A.map (fun j=>G j (rayPt q v)) i :=
    ((show ∀ᶠ v in 𝓝 t,v∈Ioo l u from isOpen_Ioo.mem_nhds ht)).mono fun v hv=>congrFun (he v hv) i
  exact ((rayPt_deriv (hf i)).congr_of_eventuallyEq hEq.symm).unique
    (A.deriv (fun j=>rayPt_deriv (hg j)) i)

end RayAngularMap

/-! ## The complete radius/shape/lapse junction respects the actual two angular maps -/

open Filter Set Topology
open Superposition Optics Polarization Correction AreaJunction TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure RayFields (X : Type) where
  Ω : Field X
  φ : Field X
  S : Fin 3→Field X

namespace RayFields

def triple (F : RayFields X) (x : X) (z : Vec4) : AngularTriple := fun i=>F.S i x z

def Expanding (F : RayFields X) (P : Patch) (s : ℕ) : Prop :=
  ExpandingGeometry P s F.Ω F.φ (F.S 0) (F.S 1) (F.S 2)

structure Regular (F : RayFields X) (x : X) (p : Pt2) (l u : ℝ) : Prop where
  φdiff : ∀ t∈Ioo l u,DifferentiableAt ℝ (F.φ x) (rayPt p t)
  Sdiff : ∀ t∈Ioo l u,∀ i,DifferentiableAt ℝ (F.S i x) (rayPt p t)
  xx : ∀ t∈Ioo l u,0<F.S 0 x (rayPt p t)
  det : ∀ t∈Ioo l u,0<angularDet (F.triple x (rayPt p t))

theorem regular {F : RayFields X} {P : Patch} {s : ℕ} (h : F.Expanding P s) :
    ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→F.Regular x p P.lo P.hi := by
  change ExpandingGeometry P s F.Ω F.φ (F.S 0) (F.S 1) (F.S 2) at h
  filter_upwards [h.radius.smoothFixed (k:=1) (by omega) h.radiusFixed,
    h.xx.smoothFixed (k:=1) (by omega) h.xxFixed,h.xy.smoothFixed (k:=1) (by omega) h.xyFixed,
    h.yy.smoothFixed (k:=1) (by omega) h.yyFixed,near_iff.mp h.xxPos.pos,near_iff.mp h.detPos.pos]
      with x hφ h0 h1 h2 hx hd p hp
  refine ⟨fun t ht=>(hφ.contDiffAt ((isOpen_cylH4 _ _).mem_nhds (rayPt_mem hp ht))).differentiableAt one_ne_zero,
    fun t ht i=>?_,fun t ht=>hx _ (rayPt_face hp ht),fun t ht=>hd _ (rayPt_face hp ht)⟩
  have hz:=(isOpen_cylH4 _ _).mem_nhds (rayPt_mem hp ht)
  fin_cases i
  · exact (h0.contDiffAt hz).differentiableAt one_ne_zero
  · exact (h1.contDiffAt hz).differentiableAt one_ne_zero
  · exact (h2.contDiffAt hz).differentiableAt one_ne_zero

structure Matches (F G : RayFields X) {p q : Pt2} (A : RayAngularMap p q)
    (x : X) (l u : ℝ) : Prop where
  lapse : ∀ t∈Ioo l u,F.Ω x (rayPt p t)=G.Ω x (rayPt q t)
  radius : ∀ t∈Ioo l u,F.φ x (rayPt p t)=G.φ x (rayPt q t)
  shape : ∀ t∈Ioo l u,F.triple x (rayPt p t)=A.map (G.triple x (rayPt q t))

def join (F G : RayFields X) (a b eL eR δ anchor : ℝ) : RayFields X where
  φ := joinedRadius a b eL eR δ F.φ G.φ
  S := joinedShape a b eL eR δ (F.S 0) (F.S 1) (F.S 2) (G.S 0) (G.S 1) (G.S 2)
  Ω := algebraicLapse (fun _=>anchor)
    (if anchor=a then anchorLapse a F.Ω F.φ else anchorLapse b G.Ω G.φ)
    (joinedRadius a b eL eR δ F.φ G.φ)
    (joinedShape a b eL eR δ (F.S 0) (F.S 1) (F.S 2) (G.S 0) (G.S 1) (G.S 2) 0)
    (joinedShape a b eL eR δ (F.S 0) (F.S 1) (F.S 2) (G.S 0) (G.S 1) (G.S 2) 1)
    (joinedShape a b eL eR δ (F.S 0) (F.S 1) (F.S 2) (G.S 0) (G.S 1) (G.S 2) 2)

variable {F G F' G' : RayFields X} {x : X} {p q : Pt2} {A : RayAngularMap p q}
  {a b eL eR δ anchor l u l' u' : ℝ}

lemma clamp_mem {c e l u : ℝ} (he : 0<e) (hlo : l<c-2*e) (hhi : c+2*e<u) (t : ℝ) :
    collarClamp c e t∈Ioo l u := by
  have hR:=abs_le.mp (collarClamp_range (a:=c) he t)
  exact ⟨by linarith,by linarith⟩

lemma clamp_speed_match (h : F.Matches F' A x l u)
    (hF : F.Regular x p l u) (hF' : F'.Regular x q l u)
    (he : 0<eL) (hlo : l<a-2*eL) (hhi : a+2*eL<u) (t : ℝ) :
    extendCollarField a eL (ExpandingGeometry.speedField F.φ) x (rayPt p t)=
      extendCollarField a eL (ExpandingGeometry.speedField F'.φ) x (rayPt q t) := by
  unfold extendCollarField
  rw [rayPt_clamp,rayPt_clamp]
  simp only [ExpandingGeometry.speedField,partialField,
    projH4_eq_self (show rayPt p (collarClamp a eL t) 0=0 by simp [rayPt]),
    projH4_eq_self (show rayPt q (collarClamp a eL t) 0=0 by simp [rayPt])]
  exact rayScalar_derivative (clamp_mem he hlo hhi t) (hF.φdiff _ (clamp_mem he hlo hhi t))
    (hF'.φdiff _ (clamp_mem he hlo hhi t)) h.radius

lemma join_radius_match (hL : F.Matches F' A x l u) (hR : G.Matches G' A x l' u')
    (hF : F.Regular x p l u) (hF' : F'.Regular x q l u)
    (hG : G.Regular x p l' u') (hG' : G'.Regular x q l' u')
    (heL : 0<eL) (heR : 0<eR) (hloL : l<a-2*eL) (hhiL : a+2*eL<u)
    (hloR : l'<b-2*eR) (hhiR : b+2*eR<u') (t : ℝ) :
    (F.join G a b eL eR δ anchor).φ x (rayPt p t)=
      (F'.join G' a b eL eR δ anchor).φ x (rayPt q t) := by
  exact junctionRadius_angle_congr (hL.radius a ⟨by linarith,by linarith⟩)
    (hR.radius b ⟨by linarith,by linarith⟩)
    (clamp_speed_match hL hF hF' heL hloL hhiL)
    (clamp_speed_match hR hG hG' heR hloR hhiR) t

lemma join_shape_match (hL : F.Matches F' A x l u) (hR : G.Matches G' A x l' u')
    (hF' : F'.Regular x q l u) (hG' : G'.Regular x q l' u')
    (heL : 0<eL) (heR : 0<eR) (hloL : l<a-2*eL) (hhiL : a+2*eL<u)
    (hloR : l'<b-2*eR) (hhiR : b+2*eR<u') (t : ℝ) :
    (F.join G a b eL eR δ anchor).triple x (rayPt p t)=
      A.map ((F'.join G' a b eL eR δ anchor).triple x (rayPt q t)) := by
  let v:=F'.triple x (rayPt q (collarClamp a eL t))
  let w:=G'.triple x (rayPt q (collarClamp b eR t))
  let χ:=leftCut a δ t
  have htL:=clamp_mem heL hloL hhiL t
  have htR:=clamp_mem heR hloR hhiR t
  have hL' := hL.shape _ htL
  have hR' := hR.shape _ htR
  have hv := hF'.det _ htL
  have hw := hG'.det _ htR
  have hv0:=hF'.xx _ htL
  have hw0:=hG'.xx _ htR
  let d:=min (angularDet v) (angularDet w)
  have hd : 0<d := lt_min hv hw
  have hdet : angularDet (χ•v+(1-χ)•w)≠0 := by
    have h := angularBlend_det_lower hv0 hw0 hd (min_le_left (angularDet v) (angularDet w))
      (min_le_right (angularDet v) (angularDet w)) (leftCut_nonneg a δ t) (leftCut_le_one a δ t)
    change d/2≤angularDet (χ•v+(1-χ)•w) at h
    exact ne_of_gt (by linarith)
  let T:=χ•v+(1-χ)•w
  have hM : A.map T=χ•A.map v+(1-χ)•A.map w := by simp [T,A.add,A.smul]
  have hP : (F.join G a b eL eR δ anchor).triple x (rayPt p t)=
      normalizeAngular ((roundAreaWeight2 p)^2) (A.map T 0) (A.map T 1) (A.map T 2) := by
    have hV (i : Fin 3) : F.S i x (rayPt p (collarClamp a eL t))=A.map v i := congrFun hL' i
    have hW (i : Fin 3) : G.S i x (rayPt p (collarClamp b eR t))=A.map w i := congrFun hR' i
    funext i
    simp only [triple,join,joinedShape,junctionShape,normalizedAngular,blendAngular,
      extendCollarField,rayPt,mkVec4_one,mkVec4_two,mkVec4_three,roundWeight4]
    rw [hM]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp only [rayPt] at hV hW
    have hcL := rayPt_clamp a eL p t
    have hcR := rayPt_clamp b eR p t
    simp only [rayPt] at hcL hcR
    rw [hcL,hcR,hV,hV,hV,hW,hW,hW]
  have hQ : (F'.join G' a b eL eR δ anchor).triple x (rayPt q t)=
    normalizeAngular ((roundAreaWeight2 q)^2) (T 0) (T 1) (T 2) := by
    have hcL := rayPt_clamp a eL q t
    have hcR := rayPt_clamp b eR q t
    simp only [rayPt] at hcL hcR
    funext i
    simp [triple,join,joinedShape,junctionShape,normalizedAngular,blendAngular,extendCollarField,
      roundWeight4,rayPt,T,v,w,χ,Pi.add_apply,Pi.smul_apply,hcL,hcR]
  rw [hP,hQ,A.norm T hdet]

lemma integrand_match (A : RayAngularMap p q) {H K : RayFields X} {v w t : ℝ}
    (ht : t∈Ioo v w) (hH : H.Regular x p v w) (hK : K.Regular x q v w)
    (hr : ∀ τ∈Ioo v w,H.φ x (rayPt p τ)=K.φ x (rayPt q τ))
    (hS : ∀ τ∈Ioo v w,H.triple x (rayPt p τ)=A.map (K.triple x (rayPt q τ))) :
    raychaudhuriShearIntegrand4 (H.φ x) (H.S 0 x) (H.S 1 x) (H.S 2 x) (rayPt p t)=
      raychaudhuriShearIntegrand4 (K.φ x) (K.S 0 x) (K.S 1 x) (K.S 2 x) (rayPt q t) := by
  have hd := rayScalar_derivative ht (hH.φdiff t ht) (hK.φdiff t ht) hr
  have hs := A.derivative ht (hH.Sdiff t ht) (hK.Sdiff t ht) hS
  have he : sphereMetricVShearSq4 (H.S 0 x) (H.S 1 x) (H.S 2 x) (rayPt p t)=
      sphereMetricVShearSq4 (K.S 0 x) (K.S 1 x) (K.S 2 x) (rayPt q t) := by
    rw [shearSq_as_angular,shearSq_as_angular]
    have h0 (R : RayFields X) (z : Vec4) :
        ![R.S 0 x z,R.S 1 x z,R.S 2 x z]=R.triple x z := by funext i; fin_cases i <;> rfl
    have h1 (R : RayFields X) (z : Vec4) :
        ![pderiv4 1 (R.S 0 x) z,pderiv4 1 (R.S 1 x) z,pderiv4 1 (R.S 2 x) z]=
          fun i=>pderiv4 1 (R.S i x) z := by funext i; fin_cases i <;> rfl
    rw [h0,h0,h1,h1,hS t ht,hs]
    exact A.shear _ _ (hK.det t ht).ne'
  rw [raychaudhuriShearIntegrand4,raychaudhuriShearIntegrand4,he,hr t ht,hd]

theorem join_matches (hL : F.Matches F' A x l u) (hR : G.Matches G' A x l' u')
    (hF : F.Regular x p l u) (hF' : F'.Regular x q l u)
    (hG : G.Regular x p l' u') (hG' : G'.Regular x q l' u')
    (heL : 0<eL) (heR : 0<eR) (hloL : l<a-2*eL) (hhiL : a+2*eL<u)
    (hloR : l'<b-2*eR) (hhiR : b+2*eR<u')
    (hanchor : anchor=a ∨ anchor=b) (ha : a∈Ioo (a-δ/2) (b+δ/2))
    (hb : b∈Ioo (a-δ/2) (b+δ/2))
    (hH : (F.join G a b eL eR δ anchor).Regular x p (a-δ/2) (b+δ/2))
    (hK : (F'.join G' a b eL eR δ anchor).Regular x q (a-δ/2) (b+δ/2)) :
    (F.join G a b eL eR δ anchor).Matches (F'.join G' a b eL eR δ anchor)
      A x (a-δ/2) (b+δ/2) := by
  let H:=F.join G a b eL eR δ anchor
  let K:=F'.join G' a b eL eR δ anchor
  have hφ (t : ℝ) : H.φ x (rayPt p t)=K.φ x (rayPt q t) :=
    join_radius_match hL hR hF hF' hG hG' heL heR hloL hhiL hloR hhiR t
  have hS (t : ℝ) : H.triple x (rayPt p t)=A.map (K.triple x (rayPt q t)) :=
    join_shape_match (δ:=δ) (anchor:=anchor) hL hR hF' hG' heL heR hloL hhiL hloR hhiR t
  have hA : anchor∈Ioo (a-δ/2) (b+δ/2) := hanchor.elim (fun h=>h.symm ▸ ha) (fun h=>h.symm ▸ hb)
  refine ⟨?_,fun t _=>hφ t,fun t _=>hS t⟩
  intro t ht
  have hC : (if anchor=a then anchorLapse a F.Ω F.φ else anchorLapse b G.Ω G.φ) x p=
      (if anchor=a then anchorLapse a F'.Ω F'.φ else anchorLapse b G'.Ω G'.φ) x q := by
    split_ifs with h
    · have hh : a∈Ioo l u := ⟨by linarith,by linarith⟩
      unfold anchorLapse onCut partialField
      change F.Ω x (rayPt p a)/Real.sqrt (pderiv4 1 (F.φ x) (rayPt p a))=
        F'.Ω x (rayPt q a)/Real.sqrt (pderiv4 1 (F'.φ x) (rayPt q a))
      rw [hL.lapse a hh]
      rw [rayScalar_derivative hh (hF.φdiff _ hh) (hF'.φdiff _ hh) hL.radius]
    · have hh : b∈Ioo l' u' := ⟨by linarith,by linarith⟩
      unfold anchorLapse onCut partialField
      change G.Ω x (rayPt p b)/Real.sqrt (pderiv4 1 (G.φ x) (rayPt p b))=
        G'.Ω x (rayPt q b)/Real.sqrt (pderiv4 1 (G'.φ x) (rayPt q b))
      rw [hR.lapse b hh]
      rw [rayScalar_derivative hh (hG.φdiff _ hh) (hG'.φdiff _ hh) hR.radius]
  have hV := rayScalar_derivative ht (hH.φdiff t ht) (hK.φdiff t ht) (fun τ _=>hφ τ)
  have hI : ∀ τ∈uIcc anchor t,
      raychaudhuriShearIntegrand4 (H.φ x) (H.S 0 x) (H.S 1 x) (H.S 2 x) (rayPt p τ)=
        raychaudhuriShearIntegrand4 (K.φ x) (K.S 0 x) (K.S 1 x) (K.S 2 x) (rayPt q τ) := by
    intro τ hτ
    have hτ':τ∈Ioo (a-δ/2) (b+δ/2) := by
      rcases mem_uIcc.mp hτ with h|h
      · exact ⟨lt_of_lt_of_le hA.1 h.1,lt_of_le_of_lt h.2 ht.2⟩
      · exact ⟨lt_of_lt_of_le ht.1 h.1,lt_of_le_of_lt h.2 hA.2⟩
    exact integrand_match A hτ' hH hK (fun v _=>hφ v) (fun v _=>hS v)
  exact algebraicLapse_ray_congr hC hV hI

end RayFields

end TruthMines.SubextremalKerrHorizonGluing.Collar
