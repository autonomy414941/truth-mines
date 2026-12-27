module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeRayPair

/-! The round quiet and genuine expanding tail endpoint pairs. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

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
      (by simp [RayAngularMap.turn,roundMetric,roundAreaWeight2,turned_norm])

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
end TruthMines.SubextremalKerrHorizonGluing.Collar
