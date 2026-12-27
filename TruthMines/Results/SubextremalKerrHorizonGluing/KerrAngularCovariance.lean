module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseTail
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrControlCovariance

/-!
# Exact tensoriality of the nonlinear conformal Kerr pulse

The additive free metric transforms by the genuine stereographic
Jacobian. Its determinant ratio is a scalar, so the nonlinear
normalization respects the same transition and the half-turn.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

def pullAngular (p : Pt2) (v : Fin 3→ℝ) : Fin 3→ℝ :=
  let j := stereoJac2D11 p
  let k := stereoJac2D12 p
  ![j^2*v 0+2*j*k*v 1+k^2*v 2,
    j*k*v 0+(k^2-j^2)*v 1-j*k*v 2,
    k^2*v 0-2*j*k*v 1+j^2*v 2]

def angularDet (v : Fin 3→ℝ) := v 0*v 2-v 1^2

def transitionDet (p : Pt2) := ((stereoJac2D11 p)^2+(stereoJac2D12 p)^2)^2

lemma pullAngular_add (p : Pt2) (u v : Fin 3→ℝ) :
    pullAngular p (u+v)=pullAngular p u+pullAngular p v := by
  funext i
  fin_cases i <;> simp [pullAngular,Pi.add_apply] <;> ring

lemma pullAngular_smul (p : Pt2) (a : ℝ) (v : Fin 3→ℝ) :
    pullAngular p (a•v)=a•pullAngular p v := by
  funext i
  fin_cases i <;> simp [pullAngular,Pi.smul_apply,smul_eq_mul] <;> ring

lemma angularDet_pull (p : Pt2) (v : Fin 3→ℝ) :
    angularDet (pullAngular p v)=transitionDet p*angularDet v := by
  simp [angularDet,pullAngular,transitionDet]
  ring

lemma transitionDet_pos {p : Pt2} (hp : normSq2 p≠0) : 0<transitionDet p := by
  unfold transitionDet
  rw [(stereoJac2D_orthog hp).1]
  positivity

lemma reference_stereo (b : ℝ) {p : Pt2} (hp : normSq2 p≠0) :
    pullAngular p (fun i=>referenceComponent b i (stereoTransition2 p))=
      fun i=>referenceComponent b i p := by
  funext i
  fin_cases i
  · have h := unitKerrHorG_quad_stereoTransition2 b hp 1 0 1 0
    dsimp only at h
    simp [pullAngular,referenceComponent]
    linear_combination h
  · have h := unitKerrHorG_quad_stereoTransition2 b hp 1 0 0 1
    dsimp only at h
    simp [pullAngular,referenceComponent]
    linear_combination h
  · have h := unitKerrHorG_quad_stereoTransition2 b hp 0 1 0 1
    dsimp only at h
    simp [pullAngular,referenceComponent]
    linear_combination h

lemma reference_turn (b : ℝ) (p : Pt2) (i : Fin 3) :
    referenceComponent b i (halfTurn2 p)=referenceComponent b i p := by
  fin_cases i
  · change unitKerrHorG22 b (halfTurn2 p)=unitKerrHorG22 b p
    unfold unitKerrHorG22 unitKerrHorA0 unitKerrHorB0
    simp only [turned_norm,unitKerrW_halfTurn2]
    dsimp [halfTurn2]; ring
  · change unitKerrHorG23 b (halfTurn2 p)=unitKerrHorG23 b p
    unfold unitKerrHorG23 unitKerrHorB0
    simp only [turned_norm,unitKerrW_halfTurn2]
    dsimp [halfTurn2]; ring
  · change unitKerrHorG33 b (halfTurn2 p)=unitKerrHorG33 b p
    unfold unitKerrHorG33 unitKerrHorA0 unitKerrHorB0
    simp only [turned_norm,unitKerrW_halfTurn2]
    dsimp [halfTurn2]; ring

lemma plane_stereo_map {s : ℕ} (hs : 2≤s) (T : Sym2KillingH s) {p : Pt2}
    (hp₁ : (1/4:ℝ)≤normSq2 p) (hp₂ : normSq2 p≤4) :
    pullAngular p (fun i=>plane hs T false i (stereoTransition2 p))=fun i=>plane hs T true i p := by
  obtain ⟨h₀,h₁,h₂⟩ := plane_stereo hs T hp₁ hp₂
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

lemma normAngular_pull (p : Pt2) (v g : Fin 3→ℝ)
    (hp : normSq2 p≠0) (hv : angularDet v≠0) :
    pullAngular p (fun i=>normalizeAngular (angularDet g) (v 0) (v 1) (v 2) i)=
      fun i=>normalizeAngular (angularDet (pullAngular p g)) (pullAngular p v 0)
        (pullAngular p v 1) (pullAngular p v 2) i := by
  have hd := (transitionDet_pos hp).ne'
  have he : conformalFactor (angularDet (pullAngular p g)) (pullAngular p v 0)
      (pullAngular p v 1) (pullAngular p v 2)=conformalFactor (angularDet g) (v 0) (v 1) (v 2) := by
    unfold conformalFactor
    rw [show pullAngular p v 0*pullAngular p v 2-(pullAngular p v 1)^2=
      angularDet (pullAngular p v) from rfl,angularDet_pull,angularDet_pull]
    congr 1
    rw [show v 0*v 2-v 1^2=angularDet v from rfl]
    field_simp [hd,hv]
  rw [show (fun i=>normalizeAngular (angularDet g) (v 0) (v 1) (v 2) i)=
    conformalFactor (angularDet g) (v 0) (v 1) (v 2)•v by
      funext i; fin_cases i <;> rfl,pullAngular_smul]
  funext i
  simp only [normalizeAngular,he,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

lemma angle_stereo (z : Vec4) : angle (stereoTransition4 z)=stereoTransition2 (angle z) := by
  simp [angle,stereoTransition4,stereoTransition2,normSq2]

lemma rawAngular_stereo (x : Correction.State X s) {z : Vec4}
    (hp₁ : (1/4:ℝ)≤normSq2 (angle z)) (hp₂ : normSq2 (angle z)≤4) :
    pullAngular (angle z) (fun i=>rawAngular b hb s false R x i (stereoTransition4 z))=
      fun i=>rawAngular b hb s true R x i z := by
  let p := angle z
  have hr := reference_stereo b (p:=p) (by linarith : normSq2 p≠0)
  have hS := plane_stereo_map (by omega) (shear b hb s x.2.1.1) hp₁ hp₂
  have hP := plane_stereo_map (by omega) (shear b hb s x.2.2) hp₁ hp₂
  have hR := plane_stereo_map (by omega) (shear b hb s (R x.1)) hp₁ hp₂
  have hv : stereoTransition4 z 1=z 1 := by simp [stereoTransition4]
  have he (c : Bool) (w : Vec4) :
      (fun i=>rawAngular b hb s c R x i w) =
      ((fun i=>referenceComponent b i (angle w))+
        Waveform.first (unitKerrKappa b) (w 1-1)•(fun i=>firstAngular b hb s c x i (angle w)))+
        Waveform.second (unitKerrKappa b) (w 1-1)•(fun i=>lastAngular b hb s c x i (angle w))+
        Waveform.reference (unitKerrKappa b) (w 1-1)•(fun i=>referenceAngular b hb s c R x i (angle w)) := rfl
  rw [he false,he true,angle_stereo,hv]
  simp only [pullAngular_add,pullAngular_smul,firstAngular,lastAngular,referenceAngular,p] at *
  rw [hr,hS,hP,hR]

lemma pulseAngular_turn (x : Correction.State X s) (c : Bool) (i : Fin 3) {z : Vec4}
    (hp : normSq2 (angle z)<4) :
    pulseAngular b hb s c R x i (halfTurnPolar4 z)=pulseAngular b hb s c R x i z := by
  have he : angle (halfTurnPolar4 z)=halfTurn2 (angle z) := by simp [angle,halfTurnPolar4,halfTurn2]
  have hv : halfTurnPolar4 z 1=z 1 := by simp [halfTurnPolar4]
  have hr (j : Fin 3) : rawAngular b hb s c R x j (halfTurnPolar4 z)=rawAngular b hb s c R x j z := by
    simp only [rawAngular,he,hv,reference_turn,firstAngular,lastAngular,referenceAngular,shear_halfTurn b hb s c hp]
  have hD : referenceDet b (halfTurnPolar4 z)=referenceDet b z := by
    unfold referenceDet
    rw [he,← unitKerrHor_det_eq,← unitKerrHor_det_eq]
    exact congrArg₂ (·-·)
      (congrArg₂ (·*·) (reference_turn b (angle z) 0) (reference_turn b (angle z) 2))
      (congrArg (·^2) (reference_turn b (angle z) 1))
  simp only [pulseAngular,hr,hD]

lemma pulseLapse_stereo (x : Correction.State X s) {z : Vec4}
    (hp₁ : (1/4:ℝ)≤normSq2 (angle z)) (hp₂ : normSq2 (angle z)≤4) :
    pulseLapse b hb s false x (stereoTransition4 z)=pulseLapse b hb s true x z := by
  have hv : stereoTransition4 z 1=z 1 := by simp [stereoTransition4]
  have he : lapseAngular b hb s false x (stereoTransition2 (angle z))=
      lapseAngular b hb s true x (angle z) := by
    unfold lapseAngular
    simpa only [eval_apply] using evalChartH_transition (s+6) (by omega)
      (speed b hb s x.2.1.2) hp₁ hp₂
  simp only [pulseLapse,angle_stereo,hv,he]

lemma pulseLapse_turn (x : Correction.State X s) (c : Bool) {z : Vec4}
    (hp : normSq2 (angle z)<4) :
    pulseLapse b hb s c x (halfTurnPolar4 z)=pulseLapse b hb s c x z := by
  have he : angle (halfTurnPolar4 z)=halfTurn2 (angle z) := by simp [angle,halfTurnPolar4,halfTurn2]
  have hv : halfTurnPolar4 z 1=z 1 := by simp [halfTurnPolar4]
  simp only [pulseLapse,he,hv,lapseAngular,speed_halfTurn b hb s c hp]

theorem pulseAngular_stereo :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈strip,(1/4:ℝ)<normSq2 (angle z) →
    pullAngular (angle z) (fun i=>pulseAngular b hb s false R x i (stereoTransition4 z))=
      fun i=>pulseAngular b hb s true R x i z := by
  filter_upwards [near_iff.mp (rawArea_lower (X:=X) b hb s false R).pos] with x hx z hz hp
  let p := angle z
  let q := stereoTransition4 z
  have hp₂ : normSq2 p<4 := by simpa only [p,normSq2,angle] using hz.2
  have hq : q∈strip := (stereoTransition4_mem_cylH4_of_annulus
    ⟨hz,by simpa only [normSq2,angle] using hp⟩).1
  let V := fun i=>rawAngular b hb s false R x i q
  let G := fun i=>referenceComponent b i (angle q)
  have hV := rawAngular_stereo b hb s R x hp.le hp₂.le
  have hG : pullAngular p G=fun i=>referenceComponent b i p := by
    unfold G q
    rw [angle_stereo]
    exact reference_stereo b (by linarith : normSq2 p≠0)
  have hv : angularDet V≠0 := by
    have hh := hx _ (Patch.project (P:=Collar.center false) hq)
    have hh' : 0<angularDet V := by simpa only [angularDet,V,area,rawAngular_proj] using hh
    exact hh'.ne'
  have hgd : angularDet G=referenceDet b q := unitKerrHor_det_eq b (angle q)
  have hgt : angularDet (pullAngular p G)=referenceDet b z := by
    rw [hG]
    exact unitKerrHor_det_eq b p
  have h := normAngular_pull p V G (by linarith : normSq2 p≠0) hv
  rw [hgd,hgt] at h
  simp only [V,q] at hV h
  rw [hV] at h
  exact h

end TruthMines.SubextremalKerrHorizonGluing.Correction
