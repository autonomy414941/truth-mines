module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowPack

/-!
# Native stereographic transition and half-turn symmetry

The scalar window profiles are intrinsic sphere values, while their
angular metric components transform by the actual Jacobian. The
time profile and all optical costs are scalar across the overlap.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff BigOperators

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

lemma angle_stereo (z : Vec4) : angle (stereoTransition4 z)=stereoTransition2 (angle z) := by
  ext <;> simp [angle,stereoTransition4,stereoTransition2,normSq2]

lemma angle_turn (z : Vec4) : angle (halfTurnPolar4 z)=halfTurn2 (angle z) := by
  ext <;> simp [angle,halfTurnPolar4,halfTurn2]

lemma frameX_even (source c : Bool) (E : Polarization) (p : Pt2) :
    frameX source c E (-p)=frameX source c E p := by
  simp [frameX,otherE₁,regularJ,regularK,safeRadius_even]

lemma frameY_even (source c : Bool) (E : Polarization) (p : Pt2) :
    frameY source c E (-p)=frameY source c E p := by
  simp [frameY,otherE₂,regularJ,regularK,safeRadius_even]

namespace SphereWindow

variable (W : SphereWindow X s)

lemma rho_stereo_general (c : Bool) (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    W.rho (!c) x (stereoTransition4 z)=W.rho c x z := by
  have ht : stereoTransition4 z 1=z 1 := by simp [stereoTransition4]
  simp only [rho,angle_stereo,ht]
  rw [W.amplitude_stereo c x hp,W.quadrature_stereo c x hp]

lemma rhoV_stereo_general (c : Bool) (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    W.rhoV (!c) x (stereoTransition4 z)=W.rhoV c x z := by
  have ht : stereoTransition4 z 1=z 1 := by simp [stereoTransition4]
  simp only [rhoV,angle_stereo,ht]
  rw [W.amplitude_stereo c x hp,W.quadrature_stereo c x hp]

theorem shape_other (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    W.shape (!W.source) x z=
      pullAngular (angle z) (W.shape W.source x (stereoTransition4 z)) := by
  have hρ : W.rho (!W.source) x z=0 ∨ 1/16<normSq2 (angle z) := by
    by_cases h : 1/16<normSq2 (angle z)
    · exact Or.inr h
    · exact Or.inl (W.rho_other_zero x (by linarith))
  have he := W.rho_stereo_general (!W.source) x hp
  simp only [Bool.not_not] at he
  unfold shape
  rw [angle_stereo,he]
  exact windowShape_other W.source W.pol _ hp hρ

theorem shape_stereo (c : Bool) (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    W.shape c x z=
      pullAngular (angle z) (W.shape (!c) x (stereoTransition4 z)) := by
  by_cases hc : c=W.source
  · subst c
    have hq : normSq2 (angle (stereoTransition4 z))≠0 := by
      rw [angle_stereo]; exact Disk.norm_inversion hp
    have he := W.shape_other x (z:=stereoTransition4 z) hq
    have hangle : angle (stereoTransition4 (stereoTransition4 z))=angle z := by
      rw [angle_stereo,angle_stereo,stereoTransition2_involutive hp]
    have h4 : stereoTransition4 (stereoTransition4 z)=z := by
      ext i
      fin_cases i
      · simp [stereoTransition4]
      · simp [stereoTransition4]
      · exact congrArg Prod.fst hangle
      · exact congrArg Prod.snd hangle
    rw [h4,angle_stereo] at he
    rw [he,pullAngular_inverse hp]
  · have he : c= !W.source := by cases hW : W.source <;> cases c <;> simp_all
    rw [he,Bool.not_not]
    exact W.shape_other x hp

def EvenAmplitudes : Prop :=
  ∀ c x p,W.amplitude c x (halfTurn2 p)=W.amplitude c x p ∧
      W.quadrature c x (halfTurn2 p)=W.quadrature c x p

lemma rho_turn (h : W.EvenAmplitudes) (c : Bool) (x : X) (z : Vec4) :
    W.rho c x (halfTurnPolar4 z)=W.rho c x z := by
  have ht : halfTurnPolar4 z 1=z 1 := by simp [halfTurnPolar4]
  simp only [rho,angle_turn,ht]
  rw [(h c x (angle z)).1,(h c x (angle z)).2]

lemma rhoV_turn (h : W.EvenAmplitudes) (c : Bool) (x : X) (z : Vec4) :
    W.rhoV c x (halfTurnPolar4 z)=W.rhoV c x z := by
  have ht : halfTurnPolar4 z 1=z 1 := by simp [halfTurnPolar4]
  simp only [rhoV,angle_turn,ht]
  rw [(h c x (angle z)).1,(h c x (angle z)).2]

theorem shape_turn (h : W.EvenAmplitudes) (c : Bool) (x : X) (z : Vec4) :
    W.shape c x (halfTurnPolar4 z)=W.shape c x z := by
  unfold shape
  rw [W.rho_turn h c x z,angle_turn]
  have he : halfTurn2 (angle z)= -(angle z) := rfl
  rw [he]
  simp [windowShape,frameX_even,frameY_even,roundAreaWeight2,normSq2]

end SphereWindow

lemma pullAngular_sub (p : Pt2) (a b : Fin 3→ℝ) :
    pullAngular p (a-b)=pullAngular p a-pullAngular p b := by
  funext i
  fin_cases i <;> simp [pullAngular,Pi.sub_apply] <;> ring

lemma pullAngular_sum {ι : Type} (p : Pt2) (T : Finset ι) (F : ι→Fin 3→ℝ) :
    pullAngular p (∑ i∈T,F i)=∑ i∈T,pullAngular p (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    funext i
    fin_cases i <;> simp [pullAngular]
  | @insert i T hi ih =>
    simp only [sum_insert hi,pullAngular_add,ih]

namespace WindowPack

variable {n : ℕ} (pack : WindowPack X s n)

theorem shape_stereo (c : Bool) (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    pack.shape c x z=pullAngular (angle z) (pack.shape (!c) x (stereoTransition4 z)) := by
  unfold shape
  rw [pullAngular_add,pullAngular_sum,angle_stereo,roundMetric_pull hp]
  simp_rw [pullAngular_sub,roundMetric_pull hp,← SphereWindow.shape_stereo _ c x hp]

theorem expense_stereo (c : Bool) (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    pack.expense (!c) x (stereoTransition4 z)=pack.expense c x z := by
  simp only [expense]
  simp_rw [SphereWindow.rhoV_stereo_general _ c x hp]

theorem shape_turn (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (x : X) (z : Vec4) :
    pack.shape c x (halfTurnPolar4 z)=pack.shape c x z := by
  unfold shape
  simp_rw [SphereWindow.shape_turn _ (h _) c x z,angle_turn]
  have he : halfTurn2 (angle z)= -(angle z) := rfl
  rw [he]
  simp [roundMetric,roundAreaWeight2,normSq2]

theorem expense_turn (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (x : X) (z : Vec4) :
    pack.expense c x (halfTurnPolar4 z)=pack.expense c x z := by
  simp only [expense]
  simp_rw [SphereWindow.rhoV_turn _ (h _) c x z]

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
