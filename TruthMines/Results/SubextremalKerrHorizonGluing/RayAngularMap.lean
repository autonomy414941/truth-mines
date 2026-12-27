module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AlgebraicLapseCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.IncomingCut

/-! The two angular-coordinate changes, expressed along the same generator. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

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
  norm := by intros; simp [roundAreaWeight2,turned_norm]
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

end TruthMines.SubextremalKerrHorizonGluing.Collar
