module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionIntrinsic
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalCoordinateChange

/-! The common radius and normalized shape interpolation commute with chart changes. -/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Rotation Correction AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma junctionRadius_angle_congr {a b δ : ℝ} {A B A' B' : Data X}
    {dL dR dL' dR' : Field X} {x : X} {p q : Pt2}
    (ha : A x p=A' x q) (hb : B x p=B' x q)
    (hL : ∀ t,dL x (mkVec4 0 t p.1 p.2)=dL' x (mkVec4 0 t q.1 q.2))
    (hR : ∀ t,dR x (mkVec4 0 t p.1 p.2)=dR' x (mkVec4 0 t q.1 q.2)) (t : ℝ) :
    junctionRadius a b δ A B dL dR x (mkVec4 0 t p.1 p.2)=
      junctionRadius a b δ A' B' dL' dR' x (mkVec4 0 t q.1 q.2) := by
  rw [junction_model,junction_model,ha,hb]
  exact congrArg₂ (fun f g=>join a b (A' x q) (B' x q) (leftCut a δ) (rightCut b δ) f g t)
    (funext hL) (funext hR)

lemma metricRadius_congr_pull {p : Pt2} (hp : normSq2 p≠0) {u v : Fin 3 → ℝ} (he : u=pullAngular p v)
    (hd : 0<angularDet v) :
    angularRadius ((roundAreaWeight2 p)^2) (u 0) (u 1) (u 2)=
      angularRadius ((roundAreaWeight2 (stereoTransition2 p))^2) (v 0) (v 1) (v 2) := by
  have hD : (roundAreaWeight2 p)^2=transitionDet p*(roundAreaWeight2 (stereoTransition2 p))^2 := by
    rw [← roundMetric_det p,← roundMetric_pull hp,angularDet_pull,roundMetric_det]
  have hU : angularDet u=transitionDet p*angularDet v := he ▸ angularDet_pull p v
  have hd' := (transitionDet_pos hp).ne'
  have hW : (roundAreaWeight2 (stereoTransition2 p))^2≠0 :=
    pow_ne_zero _ (roundAreaWeight2_pos _).ne'
  unfold angularRadius
  change Real.sqrt (Real.sqrt (angularDet u/(roundAreaWeight2 p)^2))=
    Real.sqrt (Real.sqrt (angularDet v/(roundAreaWeight2 (stereoTransition2 p))^2))
  rw [hD,hU]
  congr 2
  field_simp [hd',hW]

lemma metricConformalPhi_as_angularRadius {l m n : Vec4 → ℝ} (z : Vec4) (hd : 0<l z*n z-(m z)^2) :
    metricConformalPhi l m n z=angularRadius ((roundWeight4 z)^2) (l z) (m z) (n z) := by
  unfold metricConformalPhi angularRadius
  rw [Real.sqrt_div hd.le,Real.sqrt_sq (roundWeight4_pos z).le]

lemma normalizeRound_pull {p : Pt2} (hp : normSq2 p≠0) (v : Fin 3 → ℝ) (hd : angularDet v≠0) :
    pullAngular p (fun i=>normalizeAngular ((roundAreaWeight2 (stereoTransition2 p))^2) (v 0) (v 1) (v 2) i)=
      fun i=>normalizeAngular ((roundAreaWeight2 p)^2) (pullAngular p v 0) (pullAngular p v 1) (pullAngular p v 2) i := by
  rw [← roundMetric_det (stereoTransition2 p),normAngular_pull p v _ hp hd,roundMetric_pull hp,roundMetric_det]

end TruthMines.SubextremalKerrHorizonGluing.Collar
