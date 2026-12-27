module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PlanarControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.ConformalOpticalSeed
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalDerivative
public import TruthMines.Results.SubextremalKerrHorizonGluing.ControlExperiment

/-!
# Nonlinear lapse and free metric from the three Kerr controls

The first and last spin-two controls and the lapse control are the
actual continuous linear directions in the terminal correction theorem.
Their waveforms are inserted in the reference chart before solving the
optical equations. The free angular determinant is preserved exactly.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))

local instance stateNormedSpace : NormedSpace ℝ (Correction.State X s) :=
  inferInstanceAs (NormedSpace ℝ (X × (((SphereEvenL2H (s+8) × SphereEvenL2H (s+8)) ×
    SphereEvenH (s+6)) × (SphereEvenL2H (s+8) × SphereEvenL2H (s+8)))))


def referenceComponent (b : ℝ) (i : Fin 3) (p : Pt2) :=
  ![unitKerrHorG22 b p,unitKerrHorG23 b p,unitKerrHorG33 b p] i

lemma referenceComponent_smooth (b : ℝ) (i : Fin 3) :
    ContDiff ℝ smoothOrder (referenceComponent b i) := by
  obtain ⟨h₁,h₂,h₃⟩ := contDiff_unitKerrHorG b
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

def firstAngular (x : Correction.State X s) (i : Fin 3) (p : Pt2) :=
  plane (by omega) (shear b hb s x.2.1.1) c i p

def lastAngular (x : Correction.State X s) (i : Fin 3) (p : Pt2) :=
  plane (by omega) (shear b hb s x.2.2) c i p

def referenceAngular (x : Correction.State X s) (i : Fin 3) (p : Pt2) :=
  plane (by omega) (shear b hb s (R x.1)) c i p

def lapseAngular (x : Correction.State X s) (p : Pt2) :=
  eval (by omega) c p (speed b hb s x.2.1.2)

def rawAngular (x : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  referenceComponent b i (angle z)+
    Waveform.first (unitKerrKappa b) (z 1-1)*firstAngular b hb s c x i (angle z)+
    Waveform.second (unitKerrKappa b) (z 1-1)*lastAngular b hb s c x i (angle z)+
    Waveform.reference (unitKerrKappa b) (z 1-1)*referenceAngular b hb s c R x i (angle z)

def pulseLapse (x : Correction.State X s) (z : Vec4) :=
  Real.exp (unitKerrKappa b/2*(z 1-1)+
    (1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c x (angle z))

def referenceDet (b : ℝ) (z : Vec4) := unitKerrHorDet b (angle z)

def pulseAngular (x : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  normalizeAngular (referenceDet b z) (rawAngular b hb s c R x 0 z)
    (rawAngular b hb s c R x 1 z) (rawAngular b hb s c R x 2 z) i

private theorem cut_constant {f : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) :
    CutRep (X:=Correction.State X s) c (s+1) (fun _ p=>f p) := by
  refine ⟨fun _=>smoothToSphereH (s+6) (Disk.extend c hf),contDiff_const,?_⟩
  exact Eventually.of_forall fun _ p hp=>by
    rw [eval_smooth,Disk.extend_same c hf hp]

lemma firstAngular_rep (i : Fin 3) : CutRep c (s+1) (fun (x : Correction.State X s) p=>
    firstAngular b hb s c x i p) := by
  let A : Correction.State X s →L[ℝ] Sym2KillingH (s+6) :=
    (shear b hb s).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let B : Correction.State X s →L[ℝ] SphereH (s+6) := (planeCLM (s+6) c i).comp A
  have hB := @ContinuousLinearMap.contDiff ℝ (Correction.State X s) (SphereH (s+6))
    inferInstance inferInstance (stateNormedSpace (X:=X) s) inferInstance inferInstance ∞ B
  refine ⟨fun x=>B x,hB,?_⟩
  exact Eventually.of_forall fun x p hp=>by
    change eval (by omega) c p (planeCLM (s+6) c i (A x)) = _
    rw [eval_planeCLM _ c i _ hp]
    rfl

lemma lastAngular_rep (i : Fin 3) : CutRep c (s+1) (fun (x : Correction.State X s) p=>
    lastAngular b hb s c x i p) := by
  let A : Correction.State X s →L[ℝ] Sym2KillingH (s+6) :=
    (shear b hb s).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let B : Correction.State X s →L[ℝ] SphereH (s+6) := (planeCLM (s+6) c i).comp A
  have hB := @ContinuousLinearMap.contDiff ℝ (Correction.State X s) (SphereH (s+6))
    inferInstance inferInstance (stateNormedSpace (X:=X) s) inferInstance inferInstance ∞ B
  refine ⟨fun x=>B x,hB,?_⟩
  exact Eventually.of_forall fun x p hp=>by
    change eval (by omega) c p (planeCLM (s+6) c i (A x)) = _
    rw [eval_planeCLM _ c i _ hp]
    rfl

lemma referenceAngular_rep (i : Fin 3) : CutRep c (s+1) (fun (x : Correction.State X s) p=>
    referenceAngular b hb s c R x i p) := by
  let A : Correction.State X s →L[ℝ] Sym2KillingH (s+6) :=
    (shear b hb s).comp (R.comp (ContinuousLinearMap.fst ℝ _ _))
  let B : Correction.State X s →L[ℝ] SphereH (s+6) := (planeCLM (s+6) c i).comp A
  have hB := @ContinuousLinearMap.contDiff ℝ (Correction.State X s) (SphereH (s+6))
    inferInstance inferInstance (stateNormedSpace (X:=X) s) inferInstance inferInstance ∞ B
  refine ⟨fun x=>B x,hB,?_⟩
  exact Eventually.of_forall fun x p hp=>by
    change eval (by omega) c p (planeCLM (s+6) c i (A x)) = _
    rw [eval_planeCLM _ c i _ hp]
    rfl

lemma lapseAngular_rep : CutRep c (s+1) (lapseAngular b hb s c : Correction.State X s→Pt2→ℝ) := by
  refine ⟨fun x=>speed b hb s x.2.1.2,(speed b hb s).contDiff.comp (by fun_prop),?_⟩
  exact Eventually.of_forall fun _ _ _=>rfl

private lemma time_rep (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Rep (Collar.center c) (s+1) (fun (_ : Correction.State X s) z=>f (z 1-1)) :=
  Rep.scalar (a:=fun q=>f (q.2-1)) (hf.comp (contDiff_snd.sub contDiff_const))

lemma rawAngular_rep (i : Fin 3) :
    Rep (Collar.center c) (s+1) (fun (x : Correction.State X s) z=>rawAngular b hb s c R x i z) := by
  have h0 := (cut_constant (X:=X) (s:=s) (c:=c) (referenceComponent_smooth b i)).slab (Collar.center c) rfl
  have h1 := (firstAngular_rep (X:=X) b hb s c i).slab (Collar.center c) rfl
  have h2 := (lastAngular_rep (X:=X) b hb s c i).slab (Collar.center c) rfl
  have hf := time_rep (X:=X) s c (Waveform.first (unitKerrKappa b)) (Waveform.first _).smooth
  have hg := time_rep (X:=X) s c (Waveform.second (unitKerrKappa b)) (Waveform.second _).smooth
  have h3 := (referenceAngular_rep b hb s c R i).slab (Collar.center c) rfl
  have hk := time_rep (X:=X) s c (Waveform.reference (unitKerrKappa b)) (Waveform.reference _).smooth
  exact ((h0.add (hf.mul h1)).add (hg.mul h2)).add (hk.mul h3)

lemma pulseLapse_rep :
    Rep (Collar.center c) (s+1) (pulseLapse b hb s c : Correction.State X s→Vec4→ℝ) := by
  have h0 := time_rep (X:=X) s c (fun t=>unitKerrKappa b/2*t) (by fun_prop)
  have h1 := (lapseAngular_rep (X:=X) b hb s c).slab (Collar.center c) rfl
  have hf := time_rep (X:=X) s c (Waveform.first (unitKerrKappa b)) (Waveform.first _).smooth
  exact (h0.add ((hf.scale (1/2)).mul h1)).exp

lemma rawAngular_zero (i : Fin 3) (z : Vec4) :
    rawAngular b hb s c R (0:Correction.State X s) i z=referenceComponent b i (angle z) := by
  have h₁ : plane (by omega) (0:Sym2KillingH (s+6)) c i (angle z)=0 := by
    fin_cases i <;> simp [plane,planar22OfKilling,planar23OfKilling,planar33OfKilling]
  simp [rawAngular,firstAngular,lastAngular,referenceAngular,h₁]

lemma pulseLapse_zero (z : Vec4) :
    pulseLapse b hb s c (0:Correction.State X s) z=kerrExpWeight b (1/2) z := by
  simp [pulseLapse,lapseAngular,kerrExpWeight,div_eq_mul_inv,mul_comm]

lemma pulseAngular_zero (i : Fin 3) (z : Vec4) :
    pulseAngular b hb s c R (0:Correction.State X s) i z=referenceComponent b i (angle z) := by
  unfold pulseAngular referenceDet
  rw [rawAngular_zero,rawAngular_zero,rawAngular_zero]
  have hd := unitKerrHorDet_pos b (angle z)
  have hdet := unitKerrHor_det_eq b (angle z)
  change normalizeAngular (unitKerrHorDet b (angle z))
    (unitKerrHorG22 b (angle z)) (unitKerrHorG23 b (angle z))
    (unitKerrHorG33 b (angle z)) i = _
  rw [← hdet]
  exact normalizeAngular_self (by rw [hdet]; exact hd) i

end TruthMines.SubextremalKerrHorizonGluing.Correction
