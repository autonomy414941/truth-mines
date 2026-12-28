module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalizedTorsionInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarCut

/-!
# Smooth Sobolev-parametric local torsion coefficients

The two primary amplitudes, the two commutator components and the
three annular corrections all possess representatives one angular
derivative better than the input. The construction uses bounded
linear maps and fixed smooth multipliers, not differentiation of
the input family.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : Bool} {s : ℕ}
    {f g : Data X}

lemma CutRep.congr (h : CutRep b s f) (he : ∀ x p,f x p=g x p) :
    CutRep b s g := by
  obtain ⟨U,hU,hu⟩ := h
  refine ⟨U,hU,?_⟩
  filter_upwards [hu] with x hx p hp
  exact (hx p hp).trans (he x p)

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open TruthMines.BlackHoleUniqueness Superposition Collar Rotation

def cutMultiplier (p : Pt2) := localCut p/roundAreaWeight2 p
def commutatorX (p : Pt2) := pderivX localCut p/roundAreaWeight2 p
def commutatorY (p : Pt2) := pderivY localCut p/roundAreaWeight2 p

lemma cutMultiplier_smooth : ContDiff ℝ smoothOrder cutMultiplier :=
  localCut_smooth.div contDiff_roundAreaWeight2 (fun p=>(roundAreaWeight2_pos p).ne')

lemma commutatorX_smooth : ContDiff ℝ smoothOrder commutatorX :=
  (contDiff_smooth_pderivX localCut_smooth).div contDiff_roundAreaWeight2
    (fun p=>(roundAreaWeight2_pos p).ne')

lemma commutatorY_smooth : ContDiff ℝ smoothOrder commutatorY :=
  (contDiff_smooth_pderivY localCut_smooth).div contDiff_roundAreaWeight2
    (fun p=>(roundAreaWeight2_pos p).ne')

def coefficientX (i j : Fin 2) :=
  annularCoeff (fun _=>1) (fun _=>0) i j

def coefficientY (i j : Fin 2) :=
  annularCoeff (fun _=>0) (fun _=>1) i j

lemma coefficientX_smooth (i j : Fin 2) : ContDiff ℝ smoothOrder (coefficientX i j) :=
  annularCoeff_smooth contDiff_const contDiff_const i j

lemma coefficientY_smooth (i j : Fin 2) : ContDiff ℝ smoothOrder (coefficientY i j) :=
  annularCoeff_smooth contDiff_const contDiff_const i j

lemma coefficient_linear (f g : Pt2→ℝ) (i j : Fin 2) (p : Pt2) :
    annularCoeff f g i j p=coefficientX i j p*f p+coefficientY i j p*g p := by
  unfold coefficientX coefficientY annularCoeff
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [(safeRadius_pos p).ne'] <;> ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} (b : Bool) {U : X→Disk.Pair (r+5)} (hU : ContDiff ℝ ∞ U)

include hU

lemma densityPair_rep (i : Bool) :
    CutRep (X:=X) b (r+1) (fun x p=>densityPair (by omega : 2≤r+5) b (U x) i p) := by
  let L := Disk.inverse (r+5) b
  have hL : ContDiff ℝ ∞ (fun x=>L (U x)) := L.contDiff.comp hU
  cases i
  · refine ⟨fun x=>(L (U x)).1,hL.fst,Eventually.of_forall fun x p _=>?_⟩
    simp [eval_apply,densityPair,L]
  · refine ⟨fun x=>(L (U x)).2,hL.snd,Eventually.of_forall fun x p _=>?_⟩
    simp [eval_apply,densityPair,L]

lemma localizedAmplitude_rep (i : Bool) :
    CutRep (X:=X) b (r+1) (fun x p=>localizedAmplitude (by omega : 2≤r+5) b (U x) i p) := by
  refine ((densityPair_rep b hU i).coeff cutMultiplier_smooth).congr ?_
  intro x p
  unfold localizedAmplitude cutMultiplier
  ring

lemma errorX_rep :
    CutRep (X:=X) b (r+1) (fun x p=>errorX (by omega : 2≤r+5) b (U x) p) := by
  refine (((densityPair_rep b hU false).coeff commutatorX_smooth).add
    ((densityPair_rep b hU true).coeff commutatorY_smooth)).congr ?_
  intro x p
  unfold errorX commutatorX commutatorY
  ring

lemma errorY_rep :
    CutRep (X:=X) b (r+1) (fun x p=>errorY (by omega : 2≤r+5) b (U x) p) := by
  refine (((densityPair_rep b hU true).coeff commutatorX_smooth).sub
    ((densityPair_rep b hU false).coeff commutatorY_smooth)).congr ?_
  intro x p
  unfold errorY commutatorX commutatorY
  ring

theorem annularCorrection_rep (i j : Fin 2) :
    CutRep (X:=X) b (r+1)
      (fun x p=>annularCoeff (errorX (by omega : 2≤r+5) b (U x))
        (errorY (by omega : 2≤r+5) b (U x)) i j p) := by
  refine (((errorX_rep b hU).coeff (coefficientX_smooth i j)).add
    ((errorY_rep b hU).coeff (coefficientY_smooth i j))).congr ?_
  intro x p
  exact (coefficient_linear _ _ i j p).symm

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
