module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SpinPart

/-!
# Projection onto half-turn invariant symmetric tangential spin-two tensors
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


def readMat {s : ℕ} (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) (p : Pt2) : Mat :=
  fun a d => eval hs c p (T a d)

def signPart (s : ℕ) : Sym2KillingH s →L[ℝ] Sym2KillingH s :=
  mkSym2KillingCLM fun a d => (1/2 : ℝ) •
    (projKillingMatCLM s a d + parity a d • ((halfTurnCLM s).comp (projKillingMatCLM s a d)))

def project (s : ℕ) : Sym2KillingH s →L[ℝ] Sym2KillingH s :=
  (signPart s).comp (roundTanTracefreeCLM s)

variable {s : ℕ}

lemma eval_half (hs : 2 ≤ s) (u : SphereH s) (c : Bool) (p : Pt2) :
    eval hs c p (halfTurnCLM s u) = eval hs c (halfTurn2 p) u := by
  have h : (eval hs c p).comp (halfTurnCLM s) = eval hs c (halfTurn2 p) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    rw [ContinuousLinearMap.comp_apply,halfTurnCLM_smooth,eval_smooth,eval_smooth]
    rfl
  exact DFunLike.congr_fun h u

lemma eval_coeff (hs : 2 ≤ s) (u : SphereH s) (c : Bool) (p : Pt2) (a : SmoothSphereFn) :
    eval hs c p (mulSmoothCLM a s u) = a.chart c p * eval hs c p u := by
  rw [eval_apply,eval_apply,evalChartH_mulSmoothCLM]

lemma signPart_read (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) (p : Pt2) :
    readMat hs (signPart s T) c p = fun a d =>
      (1/2 : ℝ)*(readMat hs T c p a d + parity a d * readMat hs T c (halfTurn2 p) a d) := by
  funext a d
  simp only [signPart,readMat,mkSym2KillingCLM_apply,_root_.smul_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,projKillingMatCLM_apply,map_smul,map_add,smul_eq_mul,eval_half]

lemma round_read (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) (p : Pt2) :
    readMat hs (roundTanTracefreeCLM s T) c p = spinPart c p (readMat hs T c p) := by
  funext a d
  simp only [roundTanTracefreeCLM,readMat,mkSym2KillingCLM_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,projKillingMatCLM_apply,map_sum,eval_coeff,spinPart]

lemma project_pure (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) (p : Pt2) :
    Pure c p (readMat hs (project s T) c p) := by
  rw [project,ContinuousLinearMap.comp_apply,signPart_read,round_read,round_read]
  exact Pure.average ⟨_,_,spinPart_eq _ _ _⟩ ⟨_,_,spinPart_eq _ _ _⟩

lemma project_turn (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) (p : Pt2) (a d : Fin 3) :
    readMat hs (project s T) c (halfTurn2 p) a d =
      parity a d * readMat hs (project s T) c p a d := by
  have he : halfTurn2 (halfTurn2 p) = p := by simp [halfTurn2]
  rw [project,ContinuousLinearMap.comp_apply,signPart_read,signPart_read,he]
  linear_combination -(readMat hs (roundTanTracefreeCLM s T) c (halfTurn2 p) a d / 2) *
    parity_sq a d

end TruthMines.SubextremalKerrHorizonGluing.Correction
