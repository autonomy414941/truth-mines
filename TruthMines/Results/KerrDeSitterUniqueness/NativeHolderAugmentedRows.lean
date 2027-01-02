/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! # Smooth assembly of the actual finite border and auxiliary columns -/

@[expose] public noncomputable section
open scoped ContDiff Matrix BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

variable {X Y:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedAddCommGroup Y][NormedSpace ℝ Y]
local notation "Z" => ((Fin 4→X)×ℝ)
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "T" => ((Fin 4→Y)×(Fin 4→ℝ))

def augmentedRows (R:Z→Fin 4→Y)(B:Z→Fin 4→ℝ)(E G:Fin 3→Z→Y)
    (w:D×ℝ):T:=
  let z:Z:=(w.1.1,w.1.2.1)
  let β:=w.1.2.2
  let e:=∑ j,β j•E j z
  let g:=∑ j,β j•G j z
  (R z-![0,e,g-e,0],B (w.1.1,w.2))

theorem augmentedRows_smoothAt (R:Z→Fin 4→Y)(B:Z→Fin 4→ℝ)(E G:Fin 3→Z→Y)
    (hR:ContDiff ℝ ∞ R)(hB:ContDiff ℝ ∞ B)(w:D×ℝ)
    (hE:∀j,ContDiffAt ℝ ∞ (E j) (w.1.1,w.1.2.1))
    (hG:∀j,ContDiffAt ℝ ∞ (G j) (w.1.1,w.1.2.1)):
    ContDiffAt ℝ ∞ (augmentedRows R B E G) w:=by
  let arg:D×ℝ→Z:=fun x=>(x.1.1,x.1.2.1)
  let β:D×ℝ→Fin 3→ℝ:=fun x=>x.1.2.2
  have U:ContDiff ℝ ∞ (fun x:D×ℝ=>x.1.1):=contDiff_fst.comp contDiff_fst
  have K:ContDiff ℝ ∞ (fun x:D×ℝ=>x.1.2.1):=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have Arg:ContDiff ℝ ∞ arg:=U.prodMk K
  have Bet:ContDiff ℝ ∞ β:=contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have I(j:Fin 3):ContDiffAt ℝ ∞ (fun x:D×ℝ=>β x j) w:=
    ((contDiff_apply ℝ _ j).comp Bet).contDiffAt
  let e:D×ℝ→Y:=fun x=>∑ j,β x j•E j (arg x)
  let g:D×ℝ→Y:=fun x=>∑ j,β x j•G j (arg x)
  have ec:ContDiffAt ℝ ∞ e w:=by
    apply ContDiffAt.sum
    intro j _
    exact (I j).smul ((hE j).comp w Arg.contDiffAt)
  have gc:ContDiffAt ℝ ∞ g w:=by
    apply ContDiffAt.sum
    intro j _
    exact (I j).smul ((hG j).comp w Arg.contDiffAt)
  have V:ContDiffAt ℝ ∞ (fun x:D×ℝ=>![0,e x,g x-e x,0]) w:=by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact ec
    · exact gc.sub ec
    · exact contDiffAt_const
  exact (((hR.comp Arg).contDiffAt).sub V).prodMk
    ((hB.comp (U.prodMk contDiff_snd)).contDiffAt)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
@[simp] theorem augmentedRows_beta_zero (R:Z→Fin 4→Y)(B:Z→Fin 4→ℝ)(E G:Fin 3→Z→Y)
    (u:Fin 4→X)(k area:ℝ):
    augmentedRows R B E G ((u,(k,0)),area)=(R (u,k), B (u,area)):=by
  have v:(![0,0,0,0]:Fin 4→Y)=0:=by
    funext i
    fin_cases i <;> rfl
  simp [augmentedRows,v]

end TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus
