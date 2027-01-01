/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMapCalculus
import Mathlib.Tactic

/-! # Separation of highest-order and compact-order arguments

The four-row assembly is applied to paired coefficient fields.
Each high derivative reads the first component; every lower
nonlinear term reads the second component. -/

@[expose] public noncomputable section
open scoped ContDiff Matrix

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

variable {X Z Y:Type*}
  [NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedAddCommGroup Z][NormedSpace ℝ Z]
  [NormedAddCommGroup Y][NormedSpace ℝ Y]

def pairedRows (row:ℕ→ℕ→ℝ→ℝ→X→Y)(grad spin:ℝ→Z→Z→Y)
    (Tx Ty Dy:X→L[ℝ]Y)(low:Z→L[ℝ]Y)(mul:Y→Y→Y)(exp:Y→Y)
    (con:ℝ→Y)(cos:Y)(Λ J:ℝ)(k:ℝ)(z:(Fin 4→X)×(Fin 4→Z)):Fin 4→Y:=
  regularRows
    (fun i j ν k u=>row i j ν k u.1)
    (fun k u v=>grad k u.2 v.2) (fun k u v=>spin k u.2 v.2)
    (Tx.comp (ContinuousLinearMap.fst ℝ X Z))
    (Ty.comp (ContinuousLinearMap.fst ℝ X Z))
    (Dy.comp (ContinuousLinearMap.fst ℝ X Z))
    (low.comp (ContinuousLinearMap.snd ℝ X Z)) mul exp con cos Λ J
    ((fun i=>(z.1 i,z.2 i)),k)

theorem pairedRows_smooth (row:ℕ→ℕ→ℝ→ℝ→X→Y)(grad spin:ℝ→Z→Z→Y)
    (Tx Ty Dy:X→L[ℝ]Y)(low:Z→L[ℝ]Y)(mul:Y→Y→Y)(exp:Y→Y)
    (con:ℝ→Y)(cos:Y)(Λ J k:ℝ)
    (hrow:∀i j ν,ContDiff ℝ ∞ fun z:ℝ×X=>row i j ν z.1 z.2)
    (hgrad:ContDiff ℝ ∞ fun z:ℝ×(Z×Z)=>grad z.1 z.2.1 z.2.2)
    (hspin:ContDiff ℝ ∞ fun z:ℝ×(Z×Z)=>spin z.1 z.2.1 z.2.2)
    (hmul:ContDiff ℝ ∞ fun z:Y×Y=>mul z.1 z.2)
    (hexp:ContDiff ℝ ∞ exp)(hcon:ContDiff ℝ ∞ con):
    ContDiff ℝ ∞ (pairedRows row grad spin Tx Ty Dy low mul exp con cos Λ J k):=by
  have HR(i j:ℕ)(ν:ℝ):
      ContDiff ℝ ∞ (fun z:ℝ×(X×Z)=>row i j ν z.1 z.2.1):=
    (hrow i j ν).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  let P:=ℝ×((X×Z)×(X×Z))
  have HS:ContDiff ℝ ∞ (fun z:P=>(z.1,(z.2.1.2,z.2.2.2))):=
    contDiff_fst.prodMk
      (((contDiff_snd.comp contDiff_fst).comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).comp contDiff_snd))
  have HG:ContDiff ℝ ∞ (fun z:P=>grad z.1 z.2.1.2 z.2.2.2):=hgrad.comp HS
  have HN:ContDiff ℝ ∞ (fun z:P=>spin z.1 z.2.1.2 z.2.2.2):=hspin.comp HS
  have hp:ContDiff ℝ ∞ (fun z:(Fin 4→X)×(Fin 4→Z)=>fun i:Fin 4=>(z.1 i,z.2 i)):=by
    apply contDiff_pi.mpr
    intro i
    exact ((contDiff_apply ℝ _ i).comp contDiff_fst).prodMk
      ((contDiff_apply ℝ _ i).comp contDiff_snd)
  exact (regularRows_smooth
    (fun i j ν k (u:X×Z)=>row i j ν k u.1)
    (fun k (u v:X×Z)=>grad k u.2 v.2) (fun k (u v:X×Z)=>spin k u.2 v.2)
    (Tx.comp (ContinuousLinearMap.fst ℝ X Z))
    (Ty.comp (ContinuousLinearMap.fst ℝ X Z))
    (Dy.comp (ContinuousLinearMap.fst ℝ X Z))
    (low.comp (ContinuousLinearMap.snd ℝ X Z)) mul exp con cos Λ J
    HR HG HN hmul hexp hcon).comp (hp.prodMk contDiff_const)

/-- With the lower argument fixed, the remaining four rows are
affine in the highest-order argument. The displayed homogeneous
part retains all and only the lower-triangular principal blocks. -/
theorem pairedRows_high_delta
    (row:ℕ→ℕ→ℝ→ℝ→(X→L[ℝ]Y))(grad spin:ℝ→Z→Z→Y)
    (Tx Ty Dy:X→L[ℝ]Y)(low:Z→L[ℝ]Y)(mul:Y→(Y→L[ℝ]Y))(exp:Y→Y)
    (con:ℝ→Y)(cos:Y)(Λ J k:ℝ)(u:Fin 4→X)(v:Fin 4→Z):
    let f:=pairedRows (fun i j ν k w=>row i j ν k w) grad spin Tx Ty Dy low
      (fun a b=>mul a b) exp con cos Λ J k
    let B:=mul (con (6*J)+(4:ℝ)•mul cos (low (v 3)))
    f (u,v)-f (0,v)=
      ![row 2 2 0 k (u 0),
        row 1 1 0 k (u 1)+Ty (u 0),
        row 0 0 0 k (u 2)-Ty (u 0)+(Ty (u 1)-k^2•Tx (u 1)),
        row 1 5 4 k (u 3)+B (Dy (u 0))-(4:ℝ)•B (Dy (u 1))]:=by
  funext i
  fin_cases i <;>
    simp [pairedRows,regularRows,map_sub,map_smul] <;> abel

end TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus
