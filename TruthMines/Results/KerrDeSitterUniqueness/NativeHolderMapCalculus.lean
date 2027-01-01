/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! # Smooth assembly of the native four regular rows

The expressions are written with abstract Banach-space coefficient
types to avoid repeatedly reducing the concrete Holder subtype and
its normed-space instances during elaboration. Each parameter is a
genuine operation on the coefficient spaces used in the caller. -/

@[expose] public noncomputable section
open scoped ContDiff Matrix

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

section Gradient
variable {X Z Y:Type*}
  [NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedAddCommGroup Z][NormedSpace ℝ Z]
  [NormedAddCommGroup Y][NormedSpace ℝ Y]

def gradient (L:X→L[ℝ]Z)(Dx Dy:Z→Z→Y)(z:ℝ×(X×X)):Y:=
  z.1^2•Dx (L z.2.1) (L z.2.2)+Dy (L z.2.1) (L z.2.2)

theorem gradient_smooth (L:X→L[ℝ]Z)(Dx Dy:Z→Z→Y)
    (hx:ContDiff ℝ ∞ fun z:Z×Z=>Dx z.1 z.2)
    (hy:ContDiff ℝ ∞ fun z:Z×Z=>Dy z.1 z.2):
    ContDiff ℝ ∞ (gradient L Dx Dy):=by
  have U:ContDiff ℝ ∞ (fun z:ℝ×(X×X)=>L z.2.1):=
    L.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have V:ContDiff ℝ ∞ (fun z:ℝ×(X×X)=>L z.2.2):=
    L.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_fst.pow 2).smul (hx.comp (U.prodMk V))).add (hy.comp (U.prodMk V))

def spinDensity (Lf:X→L[ℝ]Z)(Ls:X→L[ℝ]Y)(Dx:Z→Z→Y)
    (Dsin:Z→L[ℝ]Y)(mul:Y→Y→Y)(exp:Y→Y)(c s cos:Y)(z:ℝ×(X×X)):Y:=
  let g:=c+(4:ℝ)•mul cos (Ls z.2.2)+Dsin (Lf z.2.2)
  (1/4:ℝ)•mul (exp ((-4:ℝ)•Ls z.2.1))
    (z.1^2•mul (mul s s) (Dx (Lf z.2.2) (Lf z.2.2))+mul s (mul g g))

theorem spinDensity_smooth (Lf:X→L[ℝ]Z)(Ls:X→L[ℝ]Y)(Dx:Z→Z→Y)
    (Dsin:Z→L[ℝ]Y)(mul:Y→Y→Y)(exp:Y→Y)(c s cos:Y)
    (hdx:ContDiff ℝ ∞ fun z:Z×Z=>Dx z.1 z.2)
    (hmul:ContDiff ℝ ∞ fun z:Y×Y=>mul z.1 z.2)(hexp:ContDiff ℝ ∞ exp):
    ContDiff ℝ ∞ (spinDensity Lf Ls Dx Dsin mul exp c s cos):=by
  let D:=ℝ×(X×X)
  have A:ContDiff ℝ ∞ (fun z:D=>Ls z.2.1):=
    Ls.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have W:ContDiff ℝ ∞ (fun z:D=>Ls z.2.2):=
    Ls.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have W₁:ContDiff ℝ ∞ (fun z:D=>Lf z.2.2):=
    Lf.contDiff.comp (contDiff_snd.comp contDiff_snd)
  let g:D→Y:=fun z=>c+(4:ℝ)•mul cos (Ls z.2.2)+Dsin (Lf z.2.2)
  have G:ContDiff ℝ ∞ g:=
    (contDiff_const.add (contDiff_const.smul (hmul.comp (contDiff_const.prodMk W)))).add
      (Dsin.contDiff.comp W₁)
  have gSq:ContDiff ℝ ∞ (fun z:D=>mul (g z) (g z)):=hmul.comp (G.prodMk G)
  have dxSq:ContDiff ℝ ∞ (fun z:D=>Dx (Lf z.2.2) (Lf z.2.2)):=
    hdx.comp (W₁.prodMk W₁)
  have B:ContDiff ℝ ∞ (fun z:D=>z.1^2•mul (mul s s) (Dx (Lf z.2.2) (Lf z.2.2))+
      mul s (mul (g z) (g z))):=
    ((contDiff_fst.pow 2).smul (hmul.comp (contDiff_const.prodMk dxSq))).add
      (hmul.comp (contDiff_const.prodMk gSq))
  exact contDiff_const.smul (hmul.comp
    ((hexp.comp (contDiff_const.smul A)).prodMk B))

end Gradient

section Rows
variable {X Y:Type*}
  [NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedAddCommGroup Y][NormedSpace ℝ Y]
local notation "D" => ((Fin 4→X)×ℝ)
local notation "R" => (Fin 4→Y)

def regularRows (row:ℕ→ℕ→ℝ→ℝ→X→Y)(grad:ℝ→X→X→Y)(spin:ℝ→X→X→Y)
    (Tx Ty Dy:X→L[ℝ]Y)(low:X→L[ℝ]Y)(mul:Y→Y→Y)(exp:Y→Y)
    (con:ℝ→Y)(cos:Y)(Λ J:ℝ)(z:D):R:=
  let r:=z.1 0
  let a:=z.1 1
  let b:=z.1 2
  let W:=z.1 3
  let k:=z.2
  let N:=spin k a W
  let lam:=Λ•exp ((2:ℝ)•low b)
  ![row 2 2 0 k r+grad k r r-con (k^2+1)+(2:ℝ)•lam,
    row 1 1 0 k a+Ty r+grad k r a-con 1+(2:ℝ)•N+lam,
    row 0 0 0 k b+Ty a-k^2•Tx a-Ty r+grad k a a-grad k r a-N,
    row 1 5 4 k W+grad k (r-(4:ℝ)•a) W+
      mul (con (6*J)+(4:ℝ)•mul cos (low W)) (Dy (r-(4:ℝ)•a))]

theorem regularRows_smooth (row:ℕ→ℕ→ℝ→ℝ→X→Y)(grad spin:ℝ→X→X→Y)
    (Tx Ty Dy:X→L[ℝ]Y)(low:X→L[ℝ]Y)(mul:Y→Y→Y)(exp:Y→Y)
    (con:ℝ→Y)(cos:Y)(Λ J:ℝ)
    (hrow:∀i j ν,ContDiff ℝ ∞ fun z:ℝ×X=>row i j ν z.1 z.2)
    (hgrad:ContDiff ℝ ∞ fun z:ℝ×(X×X)=>grad z.1 z.2.1 z.2.2)
    (hspin:ContDiff ℝ ∞ fun z:ℝ×(X×X)=>spin z.1 z.2.1 z.2.2)
    (hmul:ContDiff ℝ ∞ fun z:Y×Y=>mul z.1 z.2)
    (hexp:ContDiff ℝ ∞ exp)(hconst:ContDiff ℝ ∞ con):
    ContDiff ℝ ∞ (regularRows row grad spin Tx Ty Dy low mul exp con cos Λ J):=by
  let u (i:Fin 4):D→X:=fun z=>z.1 i
  let k:D→ℝ:=Prod.snd
  have U(i:Fin 4):ContDiff ℝ ∞ (u i):=(contDiff_apply ℝ _ i).comp contDiff_fst
  have K:ContDiff ℝ ∞ k:=contDiff_snd
  have Row (i j:ℕ)(ν:ℝ)(f:D→X)(hf:ContDiff ℝ ∞ f):
      ContDiff ℝ ∞ (fun z=>row i j ν (k z) (f z)):=
    (hrow i j ν).comp (K.prodMk hf)
  have Dot(f g:D→X)(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
      ContDiff ℝ ∞ (fun z=>grad (k z) (f z) (g z)):=
    hgrad.comp (K.prodMk (hf.prodMk hg))
  let N:D→Y:=fun z=>spin (k z) (u 1 z) (u 3 z)
  have Nc:ContDiff ℝ ∞ N:=hspin.comp (K.prodMk ((U 1).prodMk (U 3)))
  let lam:D→Y:=fun z=>Λ•exp ((2:ℝ)•low (u 2 z))
  have Lc:ContDiff ℝ ∞ lam:=contDiff_const.smul
    (hexp.comp (contDiff_const.smul (low.contDiff.comp (U 2))))
  let tx(f:D→X):D→Y:=fun z=>(k z)^2•Tx (f z)
  let ty(f:D→X):D→Y:=fun z=>Ty (f z)
  have TX(f:D→X)(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (tx f):=
    (K.pow 2).smul (Tx.contDiff.comp hf)
  have TY(f:D→X)(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (ty f):=
    Ty.contDiff.comp hf
  let diff:D→X:=fun z=>u 0 z-(4:ℝ)•u 1 z
  have DC:ContDiff ℝ ∞ diff:=(U 0).sub (contDiff_const.smul (U 1))
  let g:D→Y:=fun z=>con (6*J)+(4:ℝ)•mul cos (low (u 3 z))
  have GC:ContDiff ℝ ∞ g:=contDiff_const.add (contDiff_const.smul
    (hmul.comp (contDiff_const.prodMk (low.contDiff.comp (U 3)))))
  let B:D→Y:=fun z=>Dy (diff z)
  have BC:ContDiff ℝ ∞ B:=Dy.contDiff.comp DC
  have E:ContDiff ℝ ∞ (fun z:D=>con ((k z)^2+1)):=
    hconst.comp ((K.pow 2).add contDiff_const)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z:D=>row 2 2 0 (k z) (u 0 z)+
      grad (k z) (u 0 z) (u 0 z)-con ((k z)^2+1)+(2:ℝ)•lam z)
    exact (((Row 2 2 0 _ (U 0)).add (Dot _ _ (U 0) (U 0))).sub E).add (contDiff_const.smul Lc)
  · change ContDiff ℝ ∞ (fun z:D=>row 1 1 0 (k z) (u 1 z)+ty (u 0) z+
      grad (k z) (u 0 z) (u 1 z)-con 1+(2:ℝ)•N z+lam z)
    exact (((((Row 1 1 0 _ (U 1)).add (TY _ (U 0))).add (Dot _ _ (U 0) (U 1))).sub contDiff_const).add
      (contDiff_const.smul Nc)).add Lc
  · change ContDiff ℝ ∞ (fun z:D=>row 0 0 0 (k z) (u 2 z)+ty (u 1) z-
      tx (u 1) z-ty (u 0) z+grad (k z) (u 1 z) (u 1 z)-grad (k z) (u 0 z) (u 1 z)-N z)
    exact ((((((Row 0 0 0 _ (U 2)).add (TY _ (U 1))).sub (TX _ (U 1))).sub (TY _ (U 0))).add
      (Dot _ _ (U 1) (U 1))).sub (Dot _ _ (U 0) (U 1))).sub Nc
  · change ContDiff ℝ ∞ (fun z:D=>row 1 5 4 (k z) (u 3 z)+
      grad (k z) (diff z) (u 3 z)+mul (g z) (B z))
    exact ((Row 1 5 4 _ (U 3)).add (Dot _ _ DC (U 3))).add (hmul.comp (GC.prodMk BC))

end Rows
end TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus
