module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementRootTransform
/-! # Exact spectral weights in the lower-triangular Haar coordinates

For the real positive lower-triangular multiplier, the Gaussian row weights
are the right Haar coordinate density times the determinant power and the
actual lower-rank inducing section at the long-Weyl translate of its
inverse. No Haar decomposition or Whittaker recurrence is assumed here. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem godementGroup_lower (p:GodementRows n)(i j:Fin n)(h:i<j):
    (godementRowGroup p).val i j=0:=by
  change prefixCoefficients i _ _ j=0
  rw [prefixCoefficients,dite_eq_right (show ¬ j.val < i.val from h.not_gt),ite_eq_right h.ne']

theorem godementGroup_diag (p:GodementRows n)(i:Fin n):
    (godementRowGroup p).val i i=Real.exp (p i).1:=by
  change prefixCoefficients i _ _ i=_
  rw [prefixCoefficients,dite_eq_right (lt_irrefl _),ite_eq_left rfl]

private theorem w_coord (i:Fin n):diagonalCoordinate (Gn.w0 n ℝ) i=1:=by
  have q (s:Finset (Fin n)):flagVolume s (Gn.w0 n ℝ)=1:=by
    have H:=flagVolume_right_orthogonal s 1 (Gn.w0 n ℝ) (longWeyl_orthogonal n)
    simpa only [one_mul,flagVolume_one] using H
  simp [diagonalCoordinate,q]

/-- Gram coordinates of the inverse actual lower matrix, including their
order reversal, with no chosen inverse triangular model. -/
theorem diagonalCoordinate_lower_inverse (B:Gn n ℝ)
    (lower:∀i j:Fin n,i<j→B.val i j=0)(pos:∀i,0<B.val i i)(i:Fin n):
    diagonalCoordinate (Gn.w0 n ℝ*B⁻¹) i.rev=(B.val i i)⁻¹:=by
  let w:=Gn.w0 n ℝ
  let L:=w*B*w
  have en (j k:Fin n):L.val j k=B.val j.rev k.rev:=by
    change ((w.val*B.val)*w.val) j k=_
    dsimp only [w];rw [Gn.w0,Gn.mul_perm,Gn.perm_mul];rfl
  have hup:L.val.IsUpperTriangular:=by
    intro j k h
    rw [en];exact lower _ _ (Fin.rev_lt_rev.mpr h)
  have ww:w*w=1:=by simpa only [w,Gn.inv_w0] using (inv_mul_cancel w)
  have eq:L*(w*B⁻¹)=w:=by
    change (w*B*w)*(w*B⁻¹)=w
    simp only [mul_assoc,←mul_assoc w w B⁻¹,ww,one_mul,mul_inv_cancel,mul_one]
  have H:=diagonalCoordinate_upper L (w*B⁻¹) hup i.rev
  rw [eq,w_coord,en,Fin.rev_rev,abs_of_pos (pos i)] at H
  change diagonalCoordinate (w*B⁻¹) i.rev=_
  rw [inv_eq_one_div (B.val i i)]
  apply (eq_div_iff (pos i).ne').mpr
  simpa only [mul_comm (B.val i i)] using H.symm

def tailSpectral (a:Fin (n+1)→ℂ)(i:Fin n):ℂ:=a i.succ

private theorem tail_at_inverse (a:Fin (n+1)→ℂ)(p:GodementRows n):
    sphericalVector (tailSpectral a) (Gn.w0 n ℝ*(godementRowGroup p)⁻¹)=
      ∏i:Fin n,Complex.exp (-((p i).1:ℂ)*godementExponent (tailSpectral a) i):=by
  let g:=Gn.w0 n ℝ*(godementRowGroup p)⁻¹
  have pos (i:Fin n):0<(godementRowGroup p).val i i:=by rw [godementGroup_diag];exact Real.exp_pos _
  unfold sphericalVector
  rw [←Equiv.prod_comp (Fin.revPerm (n:=n))
    (fun i=>(diagonalCoordinate g i:ℂ)^((tailSpectral a) i+rootShift i))]
  apply Finset.prod_congr rfl;intro i _
  change (diagonalCoordinate (Gn.w0 n ℝ*(godementRowGroup p)⁻¹) i.rev:ℂ)^_ = _
  rw [diagonalCoordinate_lower_inverse _ (godementGroup_lower p) pos,godementGroup_diag,
    ←Real.exp_neg,exp_cpow_real,Complex.ofReal_neg]
  rfl

/-- Right Haar density on lower-triangular matrices with positive diagonal
relative to additive lower entries and the logarithmic diagonals. Its
exponent counts the subsequent rows which contain the indicated column. -/
def godementLowerDensity (p:GodementRows n):ℝ:=
  ∏i:Fin n,Real.exp (-((n-1-i.val:ℕ):ℝ)*(p i).1)

/-- Determinant exponent appearing in the lower-rank group integral in
the real Godement section; normalization follows Ishii--Miyazaki §3.1. -/
def godementLowerDetExponent (a:Fin (n+1)→ℂ):ℂ:=a 0+(n+1:ℕ)/2

private theorem tail_balance (a:Fin (n+1)→ℂ)(i:Fin n):
    -((n-1-i.val:ℕ):ℂ)+godementLowerDetExponent a-godementExponent (tailSpectral a) i=
    godementNu a i:=by
  have rev:i.castSucc.rev=i.rev.succ:=by apply Fin.ext;change n+1-(i.val+1)=(n-(i.val+1))+1;omega
  have x:i.rev.val+i.val+1=n:=by change n-(i.val+1)+i.val+1=n;omega
  have y:n-1-i.val+i.val+1=n:=by omega
  have hx:(i.rev.val:ℂ)+(i.val:ℂ)+1=(n:ℂ):=by exact_mod_cast x
  have hy:((n-1-i.val:ℕ):ℂ)+(i.val:ℂ)+1=(n:ℂ):=by exact_mod_cast y
  simp only [godementLowerDetExponent,godementExponent,tailSpectral,godementNu,rootShift,rev,Nat.cast_add,Nat.cast_one]
  linear_combination hx-hy

/-- An equality of actual source densities: the same lower-rank spherical
section that enters the Jacquet integral, times its determinant character
and the explicitly normalized Haar density. -/
theorem godementWeight_eq_lowerSection (a:Fin (n+1)→ℂ)(p:GodementRows n):
    godementRowWeight a p=(godementLowerDensity p:ℂ)*
      ((|(godementRowGroup p).val.det|:ℝ):ℂ)^(godementLowerDetExponent a)*
      sphericalVector (tailSpectral a) (Gn.w0 n ℝ*(godementRowGroup p)⁻¹):=by
  have det:(godementRowGroup p).val.det=∏i,Real.exp (p i).1:=godementRowTriangle_det p
  have pos:0<∏i,Real.exp (p i).1:=Finset.prod_pos (fun i _=>Real.exp_pos _)
  rw [det,abs_of_pos pos,←Real.exp_sum,exp_cpow_real,Complex.ofReal_sum,Finset.sum_mul,
    Complex.exp_sum,tail_at_inverse]
  unfold godementLowerDensity godementRowWeight
  rw [Complex.ofReal_prod,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast,
    ←Complex.exp_add,←Complex.exp_add,←tail_balance a i]
  congr 1;ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godementWeight_eq_lowerSection
