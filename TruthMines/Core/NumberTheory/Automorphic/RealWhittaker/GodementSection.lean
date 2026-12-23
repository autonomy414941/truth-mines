module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementPivots
public import Mathlib.MeasureTheory.Integral.Pi
/-! # The Godement Gaussian realization on the actual real general linear group

Integrating the first rows of a lower triangular matrix with positive diagonal
against the Gaussian of their actual product with an arbitrary invertible
matrix recovers the spherical principal-series inducing section. The
determinants in the row substitutions telescope to its Gram coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem flagPivot_prod (M:Gn n ℝ):(∏i, flagPivot M i)=|M.val.det|:=by
  obtain ⟨L,K,hM,hK,ht,hd⟩:=realLQ_exists M
  have dL:L.val.det=∏i,flagPivot M i:=by
    rw [←Matrix.det_transpose]
    have hu:L.valᵀ.IsUpperTriangular:=fun _ _ h=>ht _ _ h
    rw [Matrix.det_of_isUpperTriangular hu]
    simp only [Matrix.transpose_apply,hd]
  have eq:=congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hK)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at eq
  have ad:|K.val.det|=1:=by
    have hsq:|K.val.det|^2=1:=by rw [sq_abs,sq,eq]
    nlinarith [abs_nonneg K.val.det]
  have pos:0<∏i,flagPivot M i:=Finset.prod_pos (fun i _=>flagPivot_pos M i)
  calc
    _=|L.val.det| * |K.val.det|:=by rw [dL,ad,mul_one,abs_of_pos pos]
    _=|M.val.det|:=by rw [hM,Units.val_mul,Matrix.det_mul,abs_mul]

private theorem prod_cpow {ι:Type*}(s:Finset ι)(p:ι→ℝ)(hp:∀i,0<p i)(a:ℂ):
    ((∏i∈s,p i:ℝ):ℂ)^a=∏i∈s,(p i:ℂ)^a:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s h ih=>
    rw [Finset.prod_insert h,Finset.prod_insert h,Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hp i).le (Finset.prod_nonneg (fun j _=>(hp j).le)),ih]

/-- Each prefix determinant contains a fixed pivot in exactly the rows
strictly after it. Kept separate from complex powers and measure theory. -/
private theorem prod_prefix {G:Type*}[CommMonoid G](k:ℕ)(f:Fin k→G):
    (∏i:Fin k,∏j:Fin i.val,f (j.castLE i.isLt.le))=
      ∏i:Fin k,(f i)^(k-1-i.val):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc (fun i:Fin (k+1)=>(f i)^((k+1)-1-i.val))]
    change (∏i:Fin k,∏j:Fin i.val,f ((j.castLE i.isLt.le).castSucc))*(∏j:Fin k,f j.castSucc)=_
    rw [ih (fun j=>f j.castSucc)]
    simp only [Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [←pow_succ]
    congr 1
    change k-1-i.val+1=k-i.val
    omega

/-- Parameters of the successive Mellin rows and the induced spherical
section, with the half-sum of the positive roots included. -/
def godementNu (a:Fin (n+1)→ℂ)(i:Fin n):ℂ:=1+a 0-a i.castSucc.rev

def godementExponent (a:Fin n→ℂ)(i:Fin n):ℂ:=a i.rev+rootShift i.rev

private theorem exponent_balance (a:Fin (n+1)→ℂ)(i:Fin n):
    godementExponent a (Fin.last n)-((n-1-i.val:ℕ):ℂ)-godementNu a i=
      godementExponent a i.castSucc:=by
  simp only [godementExponent,godementNu,rootShift,Fin.rev_last,Fin.val_zero,
    Nat.cast_zero,sub_zero]
  have H:(i.castSucc.rev).val+(i.val)=n:=by
    change (n+1-(i.val+1))+i.val=n
    omega
  have D:(n-1-i.val)+i.val+1=n:=by omega
  have e₁:((i.castSucc.rev).val:ℂ)+(i.val:ℂ)=(n:ℂ):=by exact_mod_cast H
  have e₂:((n-1-i.val:ℕ):ℂ)+(i.val:ℂ)+1=(n:ℂ):=by exact_mod_cast D
  linear_combination e₁-e₂

/-- Lebesgue coordinates on positive lower triangular rows: log of the
diagonal coordinate and the actual entries strictly before it. -/
abbrev GodementRows (n:ℕ):= (i:Fin n)→ℝ×(Fin i.val→ℝ)

def godementSectionKernel (M:Gn (n+1) ℝ)(a:Fin (n+1)→ℂ)(p:GodementRows n):ℂ:=
  ∏i:Fin n,originalGodementRow M i.castSucc (godementNu a i) (p i)

private theorem sphericalVector_pivots (M:Gn n ℝ)(a:Fin n→ℂ):
    sphericalVector a (Gn.w0 n ℝ*M)=∏i,(flagPivot M i:ℂ)^(godementExponent a i):=by
  unfold sphericalVector
  rw [←Equiv.prod_comp (Fin.revPerm (n:=n))
    (fun i=>(diagonalCoordinate (Gn.w0 n ℝ*M) i:ℂ)^(a i+rootShift i))]
  rfl

/-- Factorization before absorbing the determinant on the ambient group.
In particular Fubini is justified on these actual Gaussian rows. -/
theorem godementSectionKernel_integral (M:Gn (n+1) ℝ)(a:Fin (n+1)→ℂ)
    (ha:∀i:Fin n,0<(godementNu a i).re):
    Integrable (godementSectionKernel M a) ∧
    2^n*(∫p:GodementRows n,godementSectionKernel M a p)=
      (∏i:Fin n,((flagPivot M i.castSucc:ℂ)⁻¹)^(n-1-i.val))*
      (∏i:Fin n,(flagPivot M i.castSucc:ℂ)^(-godementNu a i))*
      ∏i:Fin n,Complex.Gammaℝ (godementNu a i):=by
  let f:=(fun (i:Fin n)(z:ℝ×(Fin i.val→ℝ))=>originalGodementRow M i.castSucc (godementNu a i) z)
  have row (i:Fin n):=originalGodementRow_integral M i.castSucc (ha i)
  have hi:Integrable (godementSectionKernel M a):=
    Integrable.fintype_prod_dep (μ:=fun i:Fin n=>(volume:Measure (ℝ×(Fin i.val→ℝ))))
      (f:=f) (fun i=>(row i).1)
  refine ⟨hi,?_⟩
  change 2^n*(∫p:GodementRows n,∏i:Fin n,f i (p i))=_
  rw [integral_fintype_prod_volume_eq_prod f]
  rw [show (2:ℂ)^n=∏_:Fin n,(2:ℂ) by simp,←Finset.prod_mul_distrib]
  have eq (i:Fin n):2*(∫z,f i z)=
      (∏j:Fin i.val,(flagPivot M ((j.castLE i.isLt.le).castSucc):ℂ)⁻¹)*
      (flagPivot M i.castSucc:ℂ)^(-godementNu a i)*Complex.Gammaℝ (godementNu a i):=by
    change 2*(∫z,originalGodementRow M i.castSucc (godementNu a i) z ∂((volume:Measure ℝ).prod volume))=_
    rw [(row i).2]
    simp only [Complex.ofReal_inv,Complex.ofReal_prod,Finset.prod_inv_distrib]
    rfl
  simp_rw [eq]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,prod_prefix n (fun j=>(flagPivot M j.castSucc:ℂ)⁻¹)]

/-- The Gaussian section evaluates to the *genuine* normalized spherical
inducing vector at the long-Weyl translate of every invertible real matrix.
The measure on each logarithmic diagonal is multiplicative, and every
off-diagonal coordinate has its ordinary Lebesgue measure. -/
theorem godement_spherical_section (M:Gn (n+1) ℝ)(a:Fin (n+1)→ℂ)
    (ha:∀i:Fin n,0<(godementNu a i).re):
    Integrable (godementSectionKernel M a) ∧
    (2^n*(∫p:GodementRows n,godementSectionKernel M a p))*
      ((|M.val.det|:ℝ):ℂ)^(godementExponent a (Fin.last n))=
      (∏i:Fin n,Complex.Gammaℝ (godementNu a i))*sphericalVector a (Gn.w0 (n+1) ℝ*M):=by
  obtain ⟨hi,H⟩:=godementSectionKernel_integral M a ha
  refine ⟨hi,?_⟩
  let e:=godementExponent a (Fin.last n)
  rw [H,←flagPivot_prod M,prod_cpow _ _ (flagPivot_pos M),sphericalVector_pivots]
  rw [Fin.prod_univ_castSucc (fun i:Fin (n+1)=>(flagPivot M i:ℂ)^e),
    Fin.prod_univ_castSucc (fun i:Fin (n+1)=>(flagPivot M i:ℂ)^godementExponent a i)]
  have hs (i:Fin n):
      ((flagPivot M i.castSucc:ℂ)⁻¹)^(n-1-i.val)*
        (flagPivot M i.castSucc:ℂ)^(-godementNu a i)*
        (flagPivot M i.castSucc:ℂ)^e=(flagPivot M i.castSucc:ℂ)^(godementExponent a i.castSucc):=by
    let z:ℂ:=flagPivot M i.castSucc
    have nz:z≠0:=Complex.ofReal_ne_zero.mpr (flagPivot_pos M i.castSucc).ne'
    change (z⁻¹)^(n-1-i.val)*z^(-godementNu a i)*z^e=z^_
    rw [inv_pow,←Complex.cpow_natCast,←Complex.cpow_neg,←Complex.cpow_add _ _ nz,←Complex.cpow_add _ _ nz]
    congr 1
    rw [←exponent_balance a i]
    dsimp only [e];ring
  have Ps:=Finset.prod_congr (s₁:=Finset.univ) (g:=fun i:Fin n=>(flagPivot M i.castSucc:ℂ)^(godementExponent a i.castSucc))
    rfl (fun i _=>hs i)
  simp only [Finset.prod_mul_distrib] at Ps
  rw [←Ps]
  dsimp only [e]
  ring
end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godement_spherical_section
