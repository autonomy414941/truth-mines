/- SPDX-License-Identifier: MIT -/
module

/- The shared real matrix algebra comes from Truth Mines commit
   71d869b0502fca73dc63a928e20e9e1183920103 (real Whittaker work). -/
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.UnipotentCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GramIwasawa
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
/-! # Real Iwasawa decomposition with the actual positive flag coordinates

This is an algebraic factorization of genuine real invertible matrices; it
does not assert an integration formula for Haar measure on the whole group. -/
@[expose] public section
noncomputable section
open Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

private theorem orthogonal_upper (g:Gn n ℝ):
    ∃b k:Gn n ℝ,g=b*k ∧ b.val.IsUpperTriangular ∧ k.val∈Matrix.orthogonalGroup (Fin n) ℝ:=by
  let E:=EuclideanSpace ℝ (Fin n)
  let f:Fin n→E:=fun i=>WithLp.toLp 2 (g.val i.rev)
  have dim:Module.finrank ℝ (EuclideanSpace ℝ (Fin n))=Fintype.card (Fin n):=
    finrank_euclideanSpace
  let B:=InnerProductSpace.gramSchmidtOrthonormalBasis dim f
  let Q:Matrix (Fin n) (Fin n) ℝ:=Matrix.of fun i j=>(B i.rev) j
  have H:Q*Qᵀ=1:=by
    ext i j
    have eq:(Q*Qᵀ) i j=inner ℝ (B i.rev) (B j.rev):=by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Q,Matrix.of_apply,PiLp.inner_apply,Real.inner_apply]
    rw [eq,orthonormal_iff_ite.mp B.orthonormal,Matrix.one_apply]
    simp only [Fin.rev_inj]
  have ort:Q∈Matrix.orthogonalGroup (Fin n) ℝ:=(Matrix.mem_orthogonalGroup_iff _ _).mpr H
  let k:Gn n ℝ:=⟨Q,Qᵀ,H,(Matrix.mem_orthogonalGroup_iff' _ _).mp ort⟩
  refine ⟨g*k⁻¹,k,by group,?_,ort⟩
  intro i j hij
  change (g.val*Qᵀ) i j=0
  have eq:(g.val*Qᵀ) i j=inner ℝ (B j.rev) (f i.rev):=by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Q,Matrix.of_apply,PiLp.inner_apply,
      Real.inner_apply,f,Fin.rev_rev]
    apply Finset.sum_congr rfl;intro l _
    exact mul_comm _ _
  rw [eq]
  have hij' : j < i := hij
  exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular dim f (Fin.rev_lt_rev.mpr hij')

/-- The positive part is recovered from the actual trailing row-Gram volumes. -/
def positiveTorus (g:Gn n ℝ):Fin n→ℝˣ:=fun i=>
  Units.mk0 (diagonalCoordinate g i) (diagonalCoordinate_pos g i).ne'

/-- Every real invertible matrix admits an upper-unitriangular / positive
diagonal / orthogonal factorization, with the explicitly defined diagonal
used in our actual spherical inducing vector. -/
theorem realIwasawa_exists (g:Gn n ℝ):
    ∃(u:Unitriangular n ℝ)(k:Gn n ℝ),k.val∈Matrix.orthogonalGroup (Fin n) ℝ ∧
      g=((longestUnipotentEquiv n ℝ) u).val*Gn.diag (positiveTorus g)*k:=by
  obtain ⟨b,k,eq,hb,hk⟩:=orthogonal_upper g
  have hcoord (i:Fin n):diagonalCoordinate g i=|b.val i i|:=by
    rw [eq]
    have H:diagonalCoordinate (b*k) i=diagonalCoordinate b i:=by
      simp only [diagonalCoordinate,flagVolume_right_orthogonal _ b k hk]
    rw [H,←mul_one b,diagonalCoordinate_upper b 1 hb,diagonalCoordinate_one,mul_one,mul_one]
  have hn (i:Fin n):b.val i i≠0:=fun h=>by
    have pp:=diagonalCoordinate_pos g i
    rw [hcoord,h,abs_zero] at pp;exact lt_irrefl _ pp
  let d:Fin n→ℝˣ:=fun i=>Units.mk0 (b.val i i) (hn i)
  let D:=Gn.diag d
  let a:=positiveTorus g
  let A:=Gn.diag a
  let u:Unitriangular n ℝ:={
    toMatrix:=(b*D⁻¹).val
    diag_one:=fun i=>by
      change (b.val*(Gn.diag d)⁻¹.val) i i=_
      rw [←map_inv,Gn.val_diag,Matrix.mul_diagonal]
      change (b.val i i)*(b.val i i)⁻¹=1
      exact mul_inv_cancel₀ (hn i)
    below_diag_zero:=fun {i j} h=>by
      change (b.val*(Gn.diag d)⁻¹.val) i j=_
      rw [←map_inv,Gn.val_diag,Matrix.mul_diagonal,hb h,zero_mul]}
  let S:=A⁻¹*D
  have Su:S=Gn.diag (fun i=>(a i)⁻¹*d i):=by
    change (Gn.diag a)⁻¹*Gn.diag d=_
    rw [←map_inv,←map_mul];rfl
  have so:S.val∈Matrix.orthogonalGroup (Fin n) ℝ:=by
    apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
    rw [Su,Gn.val_diag,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      change ((diagonalCoordinate g i)⁻¹*b.val i i)*((diagonalCoordinate g i)⁻¹*b.val i i)=1
      rw [hcoord]
      rcases lt_or_gt_of_ne (hn i) with neg|pos
      · rw [abs_of_neg neg];field_simp [hn i]
      · rw [abs_of_pos pos];field_simp [hn i]
    · exact (Matrix.diagonal_apply_ne _ h).trans (Matrix.one_apply_ne h).symm
  have U:((longestUnipotentEquiv n ℝ) u).val=b*D⁻¹:=Units.ext rfl
  refine ⟨u,S*k,?_,?_⟩
  · exact (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem so hk
  · calc
      g=b*k:=eq
      _=_:=by
        rw [U]
        change b*k=b*D⁻¹*A*(A⁻¹*D*k)
        group

/-- Positive upper-triangular and real orthogonal subgroups intersect in the
identity. In particular the triangular/orthogonal factorization is unique. -/
theorem positiveUpper_orthogonal_eq_one (g:Gn n ℝ)(hb:g.val.IsUpperTriangular)
    (hp:∀i,0<g.val i i)(hk:g.val∈Matrix.orthogonalGroup (Fin n) ℝ):g=1:=by
  have vf (s:Finset (Fin n)):flagVolume s g=1:=by
    have H:=flagVolume_right_orthogonal s 1 g hk
    simpa only [one_mul,flagVolume_one] using H
  have diag (i:Fin n):g.val i i=1:=by
    have up:=diagonalCoordinate_upper g 1 hb i
    rw [mul_one,diagonalCoordinate_one,mul_one,abs_of_pos (hp i)] at up
    rw [←up,diagonalCoordinate,vf,vf,div_self one_ne_zero]
  apply Units.ext
  ext i j
  by_cases h:i=j
  · subst j;exact (diag i).trans (Matrix.one_apply_eq i).symm
  · have es:(∑l,(g.val i l)^2)=1:=by
      have vv:=congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hk) i) i
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,sq] using vv
    have er:(∑l∈Finset.univ.erase i,(g.val i l)^2)=0:=by
      have p:=Finset.sum_erase_add (s:=Finset.univ) (fun l=>(g.val i l)^2) (Finset.mem_univ i)
      rw [es,diag,one_pow] at p;linarith
    have bd:=Finset.single_le_sum (f:=fun l=>(g.val i l)^2)
      (fun l (_:l∈Finset.univ.erase i)=>sq_nonneg (g.val i l))
      (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩)
    rw [er] at bd
    change g.val i j=(1:Matrix (Fin n) (Fin n) ℝ) i j
    rw [Matrix.one_apply_ne h]
    nlinarith [sq_nonneg (g.val i j)]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
