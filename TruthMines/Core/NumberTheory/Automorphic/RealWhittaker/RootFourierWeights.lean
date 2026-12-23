module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankToda
/-! # Rectangular Fourier weights in actual logarithmic diagonal entries -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

private theorem rootSum_snd (f:Fin n→ℝ):
    (∑q:Unitriangular.UpperIndex n,f q.val.2)=∑j:Fin n,(j.val:ℝ)*f j:=by
  rw [←Equiv.sum_comp (rootSigmaEquiv n) (fun q:Unitriangular.UpperIndex n=>f q.val.2),Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro j _
  change (∑_:Fin j.val,f j)=(j.val:ℝ)*f j
  simp [nsmul_eq_mul]

private theorem rootSum_fst (f:Fin n→ℝ):
    (∑q:Unitriangular.UpperIndex n,f q.val.1)=∑j:Fin n,((n-1-j.val:ℕ):ℝ)*f j:=by
  rw [←Equiv.sum_comp (flipRoot n) (fun q:Unitriangular.UpperIndex n=>f q.val.1)]
  change (∑q:Unitriangular.UpperIndex n,f q.val.2.rev)=_
  rw [rootSum_snd (fun j=>f j.rev),←Equiv.sum_comp (Fin.revPerm (n:=n)) (fun j:Fin n=>(j.val:ℝ)*f j.rev)]
  apply Finset.sum_congr rfl;intro j _
  change (j.rev.val:ℝ)*f j.rev.rev=_
  rw [Fin.rev_rev]
  have i:j.rev.val=n-1-j.val:=by change n-(j.val+1)=_;omega
  rw [i]

private theorem rootRowSum (y:Fin n→ℝ):
    (∑q:Unitriangular.UpperIndex (n+1),y (rootRow q))=∑i:Fin n,((n-i.val:ℕ):ℝ)*y i:=by
  have H:=rootSum_fst (Fin.snoc (α:=fun _:Fin (n+1)=>ℝ) y 0)
  have eq (q:Unitriangular.UpperIndex (n+1)):Fin.snoc (α:=fun _:Fin (n+1)=>ℝ) y 0 q.val.1=y (rootRow q):=by
    have h:(rootRow q).castSucc=q.val.1:=Fin.ext rfl
    rw [←h,Fin.snoc_castSucc]
  simp_rw [eq] at H
  rw [H,Fin.sum_univ_castSucc]
  simp only [Nat.add_sub_cancel,Fin.val_castSucc,Fin.snoc_castSucc,Fin.snoc_last,mul_zero,add_zero]

private theorem logRect_dilation (x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    (∏q:Unitriangular.UpperIndex (n+1),((Real.exp (y (rootRow q)))⁻¹*Real.exp (x q.val.2):ℝ)⁻¹)=
      Real.exp ((∑i:Fin n,((n-i.val:ℕ):ℝ)*y i)-(∑j:Fin (n+1),(j.val:ℝ)*x j)):=by
  have eq (q:Unitriangular.UpperIndex (n+1)):
      ((Real.exp (y (rootRow q)))⁻¹*Real.exp (x q.val.2))⁻¹=Real.exp (y (rootRow q)-x q.val.2):=by
    rw [_root_.mul_inv_rev,inv_inv,Real.exp_sub,div_eq_mul_inv,mul_comm]
  simp_rw [eq]
  rw [←Real.exp_sum,Finset.sum_sub_distrib,rootRowSum,rootSum_snd]

/-- Count ordinary entries, not roots modulo the scalar torus: the terminal
coordinate on the top row still occurs with multiplicity n. -/
theorem rootRectValue_log (x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    rootRectValue (fun i=>(Real.exp (y i))⁻¹) (fun j=>Real.exp (x j))=
      (Real.exp ((∑i:Fin n,((n-i.val:ℕ):ℝ)*y i)-(∑j:Fin (n+1),(j.val:ℝ)*x j)):ℂ)*
      (Real.exp (-Real.pi*rankEnergy x y):ℂ):=by
  have edge (a b:ℝ):((Real.exp b)⁻¹*Real.exp a)^2=logEdge a b:=by
    rw [mul_comm,←div_eq_mul_inv,←Real.exp_sub,←Real.exp_nat_mul]
    rfl
  have edge' (a b:ℝ):(((Real.exp b)⁻¹*Real.exp a)⁻¹)^2=logEdge b a:=by
    rw [_root_.mul_inv_rev,inv_inv,edge]
  have gamma (q:Unitriangular.UpperIndex (n+1)):
      ((((Real.exp (y (rootRow q)))⁻¹*Real.exp (x q.val.2):ℝ):ℂ))⁻¹=
        ((((Real.exp (y (rootRow q)))⁻¹*Real.exp (x q.val.2):ℝ)⁻¹:ℝ):ℂ):=by rw [Complex.ofReal_inv]
  unfold rootRectValue
  simp_rw [edge,edge',gamma]
  rw [←Complex.ofReal_prod,logRect_dilation,←Complex.ofReal_prod,←Real.exp_sum,←Finset.mul_sum]
  unfold rankEnergy
  rw [mul_add,Real.exp_add,Complex.ofReal_mul]
  ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rootRectValue_log
