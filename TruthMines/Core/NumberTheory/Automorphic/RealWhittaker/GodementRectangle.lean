module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementGaussian
/-! # Actual rectangular propagation kernel, including the adjacent-root exponents -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

/-- Remove the last row. Its diagonal scale is set to one, which does not
affect any of the retained entries. -/
def godementRectangle (l:Fin n→ℝ)(r:Fin (n+1)→ℝ)(x:UpperCoordinates (n+1)):
    Matrix (Fin n) (Fin (n+1)) ℝ:=
  (scaledUnipotent (Fin.snoc l 1) r x).submatrix Fin.castSucc id

/-- The earlier endpoint of a positive root never equals the final index. -/
def rootRow (p:Unitriangular.UpperIndex (n+1)):Fin n:=
  ⟨p.val.1.val,by have hi:=p.val.2.isLt;have h:p.val.1.val<p.val.2.val:=p.2;omega⟩

private def adjacentIndex (n:ℕ):Fin n ↪ Unitriangular.UpperIndex (n+1) where
  toFun i:=⟨(i.castSucc,i.succ),i.castSucc_lt_succ⟩
  inj' :=fun i j h=>Fin.ext (congrArg (fun p:Unitriangular.UpperIndex (n+1)=>p.val.1.val) h)

private theorem simple_product (l:Fin n→ℝ)(r:Fin (n+1)→ℝ):
    (∏p:Unitriangular.UpperIndex (n+1),(Real.exp
      (-Real.pi*(rootFrequency p/(l (rootRow p)*r p.val.2))^2):ℂ))=
    ∏i:Fin n,(Real.exp (-Real.pi*((l i*r i.succ)⁻¹)^2):ℂ):=by
  classical
  let f:=fun p:Unitriangular.UpperIndex (n+1)=>(Real.exp
      (-Real.pi*(rootFrequency p/(l (rootRow p)*r p.val.2))^2):ℂ)
  let E:=adjacentIndex n
  have h (i:Fin n):f (E i)=(Real.exp (-Real.pi*((l i*r i.succ)⁻¹)^2):ℂ):=by
    have s:IsSimpleRoot (E i).val.1 (E i).val.2:=rfl
    simp only [f,rootFrequency,if_pos s,one_div];rfl
  change (∏p,f p)=_
  simp_rw [←h]
  rw [←Finset.prod_map]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro p _ hno
  have hn:¬IsSimpleRoot p.val.1 p.val.2:=by
    intro hs
    have e:E (rootRow p)=p:=Subtype.ext (Prod.ext rfl (Fin.ext hs))
    exact hno (Finset.mem_map.mpr ⟨rootRow p,Finset.mem_univ _,e⟩)
  simp [f,rootFrequency,hn]

private theorem rectangle_gaussian (l:Fin n→ℝ)(r:Fin (n+1)→ℝ)(x:UpperCoordinates (n+1)):
    GodementJacquet.rectangularGaussian (godementRectangle l r x)=
      (Real.exp (Real.pi*(r (Fin.last n))^2):ℂ)*
        GodementJacquet.rectangularGaussian (scaledUnipotent (Fin.snoc l 1) r x):=by
  let A:=scaledUnipotent (Fin.snoc l 1) r x
  have row (j:Fin (n+1)):A (Fin.last n) j=if Fin.last n=j then r (Fin.last n) else 0:=by
    change (Matrix.diagonal (Fin.snoc l 1)*(rootChart (n+1) x).val.val*Matrix.diagonal r) _ _=_
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Fin.snoc_last]
    by_cases e:Fin.last n=j
    · subst j
      change 1*(Unitriangular.ofUpper x).toMatrix _ _*_=_
      simp
    · have lt:j<Fin.last n:=lt_of_le_of_ne (Fin.le_last _) (Ne.symm e)
      change 1*(Unitriangular.ofUpper x).toMatrix _ _*_=_
      simp [e,(Unitriangular.ofUpper x).below_diag_zero lt]
  have last:(∑j,A (Fin.last n) j^2)=r (Fin.last n)^2:=by
    simp_rw [row]
    simp [ite_pow]
  simp_rw [GodementJacquet.rectangularGaussian_rows]
  change (Real.exp (-Real.pi*(∑i:Fin n,∑j,A i.castSucc j^2)):ℂ)=
    (Real.exp _:ℂ)*(Real.exp (-Real.pi*(∑i:Fin (n+1),∑j,A i j^2)):ℂ)
  rw [←Complex.ofReal_mul,←Real.exp_add,Fin.sum_univ_castSucc,last]
  congr 2;ring

/-- The exact real rectangular-matrix Gaussian in the original unipotent
integral of Ishii--Miyazaki, Appendix (A.1). In the source's positive
coordinates take (l_i=1/t_i), (r_j=a_j). -/
theorem godement_rectangle_fourier (l:Fin n→ℝ)(r:Fin (n+1)→ℝ)(hl:∀i,0<l i)(hr:∀i,0<r i):
    let f:=fun x:UpperCoordinates (n+1)=>
      GodementJacquet.rectangularGaussian (godementRectangle l r x)*((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle)
    Integrable f ∧ (∫x:UpperCoordinates (n+1),f x)=
      (Real.exp (-Real.pi*∑i:Fin n,(l i*r i.castSucc)^2):ℂ)*
      (∏p:Unitriangular.UpperIndex (n+1),((l (rootRow p)*r p.val.2:ℝ):ℂ)⁻¹)*
      ∏i:Fin n,(Real.exp (-Real.pi*((l i*r i.succ)⁻¹)^2):ℂ):=by
  dsimp only
  let L:Fin (n+1)→ℝ:=Fin.snoc l 1
  let D:ℂ:=(Real.exp (Real.pi*(r (Fin.last n))^2):ℂ)
  have hL (i:Fin (n+1)):0<L i:=by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [L]
    · simpa [L] using hl j
  have H:=godement_scaled_unipotent L r hL hr
  have top (p:Unitriangular.UpperIndex (n+1)):L p.val.1=l (rootRow p):=by
    have pp:p.val.1=(rootRow p).castSucc:=rfl
    rw [pp];simp [L]
  have diag:D*(Real.exp (-Real.pi*∑i:Fin (n+1),(L i*r i)^2):ℂ)=
      (Real.exp (-Real.pi*∑i:Fin n,(l i*r i.castSucc)^2):ℂ):=by
    unfold D
    rw [←Complex.ofReal_mul,←Real.exp_add,Fin.sum_univ_castSucc]
    simp only [L,Fin.snoc_castSucc,Fin.snoc_last,one_mul]
    congr 2;ring
  simp_rw [rectangle_gaussian,mul_assoc (Real.exp (Real.pi*(r (Fin.last n))^2):ℂ)]
  constructor
  · exact H.1.const_mul D
  · rw [integral_const_mul,H.2,←mul_assoc,diag,Finset.prod_mul_distrib]
    simp_rw [top]
    rw [simple_product]
    ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
