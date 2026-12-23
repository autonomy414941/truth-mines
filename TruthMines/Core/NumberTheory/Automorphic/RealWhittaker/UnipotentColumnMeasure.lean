module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepMass
/-! # Product Lebesgue coordinates for the true long unipotent group -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def oldRoot (p:Unitriangular.UpperIndex n):Unitriangular.UpperIndex (n+1):=
  ⟨(p.val.1.castSucc,p.val.2.castSucc),p.2⟩
def newRoot (i:Fin n):Unitriangular.UpperIndex (n+1):=
  ⟨(i.castSucc,Fin.last n),i.isLt⟩

def appendRootEquiv (n:ℕ):Unitriangular.UpperIndex n ⊕ Fin n ≃ Unitriangular.UpperIndex (n+1):=
  Equiv.ofBijective (Sum.elim oldRoot newRoot) <|by
    constructor
    · intro a b eq
      have h₁:=congrArg (fun p:Unitriangular.UpperIndex (n+1)=>p.val.1.val) eq
      have h₂:=congrArg (fun p:Unitriangular.UpperIndex (n+1)=>p.val.2.val) eq
      rcases a with p|i <;> rcases b with q|j
      · apply congrArg Sum.inl
        exact Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      · exact False.elim (p.val.2.isLt.ne h₂)
      · exact False.elim (q.val.2.isLt.ne h₂.symm)
      · exact congrArg Sum.inr (Fin.ext h₁)
    · rintro ⟨⟨i,j⟩,h⟩
      by_cases hj:j.val<n
      · refine ⟨Sum.inl ⟨(⟨i.val,lt_trans h hj⟩,⟨j.val,hj⟩),h⟩,rfl⟩
      · have he:j=Fin.last n:=Fin.ext (by have h':=j.isLt;change j.val=n;omega)
        subst j
        exact ⟨Sum.inr ⟨i.val,h⟩,rfl⟩

def rawSnocEquiv (n:ℕ):(UpperCoordinates n × (Fin n→ℝ)) ≃ᵐ UpperCoordinates (n+1):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unitriangular.UpperIndex n ⊕ Fin n=>ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Unitriangular.UpperIndex (n+1)=>ℝ) (appendRootEquiv n))

theorem rawSnoc_preserves (n:ℕ):MeasurePreserving (rawSnocEquiv n) (volume.prod volume) volume:=
  (volume_measurePreserving_piCongrLeft (fun _ : Unitriangular.UpperIndex (n+1)=>ℝ)
    (appendRootEquiv n)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Unitriangular.UpperIndex n ⊕ Fin n=>ℝ))

theorem rawSnoc_apply (x:UpperCoordinates n)(w:Fin n→ℝ):
    rawSnocEquiv n (x,w)=Unitriangular.upperEquiv ((Unitriangular.ofUpper x).snoc w):=by
  funext p
  obtain ⟨q,rfl⟩:=(appendRootEquiv n).surjective p
  unfold rawSnocEquiv
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  cases q with
  | inl p =>
    change x p=(Unitriangular.ofUpper x).snoc w p.val.1.castSucc p.val.2.castSucc
    rw [Unitriangular.snoc_cast,Unitriangular.ofUpper_apply _ p.2]
  | inr i =>
    change w i=(Unitriangular.ofUpper x).snoc w i.castSucc (Fin.last n)
    rw [Unitriangular.snoc_last]

private theorem act_coordinates_measurable (n:ℕ):Measurable (fun p:UpperCoordinates n × (Fin n→ℝ)=>
    (Unitriangular.ofUpper p.1).actVec p.2):=by
  apply Measurable.of_eval;intro i
  simp only [Unitriangular.actVec_apply,Unitriangular.ofUpper,Matrix.of_apply]
  fun_prop

private theorem act_coordinates_map (x:UpperCoordinates n):
    Measure.map (fun v=>(Unitriangular.ofUpper x).actVec v) volume=volume:=by
  let u:=Unitriangular.ofUpper x
  have ht:u.toMatrix.IsUpperTriangular:=fun _ _ h=>u.below_diag_zero h
  have hd:u.toMatrix.det=1:=by rw [Matrix.det_of_isUpperTriangular ht];simp
  change Measure.map (Matrix.toLin' u.toMatrix) volume=volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd];norm_num),hd]
  simp

/-- The true last-column parametrization includes multiplication by the
previous unipotent block, and still has exactly unit Jacobian. -/
theorem measurePreserving_rankSnoc (n:ℕ):
    MeasurePreserving (fun p:UpperCoordinates n × (Fin n→ℝ)=>
      Unitriangular.upperEquiv ((Unitriangular.ofUpper p.1).snoc
        ((Unitriangular.ofUpper p.1).actVec p.2))) (volume.prod volume) volume:=by
  let g:UpperCoordinates n→(Fin n→ℝ)→(Fin n→ℝ):=fun x v=>(Unitriangular.ofUpper x).actVec v
  have hm:=MeasurePreserving.skew_product (g:=g) (MeasurePreserving.id (volume:Measure (UpperCoordinates n)))
    (act_coordinates_measurable n) (Filter.Eventually.of_forall (act_coordinates_map (n:=n)))
  have h:((rawSnocEquiv n) ∘ (fun p:UpperCoordinates n × (Fin n→ℝ)=>(p.1,g p.1 p.2)))=
      (fun p=> Unitriangular.upperEquiv ((Unitriangular.ofUpper p.1).snoc
        ((Unitriangular.ofUpper p.1).actVec p.2))):=by
    funext p
    exact rawSnoc_apply _ _
  rw [←h]
  exact (rawSnoc_preserves n).comp hm

theorem rootJacobian_append (d:Fin (n+1)→ℝˣ):
    rootJacobian d=rootJacobian (fun i:Fin n=>d i.castSucc)*
      ∏i:Fin n,(d (Fin.last n):ℝ)/(d i.castSucc:ℝ):=by
  unfold rootJacobian
  rw [←(appendRootEquiv n).prod_comp (fun p=>(d p.val.2:ℝ)/(d p.val.1:ℝ)),Fintype.prod_sum_type]
  rfl

/-- Each diagonal contributes one factor for every root in its column and
one inverse factor for every root in its row. -/
theorem rootJacobian_powers (n:ℕ)(d:Fin n→ℝˣ)(hd:∀i,0<(d i:ℝ)):
    rootJacobian d=∏i,(d i:ℝ)^((2:ℝ)*i.val+1-n):=by
  induction n with
  | zero =>
    let : IsEmpty (Unitriangular.UpperIndex 0):=⟨fun p=>Fin.elim0 p.val.1⟩
    simp [rootJacobian]
  | succ n ih =>
    rw [rootJacobian_append,ih _ (fun i=>hd i.castSucc),Finset.prod_div_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fin.prod_univ_castSucc]
    let a:Fin n→ℝ:=fun i=>d i.castSucc
    let b:ℝ:=d (Fin.last n)
    change (∏i,(a i)^((2:ℝ)*i.val+1-n))*(b^n/(∏i,a i))=
      (∏i,(a i)^((2:ℝ)*i.val+1-((n+1:ℕ):ℝ)))*b^((2:ℝ)*n+1-((n+1:ℕ):ℝ))
    push_cast
    rw [show (2:ℝ)*n+1-(n+1)=n by ring,Real.rpow_natCast]
    calc
      _=((∏i,(a i)^((2:ℝ)*i.val+1-n))/(∏i,a i))*b^n:=by ring
      _=_:=by
        rw [←Finset.prod_div_distrib]
        congr 1
        apply Finset.prod_congr rfl;intro i _
        rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add (hd i.castSucc)]
        congr 1;ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.measurePreserving_rankSnoc
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rootJacobian_powers
