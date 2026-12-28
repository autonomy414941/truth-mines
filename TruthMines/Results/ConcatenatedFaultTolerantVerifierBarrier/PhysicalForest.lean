module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalStageGrouping

/-! The actual spatial forest of the block verifier. Splitting every
subtree into its nine children enumerates exactly the next physical
level, and all distinct subtrees at a given level have disjoint real
data/witness wire embeddings. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem subtreeIndex_injective {L j r : ℕ} (h : j+r=L) :
    Function.Injective (Function.uncurry (subtreeIndex h)) := by
  rintro ⟨p,i⟩ ⟨q,k⟩ he
  have hp : 0<9^r := by positivity
  have hi := congrArg Fin.val he
  change p.1*9^r+i.1=q.1*9^r+k.1 at hi
  have hpd : (p.1*9^r+i.1)/9^r=p.1 := by
    rw [Nat.add_comm,Nat.mul_comm p.1,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.2,zero_add]
  have hqd : (q.1*9^r+k.1)/9^r=q.1 := by
    rw [Nat.add_comm,Nat.mul_comm q.1,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt k.2,zero_add]
  have hh : p=q := Fin.ext (hpd.symm.trans (congrArg (fun x => x/9^r) hi) |>.trans hqd)
  subst q
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hi))

theorem physicalTreeEmbedding_disjoint {L j r : ℕ} (h : j+r=L)
    {bp cq : Fin (3^L) × Fin (9^j)} (hne : bp≠cq) :
    WireDisjoint (physicalTreeEmbedding h bp.1 bp.2) (physicalTreeEmbedding h cq.1 cq.2) := by
  intro u v he
  rw [physicalTreeEmbedding_apply,physicalTreeEmbedding_apply] at he
  have hidx : finProdFinEquiv (bp.1,subtreeIndex h bp.2 ((treePair r).symm u).1) ≠
      (finProdFinEquiv (cq.1,subtreeIndex h cq.2 ((treePair r).symm v).1) : Fin (ftConcatCodeLen L)) := by
    intro hi
    have hh := Prod.mk.inj (finProdFinEquiv.injective hi)
    have hp := subtreeIndex_injective h
      (show Function.uncurry (subtreeIndex h) (bp.2,((treePair r).symm u).1) =
        Function.uncurry (subtreeIndex h) (cq.2,((treePair r).symm v).1) from hh.2)
    exact hne (Prod.ext hh.1 (Prod.mk.inj hp).1)
  split_ifs at he with hu hv <;>
    first
    | exact hidx (injective_localConcatDataIdx L he)
    | exact hidx (injective_localConcatWitIdx L he)
    | exact localConcatDataIdx_ne_wit L _ _ he
    | exact localConcatDataIdx_ne_wit L _ _ he.symm

theorem childPrefix_injective (j : ℕ) :
    Function.Injective (Function.uncurry (childPrefix (j:=j))) := by
  rintro ⟨p,k⟩ ⟨q,i⟩ h
  have he := congrArg Fin.val h
  change 9*p.1+k.1=9*q.1+i.1 at he
  have hk := k.2
  have hi := i.2
  have hp : p.1=q.1 := by omega
  have hc : k.1=i.1 := by omega
  exact Prod.ext (Fin.ext hp) (Fin.ext hc)

theorem childPrefix_surjective (j : ℕ) :
    Function.Surjective (Function.uncurry (childPrefix (j:=j))) := by
  intro i
  have hi : i.1<9*9^j := calc
    i.1<9^(j+1) := i.2
    _=9*9^j := by rw [Nat.pow_succ,Nat.mul_comm]
  let p : Fin (9^j) := ⟨i.1/9,Nat.div_lt_of_lt_mul hi⟩
  let k : Fin 9 := ⟨i.1%9,Nat.mod_lt _ (by decide)⟩
  refine ⟨(p,k),Fin.ext ?_⟩
  change 9*(i.1/9)+i.1%9=i.1
  omega

def childForestList (L j : ℕ) : List (Fin (3^L) × Fin (9^(j+1))) :=
  (shorFrameList L j).flatMap fun bp =>
    (List.finRange 9).map fun k => (bp.1,childPrefix bp.2 k)

theorem childForestList_nodup (L j : ℕ) : (childForestList L j).Nodup := by
  unfold childForestList
  rw [List.nodup_flatMap]
  refine ⟨fun bp _ => (List.nodup_finRange 9).map ?_,?_⟩
  · intro k k' hk
    have h := childPrefix_injective j
      (show Function.uncurry (childPrefix (j:=j)) (bp.2,k) =
        Function.uncurry (childPrefix (j:=j)) (bp.2,k') from (Prod.mk.inj hk).2)
    exact (Prod.mk.inj h).2
  · refine (nodup_shorFrameList L j).imp fun {bp cq} hne w hb hc => ?_
    obtain ⟨k,_,hk⟩ := List.mem_map.1 hb
    obtain ⟨i,_,hi⟩ := List.mem_map.1 hc
    have hbb := Prod.mk.inj (hk.trans hi.symm)
    have h := childPrefix_injective j
      (show Function.uncurry (childPrefix (j:=j)) (bp.2,k) =
        Function.uncurry (childPrefix (j:=j)) (cq.2,i) from hbb.2)
    exact hne (Prod.ext hbb.1 (Prod.mk.inj h).1)

theorem childForestList_perm (L j : ℕ) :
    (childForestList L j).Perm (shorFrameList L (j+1)) := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq (childForestList_nodup L j) (nodup_shorFrameList L (j+1))
  ext w
  simp only [List.mem_toFinset]
  constructor
  · intro _; exact mem_shorFrameList _ _ w
  · intro _
    obtain ⟨⟨p,k⟩,hk⟩ := childPrefix_surjective j w.2
    apply List.mem_flatMap.2
    refine ⟨(w.1,p),mem_shorFrameList _ _ _,List.mem_map.2 ⟨k,by simp,?_⟩⟩
    exact Prod.ext rfl hk

/-- Product of a commuting family is unchanged by reordering
distinct indices. The matrices themselves need not commute globally. -/
theorem listProd_map_perm_distinct {α M : Type*} [Monoid M] (A : α→M)
    (hc : ∀ i j, i≠j → A i*A j=A j*A i)
    {xs ys : List α} (hp : xs.Perm ys) (hn : xs.Nodup) :
    (xs.map A).prod=(ys.map A).prod := by
  induction hp with
  | nil => rfl
  | @cons i xs ys hp ih =>
    simp only [List.map_cons,List.prod_cons,ih (List.nodup_cons.1 hn).2]
  | @swap i j xs =>
    have hij : i≠j := by
      intro h
      subst j
      exact (List.nodup_cons.1 hn).1 List.mem_cons_self
    simp only [List.map_cons,List.prod_cons]
    rw [←mul_assoc,hc j i hij.symm,mul_assoc]
  | @trans xs mid ys h₁ h₂ ih₁ ih₂ =>
    rw [ih₁ hn,ih₂ (h₁.nodup_iff.1 hn)]

def forestProduct {L j r : ℕ} (h : j+r=L)
    (A : Fin (3^L) × Fin (9^j) → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  wireFamilyProduct (d:=fun _ => treeWireCount r) (fun bp => physicalTreeEmbedding h bp.1 bp.2)
    A (shorFrameList L j)

theorem forestProduct_mul {L j r : ℕ} (h : j+r=L)
    (A B : Fin (3^L) × Fin (9^j) → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    forestProduct h (fun bp => A bp*B bp)=forestProduct h A*forestProduct h B :=
  wireFamilyProduct_mul _ A B (fun _ _ hne => physicalTreeEmbedding_disjoint h hne) _ (nodup_shorFrameList L j)

theorem forestProduct_one {L j r : ℕ} (h : j+r=L) :
    forestProduct h (fun _ => 1)=1 := wireFamilyProduct_one _ _

/-- Splitting every physical subtree into its child registers is
precisely the next level's physical forest product. -/
theorem forestProduct_children {L j r : ℕ} (h : j+(r+1)=L)
    (A : Fin (3^L) × Fin (9^(j+1)) → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    forestProduct h (fun bp => childOperators r (fun k => A (bp.1,childPrefix bp.2 k))) =
      forestProduct (show j+1+r=L by omega) A := by
  unfold forestProduct childOperators
  simp only [wireFamilyProduct]
  have he (bp : Fin (3^L) × Fin (9^j)) :
      wireLift (physicalTreeEmbedding h bp.1 bp.2)
        ((List.finRange 9).map fun k => wireLift (treeChildEmbedding r k) (A (bp.1,childPrefix bp.2 k))).prod =
      ((List.finRange 9).map fun k => wireLift
        (physicalTreeEmbedding (show j+1+r=L by omega) bp.1 (childPrefix bp.2 k))
        (A (bp.1,childPrefix bp.2 k))).prod := by
    have hh := wireLift_familyProduct (physicalTreeEmbedding h bp.1 bp.2)
      (treeChildEmbedding r) (fun k => A (bp.1,childPrefix bp.2 k)) (List.finRange 9)
    unfold wireFamilyProduct at hh
    rw [hh]
    simp only [physicalTreeEmbedding_child]
  simp only [he]
  have hprod : ((shorFrameList L j).map fun bp =>
        ((List.finRange 9).map fun k => wireLift
          (physicalTreeEmbedding (show j+1+r=L by omega) bp.1 (childPrefix bp.2 k))
          (A (bp.1,childPrefix bp.2 k))).prod).prod =
      ((childForestList L j).map fun bp =>
        wireLift (physicalTreeEmbedding (show j+1+r=L by omega) bp.1 bp.2) (A bp)).prod := by
    unfold childForestList
    generalize shorFrameList L j=bs
    induction bs with
    | nil => rfl
    | cons bp bs ih =>
      rw [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_map]
      rfl
  rw [hprod]
  exact listProd_map_perm_distinct _ (fun x y hne =>
    wireLift_comm_disjoint (physicalTreeEmbedding_disjoint (show j+1+r=L by omega) hne) (A x) (A y))
      (childForestList_perm L j) (childForestList_nodup L j)

/-- Parent frame is the original physical frame at the same level. -/
theorem forestProduct_frame {L j r : ℕ} (h : j+(r+1)=L)
    (A : Fin (3^L) × Fin (9^j) → Matrix (ABNOut 9) (ABNOut 9) ℂ) :
    forestProduct h (fun bp => wireLift (treeFrameEmbedding r) (A bp)) =
      frameBatch (show j+1+r=L by omega) A := by
  unfold forestProduct wireFamilyProduct frameBatch
  simp only [wireLift_nested,physicalTreeEmbedding_frame]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
