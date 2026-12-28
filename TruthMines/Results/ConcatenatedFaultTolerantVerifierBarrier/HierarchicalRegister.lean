module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.NoisyFrameStage

/-! Canonical spatial coordinates of a genuine concatenated Shor
subtree: every leaf comprises the actual data and witness qubit.
The nine child registers partition the parent, and the frame consists
precisely of the retained data roots of the child registers. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def treeWireCount (r : ℕ) : ℕ := 9^r*2

def treePair (r : ℕ) : Fin (9^r) × Fin 2 ≃ Fin (treeWireCount r) := finProdFinEquiv

def treeRoot (r : ℕ) : Fin (treeWireCount r) := treePair r (⟨0,by positivity⟩,0)

def treeChildLeaf (r : ℕ) (k : Fin 9) (j : Fin (9^r)) : Fin (9^(r+1)) :=
  ⟨k.1*9^r+j.1,by
    rw [Nat.pow_succ]
    have hk := k.2
    have hj := j.2
    have h := Nat.mul_le_mul_right (9^r) (show k.1+1≤9 by omega)
    nlinarith⟩

theorem treeChildLeaf_injective (r : ℕ) :
    Function.Injective (Function.uncurry (treeChildLeaf r)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hp : 0<9^r := by positivity
  have he := congrArg Fin.val h
  change a.1*9^r+i.1=b.1*9^r+j.1 at he
  have ha : (a.1*9^r+i.1)/9^r=a.1 := by
    rw [Nat.add_comm,Nat.mul_comm a.1, Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.2,zero_add]
  have hb : (b.1*9^r+j.1)/9^r=b.1 := by
    rw [Nat.add_comm,Nat.mul_comm b.1, Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt j.2,zero_add]
  have hab : a=b := Fin.ext (ha.symm.trans (congrArg (fun x => x/9^r) he) |>.trans hb)
  subst b
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel he))

/-- Insertion of an entire child data/witness subtree into the parent. -/
def treeChildEmbedding (r : ℕ) (k : Fin 9) : Fin (treeWireCount r) ↪ Fin (treeWireCount (r+1)) :=
  ⟨fun w => treePair (r+1) (treeChildLeaf r k ((treePair r).symm w).1,((treePair r).symm w).2),
    fun u v h => by
      have he := Prod.mk.inj ((treePair (r+1)).injective h)
      have h₁ := Prod.mk.inj (treeChildLeaf_injective r
        (show Function.uncurry (treeChildLeaf r) (k,((treePair r).symm u).1) =
          Function.uncurry (treeChildLeaf r) (k,((treePair r).symm v).1) from he.1))
      exact (treePair r).symm.injective (Prod.ext h₁.2 he.2)⟩

theorem treeChildEmbedding_apply (r : ℕ) (k : Fin 9) (w : Fin (treeWireCount r)) :
    treeChildEmbedding r k w =
      treePair (r+1) (treeChildLeaf r k ((treePair r).symm w).1,((treePair r).symm w).2) := rfl

theorem treeChildEmbedding_disjoint (r : ℕ) {i j : Fin 9} (h : i≠j) :
    WireDisjoint (treeChildEmbedding r i) (treeChildEmbedding r j) := by
  intro u v he
  have hh := Prod.mk.inj ((treePair (r+1)).injective he)
  have h' := treeChildLeaf_injective r
    (show Function.uncurry (treeChildLeaf r) (i,((treePair r).symm u).1) =
      Function.uncurry (treeChildLeaf r) (j,((treePair r).symm v).1) from hh.1)
  exact h (Prod.mk.inj h').1

theorem treeChildEmbedding_cover (r : ℕ) (w : Fin (treeWireCount (r+1))) :
    ∃ k : Fin 9, ∃ x, treeChildEmbedding r k x=w := by
  let ij := (treePair (r+1)).symm w
  let k : Fin 9 := ⟨ij.1.1 / 9^r,by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    calc
      ij.1.1 < 9^(r+1) := ij.1.2
      _ = 9*9^r := by rw [Nat.pow_succ,Nat.mul_comm]⟩
  let j : Fin (9^r) := ⟨ij.1.1 % 9^r,Nat.mod_lt _ (by positivity)⟩
  refine ⟨k,treePair r (j,ij.2),?_⟩
  have h : treeChildLeaf r k j=ij.1 := by
    apply Fin.ext
    change ij.1.1 / 9^r * 9^r + ij.1.1 % 9^r=ij.1.1
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  rw [treeChildEmbedding_apply]
  simp only [Equiv.symm_apply_apply,h]
  exact (treePair (r+1)).apply_symm_apply w

/-- The nine frame wires are exactly the nine child roots. -/
def treeFrameEmbedding (r : ℕ) : Fin 9 ↪ Fin (treeWireCount (r+1)) :=
  ⟨fun k => treeChildEmbedding r k (treeRoot r),
    fun i j h => by
      by_contra hn
      exact treeChildEmbedding_disjoint r hn _ _ h⟩

@[simp] theorem treeFrameEmbedding_zero (r : ℕ) :
    treeFrameEmbedding r 0=treeRoot (r+1) := by
  change treeChildEmbedding r 0 (treeRoot r)=treeRoot (r+1)
  rw [treeChildEmbedding_apply]
  unfold treeRoot
  simp only [Equiv.symm_apply_apply]
  congr 2
  apply Fin.ext
  change 0*9^r+0=0
  simp

theorem treeFrame_intersects_child_iff (r : ℕ) (a b : Fin 9) (w : Fin (treeWireCount r)) :
    treeFrameEmbedding r a=treeChildEmbedding r b w ↔ a=b ∧ w=treeRoot r := by
  constructor
  · intro h
    have h₁ : a=b := by
      by_contra hn; exact treeChildEmbedding_disjoint r hn _ _ h
    subst b
    exact ⟨rfl,((treeChildEmbedding r a).injective h).symm⟩
  · rintro ⟨rfl,rfl⟩; rfl

/-- Actual physical data/witness layout for an arbitrary subtree of a
specific branch of the implemented verifier block. -/
def physicalTreeEmbedding {L j r : ℕ} (h : j+r=L) (br : Fin (3^L)) (p : Fin (9^j)) :
    Fin (treeWireCount r) ↪ Fin (ftConcatM L) :=
  ⟨fun w =>
    let i := subtreeIndex h p ((treePair r).symm w).1
    let ci := finProdFinEquiv (br,i)
    if ((treePair r).symm w).2=0 then localConcatDataIdx L ci else localConcatWitIdx L ci,
    fun u v he => by
      dsimp only at he
      have hidx : Function.Injective (fun i : Fin (9^r) => finProdFinEquiv (br,subtreeIndex h p i)) := by
        intro i j hh
        have he' := (Prod.mk.inj (finProdFinEquiv.injective hh)).2
        have hv := congrArg Fin.val he'
        change p.1*9^r+i.1=p.1*9^r+j.1 at hv
        exact Fin.ext (by omega)
      by_cases hu : ((treePair r).symm u).2=0 <;> by_cases hv : ((treePair r).symm v).2=0
      · rw [ite_eq_left hu,ite_eq_left hv] at he
        exact (treePair r).symm.injective (Prod.ext (hidx (injective_localConcatDataIdx L he)) (hu.trans hv.symm))
      · rw [ite_eq_left hu,ite_eq_right hv] at he
        exact False.elim (localConcatDataIdx_ne_wit L _ _ he)
      · rw [ite_eq_right hu,ite_eq_left hv] at he
        exact False.elim (localConcatDataIdx_ne_wit L _ _ he.symm)
      · rw [ite_eq_right hu,ite_eq_right hv] at he
        have hu' := (fin2_eq_zero_or_one ((treePair r).symm u).2).resolve_left hu
        have hv' := (fin2_eq_zero_or_one ((treePair r).symm v).2).resolve_left hv
        exact (treePair r).symm.injective (Prod.ext (hidx (injective_localConcatWitIdx L he)) (hu'.trans hv'.symm))⟩

theorem physicalTreeEmbedding_apply {L j r : ℕ} (h : j+r=L) (br : Fin (3^L))
    (p : Fin (9^j)) (w : Fin (treeWireCount r)) :
    physicalTreeEmbedding h br p w =
      if ((treePair r).symm w).2=0 then
        localConcatDataIdx L (finProdFinEquiv (br,subtreeIndex h p ((treePair r).symm w).1))
      else localConcatWitIdx L (finProdFinEquiv (br,subtreeIndex h p ((treePair r).symm w).1)) := rfl

/-- Child and parent physical embeddings agree on every wire,
including all witness coordinates. -/
theorem physicalTreeEmbedding_child {L j r : ℕ} (h : j+(r+1)=L)
    (br : Fin (3^L)) (p : Fin (9^j)) (k : Fin 9) :
    (treeChildEmbedding r k).trans (physicalTreeEmbedding h br p) =
      physicalTreeEmbedding (show j+1+r=L by omega) br (childPrefix p k) := by
  apply Function.Embedding.ext
  intro w
  have he : subtreeIndex h p (treeChildLeaf r k ((treePair r).symm w).1) =
      subtreeIndex (show j+1+r=L by omega) (childPrefix p k) ((treePair r).symm w).1 := by
    apply Fin.ext
    change p.1*9^(r+1)+(k.1*9^r+((treePair r).symm w).1.1) =
      (9*p.1+k.1)*9^r+((treePair r).symm w).1.1
    rw [Nat.pow_succ]
    ring
  change physicalTreeEmbedding h br p (treeChildEmbedding r k w) = _
  rw [physicalTreeEmbedding_apply,treeChildEmbedding_apply,physicalTreeEmbedding_apply]
  simp only [Equiv.symm_apply_apply,he]

/-- The actual frame embedding in the original six/16-layer gate list
is exactly the child-root embedding in the spatial subtree. -/
theorem physicalTreeEmbedding_frame {L j r : ℕ} (h : j+(r+1)=L)
    (br : Fin (3^L)) (p : Fin (9^j)) :
    (treeFrameEmbedding r).trans (physicalTreeEmbedding h br p) =
      frameWireEmbedding (show j+1+r=L by omega) (br,p) := by
  apply Function.Embedding.ext
  intro k
  have he : subtreeIndex h p (treeChildLeaf r k (⟨0,by positivity⟩ : Fin (9^r))) =
      shorStrideSubIdx (show j+1+r=L by omega) p k := by
    apply Fin.ext
    change p.1*9^(r+1)+(k.1*9^r+0)=(9*p.1+k.1)*9^r
    rw [Nat.pow_succ]
    ring
  change physicalTreeEmbedding h br p (treeChildEmbedding r k (treeRoot r)) = _
  rw [physicalTreeEmbedding_apply,treeChildEmbedding_apply]
  unfold treeRoot
  simp only [Equiv.symm_apply_apply,↓reduceIte,he]
  rfl

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
