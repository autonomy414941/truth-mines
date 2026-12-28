module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontSizes
public import TruthMines.Core.Complexity.SubexponentialSAT.AtomFrames

/-! Initialize every fixed IPZ reduction register from the dimensions
already computed from the input, not from a mathematical replay oracle. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured BoundedLanguage BoundedLanguage.Expression
open LeafRegisters ReplayMachine

inductive FixedKind
  | zero | literals | base | capacity

def reductionKind : RegisterReduction.Reg→FixedKind
  | .flower i => if i=18 then .literals else if i=10 then .base else if i=26 then .capacity else .zero
  | .copy i => if i=3 then .capacity else .zero
  | .petals i => if i=18 ∨ i=41 then .literals else if i=10 ∨ i=31 then .base else
      if i=47 then .capacity else .zero
  | .heart i => if i=20 then .literals else if i=10 then .base else .zero
  | .prune i => if i=18 then .literals else if i=10 then .base else if i=26 then .capacity else .zero

def FixedKind.value (m k : ℕ) : FixedKind→ℕ
  | .zero => 0
  | .literals => m
  | .base => clauseBase m
  | .capacity => (clauseBase m)^k

theorem reductionKind_correct (m k : ℕ) (i : RegisterReduction.Reg) (v : ℕ)
    (h : RegisterReduction.fixedValue m k i=some v) : (reductionKind i).value m k=v := by
  cases i <;> simp only [RegisterReduction.fixedValue,reductionKind] at h ⊢ <;>
    split_ifs at h ⊢ <;> simp_all [FixedKind.value]

def reduceRole (p : Stmt Scalar Buffer) := RegisterReplay.reduceRoles (replayRoles (U:=ExtraReg) p)

@[simp] theorem reduceRole_apply (p : Stmt Scalar Buffer) (i : RegisterReduction.Reg) :
    reduceRole p i=.inr (.inl (.reduce i)) := rfl

def reductionAtom (p : Stmt Scalar Buffer) (i : RegisterReduction.Reg) : Atom (S p) :=
  match reductionKind i with
  | .zero => .const (reduceRole p i) 0
  | .literals => .copy (leafScalar p literalCount) (reduceRole p i) (by simp [leafScalar])
  | .base => .copy (baseReg p) (reduceRole p i) (by simp [baseReg])
  | .capacity => .copy (leafScalar p factorCount) (reduceRole p i) (by simp [leafScalar])

@[simp] theorem reductionAtom_dst (p : Stmt Scalar Buffer) (i : RegisterReduction.Reg) :
    (reductionAtom p i).dst=reduceRole p i := by
  unfold reductionAtom
  cases reductionKind i <;> rfl

theorem reductionAtom_value (p : Stmt Scalar Buffer) {a d k : ℕ} {M : Registers (S p) A}
    (h : PreparedSizes p a d k M) (i : RegisterReduction.Reg) :
    (reductionAtom p i).value M=(reductionKind i).value (2*d) k := by
  unfold reductionAtom
  cases reductionKind i
  · rfl
  · exact h.dimensions.literals
  · exact h.base
  · exact h.dimensions.factors

theorem reductionAtom_not_read (p : Stmt Scalar Buffer) (i j : RegisterReduction.Reg) :
    ¬(reductionAtom p i).Reads (reduceRole p j) := by
  unfold reductionAtom
  cases reductionKind i <;> simp [Atom.Reads,baseReg,leafScalar]

noncomputable def reductionAtoms (p : Stmt Scalar Buffer) : List (Atom (S p)) :=
  (Finset.univ : Finset RegisterReduction.Reg).toList.map (reductionAtom p)

theorem reductionAtoms_independent (p : Stmt Scalar Buffer) : Independent (reductionAtoms p) := by
  refine ⟨?_,?_⟩
  · unfold reductionAtoms
    rw [List.map_map,show Atom.dst ∘ reductionAtom p = reduceRole p from funext (reductionAtom_dst p)]
    exact (Finset.nodup_toList _).map (reduceRole p).injective
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    simpa only [reductionAtom_dst] using reductionAtom_not_read p i j

noncomputable def reductionInit (p : Stmt Scalar Buffer) : BoundedLanguage.Cmd (S p) A := atomsCmd (reductionAtoms p)

theorem reductionInit_exec (p : Stmt Scalar Buffer) (a d k B : ℕ) (M : Registers (S p) A)
    (hM : Bounded B M) (hSizes : PreparedSizes p a d k M) (hB : SizesBound a d k B) :
    ∃ N,Exec B (reductionInit p) M N ((reductionAtoms p).length+1) ∧ Bounded B N ∧
      RegisterReduction.Data (reduceRole p) N B (2*d) k ∧ N.array=M.array ∧
      ∀ x,(∀ i,reduceRole p i≠x)→N.scalar x=M.scalar x := by
  let as := reductionAtoms p
  let N := atomsState M as
  have hI := reductionAtoms_independent p
  have hv (x : Atom (S p)) (hx : x∈as) : x.value M≤B := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [reductionAtom_value p hSizes]
    cases reductionKind i
    · exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans hB.base
    · exact hB.base
    · exact hB.capacity
  obtain ⟨he,hNb⟩ := atoms_exec as M B hM (atomsGood_independent as M B hI hv)
  refine ⟨N,he,hNb,⟨fun i => hNb.scalar _,?_⟩,atomsState_array _ _,?_⟩
  · intro i v hV
    have hi : reductionAtom p i∈as := List.mem_map.mpr ⟨i,by simp,rfl⟩
    have h := atomsState_independent as M hI (reductionAtom p i) hi
    rw [reductionAtom_dst,reductionAtom_value p hSizes] at h
    exact h.trans (reductionKind_correct _ _ i v hV)
  · intro x hx
    apply atomsState_scalar
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rw [reductionAtom_dst]
    exact hx i

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
