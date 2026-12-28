module

public import TruthMines.Core.Complexity.SubexponentialSAT.InitFixed

/-! Initialize the family scan controls, sparse-mask controls and
Boolean answer. All source values were computed by earlier code. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured BoundedLanguage BoundedLanguage.Expression
open LeafRegisters ReplayMachine

attribute [local simp] Registers.scalar_set_ne
attribute [local simp] leafScalar found outerControl

def emptyAddress (p : Stmt Scalar Buffer) : S p := control p 12
def emptyMarker (p : Stmt Scalar Buffer) : S p := control p 13

def smallAtoms (p : Stmt Scalar Buffer) : List (Atom (S p)) :=
  [.const (initRoles p 0) 0,
   .copy (parserRoles p 9) (initRoles p 18) (by simp),
   .copy (leafScalar p literalCount) (initRoles p 19) (by simp),
   .copy (parserRoles p 7) (initRoles p 20) (by simp),
   .const (enumRoles p 0) 0,.const (enumRoles p 1) 0,
   .copy (rareReg p) (enumRoles p 2) (by simp [rareReg]),
   .const (enumRoles p 3) 0,.const (enumRoles p 4) 1,
   .const (found p) 0,.const (emptyAddress p) 0]

def smallInit (p : Stmt Scalar Buffer) : BoundedLanguage.Cmd (S p) A := atomsCmd (smallAtoms p)

structure SmallRegisters (p : Stmt Scalar Buffer) (d R clauses incidences : ℕ)
    (M : Registers (S p) A) : Prop where
  first : M.scalar (initRoles p 0)=0
  incidences' : M.scalar (initRoles p 18)=incidences
  literals : M.scalar (initRoles p 19)=2*d
  clauses' : M.scalar (initRoles p 20)=clauses
  enumFirst : M.scalar (enumRoles p 0)=0
  enumRemaining : M.scalar (enumRoles p 1)=0
  enumRare : M.scalar (enumRoles p 2)=R
  enumCell : M.scalar (enumRoles p 3)=0
  enumRunning : M.scalar (enumRoles p 4)=1
  answer : M.scalar (found p)=0
  address : M.scalar (emptyAddress p)=0

theorem smallInit_exec (p : Stmt Scalar Buffer) (a d k B clauses incidences : ℕ) (M : Registers (S p) A)
    (hM : Bounded B M) (hB : 1≤B) (hS : PreparedSizes p a d k M)
    (hC : M.scalar (parserRoles p 7)=clauses) (hI : M.scalar (parserRoles p 9)=incidences) :
    ∃ N,Exec B (smallInit p) M N ((smallAtoms p).length+1) ∧ Bounded B N ∧
      SmallRegisters p d (k*(2*d)/a) clauses incidences N ∧ N.array=M.array ∧
      ∀ x,(∀ i,initRoles p i≠x)→(∀ i,enumRoles p i≠x)→found p≠x→emptyAddress p≠x→N.scalar x=M.scalar x := by
  have hG : AtomsGood B M (smallAtoms p) := by
    simp [smallAtoms,AtomsGood,Atom.apply,Atom.value,Atom.dst,rareReg,emptyAddress,hB]
    exact ⟨hM.scalar _,hM.scalar _,hM.scalar _,hM.scalar _⟩
  let N := atomsState M (smallAtoms p)
  obtain ⟨hN,hNB⟩ := atoms_exec (smallAtoms p) M B hM hG
  have hL := hS.dimensions.literals
  have hR := hS.rare
  simp [literalCount,rareReg] at hL hR
  simp at hC hI
  refine ⟨N,hN,hNB,?_,atomsState_array _ _,?_⟩
  · constructor <;> simp [N,smallAtoms,atomsState,Atom.apply,Atom.value,Atom.dst,emptyAddress,rareReg,literalCount,hL,hR,hC,hI]
  · intro x hinit hen hfound haddress
    apply atomsState_scalar
    intro q hq
    simp only [smallAtoms,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hinit 0
    · exact hinit 18
    · exact hinit 19
    · exact hinit 20
    · exact hen 0
    · exact hen 1
    · exact hen 2
    · exact hen 3
    · exact hen 4
    · exact hfound
    · exact haddress

theorem PreparedSizes.reframe {p : Stmt Scalar Buffer} {a d k : ℕ} {M N : Registers (S p) A}
    (h : PreparedSizes p a d k M) (hLeaf : ∀ x,N.scalar (leafScalar p x)=M.scalar (leafScalar p x))
    (hb : N.scalar (baseReg p)=M.scalar (baseReg p))
    (hd : N.scalar (maskLength p)=M.scalar (maskLength p))
    (hr : N.scalar (rareReg p)=M.scalar (rareReg p)) : PreparedSizes p a d k N :=
  ⟨h.dimensions.reframe hLeaf,hb.trans h.base,hd.trans h.depth,hr.trans h.rare⟩

theorem reductionData_reframe {p : Stmt Scalar Buffer} {B d k : ℕ} {M N : Registers (S p) A}
    (h : RegisterReduction.Data (reduceRole p) M B (2*d) k)
    (hf : ∀ i,N.scalar (reduceRole p i)=M.scalar (reduceRole p i)) :
    RegisterReduction.Data (reduceRole p) N B (2*d) k :=
  ⟨fun i => (hf i).symm ▸ h.bound i,fun i v hv => (hf i).trans (h.fixed i v hv)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
