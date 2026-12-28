module

public import TruthMines.Core.Complexity.SubexponentialSAT.StraightAtoms
public import TruthMines.Core.Complexity.SubexponentialSAT.ReplayBank

/-! All input-dependent dimensions for family and sparse mask
allocation are calculated by genuine fixed code on the register file.
The workspace size bound is used only to verify the program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured RegisterBinary Sparsification BoundedLanguage
open BoundedLanguage.Expression LeafRegisters ReplayMachine

attribute [local simp] Registers.scalar_set_ne
attribute [local simp] leafScalar maskLength outerControl variableCount literalCount factorCount slotCount one

def baseReg (p : Stmt Scalar Buffer) : S p := control p 4
def rareReg (p : Stmt Scalar Buffer) : S p := control p 8

def preSizes (p : Stmt Scalar Buffer) (a k : ℕ) : List (Atom (S p)) :=
  [.copy (denseRoles p 2) (leafScalar p variableCount) (by simp),
   .assign .add (leafScalar p literalCount) (leafScalar p variableCount) (leafScalar p variableCount),
   .const (control p 3) 2,
   .assign .add (baseReg p) (leafScalar p literalCount) (control p 3),
   .const (leafScalar p factorCount) 1,.const (leafScalar p one) 1,
   .const (control p 5) k,.const (control p 6) a,.const (control p 7) (introBudget a k)]

def powerAtoms (p : Stmt Scalar Buffer) (k : ℕ) : List (Atom (S p)) :=
  List.replicate k (.assign .mul (leafScalar p factorCount) (leafScalar p factorCount) (baseReg p))

def postSizes (p : Stmt Scalar Buffer) : List (Atom (S p)) :=
  [.assign .mul (leafScalar p slotCount) (leafScalar p factorCount) (leafScalar p literalCount),
   .assign .mul (maskLength p) (control p 7) (leafScalar p literalCount),
   .assign .mul (rareReg p) (control p 5) (leafScalar p literalCount),
   .assign .div (rareReg p) (rareReg p) (control p 6)]

def sizesAtoms (p : Stmt Scalar Buffer) (a k : ℕ) : List (Atom (S p)) :=
  preSizes p a k++powerAtoms p k++postSizes p

structure SizesBound (a d k B : ℕ) : Prop where
  base : 2*d+2≤B
  capacity : (clauseBase (2*d))^k≤B
  span : (clauseBase (2*d))^k*(2*d)≤B
  depth : introBudget a k*(2*d)≤B
  rareNumerator : k*(2*d)≤B
  width : k≤B
  fixedA : a≤B
  fixedBudget : introBudget a k≤B

structure PreparedSizes (p : Stmt Scalar Buffer) (a d k : ℕ) (M : Registers (S p) A) : Prop where
  dimensions : Dimensions p d k M
  base : M.scalar (baseReg p)=clauseBase (2*d)
  depth : M.scalar (maskLength p)=introBudget a k*(2*d)
  rare : M.scalar (rareReg p)=k*(2*d)/a

theorem powerAtoms_frame (p : Stmt Scalar Buffer) (k : ℕ) (M : Registers (S p) A) (x : S p)
    (hx : x≠leafScalar p factorCount) :
    (atomsState M (powerAtoms p k)).scalar x=M.scalar x := by
  apply atomsState_scalar
  intro a ha
  have ha' : a=.assign .mul (leafScalar p factorCount) (leafScalar p factorCount) (baseReg p) := by
    simp only [powerAtoms,List.mem_replicate] at ha
    exact ha.2
  subst a
  exact Ne.symm hx

theorem powerAtoms_good (p : Stmt Scalar Buffer) (k B b v : ℕ) (M : Registers (S p) A)
    (hb : 1≤b) (hM : M.scalar (baseReg p)=b)
    (hv : M.scalar (leafScalar p factorCount)=v) (hbound : v*b^k≤B) :
    AtomsGood B M (powerAtoms p k) ∧
      (atomsState M (powerAtoms p k)).scalar (leafScalar p factorCount)=v*b^k := by
  induction k generalizing M v with
  | zero => exact ⟨trivial,by simpa [powerAtoms,atomsState] using hv⟩
  | succ k ih =>
    have hprod : v*b≤B := by
      have h := Nat.le_mul_of_pos_right (v*b) (pow_pos (by omega : 0<b) k)
      exact h.trans (by simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hbound)
    have hM' := hM
    have hv' := hv
    simp [baseReg] at hM'
    simp at hv'
    let N := M.setScalar (leafScalar p factorCount) (v*b)
    have hNbase : N.scalar (baseReg p)=b := by simp [N,baseReg,hM']
    have hNv : N.scalar (leafScalar p factorCount)=v*b := by simp [N]
    have hNbound : (v*b)*b^k≤B := by simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hbound
    obtain ⟨hG,hS⟩ := ih (v*b) N hNbase hNv hNbound
    have hStep : (Atom.assign .mul (leafScalar p factorCount) (leafScalar p factorCount) (baseReg p)).apply M=N := by
      simp [Atom.apply,Atom.dst,Atom.value,Op.eval,hv',hM,N]
    constructor
    · rw [powerAtoms,List.replicate_succ,AtomsGood,hStep]
      exact ⟨by simpa [Atom.value,Op.eval,hv',hM] using hprod,hG⟩
    · rw [powerAtoms,List.replicate_succ,atomsState,hStep]
      simpa [powerAtoms,pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hS

def sizesCommand (p : Stmt Scalar Buffer) (a k : ℕ) : BoundedLanguage.Cmd (S p) A :=
  atomsCmd (sizesAtoms p a k)

theorem sizesCommand_exec (p : Stmt Scalar Buffer) (a d k B : ℕ) (M : Registers (S p) A)
    (hM : Bounded B M) (hd : M.scalar (denseRoles p 2)=d) (hB : SizesBound a d k B) :
    ∃ N,Exec B (sizesCommand p a k) M N ((sizesAtoms p a k).length+1) ∧ Bounded B N ∧
      PreparedSizes p a d k N ∧ N.array=M.array ∧
      ∀ i : Fin 13,N.scalar (parserRoles p i)=M.scalar (parserRoles p i) := by
  have hd' := hd
  simp at hd'
  have hb0 := hB.base
  have h₀ : AtomsGood B M (preSizes p a k) := by
    simp [preSizes,AtomsGood,Atom.apply,Atom.value,Atom.dst,Op.eval,baseReg,hd',
      show d≤B by omega,show d+d≤B by omega,show 2≤B by omega,show d+d+2≤B by omega,
      show 1≤B by omega,hB.width,hB.fixedA,hB.fixedBudget]
  let P := atomsState M (preSizes p a k)
  have hPvar : P.scalar (leafScalar p variableCount)=d := by
    simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,baseReg,hd']
  have hPlit : P.scalar (leafScalar p literalCount)=2*d := by
    simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,Op.eval,baseReg,hd']
    omega
  have hPbase : P.scalar (baseReg p)=clauseBase (2*d) := by
    simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,Op.eval,baseReg,hd',clauseBase]
    omega
  have hPfac : P.scalar (leafScalar p factorCount)=1 := by
    simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,baseReg]
  have hPone : P.scalar (leafScalar p one)=1 := by
    simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,baseReg]
  have hPk : P.scalar (control p 5)=k := by simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,baseReg]
  have hPa : P.scalar (control p 6)=a := by simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,baseReg]
  have hPbudget : P.scalar (control p 7)=introBudget a k := by simp [P,preSizes,atomsState,Atom.apply,Atom.value,Atom.dst,baseReg]
  obtain ⟨hPow,hFac⟩ := powerAtoms_good p k B (clauseBase (2*d)) 1 P (by unfold clauseBase; omega)
    hPbase hPfac (by simpa using hB.capacity)
  let Q := atomsState P (powerAtoms p k)
  have hQfac : Q.scalar (leafScalar p factorCount)=(clauseBase (2*d))^k := by simpa only [Q,one_mul] using hFac
  have hQvar : Q.scalar (leafScalar p variableCount)=d := (powerAtoms_frame p k P (leafScalar p variableCount) (by simp)).trans hPvar
  have hQlit : Q.scalar (leafScalar p literalCount)=2*d := (powerAtoms_frame p k P (leafScalar p literalCount) (by simp)).trans hPlit
  have hQbase : Q.scalar (baseReg p)=clauseBase (2*d) := (powerAtoms_frame p k P (baseReg p) (by simp [baseReg])).trans hPbase
  have hQone : Q.scalar (leafScalar p one)=1 := (powerAtoms_frame p k P (leafScalar p one) (by simp)).trans hPone
  have hQk : Q.scalar (control p 5)=k := (powerAtoms_frame p k P (control p 5) (by simp)).trans hPk
  have hQa : Q.scalar (control p 6)=a := (powerAtoms_frame p k P (control p 6) (by simp)).trans hPa
  have hQbudget : Q.scalar (control p 7)=introBudget a k := (powerAtoms_frame p k P (control p 7) (by simp)).trans hPbudget
  simp [baseReg] at hQvar hQlit hQfac hQbase hQone hQk hQa hQbudget
  have hPost : AtomsGood B Q (postSizes p) := by
    simp [postSizes,AtomsGood,Atom.apply,Atom.value,Atom.dst,Op.eval,rareReg,hQfac,hQlit,hQk,hQa,hQbudget]
    exact ⟨hB.span,hB.depth,hB.rareNumerator,(Nat.div_le_self _ _).trans hB.rareNumerator⟩
  have hGood : AtomsGood B M (sizesAtoms p a k) := by
    unfold sizesAtoms
    rw [atomsGood_append,atomsGood_append,atomsState_append]
    exact ⟨⟨h₀,hPow⟩,hPost⟩
  let N := atomsState M (sizesAtoms p a k)
  have hN : N=atomsState Q (postSizes p) := by simp [N,sizesAtoms,atomsState_append,P,Q]
  obtain ⟨he,hNb⟩ := atoms_exec (sizesAtoms p a k) M B hM hGood
  refine ⟨N,he,hNb,?_,atomsState_array _ _,?_⟩
  · rw [hN]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    all_goals simp [postSizes,atomsState,Atom.apply,Atom.dst,Atom.value,Op.eval,rareReg,baseReg,
      hQvar,hQlit,hQfac,hQbase,hQone,hQk,hQa,hQbudget]
  · intro i
    apply atomsState_scalar
    intro at' hAt
    simp only [sizesAtoms,List.mem_append,preSizes,powerAtoms,List.mem_replicate,postSizes,List.mem_cons,List.not_mem_nil,or_false] at hAt
    rcases hAt with h|h
    · rcases h with h|h
      · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Atom.dst,baseReg]
      · rw [h.2]; simp [Atom.dst]
    · rcases h with rfl|rfl|rfl|rfl <;> simp [Atom.dst,rareReg]

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
