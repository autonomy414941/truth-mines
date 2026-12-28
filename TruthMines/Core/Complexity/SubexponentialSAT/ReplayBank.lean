module

public import TruthMines.Core.Complexity.SubexponentialSAT.ReplaySAT
public import TruthMines.Core.Complexity.SubexponentialSAT.EmbeddedStmt
public import TruthMines.Core.Complexity.SubexponentialSAT.MixedVisit
public import TruthMines.Core.Complexity.SubexponentialSAT.LeafRate

/-! Distinct banks for the retained start family, sparse mask carry,
IPZ replay, and the fully compiled leaf evaluator. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine

open Finset Sparsification FiniteStackTM2.Structured
open BoundedLanguage.Expression LeafRegisters
open scoped Classical

variable {U V : Type}

abbrev Outer (U : Type) := RegisterReplay.Reg ⊕ (Fin 5 ⊕ (Fin 2 ⊕ U))
abbrev OuterArray (V : Type) := Fin 3 ⊕ V
abbrev ScalarBank (p : Stmt Scalar Buffer) (U : Type) := Bank p ⊕ Outer U
abbrev ArrayBank (V : Type) := Buffer ⊕ OuterArray V

def replayRoles (p : Stmt Scalar Buffer) : RegisterReplay.Roles (ScalarBank p U) :=
  (leftEmbed _ _).trans (rightEmbed _ _)

def enumRoles (p : Stmt Scalar Buffer) : RegisterCarry.Roles (ScalarBank p U) :=
  (leftEmbed _ _).trans ((rightEmbed _ _).trans (rightEmbed _ _))

def outerControl (p : Stmt Scalar Buffer) (i : Fin 2) : ScalarBank p U :=
  .inr (.inr (.inr (.inl i)))

def maskLength (p : Stmt Scalar Buffer) : ScalarBank p U := outerControl p 0
def found (p : Stmt Scalar Buffer) : ScalarBank p U := outerControl p 1
def root : ArrayBank V := .inr (.inl 0)
def scratch : ArrayBank V := .inr (.inl 1)
def mask : ArrayBank V := .inr (.inl 2)
def current : ArrayBank V := .inl family
def leafScalar (p : Stmt Scalar Buffer) (x : Scalar) : ScalarBank p U := .inl (.inl x)

@[simp] theorem replayRoles_apply (p : Stmt Scalar Buffer) (i : RegisterReplay.Reg) :
    replayRoles (U:=U) p i=.inr (.inl i) := rfl

@[simp] theorem enumRoles_apply (p : Stmt Scalar Buffer) (i : Fin 5) :
    enumRoles (U:=U) p i=.inr (.inr (.inl i)) := rfl

@[simp] theorem leafScalar_ne_replay (p : Stmt Scalar Buffer) (x : Scalar) (i : RegisterReplay.Reg) :
    replayRoles (U:=U) p i ≠ leafScalar p x := by simp [leafScalar]

@[simp] theorem leafScalar_ne_enum (p : Stmt Scalar Buffer) (x : Scalar) (i : Fin 5) :
    enumRoles (U:=U) p i ≠ leafScalar p x := by simp [leafScalar]

@[simp] theorem replay_ne_enum (p : Stmt Scalar Buffer) (i : RegisterReplay.Reg) (j : Fin 5) :
    replayRoles (U:=U) p i ≠ enumRoles p j := by simp

@[simp] theorem enum_ne_replay (p : Stmt Scalar Buffer) (i : Fin 5) (j : RegisterReplay.Reg) :
    enumRoles (U:=U) p i ≠ replayRoles p j := by simp

@[simp] theorem replay_ne_len (p : Stmt Scalar Buffer) (i : RegisterReplay.Reg) :
    replayRoles (U:=U) p i ≠ maskLength p := by simp [maskLength,outerControl]

@[simp] theorem enum_ne_len (p : Stmt Scalar Buffer) (i : Fin 5) :
    enumRoles (U:=U) p i ≠ maskLength p := by simp [maskLength,outerControl]

@[simp] theorem replay_ne_found (p : Stmt Scalar Buffer) (i : RegisterReplay.Reg) :
    replayRoles (U:=U) p i ≠ found p := by simp [found,outerControl]

@[simp] theorem enum_ne_found (p : Stmt Scalar Buffer) (i : Fin 5) :
    enumRoles (U:=U) p i ≠ found p := by simp [found,outerControl]

@[simp] theorem mask_ne_root : (mask : ArrayBank V) ≠ root := by simp [mask,root]
@[simp] theorem mask_ne_current : (mask : ArrayBank V) ≠ current := by simp [mask,current]
@[simp] theorem mask_ne_scratch : (mask : ArrayBank V) ≠ scratch := by simp [mask,scratch]

structure Dimensions (p : Stmt Scalar Buffer) (d k : ℕ)
    (M : Registers (ScalarBank p U) (ArrayBank V)) : Prop where
  variables' : M.scalar (leafScalar p variableCount)=d
  literals : M.scalar (leafScalar p literalCount)=2*d
  factors : M.scalar (leafScalar p factorCount)=(clauseBase (2*d))^k
  span : M.scalar (leafScalar p slotCount)=(clauseBase (2*d))^k*(2*d)
  one' : M.scalar (leafScalar p one)=1

theorem Dimensions.reframe {p : Stmt Scalar Buffer} {d k : ℕ}
    {M N : Registers (ScalarBank p U) (ArrayBank V)} (h : Dimensions p d k M)
    (hf : ∀ x,N.scalar (leafScalar p x)=M.scalar (leafScalar p x)) :
    Dimensions p d k N :=
  ⟨(hf _).trans h.variables',(hf _).trans h.literals,(hf _).trans h.factors,(hf _).trans h.span,(hf _).trans h.one'⟩

theorem Dimensions.of_source {p : Stmt Scalar Buffer} {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)}
    {M : Registers (ScalarBank p U) (ArrayBank V)} (h : LeafSource (k:=k) G B (embeddedView p M)) :
    Dimensions p d k M :=
  ⟨h.variables',h.literals,h.factors,h.span,h.one'⟩

theorem Dimensions.source {p : Stmt Scalar Buffer} {d k B : ℕ} {F : ClauseFamily (Fin (2*d))}
    {M : Registers (ScalarBank p U) (ArrayBank V)} (h : Dimensions p d k M)
    (hb : BoundedLanguage.Bounded B M) (hF : FamilyBits k F (M.array current)) :
    LeafSource (k:=k) (unindexedFamily F) B (embeddedView p M) := by
  refine ⟨?_,h.variables',h.literals,h.factors,h.span,h.one',?_⟩
  · exact viewState_bounded _ (viewState_bounded _ (BoundedLanguage.arrayView_bounded _ hb))
  · simpa only [indexed_unindexed,embeddedView_array,current] using hF

structure PayloadBound (p : Stmt Scalar Buffer) (B : ℕ) (M : Registers (ScalarBank p U) (ArrayBank V)) : Prop where
  scalar : ∀ x,(∀ i,enumRoles p i≠x)→M.scalar x≤B
  length : ∀ a,mask≠a→(M.array a).length≤B
  cell : ∀ a,mask≠a→∀ n∈M.array a,n≤B

theorem PayloadBound.of_bounded {p : Stmt Scalar Buffer} {B : ℕ} {M : Registers (ScalarBank p U) (ArrayBank V)}
    (h : BoundedLanguage.Bounded B M) : PayloadBound p B M :=
  ⟨fun x _ => h.scalar x,fun a _ => h.length a,fun a _ => h.cell a⟩

theorem PayloadBound.reframe {p : Stmt Scalar Buffer} {B : ℕ} {M N : Registers (ScalarBank p U) (ArrayBank V)}
    (h : PayloadBound p B M) (hf : RegisterCarry.SamePayload (enumRoles p) mask M N) :
    PayloadBound p B N := by
  refine ⟨fun x hx => (hf.1 x hx).symm ▸ h.scalar x hx,?_,?_⟩
  · intro a ha; rw [hf.2 a ha]; exact h.length a ha
  · intro a ha n hn; rw [hf.2 a ha] at hn; exact h.cell a ha n hn

theorem PayloadBound.bounded {p : Stmt Scalar Buffer} {B D R : ℕ} {xs : List Bool}
    {M : Registers (ScalarBank p U) (ArrayBank V)} (h : PayloadBound p B M)
    (hr : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs M)
    (hD : D≤B) (hR : R≤B) (h1 : 1≤B) : BoundedLanguage.Bounded B M := by
  refine ⟨?_,?_,?_⟩
  · intro x
    by_cases he : ∃ i,enumRoles p i=x
    · obtain ⟨i,rfl⟩ := he
      fin_cases i
      · exact hr.index_bound.trans hD
      · change M.scalar (enumRoles p 1)≤B
        rw [hr.remaining_zero]; omega
      · change M.scalar (enumRoles p 2)≤B
        rw [hr.free_capacity]; exact (Nat.sub_le _ _).trans hR
      · exact hr.cell_bound.trans h1
      · change M.scalar (enumRoles p 4)≤B
        rwa [hr.running]
    · exact h.scalar x (fun i hi => he ⟨i,hi⟩)
  · intro a
    by_cases ha : mask=a
    · subst a; rw [hr.array_bits,List.length_map,hr.length_word]; exact hD
    · exact h.length _ ha
  · intro a n hn
    by_cases ha : mask=a
    · subst a; rw [hr.array_bits] at hn
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hn
      cases v <;> simp; omega
    · exact h.cell _ ha _ hn

def wordSat {a d : ℕ} {F : ClauseFamily (Fin (2*d))} (T : Tree (thresholdFor a) F) (xs : List Bool) : Prop :=
  ∃ H,treeReplay T (RegisterReplay.wordOfBits xs)=some H ∧
    ∃ x : Fin d→Bool,Covers (unindexedFamily H) (trueLiterals x)

def seenSat {a d : ℕ} {F : ClauseFamily (Fin (2*d))} (T : Tree (thresholdFor a) F) (hist : List (List Bool)) : Prop :=
  ∃ xs∈hist,wordSat T xs

theorem seenSat_cons {a d : ℕ} {F : ClauseFamily (Fin (2*d))} (T : Tree (thresholdFor a) F)
    (xs : List Bool) (hist : List (List Bool)) :
    seenSat T (xs::hist) ↔ wordSat T xs ∨ seenSat T hist := by
  simp only [seenSat,List.mem_cons]
  aesop

structure ReplayData (p : Stmt Scalar Buffer) {a d : ℕ} (k B : ℕ)
    {F : ClauseFamily (Fin (2*d))} (T : Tree (thresholdFor a) F)
    (hist : List (List Bool)) (M : Registers (ScalarBank p U) (ArrayBank V)) : Prop where
  bound : PayloadBound p B M
  dimensions : Dimensions p d k M
  reduction : RegisterReduction.Data (RegisterReplay.reduceRoles (replayRoles p)) M B (2*d) k
  control : ∀ i : Fin 5,M.scalar (replayRoles p (.control i))≤B
  original : FamilyBits k F (M.array root)
  currentBuffer : RegisterReduction.Buffer (2*d) k (M.array current)
  scratchBuffer : RegisterReduction.Buffer (2*d) k (M.array scratch)
  result : M.scalar (found p)=(if seenSat T hist then 1 else 0)

theorem ReplayData.reframe {p : Stmt Scalar Buffer} {a d k B : ℕ} {F : ClauseFamily (Fin (2*d))}
    {T : Tree (thresholdFor a) F} {hist : List (List Bool)} {M N : Registers (ScalarBank p U) (ArrayBank V)}
    (h : ReplayData p k B T hist M) (hf : RegisterCarry.SamePayload (enumRoles p) mask M N) :
    ReplayData p k B T hist N := by
  have hR (i : RegisterReduction.Reg) :
      N.scalar (RegisterReplay.reduceRoles (replayRoles p) i)=M.scalar (RegisterReplay.reduceRoles (replayRoles p) i) :=
    hf.1 _ (fun j => enum_ne_replay p j (.reduce i))
  refine ⟨h.bound.reframe hf,h.dimensions.reframe (fun x => hf.1 _ (fun i => leafScalar_ne_enum p x i)),
    ⟨fun i => (hR i).symm ▸ h.reduction.bound i,fun i v hv => (hR i).trans (h.reduction.fixed i v hv)⟩,
    fun i => (hf.1 _ (fun j => enum_ne_replay p j (.control i))).symm ▸ h.control i,
    ?_,?_,?_,(hf.1 _ (enum_ne_found p)).trans h.result⟩
  · rw [hf.2 root mask_ne_root]; exact h.original
  · rw [hf.2 current mask_ne_current]; exact h.currentBuffer
  · rw [hf.2 scratch mask_ne_scratch]; exact h.scratchBuffer

end TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine
