module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontPack

/-! Dense names are generated on the actual register machine; the
number of generated labels is exactly the number of distinct original
variable names, not the largest binary index. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured RegisterBinary Sparsification CookLevin
open BoundedLanguage.Expression LeafRegisters
open RegisterSetup

def denseBase (n k : ℕ) : ℕ := packMemory n k+(n+8)^2
def denseTime (n k : ℕ) : ℕ :=
  2*(packMemory n k+1)*packMemory n k+1+50*(denseBase n k+3)+60*(denseBase n k+3)^2+
    901*(denseBase n k+2)^3*(n+1)
def denseMemory (n k : ℕ) : ℕ := (denseBase n k+1)*denseBase n k+denseTime n k

theorem denseDisjoint (p : Stmt Scalar Buffer) : RegisterDense.DisjointRoles (denseRoles p) (compareRoles p) :=
  fun i j => by simp

def denseCommand (p : Stmt Scalar Buffer) : RegCmd (S p) A :=
  .seq (.clearArray denseArray) (RegisterDense.densePass (denseRoles p) (compareRoles p) denseArrays
    (fillRoles p) (parserRoles p 9) (denseDisjoint p))

theorem denseCommand_preservesScalar (p : Stmt Scalar Buffer) (x : S p)
    (hr : ∀ i,denseRoles p i≠x) (hc : ∀ i,compareRoles p i≠x) (hf : ∀ i,fillRoles p i≠x) :
    ¬(denseCommand p).writesScalar x := by
  have hW := writes_writesScalar (A:=A) (RegisterDense.prepWrites (denseRoles p) (compareRoles p) (parserRoles p 9)) x
    (by
      intro q hq
      simp only [RegisterDense.prepWrites,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl
      · exact hr 1
      · exact hr 0
      · exact hr 2
      · exact hc 7)
  have hF := fillZeros_writesScalar (fillRoles p) denseArray (.scalar (parserRoles p 9)) x (hf 1) (hf 2)
  have hL := RegisterDense.denseLoop_writesScalar (denseRoles p) (compareRoles p) denseArrays (denseDisjoint p) x hr hc
  simp only [denseCommand,RegisterDense.densePass,RegisterDense.prepareDense,RegCmd.writesScalar,false_or,not_or]
  exact ⟨⟨hW,hF⟩,hL⟩

theorem encodedTokens_length_le {φ : CNF} {xs : List Bool} (h : encodeCNFBits φ=xs) :
    (encodeCNF φ).length≤xs.length := by
  rw [← h]
  change (encodeCNF φ).length≤(encodeTokens (encodeCNF φ)).length
  rw [encodeTokens_triples,flatMap_triple_length,List.length_map]
  omega

theorem denseCommand_exec (p : Stmt Scalar Buffer) (k n : ℕ) (xs : List Bool) (φ : CNF)
    (hN : xs.length=n) (hEnc : encodeCNFBits φ=xs) (M : Registers (S p) A)
    (hM : BoundedLanguage.Bounded (packMemory n k) M) (hP : ParserOutput parserArrays M φ)
    (hCount : M.scalar (parserRoles p 9)=(occurrenceRecords φ).length)
    (hClauses : M.scalar (parserRoles p 7)=φ.length) :
    ∃ (N : Registers (S p) A) (t d : ℕ) (L : Labeling φ d),t≤denseTime n k ∧ RegExec (denseCommand p) M N t ∧
      BoundedLanguage.Bounded (denseMemory n k) N ∧ d=(usedVariables φ).card ∧ d≤n ∧
      N.scalar (denseRoles p 2)=d ∧ N.scalar (parserRoles p 7)=φ.length ∧
      N.scalar (parserRoles p 9)=(occurrenceRecords φ).length ∧
      ParserOutput parserArrays N φ ∧ NativeRecords (RegisterFamilyInit.sourceArrays familyArrays) N φ d L := by
  let P := M.setArray denseArray []
  have hClear := RegExec.clearArray M denseArray
  have hPP := hP.congr (N:=P) (fun i => Registers.array_set_ne _ (Ne.symm (dense_ne_parser i)) _)
  have hCodes : (P.array (parserArrays 0)).length≤n := by
    rw [hPP.raw,List.length_map,← hN]
    exact encodedTokens_length_le hEnc
  have hCnt : (occurrenceRecords φ).length≤n := hPP.occurrences_le.trans hCodes
  let b := denseBase n k
  have hPB : BoundedLanguage.Bounded b P := (hM.setArray _ _ (by simp) (by simp)).weaken (by unfold b denseBase; omega)
  obtain ⟨Q,t,d,L,ht,hQ,hd,hQd,hQP,hRecords⟩ := RegisterDense.densePass_exec (denseRoles p) (compareRoles p) denseArrays
    (fillRoles p) (parserRoles p 9) (denseDisjoint p) (by simp) (by simp) (by simp) (by simp)
    parserArrays rfl rfl rfl (fun i => dense_ne_parser i) P b φ hPP hPB.scalar
    (by unfold b denseBase; exact (Nat.pow_le_pow_left (Nat.add_le_add_right hCodes 8) 2).trans (Nat.le_add_left _ _)) hCount (by simp [P])
  have hD : d≤n := by
    have hh := Fintype.card_le_of_surjective L.label L.onto
    change Fintype.card (Fin d)≤Fintype.card (Occurrence φ) at hh
    simpa only [Fintype.card_fin] using (show Fintype.card (Fin d)≤n from hh.trans (by simpa [Occurrence] using hCnt))
  have hQ' : RegExec (denseCommand p) M Q ((2*(encodeCells (M.array denseArray)).length+1)+t) := .seq hClear hQ
  have htD : (2*(encodeCells (M.array denseArray)).length+1)+t≤denseTime n k := by
    unfold denseTime b at *
    have h1 := hM.encoded_length denseArray
    calc
      _ ≤ 2*((packMemory n k+1)*packMemory n k)+1+
        (50*(denseBase n k+3)+60*(denseBase n k+3)^2+901*(denseBase n k+2)^3*((occurrenceRecords φ).length+1)) :=
          Nat.add_le_add (by omega) ht
      _ = (2*(packMemory n k+1)*packMemory n k+1+50*(denseBase n k+3)+60*(denseBase n k+3)^2)+
        901*(denseBase n k+2)^3*((occurrenceRecords φ).length+1) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hCnt 1)) _
  have hQB := BoundedLanguage.RegExec.bounded_output hQ hPB
  have hFrame (i : Fin 13) : Q.scalar (parserRoles p i)=M.scalar (parserRoles p i) :=
    hQ'.scalar_preserved _ (denseCommand_preservesScalar p _ (by simp) (by simp) (by simp))
  refine ⟨Q,_,d,L,htD,hQ',hQB.weaken (by unfold denseMemory b; omega),hd,hD,hQd,
    (hFrame 7).trans hClauses,(hFrame 9).trans hCount,hQP,?_⟩
  exact hRecords _ rfl rfl rfl

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
