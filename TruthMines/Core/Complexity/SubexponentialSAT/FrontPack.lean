module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontLayout

/-! Complete binary front-end, rejecting incomplete triples and all
syntactic or width violations by an actual finite-register program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured
variable {S A : Type}

theorem Bounded.weaken {B C : ℕ} {M : Registers S A} (h : Bounded B M) (hle : B≤C) : Bounded C M :=
  ⟨fun r => (h.scalar r).trans hle,fun a => (h.length a).trans hle,fun a n hn => (h.cell a n hn).trans hle⟩

variable [DecidableEq S] [DecidableEq A]

theorem Exec.weaken {B C : ℕ} {p : Cmd S A} {M N : Registers S A} {t : ℕ}
    (h : Exec B p M N t) (hle : B≤C) : Exec C p M N t := by
  induction h with
  | skip M => exact .skip M
  | assign M op dst x y h => exact .assign M op dst x y (h.weaken hle)
  | const M dst n h hn => exact .const M dst n (h.weaken hle) (hn.trans hle)
  | copy M src dst hd h => exact .copy M src dst hd (h.weaken hle)
  | get M a idx dst hd h hi => exact .get M a idx dst hd (h.weaken hle) hi
  | put M a idx src hd h hi => exact .put M a idx src hd (h.weaken hle) hi
  | cons M a src h => exact .cons M a src (h.weaken hle)
  | tail M a v vs h ha => exact .tail M a v vs (h.weaken hle) ha
  | clearArray M a h => exact .clearArray M a (h.weaken hle)
  | seq _ _ ihu ihv => exact .seq ihu ihv
  | ifTrue hr _ ih => exact .ifTrue hr ih
  | ifFalse hr _ ih => exact .ifFalse hr ih
  | whileFalse hr => exact .whileFalse hr
  | whileTrue hr _ _ ihu ihv => exact .whileTrue hr ihu ihv

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured RegisterBinary Sparsification CookLevin
open BoundedLanguage.Expression LeafRegisters
open scoped Classical

attribute [local simp] Registers.scalar_set_ne
attribute [local simp] inputLength three tripleCount remainder

def packBase (n k : ℕ) : ℕ := n+k+10
def packTime (n k : ℕ) : ℕ :=
  500*(n+10)^2+140*((packBase n k+1)*packBase n k+500*(n+10)^2+3)+501*(n+k+10)*(n+1)+8
def packMemory (n k : ℕ) : ℕ := (packBase n k+1)*packBase n k+packTime n k

def preparePack (p : Stmt Scalar Buffer) : BoundedLanguage.Cmd (S p) A :=
  .seq (.const (three p) 3) (.seq (.assign .div (tripleCount p) (inputLength p) (three p))
    (.seq (.assign .mod (remainder p) (inputLength p) (three p))
      (.seq (.copy (inputLength p) (packRoles p 3) (by simp [inputLength]))
        (.copy (tripleCount p) (reverseRoles p 2) (by simp [tripleCount])))))

def preparePackState (p : Stmt Scalar Buffer) (xs : List Bool) : Registers (S p) A :=
  (((((binaryInputWithLength input (inputLength p) xs).setScalar (three p) 3).setScalar
    (tripleCount p) (xs.length/3)).setScalar (remainder p) (xs.length%3)).setScalar
    (packRoles p 3) xs.length).setScalar (reverseRoles p 2) (xs.length/3)

theorem preparePack_exec (p : Stmt Scalar Buffer) (xs : List Bool) (B : ℕ)
    (hB : xs.length+3≤B) :
    BoundedLanguage.Exec B (preparePack p) (binaryInputWithLength input (inputLength p) xs) (preparePackState p xs) 5 ∧
      BoundedLanguage.Bounded B (preparePackState p xs) := by
  let n := xs.length
  let M := binaryInputWithLength input (inputLength p) xs
  have hM : BoundedLanguage.Bounded B M := by
    refine ⟨?_,?_,?_⟩
    · intro r
      by_cases hr : r=inputLength p
      · subst r; simp [M,binaryInputWithLength]; omega
      · change ((binaryInput input xs).setScalar (inputLength p) xs.length).scalar r≤B
        rw [Registers.scalar_set_ne _ hr]
        exact Nat.zero_le _
    · intro a
      by_cases ha : a=input <;> simp [M,binaryInputWithLength,binaryInput,ha] ; omega
    · intro a m hm
      by_cases ha : a=input
      · subst a
        simp only [M,binaryInputWithLength,Registers.array_setScalar,binaryInput] at hm
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
        cases b <;> simp ; omega
      · simp [M,binaryInputWithLength,binaryInput,ha] at hm
  let M₁ := M.setScalar (three p) 3
  let M₂ := M₁.setScalar (tripleCount p) (n/3)
  let M₃ := M₂.setScalar (remainder p) (n%3)
  let M₄ := M₃.setScalar (packRoles p 3) n
  let N := M₄.setScalar (reverseRoles p 2) (n/3)
  have hb₁ := hM.setScalar (three p) 3 (by omega)
  have hb₂ := hb₁.setScalar (tripleCount p) (n/3) ((Nat.div_le_self _ _).trans (by omega))
  have hb₃ := hb₂.setScalar (remainder p) (n%3) ((Nat.mod_le _ _).trans (by omega))
  have hb₄ := hb₃.setScalar (packRoles p 3) n (by omega)
  have hb₅ := hb₄.setScalar (reverseRoles p 2) (n/3) ((Nat.div_le_self _ _).trans (by omega))
  have h₁ : BoundedLanguage.Exec B (.const (three p) 3) M M₁ 1 := .const _ _ _ hM (by omega)
  have h₂ := BoundedLanguage.Exec.assign M₁ .div (tripleCount p) (inputLength p) (three p) hb₁
  have h₃ := BoundedLanguage.Exec.assign M₂ .mod (remainder p) (inputLength p) (three p) hb₂
  have h₄ := BoundedLanguage.Exec.copy M₃ (inputLength p) (packRoles p 3) (by simp [inputLength]) hb₃
  have h₅ := BoundedLanguage.Exec.copy M₄ (tripleCount p) (reverseRoles p 2) (by simp [tripleCount]) hb₄
  have hv₂ : (Op.div.eval (M₁.scalar (inputLength p)) (M₁.scalar (three p)))=n/3 := by
    simp [M₁,M,binaryInputWithLength,inputLength,three,n,Op.eval]
  have hv₃ : (Op.mod.eval (M₂.scalar (inputLength p)) (M₂.scalar (three p)))=n%3 := by
    simp [M₂,M₁,M,binaryInputWithLength,inputLength,three,tripleCount,n,Op.eval]
  have hv₄ : M₃.scalar (inputLength p)=n := by
    simp [M₃,M₂,M₁,M,binaryInputWithLength,inputLength,three,tripleCount,remainder,n]
  have hv₅ : M₄.scalar (tripleCount p)=n/3 := by
    simp [M₄,M₃,M₂,M₁,tripleCount,remainder,n]
  rw [hv₂] at h₂
  rw [hv₃] at h₃
  rw [hv₄] at h₄
  rw [hv₅] at h₅
  exact ⟨.seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ h₅))),hb₅⟩

def parserProgram (p : Stmt Scalar Buffer) (k : ℕ) : MixedMachine.Program (S p) A :=
  .seq (.arithmetic (preparePack p)) (.ifNonzero (remainder p) (.register .skip)
    (.register (packScan (packRoles p) (reverseRoles p) (parserRoles p) parserArrays input reversed (tripleCount p) k)))

def Parsed (p : Stmt Scalar Buffer) (k : ℕ) (xs : List Bool) (N : Registers (S p) A) : Prop :=
  (N.scalar (parserRoles p 8)=0 ∧ ¬∃ φ : CNF,encodeCNFBits φ=xs ∧ ∀ c∈φ,c.length≤k) ∨
  (N.scalar (parserRoles p 8)=1 ∧ ∃ φ : CNF,encodeCNFBits φ=xs ∧
    (∀ c∈φ,c.length≤k) ∧ ParserOutput parserArrays N φ ∧
    N.scalar (parserRoles p 7)=φ.length ∧ N.scalar (parserRoles p 9)=(occurrenceRecords φ).length)

theorem parserProgram_exec (p : Stmt Scalar Buffer) (k B : ℕ) (xs : List Bool)
    (hB : packBase xs.length k≤B) :
    ∃ N t,t≤BoundedLanguage.stepCost B*5+packTime xs.length k+2 ∧
      MixedMachine.Run B (parserProgram p k) (binaryInputWithLength input (inputLength p) xs) N t ∧
      BoundedLanguage.Bounded (packMemory xs.length k) N ∧ Parsed p k xs N := by
  let b := packBase xs.length k
  let M := preparePackState p xs
  obtain ⟨hM,hMb⟩ := preparePack_exec p xs b (by unfold b packBase; omega)
  have hPrep : MixedMachine.Run B (.arithmetic (preparePack p))
      (binaryInputWithLength input (inputLength p) xs) M (BoundedLanguage.stepCost B*5) :=
    .arithmetic (hM.weaken hB)
  have hRem : M.scalar (remainder p)=xs.length%3 := by simp [M,preparePackState,remainder]
  by_cases hr : xs.length%3=0
  · obtain ⟨ts,hts⟩ := exists_triples_of_length hr
    have hLen : 3*ts.length=xs.length := by
      rw [← hts,flatMap_triple_length]
    have hDiv : xs.length/3=ts.length := by omega
    have hP (i : Fin 5) : M.array (parserArrays i)=[] := by
      simp [M,preparePackState,binaryInputWithLength,binaryInput,Ne.symm (parser_ne_input i)]
    have hRaw : M.array input=(ts.flatMap tripleBits).map Bool.toNat := by
      simp [M,preparePackState,binaryInputWithLength,binaryInput,hts]
    have hRev : M.array reversed=[] := by simp [M,preparePackState,binaryInputWithLength,binaryInput,reversed,input,frontArray]
    have hL : M.scalar (tripleCount p)=ts.length := by simp [M,preparePackState,tripleCount,remainder,hDiv]
    have hR0 : M.scalar (packRoles p 0)=0 := by simp [M,preparePackState,binaryInputWithLength,binaryInput,inputLength,three,tripleCount,remainder]
    have hR1 : M.scalar (packRoles p 1)≤7 := by simp [M,preparePackState,binaryInputWithLength,binaryInput,inputLength,three,tripleCount,remainder]
    have hR2 : M.scalar (packRoles p 2)≤1 := by simp [M,preparePackState,binaryInputWithLength,binaryInput,inputLength,three,tripleCount,remainder]
    have hR3 : M.scalar (packRoles p 3)=3*ts.length := by simp [M,preparePackState,hLen]
    have hrr0 : M.scalar (reverseRoles p 0)=0 := by simp [M,preparePackState,binaryInputWithLength,binaryInput,inputLength,three,tripleCount,remainder]
    have hrr1 : M.scalar (reverseRoles p 1)≤7 := by simp [M,preparePackState,binaryInputWithLength,binaryInput,inputLength,three,tripleCount,remainder]
    have hrr2 : M.scalar (reverseRoles p 2)=ts.length := by simp [M,preparePackState,hDiv]
    obtain ⟨N,t,ht,hN,hParsed⟩ := packScan_exec (packRoles p) (reverseRoles p) (parserRoles p) parserArrays
      input reversed (tripleCount p) k (by simp [input,reversed,frontArray]) (parser_ne_reversed 0)
      (parser_ne_input 0) (by simp) (by simp [tripleCount]) (by simp [tripleCount])
      (fun i _ => parser_ne_input i) (fun i _ => parser_ne_reversed i) ts M b xs.length hMb
      (by unfold b packBase; omega) hLen.le (by unfold b packBase; omega) hRaw hRev hP hR0 hR1 hR2 hR3 hrr0 hrr1 hrr2 hL
    have hT : t≤packTime xs.length k := by
      refine ht.trans ?_
      unfold packTime b
      have hl : ts.length≤xs.length := by omega
      gcongr
    have hNB := BoundedLanguage.RegExec.bounded_output hN hMb
    refine ⟨N,BoundedLanguage.stepCost B*5+(1+t),by omega,.seq hPrep (.ifFalse (hRem.trans hr) (.register hN)),
      hNB.weaken (by unfold packMemory b; omega),?_⟩
    simpa only [Parsed,hts] using hParsed
  · have hInvalid : ¬∃ φ : CNF,encodeCNFBits φ=xs ∧ ∀ c∈φ,c.length≤k := by
      rintro ⟨φ,hφ,_⟩
      exact hr (hφ ▸ encoded_length_mod_three φ)
    have hz : M.scalar (parserRoles p 8)=0 := by simp [M,preparePackState,binaryInputWithLength,binaryInput,inputLength,three,tripleCount,remainder]
    exact ⟨M,BoundedLanguage.stepCost B*5+2,by omega,.seq hPrep (.ifTrue (Nat.pos_of_ne_zero (hRem.symm ▸ hr)) (.register (.skip M))),
      hMb.weaken (by unfold packMemory b; nlinarith),Or.inl ⟨hz,hInvalid⟩⟩

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
