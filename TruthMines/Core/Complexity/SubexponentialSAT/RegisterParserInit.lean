module

public import TruthMines.Core.Complexity.SubexponentialSAT.ParserOutput
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterSetup

/-! Initialize and execute the complete width-bounded token scan.
The length is read from a register and all grammar decisions are made
by the actual command, not by a mathematical CNF decoder. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterParser

open FiniteStackTM2.Structured RegisterSetup CookLevin

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 13} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (role_ne r h) _
attribute [local simp] set_ne

def initialization (r : Roles S) (len : Source S) (k : ℕ) : List (S × Source S) :=
  [(r 1,len),(r 0,.constant 0),(r 2,.constant 0),(r 3,.constant 0),(r 4,.constant 0),
   (r 5,.constant 1),(r 6,.constant 0),(r 7,.constant 0),(r 8,.constant 1),(r 9,.constant 0),
   (r 10,.constant k),(r 11,.constant 0),(r 12,.constant 0)]

def startScan (r : Roles S) (len : Source S) (k : ℕ) : RegCmd S A := writes (initialization r len k)

set_option maxHeartbeats 650000 in
theorem initialize_exec (r : Roles S) (a : Arrays A) (len : Source S) (k B : ℕ)
    (codes : List ℕ) (M : Registers S A) (hM : ∀ x,M.scalar x≤B) (hB : 1≤B) (hk : k≤B)
    (hl : len.bounded B) (hL : len.value M=codes.length)
    (hRaw : M.array (a 0)=codes) (hA : ∀ i : Fin 5,i≠0 → M.array (a i)=[]) :
    ∃ N t, t≤140*(B+3) ∧ RegExec (startScan r len k) M N t ∧
      Represents r a k codes SpanScan.initial N := by
  obtain ⟨t,ht,h₁,_⟩ := writes_exec (initialization r len k) M B hM
    (by intro p hp; simp [initialization,List.mem_cons] at hp; rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;>
      rw [hp] <;> first | exact hl | simp [Source.bounded,hB,hk])
  let N := applyWrites M (initialization r len k)
  have hN (i : Fin 5) : N.array (a i)=M.array (a i) := congrFun (applyWrites_array M (initialization r len k)) (a i)
  refine ⟨N,t,?_,h₁,?_⟩
  · simp [initialization] at ht; omega
  · have hslots (i : Fin 13) : N.scalar (r i)=
        (if i=1 then codes.length else if i=5 ∨ i=8 then 1 else if i=10 then k else 0) := by
      fin_cases i <;> simp [N,initialization,applyWrites,Source.value]
      exact hL
    constructor
    · simpa [SpanScan.initial] using hslots 0
    · simpa [SpanScan.initial] using hslots 1
    · simp [hslots]
    · simpa [SpanScan.initial] using hslots 3
    · simpa [SpanScan.initial] using hslots 4
    · simpa [SpanScan.initial] using hslots 5
    · simpa [SpanScan.initial] using hslots 6
    · simpa [SpanScan.initial] using hslots 7
    · simpa [SpanScan.initial] using hslots 8
    · simpa [SpanScan.initial] using hslots 9
    · simpa using hslots 10
    · simp [hslots]
    · simpa using hslots 12
    · exact (hN 0).trans hRaw
    · simpa [SpanScan.initial] using (hN 1).trans (hA 1 (by decide))
    · simpa [SpanScan.initial] using (hN 2).trans (hA 2 (by decide))
    · simpa [SpanScan.initial] using (hN 3).trans (hA 3 (by decide))
    · simpa [SpanScan.initial] using (hN 4).trans (hA 4 (by decide))

def scan (r : Roles S) (a : Arrays A) (len : Source S) (k : ℕ) : RegCmd S A :=
  .seq (startScan r len k) (.seq (parseLoop r a) (finishValidation r))

/-- Exact classification of all token words, including invalid codes,
unterminated clauses, noncanonical names and width violations. -/
theorem scan_exec (r : Roles S) (a : Arrays A) (len : Source S) (k B : ℕ)
    (codes : List ℕ) (hc : ∀ x∈codes,x≤7) (M : Registers S A)
    (hM : ∀ x,M.scalar x≤B) (hB : 1≤B) (hk : k≤B)
    (hl : len.bounded B) (hL : len.value M=codes.length)
    (hRaw : M.array (a 0)=codes) (hA : ∀ i : Fin 5,i≠0 → M.array (a i)=[]) :
    ∃ N t, t≤140*(B+3)+501*(codes.length+k+10)*(codes.length+1)+8 ∧
      RegExec (scan r a len k) M N t ∧
      ((N.scalar (r 8)=0 ∧ ¬∃ φ : CNF, (encodeCNF φ).map tokenCode=codes ∧ ∀ c∈φ,c.length≤k) ∨
       (N.scalar (r 8)=1 ∧ ∃ φ : CNF, (encodeCNF φ).map tokenCode=codes ∧
        (∀ c∈φ,c.length≤k) ∧ ParserOutput a N φ ∧
        N.scalar (r 7)=φ.length ∧ N.scalar (r 9)=(occurrenceRecords φ).length)) := by
  obtain ⟨P,t,ht,h₁,hP⟩ := initialize_exec r a len k B codes M hM hB hk hl hL hRaw hA
  obtain ⟨Q,u,hu,h₂,hQ⟩ := parseLoop_exec r a k codes hc SpanScan.initial P hP SpanBound.initial (by simp [SpanScan.initial])
  let s := SpanScan.initial.run k codes
  have hQ' : Represents r a k codes s Q := by simpa [s,SpanScan.initial] using hQ
  obtain ⟨N,v,hv,h₃,hvalid,harray⟩ := finishValidation_exec r a k codes s Q hQ'
  have h7 : N.scalar (r 7)=Q.scalar (r 7) := h₃.scalar_preserved _ (by
    simp [finishValidation,RegCmd.writesScalar,role_ne r (by decide : (8:Fin 13)≠7)])
  have h9 : N.scalar (r 9)=Q.scalar (r 9) := h₃.scalar_preserved _ (by
    simp [finishValidation,RegCmd.writesScalar,role_ne r (by decide : (8:Fin 13)≠9)])
  refine ⟨N,t+(u+v),?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),?_⟩
  · simp [SpanScan.initial] at hu; omega
  · cases he : s.accepts
    · left
      refine ⟨by simpa [he] using hvalid,?_⟩
      rintro ⟨φ,hφ,hw⟩
      have hv := (scan_native_initial k φ hw).1
      rw [hφ] at hv
      exact Bool.noConfusion (he.symm.trans hv)
    · right
      obtain ⟨φ,hw,hdata,hcl,hrec⟩ := parserOutput_native r a k codes Q hQ' he
      exact ⟨by simpa [he] using hvalid,φ,hdata.raw.symm.trans hQ'.raw,hw,
        hdata.congr (fun i => harray (a i)),h7.trans hcl,h9.trans hrec⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterParser
