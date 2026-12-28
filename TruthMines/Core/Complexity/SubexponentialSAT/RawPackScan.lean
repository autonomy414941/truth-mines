module

public import TruthMines.Core.Complexity.SubexponentialSAT.RawParserBridge
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterParserInit
public import TruthMines.Core.Complexity.SubexponentialSAT.StorageBound

/-! Compose the actual raw-triple grouping, reversal and canonical
width parser. The raw-word specification is proved for every accepted
or rejected complete triple list, including invalid token codes. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open FiniteStackTM2.Structured CookLevin BoundedLanguage RegisterSetup

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
theorem RegisterTokens.packLoop_writesScalar (r : RegisterTokens.Roles S) (raw rev : A) (x : S)
    (h : ∀ i : Fin 4,r i≠x) : ¬(RegisterTokens.packLoop r raw rev).writesScalar x := by
  simp [RegisterTokens.packLoop,RegisterTokens.packStep,RegisterTokens.accumulate,
    readPop,RegCmd.writesScalar,h 1,h 2,h 3]

omit [DecidableEq S] [DecidableEq A] in
theorem RegisterTokens.packLoop_writesArray (r : RegisterTokens.Roles S) (raw rev a : A)
    (hr : raw≠a) (hv : rev≠a) : ¬(RegisterTokens.packLoop r raw rev).writesArray a := by
  simp [RegisterTokens.packLoop,RegisterTokens.packStep,RegisterTokens.accumulate,readPop,
    RegCmd.writesArray,hr,hv]

omit [DecidableEq S] [DecidableEq A] in
theorem RegisterArrayOps.reverseArray_writesScalar (r : RegisterArrayOps.Roles S) (src dst : A) (x : S)
    (h1 : r 1≠x) (h2 : r 2≠x) : ¬(RegisterArrayOps.reverseArray r src dst).writesScalar x := by
  simp [RegisterArrayOps.reverseArray,readPop,RegCmd.writesScalar,h1,h2]

omit [DecidableEq S] [DecidableEq A] in
theorem RegisterArrayOps.reverseArray_writesArray (r : RegisterArrayOps.Roles S) (src dst a : A)
    (hs : src≠a) (hd : dst≠a) : ¬(RegisterArrayOps.reverseArray r src dst).writesArray a := by
  simp [RegisterArrayOps.reverseArray,readPop,RegCmd.writesArray,hs,hd]

def packReverse (r : RegisterTokens.Roles S) (rr : RegisterArrayOps.Roles S) (raw rev codes : A) : RegCmd S A :=
  .seq (RegisterTokens.packLoop r raw rev) (RegisterArrayOps.reverseArray rr rev codes)

theorem packReverse_exec (r : RegisterTokens.Roles S) (rr : RegisterArrayOps.Roles S) (raw rev codes : A)
    (hr : raw≠rev) (hc : rev≠codes) (hd : raw≠codes) (hsep : ∀ i j,r i≠rr j)
    (ts : List (Bool×Bool×Bool)) (M : Registers S A) (D : ℕ) (hD : 3*ts.length≤D)
    (hRaw : M.array raw=(ts.flatMap tripleBits).map Bool.toNat) (hRev : M.array rev=[])
    (hCodes : M.array codes=[]) (hR0 : M.scalar (r 0)=0) (hR1 : M.scalar (r 1)≤7)
    (hR2 : M.scalar (r 2)≤1) (hR3 : M.scalar (r 3)=3*ts.length)
    (hrr0 : M.scalar (rr 0)=0) (hrr1 : M.scalar (rr 1)≤7) (hrr2 : M.scalar (rr 2)=ts.length) :
    ∃ N t,t≤500*(D+10)^2 ∧ RegExec (packReverse r rr raw rev codes) M N t ∧
      N.array codes=ts.map tripleCode := by
  obtain ⟨P,t,ht,hP,_,hPa,_⟩ := RegisterTokens.packLoop_exec r raw rev hr ts M D hD hRaw hR0 hR1 hR2 hR3
  have hPb : P.array rev=(ts.map tripleCode).reverse := by simp [hPa,hRev]
  have hs (i : Fin 3) : P.scalar (rr i)=M.scalar (rr i) :=
    hP.scalar_preserved _ (RegisterTokens.packLoop_writesScalar r raw rev _ (fun j => hsep j i))
  have hPcodes : P.array codes=[] :=
    (hP.array_preserved _ (RegisterTokens.packLoop_writesArray r raw rev codes hd hc)).trans hCodes
  have hLen : ((ts.map tripleCode).reverse).length≤D := by simp; omega
  have hVal : ∀ z∈(ts.map tripleCode).reverse,z≤7 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    exact tripleCode_le x
  obtain ⟨N,u,hu,hN,_,hNc,_⟩ := RegisterArrayOps.reverseArray_exec rr rev codes hc P
    (ts.map tripleCode).reverse D 7 hPb hLen hVal ((hs 0).trans hrr0) ((hs 1).trans_le hrr1)
    (by simpa using (hs 2).trans hrr2)
  refine ⟨N,t+u,?_,RegExec.seq hP hN,by simp [hNc,hPcodes]⟩
  simp at hu
  have hlen : ts.length+1≤D+10 := by omega
  have ht' := ht.trans (Nat.mul_le_mul_left (301*(D+10)) hlen)
  have hu' := hu.trans (Nat.mul_le_mul_left (20*8*(D+2)) hlen)
  calc
    t+u ≤ 301*(D+10)*(D+10)+20*8*(D+2)*(D+10) := Nat.add_le_add ht' hu'
    _ ≤ 500*(D+10)^2 := by nlinarith

def packScan (r : RegisterTokens.Roles S) (rr : RegisterArrayOps.Roles S)
    (q : RegisterParser.Roles S) (a : RegisterParser.Arrays A) (raw rev : A) (len : S) (k : ℕ) : RegCmd S A :=
  .seq (packReverse r rr raw rev (a 0)) (RegisterParser.scan q a (.scalar len) k)

theorem packScan_exec (r : RegisterTokens.Roles S) (rr : RegisterArrayOps.Roles S)
    (q : RegisterParser.Roles S) (a : RegisterParser.Arrays A) (raw rev : A) (len : S) (k : ℕ)
    (hr : raw≠rev) (hc : rev≠a 0) (hd : raw≠a 0) (hsep : ∀ i j,r i≠rr j)
    (hrlen : ∀ i,r i≠len) (hrrlen : ∀ i,rr i≠len)
    (har : ∀ i : Fin 5,i ≠ 0 → raw ≠ a i) (hav : ∀ i : Fin 5,i ≠ 0 → rev ≠ a i)
    (ts : List (Bool×Bool×Bool)) (M : Registers S A) (B D : ℕ) (hB : Bounded B M)
    (hk : k≤B) (hD : 3*ts.length≤D) (hPos : 1≤B)
    (hRaw : M.array raw=(ts.flatMap tripleBits).map Bool.toNat) (hRev : M.array rev=[])
    (hA : ∀ i : Fin 5,M.array (a i)=[]) (hR0 : M.scalar (r 0)=0) (hR1 : M.scalar (r 1)≤7)
    (hR2 : M.scalar (r 2)≤1) (hR3 : M.scalar (r 3)=3*ts.length)
    (hrr0 : M.scalar (rr 0)=0) (hrr1 : M.scalar (rr 1)≤7) (hrr2 : M.scalar (rr 2)=ts.length)
    (hlen : M.scalar len=ts.length) :
    ∃ N t,t≤500*(D+10)^2+
      140*((B+1)*B+500*(D+10)^2+3)+501*(ts.length+k+10)*(ts.length+1)+8 ∧
      RegExec (packScan r rr q a raw rev len k) M N t ∧
      ((N.scalar (q 8)=0 ∧ ¬∃ φ : CNF,encodeCNFBits φ=ts.flatMap tripleBits ∧ ∀ c∈φ,c.length≤k) ∨
       (N.scalar (q 8)=1 ∧ ∃ φ : CNF,encodeCNFBits φ=ts.flatMap tripleBits ∧
        (∀ c∈φ,c.length≤k) ∧ ParserOutput a N φ ∧
        N.scalar (q 7)=φ.length ∧ N.scalar (q 9)=(occurrenceRecords φ).length)) := by
  obtain ⟨P,t,ht,hP,hPc⟩ := packReverse_exec r rr raw rev (a 0) hr hc hd hsep ts M D hD hRaw hRev
    (hA 0) hR0 hR1 hR2 hR3 hrr0 hrr1 hrr2
  let C := (B+1)*B+500*(D+10)^2
  have hPB : ∀ i,P.scalar i≤C := fun i => ((BoundedLanguage.RegExec.bounded_output hP hB).scalar i).trans (by unfold C; omega)
  have hPC : P.scalar len=ts.length := (hP.scalar_preserved _ (by
    simp [packReverse,RegCmd.writesScalar,RegisterTokens.packLoop_writesScalar r raw (rev) len hrlen,
      RegisterArrayOps.reverseArray_writesScalar rr rev (a 0) len (hrrlen 1) (hrrlen 2)])).trans hlen
  have hPA (i : Fin 5) (hi : i≠0) : P.array (a i)=[] := by
    have hne : a 0≠a i := fun he => hi ((a.injective he).symm)
    exact (hP.array_preserved _ (by simp [packReverse,RegCmd.writesArray,
      RegisterTokens.packLoop_writesArray r raw rev (a i) (har i hi) (hav i hi),
      RegisterArrayOps.reverseArray_writesArray rr rev (a 0) (a i) (hav i hi) hne])).trans (hA i)
  have hVal : ∀ z∈ts.map tripleCode,z≤7 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact tripleCode_le x
  obtain ⟨N,u,hu,hN,hvalid⟩ := RegisterParser.scan_exec q a (.scalar len) k C (ts.map tripleCode) hVal P hPB
    (by unfold C; nlinarith) (by unfold C; nlinarith) (by simp [Source.bounded])
    (by simp [Source.value,hPC]) hPc hPA
  refine ⟨N,t+u,?_,RegExec.seq hP hN,?_⟩
  · simp at hu
    unfold C at hu
    omega
  · rcases hvalid with ⟨hzero,hbad⟩|⟨hone,φ,hφ,hw,hdata,hcl,hrec⟩
    · exact Or.inl ⟨hzero,fun ⟨φ,hφ,hw⟩ => hbad ⟨φ,(tokenCodes_iff_raw ts φ).2 hφ,hw⟩⟩
    · exact Or.inr ⟨hone,φ,(tokenCodes_iff_raw ts φ).1 hφ,hw,hdata,hcl,hrec⟩

end TruthMines.Core.Complexity.SubexponentialSAT
