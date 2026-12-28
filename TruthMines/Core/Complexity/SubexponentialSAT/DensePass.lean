module

public import TruthMines.Core.Complexity.SubexponentialSAT.DenseFrame
public import TruthMines.Core.Complexity.SubexponentialSAT.InputLayout
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterArraySetup

/-! Allocate the actual dense labels and execute the complete
quadratic occurrence search from the validated native records. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense

open CookLevin Sparsification FiniteStackTM2.Structured RegisterSetup

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def prepWrites (r : Roles S) (c : CompareRoles S) (count : S) : List (S × Source S) :=
  [(r 1,.scalar count),(r 0,.constant 0),(r 2,.constant 0),(c 7,.constant 0)]

def prepareDense (r : Roles S) (c : CompareRoles S) (da : Arrays A)
    (f : RegisterArrayOps.Roles S) (count : S) : RegCmd S A :=
  .seq (writes (prepWrites r c count)) (fillZeros f (da 3) (.scalar count))

def densePass (r : Roles S) (c : CompareRoles S) (da : Arrays A)
    (f : RegisterArrayOps.Roles S) (count : S) (h : DisjointRoles r c) : RegCmd S A :=
  .seq (prepareDense r c da f count) (denseLoop r c da h)

omit [DecidableEq A] in
private theorem rset_ne (r : Roles S) (M : Registers S A) {i j : Fin 11} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (role_ne r h) _
attribute [local simp] rset_ne

theorem prepareDense_exec (r : Roles S) (c : CompareRoles S) (da : Arrays A)
    (f : RegisterArrayOps.Roles S) (count : S) (h : DisjointRoles r c)
    (hfr : ∀ i j,f i≠r j) (hfc : ∀ i j,f i≠c j)
    (hcount : ∀ i : Fin 11,r i≠count) (hcc : c 7≠count)
    (a : RegisterParser.Arrays A) (ha0 : da 0=a 0) (ha1 : da 1=a 1) (ha2 : da 2=a 2)
    (hsep : ∀ i : Fin 5,da 3≠a i) (M : Registers S A) (B : ℕ) (φ : CNF)
    (hP : ParserOutput a M φ) (hM : ∀ x,M.scalar x≤B)
    (hB : ((M.array (a 0)).length+8)^2≤B)
    (hL : M.scalar count=(occurrenceRecords φ).length) (hempty : M.array (da 3)=[]) :
    ∃ N t,t≤50*(B+3)+60*(B+3)^2 ∧ RegExec (prepareDense r c da f count) M N t ∧
      Data r c da N B ∧ DensePrefix da N 0 0 ∧ ParserOutput a N φ ∧
      N.scalar (r 0)=0 ∧ N.scalar (r 1)=(occurrenceRecords φ).length ∧ N.scalar (r 2)=0 := by
  obtain ⟨t,ht,h₁,hPbound⟩ := writes_exec (prepWrites r c count) M B hM
    (by intro p hp; simp [prepWrites] at hp; rcases hp with rfl|rfl|rfl|rfl <;> simp [Source.bounded])
  let P := applyWrites M (prepWrites r c count)
  have hPa := applyWrites_array M (prepWrites r c count)
  have hcP : P.scalar count=(occurrenceRecords φ).length := by
    rw [h₁.scalar_preserved _ (writes_writesScalar _ _ (by simp [prepWrites,hcount,hcc]))]
    exact hL
  have hP0 : P.scalar (r 0)=0 := by
    simp [P,prepWrites,applyWrites,Source.value,Registers.scalar_set_ne _ (h 0 7)]
  have hP1 : P.scalar (r 1)=(occurrenceRecords φ).length := by
    simp [P,prepWrites,applyWrites,Source.value,Registers.scalar_set_ne _ (h 1 7),hL]
  have hP2 : P.scalar (r 2)=0 := by
    simp [P,prepWrites,applyWrites,Source.value,Registers.scalar_set_ne _ (h 2 7)]
  have hP7 : P.scalar (c 7)=0 := by simp [P,prepWrites,applyWrites,Source.value]
  obtain ⟨N,u,hu,h₂,hLabels,hNb⟩ := fillZeros_exec f (da 3) (.scalar count) P B hPbound
    (by simp [Source.bounded]) (by rw [hPa,hempty]; simp) (by rw [hPa,hempty]; simp)
  have hLabels' : N.array (da 3)=List.replicate (occurrenceRecords φ).length 0 := by
    simpa [Source.value,hcP] using hLabels
  have hPN : ParserOutput a N φ := hP.congr fun i =>
    (h₂.array_preserved _ (fillZeros_writesArray _ _ _ _ (hsep i))).trans (congrFun hPa _)
  have hN0 : N.scalar (r 0)=0 := (h₂.scalar_preserved _ (fillZeros_writesScalar _ _ _ _ (hfr 1 0) (hfr 2 0))).trans hP0
  have hN1 : N.scalar (r 1)=(occurrenceRecords φ).length :=
    (h₂.scalar_preserved _ (fillZeros_writesScalar _ _ _ _ (hfr 1 1) (hfr 2 1))).trans hP1
  have hN2 : N.scalar (r 2)=0 := (h₂.scalar_preserved _ (fillZeros_writesScalar _ _ _ _ (hfr 1 2) (hfr 2 2))).trans hP2
  have hN7 : N.scalar (c 7)=0 := (h₂.scalar_preserved _ (fillZeros_writesScalar _ _ _ _ (hfc 1 7) (hfc 2 7))).trans hP7
  have hlay := hPN.denseLayout da ha0 ha1 ha2 (by simp [hLabels'])
    (by intro x hx; rw [hLabels'] at hx; have := List.eq_of_mem_replicate hx; omega) B
    (by rw [hPN.raw,← hP.raw]; exact hB)
  have hprefix := densePrefix_zero da N (by simp [hLabels',ha1,hPN.starts])
  refine ⟨N,t+u,?_,RegExec.seq h₁ h₂,⟨hlay,fun i => (hNb _).trans (by omega),
    fun i => (hNb _).trans (by omega),hN7⟩,hprefix,hPN,hN0,hN1,hN2⟩
  simp [prepWrites] at ht; omega

/-- The actual dense pass realizes exactly the cardinality of the
native variable support and its labeling, without decoding a large
variable-name integer. -/
theorem densePass_exec (r : Roles S) (c : CompareRoles S) (da : Arrays A)
    (f : RegisterArrayOps.Roles S) (count : S) (h : DisjointRoles r c)
    (hfr : ∀ i j,f i≠r j) (hfc : ∀ i j,f i≠c j)
    (hcount : ∀ i : Fin 11,r i≠count) (hcc : c 7≠count)
    (a : RegisterParser.Arrays A) (ha0 : da 0=a 0) (ha1 : da 1=a 1) (ha2 : da 2=a 2)
    (hsep : ∀ i : Fin 5,da 3≠a i) (M : Registers S A) (B : ℕ) (φ : CNF)
    (hP : ParserOutput a M φ) (hM : ∀ x,M.scalar x≤B)
    (hB : ((M.array (a 0)).length+8)^2≤B)
    (hL : M.scalar count=(occurrenceRecords φ).length) (hempty : M.array (da 3)=[]) :
    ∃ (N : Registers S A) (t d : ℕ) (L : Labeling φ d), t≤50*(B+3)+60*(B+3)^2+901*(B+2)^3*((occurrenceRecords φ).length+1) ∧
      RegExec (densePass r c da f count h) M N t ∧
      d=(usedVariables φ).card ∧ N.scalar (r 2)=d ∧
      ParserOutput a N φ ∧
      (∀ (fa : RegisterOccurrenceSearch.Arrays A),fa 0=da 3 → fa 1=a 3 → fa 2=a 4 → NativeRecords fa N φ d L) := by
  obtain ⟨P,t,ht,h₁,hDat,hPref,hPP,hP0,hP1,hP2⟩ := prepareDense_exec r c da f count h hfr hfc
    hcount hcc a ha0 ha1 ha2 hsep M B φ hP hM hB hL hempty
  have hlen : (P.array (da 1)).length=(occurrenceRecords φ).length := by simp [ha1,hPP.starts]
  have hbudget : ((P.array (da 1)).length+1)*(P.array (da 1)).length≤B := by
    rw [hlen]
    have hle := hP.occurrences_le
    have hh := Nat.mul_le_mul (show (occurrenceRecords φ).length+1≤(M.array (a 0)).length+8 by omega) hle
    exact hh.trans (by nlinarith)
  obtain ⟨N,u,d,hu,h₂,hN,hpref,_,_,_,hd,_⟩ := denseLoop_exec r c da h P B 0 0
    (occurrenceRecords φ).length hDat hPref hbudget (by simp [hlen]) hP0 hP1 hP2
  have hPN : ParserOutput a N φ := hPP.congr fun i =>
    h₂.array_preserved _ (denseLoop_writesArray r c da h _ (hsep i))
  have hpref' : DensePrefix da N (occurrenceRecords φ).length d := by simpa using hpref
  let L := (hPN.nativeLayout da ha0 ha1 ha2).labeling hpref'
  have hnlen : (N.array (da 3)).length=(occurrenceRecords φ).length := by
    rw [hN.layout.labels_eq,ha1,hPN.starts,List.length_map]
  refine ⟨N,t+u,d,L,?_,RegExec.seq h₁ h₂,L.card_eq,hd,hPN,?_⟩
  · rw [show 901*(B+2)*(B+2)*(B+2)=901*(B+2)^3 by ring] at hu; omega
  · intro fa hf0 hf1 hf2
    exact hPN.nativeRecords da ha0 ha1 ha2 d hpref' hnlen fa hf0 hf1 hf2

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense
