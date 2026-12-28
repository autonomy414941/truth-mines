module

public import TruthMines.Results.FixedWidthSubexponentialSAT.Statement
public import TruthMines.Core.Complexity.SubexponentialSAT.FrontRun

/-! Full native decision including malformed input, empty clauses,
all sparsifier leaves, and a one-bit output. The analytic workspace
bound is not an argument to the executable program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FixedWidthSubexponentialSAT

open TruthMines.Core.Complexity
open SubexponentialSAT SubexponentialSAT.FrontMachine SubexponentialSAT.ReplayMachine
open SubexponentialSAT.BoundedLanguage SubexponentialSAT.BoundedLanguage.Expression
open SubexponentialSAT.LeafRegisters
open FiniteStackTM2.Structured Sparsification CookLevin
open scoped Classical

def writeOutput (p : Stmt Scalar Buffer) : RegCmd (S p) A :=
  .seq (.clearArray output) (.cons output (found p))

def outputCost (B : ℕ) : ℕ := 2*(B+1)*B+10

theorem writeOutput_exec (p : Stmt Scalar Buffer) (B : ℕ) (M : Registers (S p) A)
    (b : Bool) (h : M.scalar (found p)=b.toNat) (hB : OutputBound p B M) :
    ∃ N t,t≤outputCost B ∧ RegExec (writeOutput p) M N t ∧ N.array output=[b.toNat] := by
  let P := M.setArray output []
  let N := P.setArray output [b.toNat]
  have h₁ := RegExec.clearArray M output
  have h₂ := RegExec.cons P output (found p)
  have hP : P.array output=[] := by simp [P]
  have hs : P.scalar (found p)=b.toNat := h
  rw [hP,hs] at h₂
  refine ⟨N,_,?_,.seq h₁ h₂,by simp [N]⟩
  have hLen := (encodeCells_length_le_of_all_le _ B hB.2).trans (Nat.mul_le_mul_left _ hB.1)
  have hb : P.scalar (found p)≤1 := by rw [hs]; cases b <;> decide
  unfold outputCost
  rw [Nat.mul_assoc]
  omega

noncomputable def completeProgram (p : Stmt Scalar Buffer) (a k : ℕ) : MixedMachine.Program (S p) A :=
  .seq (parserProgram p k)
    (.seq (.arithmetic (.const (found p) 0)) (.seq
      (.ifNonzero (parserRoles p 8) (validProgram p a k) (.register .skip))
      (.register (writeOutput p))))

noncomputable def completeCost (p : Stmt Scalar Buffer) (a k n B : ℕ) : ℕ :=
  BoundedLanguage.stepCost B*5+packTime n k+2+BoundedLanguage.stepCost B+
    validCost p a k n B+2+outputCost B

theorem widthSAT_iff {k : ℕ} {xs : List Bool} {φ : CNF}
    (hEnc : encodeCNFBits φ=xs) (hw : ∀ c∈φ,c.length≤k) : WidthSAT k xs ↔ φ.Satisfiable := by
  have hDec : decodeCNFBits xs=some φ := hEnc ▸ decodeCNFBits_encodeCNFBits φ
  constructor
  · rintro ⟨ψ,hψ,_,hs⟩
    have hDec' : decodeCNFBits xs=some ψ := hψ ▸ decodeCNFBits_encodeCNFBits ψ
    exact (Option.some.inj (hDec'.symm.trans hDec)) ▸ hs
  · intro h
    exact ⟨φ,hEnc,hw,h⟩

theorem variableCount_eq {k : ℕ} {xs : List Bool} {φ : CNF}
    (hEnc : encodeCNFBits φ=xs) (hw : ∀ c∈φ,c.length≤k) :
    variableCount k xs=(usedVariables φ).card := by
  have hDec : decodeCNFBits xs=some φ := hEnc ▸ decodeCNFBits_encodeCNFBits φ
  have hAll : φ.all (fun c => decide (c.length≤k))=true :=
    List.all_eq_true.mpr (fun c hc => decide_eq_true_eq.mpr (hw c hc))
  simp [variableCount,hDec,hAll]

theorem completeProgram_exec {p : Stmt Scalar Buffer} {a k q e E B : ℕ} {C ε : ℝ}
    (ha : 1<a) (hC : 0<C) (hLaw : ReplayLaw p a k q e E C ε)
    (xs : List Bool) (hCap : CapacityBounds a k q e xs.length B) :
    ∃ N t b,MixedMachine.Run B (completeProgram p a k) (binaryInputWithLength input (inputLength p) xs) N t ∧
      N.array output=[b.toNat] ∧ (b=true ↔ WidthSAT k xs) ∧
      (t:ℝ)≤(completeCost p a k xs.length B:ℝ)+C*((B:ℝ)+1)^E*Real.exp (ε*variableCount k xs) := by
  obtain ⟨M,t,ht,hM,hMB,hParsed⟩ := parserProgram_exec p k B xs hCap.packBase'
  let P := M.setScalar (found p) 0
  have hPB : Bounded (packMemory xs.length k) P := hMB.setScalar _ _ (Nat.zero_le _)
  have hP : Exec B (.const (found p) 0) M P 1 := .const _ _ _ (hMB.weaken hCap.packMemory') (Nat.zero_le _)
  have hPS (i : Fin 13) : P.scalar (parserRoles p i)=M.scalar (parserRoles p i) :=
    Registers.scalar_set_ne _ (by simp [found,outerControl]) _
  rcases hParsed with ⟨hInv,hNo⟩|⟨hValid,φ,hEnc,hw,hP₀,hCl,hCnt⟩
  · have hZero : P.scalar (found p)=false.toNat := by simp [P]
    obtain ⟨N,u,hu,hU,hOut⟩ := writeOutput_exec p B P false hZero (OutputBound.of_bounded (hPB.weaken hCap.packMemory'))
    have hNoSAT : ¬WidthSAT k xs := fun ⟨φ,hφ,hW,_⟩ => hNo ⟨φ,hφ,hW⟩
    refine ⟨N,t+(BoundedLanguage.stepCost B*1+(2+u)),false,
      .seq hM (.seq (.arithmetic hP) (.seq (.ifFalse ((hPS 8).trans hInv) (.register (.skip _))) (.register hU))),
      hOut,by simp [hNoSAT],?_⟩
    have hCost : t+(BoundedLanguage.stepCost B*1+(2+u))≤completeCost p a k xs.length B := by unfold completeCost; omega
    have hh : (↑(t+(BoundedLanguage.stepCost B*1+(2+u))):ℝ)≤completeCost p a k xs.length B := by exact_mod_cast hCost
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hP' := hP₀.congr (N:=P) (fun i => rfl)
    obtain ⟨V,u,hV,hVB,hFound,hu⟩ := validProgram_exec ha hC hLaw hCap xs φ rfl hEnc hw P hPB hP'
      ((hPS 9).trans hCnt) ((hPS 7).trans hCl)
    let b : Bool := decide φ.Satisfiable
    have hBool : V.scalar (found p)=b.toNat := by by_cases hs : φ.Satisfiable <;> simp [b,hs,hFound]
    obtain ⟨N,w,hw',hW,hOut⟩ := writeOutput_exec p B V b hBool hVB
    have hTrue : 0<P.scalar (parserRoles p 8) := by rw [hPS,hValid]; decide
    refine ⟨N,t+(BoundedLanguage.stepCost B*1+((1+u)+w)),b,
      .seq hM (.seq (.arithmetic hP) (.seq (.ifTrue hTrue hV) (.register hW))),hOut,?_,?_⟩
    · simp [b,widthSAT_iff hEnc hw]
    · rw [← variableCount_eq hEnc hw] at hu
      have ht' : (t:ℝ)≤(BoundedLanguage.stepCost B*5+packTime xs.length k+2 : ℕ) := by exact_mod_cast ht
      have hw'' : (w:ℝ)≤outputCost B := by exact_mod_cast hw'
      unfold completeCost
      push_cast at ht' hw'' ⊢
      linarith

theorem outputCost_poly : PolyBound outputCost := by unfold outputCost; poly_bound

theorem completeCost_poly (p : Stmt Scalar Buffer) (a k q e : ℕ) :
    PolyBound (fun n => completeCost p a k n (capacity a k q e n)) := by
  let f := capacity a k q e
  have hf := capacity_poly a k q e
  have hstep := stepCost_poly.comp hf
  have hvalid : PolyBound (fun n => validCost p a k n (f n)) := by
    unfold validCost
    exact (((denseTime_poly k).add ((familyPrepareCost_poly p a k).comp hf)).add
      ((familyComputeEnvelope_poly k).comp hf)).add (PolyBound.const 2)
  unfold completeCost
  exact ((((((hstep.mul (PolyBound.const 5)).add (packTime_poly k)).add (PolyBound.const 2)).add hstep).add hvalid).add
    (PolyBound.const 2)).add (outputCost_poly.comp hf)

theorem exists_complete_run (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ (p : Stmt Scalar Buffer) (a C e : ℕ),∀ xs : List Bool,
      ∃ (B : ℕ) (N : Registers (S p) A) (t : ℕ) (b : Bool),
        MixedMachine.Run B (completeProgram p a k) (binaryInputWithLength input (inputLength p) xs) N t ∧
        N.array output=[b.toNat] ∧ (b=true ↔ WidthSAT k xs) ∧
        (t:ℝ)≤(C:ℝ)*((xs.length:ℝ)+1)^e*Real.exp (ε*variableCount k xs) := by
  obtain ⟨p,a,q,e,E,C,ha,hC,hLaw⟩ := exists_replayLaw k ε hε
  let f := capacity a k q e
  let g (n : ℕ) := completeCost p a k n (f n)+(f n+1)^E+1
  have hg : PolyBound g := (((completeCost_poly p a k q e).add
    (((capacity_poly a k q e).add (PolyBound.const 1)).pow E))).add (PolyBound.const 1)
  obtain ⟨K,D,hK⟩ := hg
  let C' := ⌈(C+1)*(K:ℝ)⌉₊
  refine ⟨p,a,C',D,?_⟩
  intro xs
  let n := xs.length
  let B := f n
  obtain ⟨N,t,b,hN,hOut,hAns,ht⟩ := completeProgram_exec ha hC hLaw xs (capacity_bounds a k q e n)
  let X := Real.exp (ε*variableCount k xs)
  have hX : 1≤X := Real.one_le_exp (by positivity)
  have hf' : (completeCost p a k n B:ℝ)≤(completeCost p a k n B:ℝ)*X := by
    calc
      _ = (completeCost p a k n B:ℝ)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  have hPoly : (g n:ℝ)≤(K:ℝ)*((n:ℝ)+1)^D := by exact_mod_cast hK n
  refine ⟨B,N,t,b,hN,hOut,hAns,?_⟩
  calc
    (t:ℝ)≤(completeCost p a k n B:ℝ)+C*((B:ℝ)+1)^E*X := ht
    _ ≤ (completeCost p a k n B:ℝ)*X+C*((B:ℝ)+1)^E*X := add_le_add hf' le_rfl
    _ = ((completeCost p a k n B:ℝ)+C*((B:ℝ)+1)^E)*X := by ring
    _ ≤ (C+1)*(g n:ℝ)*X := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change _ ≤ (C+1)*((completeCost p a k n B+(B+1)^E+1 : ℕ):ℝ)
      push_cast
      nlinarith [show 0≤(C:ℝ)*(completeCost p a k n B:ℝ) by positivity,
        show 0≤((B:ℝ)+1)^E by positivity]
    _ ≤ (C+1)*((K:ℝ)*((n:ℝ)+1)^D)*X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (by positivity)) (by positivity)
    _ = ((C+1)*(K:ℝ))*((n:ℝ)+1)^D*X := by ring
    _ ≤ (C':ℝ)*((n:ℝ)+1)^D*X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) (by positivity)

end TruthMines.Results.FixedWidthSubexponentialSAT
