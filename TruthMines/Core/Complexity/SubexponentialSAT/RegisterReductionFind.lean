module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReductionPhase

/-! Actual flower selection in the disjoint reduction state. All
search scratch is local to the selector, including first-hit state. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
private theorem constant_writesScalar (r x : S) (h : r≠x) (n : ℕ) :
    ¬ (setConstant r n : RegCmd S A).writesScalar x := by
  have hi : ∀ n, ¬(incMany r n : RegCmd S A).writesScalar x := by
    intro n
    induction n with
    | zero => simp [incMany,RegCmd.writesScalar]
    | succ n ih => simp [incMany,RegCmd.writesScalar,h,ih]
  simp [setConstant,RegCmd.writesScalar,h,hi n]

omit [DecidableEq S] [DecidableEq A] in
private theorem constant_writesArray (r : S) (a : A) (n : ℕ) :
    ¬ (setConstant r n : RegCmd S A).writesArray a := by
  have hi : ∀ n, ¬(incMany r n : RegCmd S A).writesArray a := by
    intro n
    induction n with
    | zero => simp [incMany,RegCmd.writesArray]
    | succ n ih => simp [incMany,RegCmd.writesArray,ih]
  simp [setConstant,RegCmd.writesArray,hi n]

omit [DecidableEq S] [DecidableEq A] in
theorem scanPair_writesScalar (r : Roles S) (a : A) (k threshold j p : ℕ) (x : S)
    (h : ∀ i, r i≠x) : ¬ (scanPair r a k threshold j p : RegCmd S A).writesScalar x := by
  have hs := step_writesScalar r a k x (fun i _ _ _ _ => h i) (h 31) (h 32) (h 33) (h 34) (h 35)
  simp [scanPair,preparePair,scanCodes,forRange,RegCmd.writesScalar,hs,constant_writesScalar,
    h 23,h 29,h 30,h 36,h 27,h 28,h 33]

omit [DecidableEq S] [DecidableEq A] in
theorem scanPair_writesArray (r : Roles S) (a : A) (k threshold j p : ℕ) (x : A) :
    ¬ (scanPair r a k threshold j p : RegCmd S A).writesArray x := by
  simp [scanPair,preparePair,scanCodes,forRange,RegCmd.writesArray,step_writesArray,constant_writesArray]

omit [DecidableEq S] [DecidableEq A] in
theorem runPairs_writesScalar (r : Roles S) (a : A) (k : ℕ) (threshold : ℕ→ℕ)
    (pairs : List (ℕ×ℕ)) (x : S) (h : ∀ i, r i≠x) :
    ¬ (runPairs r a k threshold pairs : RegCmd S A).writesScalar x := by
  induction pairs with
  | nil => simp [runPairs,RegCmd.writesScalar]
  | cons a' ps ih =>
    rcases a' with ⟨j,p⟩
    simp [runPairs,RegCmd.writesScalar,scanPair_writesScalar,h,ih]

omit [DecidableEq S] [DecidableEq A] in
theorem runPairs_writesArray (r : Roles S) (a : A) (k : ℕ) (threshold : ℕ→ℕ)
    (pairs : List (ℕ×ℕ)) (x : A) :
    ¬ (runPairs r a k threshold pairs : RegCmd S A).writesArray x := by
  induction pairs with
  | nil => simp [runPairs,RegCmd.writesArray]
  | cons a' ps ih =>
    rcases a' with ⟨j,p⟩
    simp [runPairs,RegCmd.writesArray,scanPair_writesArray,ih]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction

open FiniteStackTM2.Structured Sparsification Finset RegisterFlower

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def findFlower (r : Roles S) (a : A) (k : ℕ) (threshold : ℕ→ℕ) : RegCmd S A :=
  .seq (.clear (r (.flower 34))) (runPairs (flowerRoles r) a k threshold (pairList k))

def findCost (B m k : ℕ) : ℕ := 2*B+1+(pairCost B m k+2)*(pairList k).length+1

omit [DecidableEq S] [DecidableEq A] in
theorem findFlower_writesScalar (r : Roles S) (a : A) (k : ℕ) (threshold : ℕ→ℕ) (x : S)
    (h : ∀ i : Fin 37, r (.flower i)≠x) :
    ¬ (findFlower r a k threshold : RegCmd S A).writesScalar x := by
  have hw := runPairs_writesScalar (flowerRoles r) a k threshold (pairList k) x h
  simp [findFlower,RegCmd.writesScalar,h 34,hw]

omit [DecidableEq S] [DecidableEq A] in
theorem findFlower_writesArray (r : Roles S) (a : A) (k : ℕ) (threshold : ℕ→ℕ) (x : A) :
    ¬ (findFlower r a k threshold : RegCmd S A).writesArray x := by
  simp [findFlower,RegCmd.writesArray,runPairs_writesArray]

theorem findFlower_exec (r : Roles S) (a : A) (k B m : ℕ) (threshold : ℕ→ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i)
    (hTB : ∀ i≤k, threshold i≤B) (hkB : k≤B) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k) :
    ∃ N t, t≤findCost B m k ∧ RegExec (findFlower r a k threshold) M N t ∧ Data r N B m k ∧
      FamilyBits k F (N.array a) ∧
      ((N.scalar (r (.flower 34))=0 ∧ ¬Nonempty (Flower F threshold)) ∨
      (N.scalar (r (.flower 34))=1 ∧ EncodedChosen k F threshold
        (N.scalar (r (.flower 23))) (N.scalar (r (.flower 36))) (N.scalar (r (.flower 35))))) := by
  let P := M.setScalar (r (.flower 34)) 0
  have hP : Data r P B m k := h.setFree (.flower 34) 0 rfl (by omega)
  have h₁ := RegExec.clear M (r (.flower 34))
  obtain ⟨N,u,hu,h₂,hD,hNF,hs⟩ := find_exec (flowerRoles r) a k B m threshold F hw hpos hTB hkB
    P hF hB hmB hP.flower (by change P.scalar (r (.flower 34))=0; simp [P])
  have hh : RegExec (findFlower r a k threshold) M N ((2*M.scalar (r (.flower 34))+1)+u) :=
    RegExec.seq h₁ h₂
  have hd := h.afterPhase flowerEmb hh (fun x hx => findFlower_writesScalar r a k threshold x hx) hD.bound
    (by
      intro i v hv
      change fixedValue m k (.flower i)=some v at hv
      fin_cases i <;> simp [fixedValue] at hv
      all_goals subst v
      · exact hD.base
      · exact hD.literals
      · exact hD.capacity)
  refine ⟨N,_,?_,hh,hd,hNF,hs⟩
  have hb := h.bound (.flower 34)
  unfold findCost; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction
