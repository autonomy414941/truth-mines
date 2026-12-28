module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPruneLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalScan

/-! Resettable whole-family operations, using the actual fixed
capacity and immutable source bitset. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 31} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def query (r : Roles S) (src dst : A) (k : ℕ) : RegCmd S A :=
  .seq (.clear (r 27)) (.seq (.copy (r 26) (r 28) (ne r (by decide))) (scan r src dst k))

def queryCost (B m k : ℕ) : ℕ := 20*(B+3)+(stepCost B m k+3)*B+1

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesScalar (r : Roles S) (src dst : A) (k : ℕ) (x : S)
    (h : ∀ i : Fin 31, r i≠x) :
    ¬ (query r src dst k : RegCmd S A).writesScalar x := by
  have hs := step_writesScalar r src dst k x (fun i _ _ _ _ => h i) (h 29) (h 30)
  simp [query,scan,forRange,RegCmd.writesScalar,hs,h 27,h 28]

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesArray (r : Roles S) (src dst : A) (k : ℕ) (x : A) (hx : dst≠x) :
    ¬ (query r src dst k : RegCmd S A).writesArray x := by
  simp [query,scan,forRange,RegCmd.writesArray,step_writesArray,hx]

theorem query_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k (prune F) 0 (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k) :
    ∃ N t, t≤queryCost B m k ∧ RegExec (query r src dst k) M N t ∧
      Data r N B m k ∧ FamilyBits k F (N.array src) ∧ FamilyBits k (prune F) (N.array dst) := by
  let P := (M.setScalar (r 27) 0).setScalar (r 28) (M.scalar (r 26))
  let t := (2*M.scalar (r 27)+1)+((2*M.scalar (r 28)+1)+(5*M.scalar (r 26)+2))
  have h₁ := RegExec.clear M (r 27)
  have h₂ : RegExec (.copy (r 26) (r 28) (ne r (by decide))) (M.setScalar (r 27) 0) P
      ((2*M.scalar (r 28)+1)+(5*M.scalar (r 26)+2)) := by
    simpa [P] using RegExec.copy (M.setScalar (r 27) 0) (r 26) (r 28) (ne r (by decide))
  have hP : Data r P B m k := by
    constructor
    · intro i
      by_cases h27 : i=27
      · subst i; simp [P]
      by_cases h28 : i=28
      · subst i; simpa [P] using h.bound 26
      simpa [P,h27,h28] using h.bound i
    · simp [P,h.literals]
    · simp [P,h.base]
    · simp [P,h.targetCard]
    · simp [P,h.capacity]
  obtain ⟨N,u,hu,h₃,hN,hNF,hND⟩ := scan_exec r src dst hne k B m F hw P hF hD hB hmB hP
    (by simp [P]) (by simp [P,h.capacity])
  have hh : RegExec (query r src dst k) M N (t+u) := by
    simpa [query,t,Nat.add_assoc] using RegExec.seq h₁ (RegExec.seq h₂ h₃)
  refine ⟨N,t+u,?_,hh,hN,hNF,hND⟩
  have h27 := h.bound 27; have h28 := h.bound 28; have h26 := h.bound 26
  have ht : t≤20*(B+3) := by dsimp [t]; omega
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _)
  unfold queryCost; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 48} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def query (r : Roles S) (src dst : A) (k : ℕ) : RegCmd S A :=
  .seq (.clear (r 19)) (.seq (.copy (r 47) (r 43) (ne r (by decide))) (scan r src dst k))

def queryCost (B m k : ℕ) : ℕ := 20*(B+3)+(stepCost B m k+3)*B+1

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesScalar (r : Roles S) (src dst : A) (k : ℕ) (x : S)
    (h : ∀ i : Fin 48, r i≠x) :
    ¬ (query r src dst k : RegCmd S A).writesScalar x := by
  have hs := step_writesScalar r src dst k x (fun i _ _ _ => h i)
    (fun i _ _ _ => h i) (h 20) (h 42) (h 45) (h 46)
  simp [query,scan,forRange,RegCmd.writesScalar,hs,h 19,h 43]

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesArray (r : Roles S) (src dst : A) (k : ℕ) (x : A) (hx : dst≠x) :
    ¬ (query r src dst k : RegCmd S A).writesArray x := by
  simp [query,scan,forRange,RegCmd.writesArray,step_writesArray,hx]

theorem query_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m j z : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : FamilyBits k F (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k j z) :
    ∃ N t, t≤queryCost B m k ∧ RegExec (query r src dst k) M N t ∧ Data r N B m k j z ∧
      FamilyBits k F (N.array src) ∧ FamilyBits k (addedPrefix k F j z ((clauseBase m)^k)) (N.array dst) := by
  let P := (M.setScalar (r 19) 0).setScalar (r 43) (M.scalar (r 47))
  let t := (2*M.scalar (r 19)+1)+((2*M.scalar (r 43)+1)+(5*M.scalar (r 47)+2))
  have h₁ := RegExec.clear M (r 19)
  have h₂ : RegExec (.copy (r 47) (r 43) (ne r (by decide))) (M.setScalar (r 19) 0) P
      ((2*M.scalar (r 43)+1)+(5*M.scalar (r 47)+2)) := by
    simpa [P] using RegExec.copy (M.setScalar (r 19) 0) (r 47) (r 43) (ne r (by decide))
  have hP : Data r P B m k j z := by
    constructor
    · intro i
      by_cases h19 : i=19
      · subst i; simp [P]
      by_cases h43 : i=43
      · subst i; simpa [P] using h.bound 47
      simpa [P,h19,h43] using h.bound i
    · simp [P,h.compareLiterals]
    · simp [P,h.compareBase]
    · simp [P,h.addLiterals]
    · simp [P,h.addBase]
    · simp [P,h.heart]
    · simp [P,h.clauseSize]
    · simp [P,h.scratch]
    · simp [P,h.capacity]
  obtain ⟨N,u,hu,h₃,hN,hNF,hND⟩ := scan_exec r src dst hne k B m j z F hw P hF hD hB hmB hP
    (by simp [P]) (by simp [P,h.capacity])
  have hh : RegExec (query r src dst k) M N (t+u) := by
    simpa [query,t,Nat.add_assoc] using RegExec.seq h₁ (RegExec.seq h₂ h₃)
  refine ⟨N,t+u,?_,hh,hN,hNF,hND⟩
  have h19 := h.bound 19; have h43 := h.bound 43; have h47 := h.bound 47
  have ht : t≤20*(B+3) := by dsimp [t]; omega
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _)
  unfold queryCost; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition
