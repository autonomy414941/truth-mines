module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BoundedSimulation

/-! Polynomial-time preprocessing automatically has polynomial storage:
a single actual symbol step increases any stack length by at most one.
This lets the verified parser and dense pass enter the bounded
arithmetic machine without a separate ad hoc storage model. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K Γ : Type} [DecidableEq K] [Inhabited Γ]

omit [Inhabited Γ] in
private theorem update_length_le (s : K→List Γ) (k : K) (xs : List Γ) (B : ℕ)
    (h : ∀ j,(s j).length≤B) (hx : xs.length≤B) :
    ∀ j,((update s k xs) j).length≤B := by
  intro j
  by_cases he : j=k
  · subst j; simp [hx]
  · simpa [he] using h j

omit [Inhabited Γ] in
private theorem takeTop_length_le (s : K→List Γ) (src dst : K) (rem : Bool) (B : ℕ)
    (h : ∀ j,(s j).length≤B) :
    ∀ j,(takeTop s src dst rem j).length≤B+1 := by
  let u := if rem then update s src (s src).tail else s
  have hu : ∀ j,(u j).length≤B := by
    cases rem
    · simpa [u] using h
    · apply update_length_le _ _ _ _ h
      rw [List.length_tail]
      have := h src
      omega
  cases he : (s src).head? with
  | none => simpa [takeTop,he,u] using fun j => (hu j).trans (Nat.le_succ B)
  | some a =>
    have hh := update_length_le u dst (a::u dst) (B+1)
      (fun j => (hu j).trans (Nat.le_succ B)) (by simp; have := hu dst; omega)
    simpa [takeTop,he,u] using hh

omit [Inhabited Γ] in
/-- Genuine stack length never grows faster than the actual instruction
count; this follows directly from the symbol-step execution relation. -/
theorem Exec.length_bound {p : Cmd K Γ} {s u : K→List Γ} {t : ℕ} (h : Exec p s u t)
    (B : ℕ) (hB : ∀ j,(s j).length≤B) : ∀ j,(u j).length≤B+t := by
  induction h generalizing B with
  | skip => exact fun j => (hB j).trans (by omega)
  | push k a s =>
    exact update_length_le _ _ _ _ (fun j => (hB j).trans (Nat.le_succ B)) (by simp; have := hB k; omega)
  | pop k s =>
    exact update_length_le _ _ _ _ (fun j => (hB j).trans (Nat.le_succ B))
      (by rw [List.length_tail]; have := hB k; omega)
  | move src dst s => exact takeTop_length_le s src dst true B hB
  | copyTop src dst s => exact takeTop_length_le s src dst false B hB
  | seq h₁ h₂ ih₁ ih₂ =>
    intro j
    have hh := ih₂ _ (ih₁ _ hB) j
    omega
  | branchTrue htest h₁ ih =>
    intro j; have hh := ih B hB j; omega
  | branchFalse htest h₁ ih =>
    intro j; have hh := ih B hB j; omega
  | loopFalse htest => exact fun j => (hB j).trans (by omega)
  | loopTrue htest h₁ h₂ ih₁ ih₂ =>
    intro j; have hh := ih₂ _ (ih₁ _ hB) j; omega

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem RegExec.storage_bound {p : RegCmd S A} {M N : Registers S A} {t B : ℕ}
    (h : RegExec p M N t) (hB : M.SizeBound B) : N.SizeBound (B+t) := by
  obtain ⟨u,hu,he⟩ := h.compile
  have hM : ∀ k,(M.encoded k).length≤B := by
    rintro ((r|a)|tmp)
    · simpa [Registers.encoded] using hB.1 r
    · exact hB.2 a
    · simp [Registers.encoded]
  have hN := he.length_bound B hM
  exact ⟨fun r => (by simpa using hN (scalarReg r) : N.scalar r≤B+u).trans (by omega),
    fun a => (by simpa using hN (arrayReg a) : (encodeCells (N.array a)).length≤B+u).trans (by omega)⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured

variable {S A : Type}

theorem bounded_of_sizeBound {M : Registers S A} {B : ℕ} (h : M.SizeBound B) : Bounded B M := by
  refine ⟨h.1,?_,?_⟩
  · intro a
    have hh := h.2 a
    rw [encodeCells_length] at hh
    omega
  · intro a n hn
    have hh := h.2 a
    rw [encodeCells_length] at hh
    have hs := List.le_sum_of_mem hn
    omega

/-- Actual register programs with polynomial execution cost can switch
to the bounded arithmetic representation using this explicit bound. -/
theorem RegExec.bounded_output [DecidableEq S] [DecidableEq A]
    {p : RegCmd S A} {M N : Registers S A} {t B : ℕ} (h : RegExec p M N t) (hM : Bounded B M) :
    Bounded ((B+1)*B+t) N := by
  apply bounded_of_sizeBound
  apply h.storage_bound
  exact ⟨fun r => (hM.scalar r).trans (by nlinarith),hM.encoded_length⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
