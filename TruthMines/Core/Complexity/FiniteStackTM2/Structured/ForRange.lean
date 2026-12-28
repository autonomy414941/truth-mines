module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterFrames

/-! A quantitative invariant rule for bounded increasing-index loops
in the actual register language. It reduces repeated finite scans to
their one-iteration proof, with the exact symbol-step overhead. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def forRange (idx rem : S) (body : RegCmd S A) : RegCmd S A :=
  .whileNonzero rem (.seq body (.seq (.inc idx) (.dec rem)))

/-- The loop body runs once for each index in the half-open interval.
The invariant may depend on the processed index, and the premise
requires the actual body execution, not an abstract unit-op oracle. -/
theorem forRange_exec (idx rem : S) (hne : idx ≠ rem) (body : RegCmd S A)
    (endIdx B : ℕ) (P : ℕ → Registers S A → Prop)
    (hidx : ¬body.writesScalar idx) (hrem : ¬body.writesScalar rem)
    (hbody : ∀ i < endIdx, ∀ M : Registers S A,
      M.scalar idx = i → M.scalar rem = endIdx-i → P i M →
      ∃ N t, t ≤ B ∧ RegExec body M N t ∧
        P (i+1) ((N.setScalar idx (i+1)).setScalar rem (endIdx-(i+1))))
    (M : Registers S A) (i : ℕ) (hi : i ≤ endIdx)
    (hi' : M.scalar idx = i) (hr' : M.scalar rem = endIdx-i) (hP : P i M) :
    ∃ N t, t ≤ (B+3)*(endIdx-i)+1 ∧ RegExec (forRange idx rem body) M N t ∧
      N.scalar idx = endIdx ∧ N.scalar rem = 0 ∧ P endIdx N := by
  generalize hn : endIdx-i = n
  induction n using Nat.strong_induction_on generalizing M i with
  | h n ih =>
    by_cases he : i = endIdx
    · have hr : M.scalar rem = 0 := by rw [hr',he,Nat.sub_self]
      have hn0 : n=0 := by omega
      exact ⟨M,1,by simp [hn0],RegExec.whileFalse hr,hi'.trans he,hr,he ▸ hP⟩
    · have hlt : i < endIdx := by omega
      obtain ⟨N,t,ht,h₁,hN⟩ := hbody i hlt M hi' hr' hP
      have hNi : N.scalar idx = i := (h₁.scalar_preserved idx hidx).trans hi'
      have hNr : N.scalar rem = endIdx-i := (h₁.scalar_preserved rem hrem).trans hr'
      let U := N.setScalar idx (i+1)
      let V := U.setScalar rem (endIdx-(i+1))
      have h₂ : RegExec (.inc idx) N U 1 := by simpa [U,hNi] using RegExec.inc N idx
      have hUr : U.scalar rem = endIdx-i := by rw [Registers.scalar_set_ne _ (Ne.symm hne),hNr]
      have h₃ : RegExec (.dec rem) U V 1 := by
        have h := RegExec.dec U rem
        rw [hUr,show endIdx-i-1=endIdx-(i+1) by omega] at h
        exact h
      have hVi : V.scalar idx = i+1 := by
        rw [Registers.scalar_set_ne _ hne,Registers.scalar_set_same]
      have hVr : V.scalar rem = endIdx-(i+1) := by simp [V]
      obtain ⟨W,u,hu,h₄,hiW,hrW,hPW⟩ := ih (endIdx-(i+1)) (by omega)
        V (i+1) (by omega) hVi hVr hN rfl
      refine ⟨W,1+(t+(1+1))+u,?_,RegExec.whileTrue (by omega)
        (RegExec.seq h₁ (RegExec.seq h₂ h₃)) h₄,hiW,hrW,hPW⟩
      have hk : endIdx-(i+1)+1=n := by omega
      have hu' : u ≤ (B+3)*(n-1)+1 := by rwa [show endIdx-(i+1)=n-1 by omega] at hu
      have hnpos : 0<n := by omega
      have he' : (B+3)*n=(B+3)*(n-1)+(B+3) := by
        conv_lhs => rw [show n=n-1+1 by omega,Nat.mul_add,Nat.mul_one]
      rw [he']; omega

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

