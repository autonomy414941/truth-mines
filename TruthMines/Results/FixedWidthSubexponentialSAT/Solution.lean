module

public import TruthMines.Results.FixedWidthSubexponentialSAT.Statement
public import TruthMines.Results.FixedWidthSubexponentialSAT.CompiledMachine

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 512

namespace TruthMines.Results.FixedWidthSubexponentialSAT

open TruthMines.Core.Complexity
open SubexponentialSAT SubexponentialSAT.FrontMachine
open FiniteStackTM2.Structured

/-- Complete resolution of the fixed-width zero exponential rate statement,
including all invalid binary words and actual native machine time. -/
theorem fixedWidthZeroExponentialRate : Claim.fixedWidthZeroExponentialRate := by
  intro k ε hε
  obtain ⟨p,a,C,e,hRun⟩ := exists_complete_run k ε hε
  let K := Fintype.card (RegisterStack (S p⊕Fin 5) A)
  refine ⟨compiledBinaryMachine p a k,33+5*K+(1+2*K)*C,max e 1,?_⟩
  intro xs
  obtain ⟨B,N,t,b,hN,hOut,hAns,ht⟩ := hRun xs
  obtain ⟨v,hv,hV⟩ := compiled_run_bound hN hOut
  exact ⟨v,b,hAns,hV,symbolBound hε xs ht hv⟩

end TruthMines.Results.FixedWidthSubexponentialSAT
