module

public import TruthMines.Results.FaultTolerantVerifierBarrier.Statement
public import TruthMines.Results.FaultTolerantVerifierBarrier.IntegratedAssembly

/-! # Exact solution of the uniform fault-tolerant verifier barrier -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.FaultTolerantVerifierBarrier

theorem abn24_fault_tolerant_verifier_soundness_barrier :
    Claim.abn24_fault_tolerant_verifier_soundness_barrier :=
  uniform_fault_tolerant_verifier_soundness_barrier

end TruthMines.Results.FaultTolerantVerifierBarrier
