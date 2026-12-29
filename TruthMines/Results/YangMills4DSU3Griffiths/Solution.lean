module

public import TruthMines.Results.YangMills4DSU3Griffiths.Statement
import TruthMines.Results.YangMills4DSU3Griffiths.Main

/-!
# Proof for 4D `SU(3)` Lattice Yang–Mills Griffiths I & II Disproof
-/

namespace TruthMines.Results.YangMills4DSU3Griffiths

/-- **Main Theorem (`su3_4d_griffiths_disproof`)**:
On every 4D periodic hypercubic lattice `(ℤ / M ℤ)⁴` of linear extent `M ≥ 63`, the 62-link witness
loop `γ = witnessLoop M` in 4D `SU(3)` Wilson lattice Yang–Mills theory is a simple closed lattice
loop and violates Griffiths' first inequality, coupling monotonicity, and Griffiths' second
inequality at sufficiently strong coupling `β ∈ (0, β₀)`. -/
public theorem su3_4d_griffiths_disproof : Claim.su3_4d_griffiths_disproof :=
  fun hM => ⟨isSimpleClosedLoop_witnessLoop (by omega), strong_coupling_griffiths_disproof hM⟩

end TruthMines.Results.YangMills4DSU3Griffiths
