module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineOrbits

/-! # Kernel checks of the projective equivalences -/

@[expose] public section

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def block (i : ℕ) := (nineOrbits.drop i).take 21

private theorem checked_0 : (block 0).all orbitPasses := by decide +kernel
private theorem checked_21 : (block 21).all orbitPasses := by decide +kernel
private theorem checked_42 : (block 42).all orbitPasses := by decide +kernel
private theorem checked_63 : (block 63).all orbitPasses := by decide +kernel
private theorem checked_84 : (block 84).all orbitPasses := by decide +kernel
private theorem checked_105 : (block 105).all orbitPasses := by decide +kernel
private theorem checked_126 : (block 126).all orbitPasses := by decide +kernel
private theorem checked_147 : (block 147).all orbitPasses := by decide +kernel
private theorem checked_168 : (block 168).all orbitPasses := by decide +kernel
private theorem checked_189 : (block 189).all orbitPasses := by decide +kernel
private theorem checked_210 : (block 210).all orbitPasses := by decide +kernel
private theorem checked_231 : (block 231).all orbitPasses := by decide +kernel
private theorem checked_252 : (block 252).all orbitPasses := by decide +kernel
private theorem checked_273 : (block 273).all orbitPasses := by decide +kernel
private theorem checked_294 : (block 294).all orbitPasses := by decide +kernel

/-- Every row of the projective-equivalence table satisfies its matrix equation. -/
theorem nineOrbits_checked : ∀ d ∈ nineOrbits, orbitPasses d := by
  apply List.all_eq_true.mp
  change (block 0 ++ block 21 ++ block 42 ++ block 63 ++ block 84 ++ block 105 ++ block 126 ++ block 147 ++ block 168 ++ block 189 ++ block 210 ++ block 231 ++ block 252 ++ block 273 ++ block 294).all orbitPasses = true
  simp only [List.all_append, checked_0, checked_21, checked_42, checked_63, checked_84, checked_105, checked_126, checked_147, checked_168, checked_189, checked_210, checked_231, checked_252, checked_273, checked_294, Bool.and_self]

end TruthMines.ChowdhuryArcMatrixRankSeparation
