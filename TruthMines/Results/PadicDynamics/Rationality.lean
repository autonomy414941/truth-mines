module

public import TruthMines.Results.PadicDynamics.Conjugates
public import TruthMines.Results.PadicDynamics.Complexity

/-!
# Complexity outside the coefficient field

Over every number field, for a contracting affine coding at any
archimedean or p-adic embedding, an algebraic starting value outside
the coefficient field forces superlinear complexity. No separation of
the branches and no rule of digit selection are needed for this part.
-/

public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith MahlerPeriods Core.Combinatorics.Words Cobham Filter Real

variable {K : Type} [Field K] [NumberField K] {v w : Place K}
  {r t : ℤ → K} {d : ℕ → ℤ} {y : ℕ → K}

theorem Escaping.large [Sampling] (hw : Escaping w y) : Large w y id := by
  obtain ⟨a,ha,h⟩ := hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  intro L
  refine ⟨a,ha,?_⟩
  filter_upwards [(eventually_ge_atTop N).filter_mono along_le] with n hn i hi _
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) ha.le)).trans
    (hN i (hn.trans hi))

variable {b : Option Nat.Primes} [Algebra K (closureAt b)] {z : ℕ → closureAt b}

/-- Superlinear complexity for all algebraic initial values outside the
field of the affine maps. The local closure is ℂ or an algebraic closure of ℚp. -/
theorem Coding.complexity (h : Coding b r t d z)
    (ha : IsAlgebraic K (z 0)) (hz : z 0 ∉ Set.range (algebraMap K (closureAt b))) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  obtain ⟨L,_,_,v,w,r,t,y,H,hw⟩ := h.lift ha hz
  apply large_complexity (w := w) H
  intro s
  exact ⟨id,H.moderate (L := 1) (.of_forall fun n => by simp),hw.large⟩

end TruthMines.PadicDynamics
