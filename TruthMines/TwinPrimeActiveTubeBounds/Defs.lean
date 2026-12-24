import TruthMines.Core.NumberTheory.Sieve.MaynardVariational
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Maynard-Tao-Polymath simplex functionals and active-tube operators

Core definitions and coordinate-slicing Fubini identities for the Maynard-Tao standard simplex
functional `M_k`, the Polymath enlarged-simplex functional `M_{k, ε}`, the reduced
`(k - 1)`-dimensional boundary-defect operator `A_k = (1 + S_{k-1}) I - L_{k-1}` governing
the active-tube regime.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory


open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.TwinPrimeActiveTubeBounds

/-- Union `⋃ i, activeTubeSet scale trunc i` of all active marginal tubes in `scale • R_{k+1}`. -/
def activeTubeUnion (k : ℕ) (scale trunc : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {t ∈ dilatedSimplex (k + 1) scale | ∃ i : Fin (k + 1), deletedSum i t ≤ trunc}


/-- Polymath `ε`-enlarged Maynard-Tao variational constant
`M_{k+1, ε} = sup { (∑_i J_{i, 1-ε}(F)) / I_{k+1, 1+ε}(F) : F admissible on (1+ε) • R_{k+1} }`. -/
noncomputable def enlargedMaynardConstant (k : ℕ) (eps : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
    IsAdmissibleSimplexTest (k + 1) (1 + eps) F ∧
      r = totalTruncatedMarginalEnergy eps F / simplexEnergy (k + 1) (1 + eps) F}

/-- The standard Maynard-Tao integral operator
`(L_{m+1} φ)(u) = ∑_{j=1}^{m+1} ∫_0^{1 - S_{-j}(u)} φ(insertNth j w u_{-j}) dw` on `R_{m+1}`. -/
noncomputable def maynardSimplexOp {m : ℕ}
    (φ : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  ∑ j : Fin (m + 1), marginalFiberIntegral 1 j φ (deletedCoord j u)

/-- The `(m + 1)`-dimensional boundary-defect operator
`(A_{m+2} φ)(u) = (1 + ∑_j u_j) φ(u) - (L_{m+1} φ)(u)` on `R_{m+1}` governing `M_{m+2, ε}`
in the active-tube regime `δ = 1 - ε`. -/
noncomputable def boundaryDefectOp {m : ℕ}
    (φ : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  (1 + ∑ j : Fin (m + 1), u j) * φ u - maynardSimplexOp φ u

/-- Single-coordinate rescaled active-tube summand `φ(t_{-i} / δ) · 1_{S_{-i}(t) ≤ δ}`. -/
noncomputable def activeTubeTerm {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 2)) (t : Fin (m + 2) → ℝ) : ℝ :=
  if deletedSum i t ≤ delta then φ (fun j => deletedCoord i t j / delta) else 0

/-- Active-tube lift `F_φ(t) = ∑_{i=1}^{m+2} φ(t_{-i} / δ) · 1_{S_{-i}(t) ≤ δ}` supported on
`(2 - δ) • R_{m+2} = (1 + ε) • R_{m+2}` for `δ = 1 - ε`. -/
noncomputable def activeTubeLift {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (t : Fin (m + 2) → ℝ) : ℝ :=
  (dilatedSimplex (m + 2) (2 - delta)).indicator
    (fun x => ∑ i : Fin (m + 2), activeTubeTerm delta φ i x) t

/-! ### Basic measurability and coordinate-decomposition lemmas -/


lemma measurableSet_activeTubeUnion (k : ℕ) (scale trunc : ℝ) :
    MeasurableSet (activeTubeUnion k scale trunc) := by
  have heq : activeTubeUnion k scale trunc = ⋃ i : Fin (k + 1), activeTubeSet scale trunc i := by
    ext t
    simp [activeTubeUnion, activeTubeSet]
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_activeTubeSet scale trunc)


end TruthMines.TwinPrimeActiveTubeBounds
