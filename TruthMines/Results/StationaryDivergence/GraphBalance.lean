module

public import TruthMines.Results.StationaryDivergence.Statement.Symbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted-section calculation

Pointwise contractions for the graph test in horizontal-sign.md.
The signed norms in the Bochner expression use the spacetime metric.
The free transverse block norms in the sharpness test are spatial.
These lemmas concern the algebra after the differential identities
have been supplied. -/
@[expose] public noncomputable section
namespace TruthMines.Results.StationaryDivergence

namespace Graph

/-- H2, after applying the chain rule for the wave operator and the
product rule for divergence. Here s is U(p), ds is U(U(p)), and
dw is U(p_w). The two transport terms are retained. -/
theorem weighted_scalar
    (pf pw F2 H2 hess s ds dw boxf boxw boxt : ℝ)
    (kill : boxf = -2 * F2)
    (bochner : boxw = -2 * H2 + 2 * ds)
    (graph : boxt = -s) :
    pf * boxf + pw * boxw + hess - 2 * (dw * s + pw * ds + pw * s * boxt) =
    -2 * pf * F2 - 2 * pw * H2 + hess + 2 * pw * s ^ 2 - 2 * dw * s := by
  rw [kill, bochner, graph]
  ring

/-- With the other first derivatives fixed, k and r are the squared
norms of the transverse trace-free second form and transverse skew
block. The common factor N has been divided out. -/
def blocks (pf pw N b c rest k r : ℝ) : ℝ :=
  rest - 2 * c * pw / N ^ 2 * k - 2 * (b + c * pf) * r

/-- Expanding the two signed norms fixes the relative factor of the
two contributions to the skew block, independently of its normalization. -/
theorem split_norms (pf pw N b c L R F H k r : ℝ) :
    L + b * (-2 * (F + r)) +
      c * (-2 * pf * (F + r) - 2 * pw * (H + k / N ^ 2) + R) =
    blocks pf pw N b c (L + b * (-2 * F) +
      c * (-2 * pf * F - 2 * pw * H + R)) k r := by
  unfold blocks
  ring

/-- Sharpness at two nonzero blocks. Varying each amplitude from
one to zero or to two suffices. No assumption on the remaining terms
of the quadratic form enters. -/
theorem sharp_blocks {pf pw N b c rest k r : ℝ}
    (hn : 0 < N) (hw : pw < 0) (hk : 0 < k) (hr : 0 < r)
    (sharp : blocks pf pw N b c rest k r = 0)
    (test : ∀ u v : ℝ, 0 ≤ blocks pf pw N b c rest (u ^ 2 * k) (v ^ 2 * r)) :
    b = 0 ∧ c = 0 := by
  have h₀ := test 0 1
  have h₂ := test 2 1
  have g₀ := test 1 0
  have g₂ := test 1 2
  unfold blocks at sharp h₀ h₂ g₀ g₂
  have he : 2 * c * pw / N ^ 2 * k = 0 := by linarith only [sharp, h₀, h₂]
  have hq := (mul_eq_zero.mp he).resolve_right hk.ne'
  have ha := (div_eq_zero_iff.mp hq).resolve_right (pow_ne_zero _ hn.ne')
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hw.ne)).resolve_left
    (two_ne_zero : (2:ℝ) ≠ 0)
  have hf : (b + c * pf) * r = 0 := by linarith only [sharp, g₀, g₂]
  exact ⟨by simpa [hc] using (mul_eq_zero.mp hf).resolve_right hr.ne', hc⟩

/-- After the two coefficient functions vanish on an open set, free
transverse components force the last coefficient to be constant. -/
theorem residual {aN af : ℝ}
    (test : ∀ A Z E : ℝ, 0 ≤ (aN * A + af * Z) * E) : aN = 0 ∧ af = 0 := by
  constructor
  · linarith only [test 1 0 1, test 1 0 (-1)]
  · linarith only [test 0 1 1, test 0 1 (-1)]

end Graph

end TruthMines.Results.StationaryDivergence
