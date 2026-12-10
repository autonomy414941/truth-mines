import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TruthMines.Frontier
import TruthMines.BlochAndLandauConstants.MainTheorem

/-!
# Named Questions and Frontier for Bloch's and Landau's Constants

For holomorphic functions `f : ℂ → ℂ` on the open unit disk `ball 0 1` normalized by
`deriv f 0 = 1`, Bloch (1925) proved that `f '' ball 0 1` always contains the injective image of
some open subdomain onto a disk of universal positive radius, and Landau (1929) introduced the
associated constants:

* **Bloch's constant** $\mathcal{B}$ (`blochConstant`),
* **Locally univalent Bloch constant** $\mathcal{B}_\infty$ (`locallyUnivalentBlochConstant`),
* **Univalent Bloch–Landau constant** $\mathcal{B}_u$ (`univalentBlochConstant`),
* **Landau's constant** $\mathcal{L}$ (`landauConstant`).

Ahlfors (1938) proved $\mathcal{B} \ge \frac{\sqrt{3}}{4} \approx 0.4330127$, improved successively
by Bonk (1990, $\frac{\sqrt{3}}{4} + 10^{-14}$), Chen and Gauthier (1996,
$\frac{\sqrt{3}}{4} + 2 \times 10^{-4}$), and Wikström (2026,
$\frac{\sqrt{3}}{4} + 0.0153 \approx 0.4483127$, unformalized C++/Arb computation over
$11{,}443{,}518$ parameter boxes). Meanwhile, Teng Zhang (2026) disproved the 1937
Ahlfors–Grunsky conjecture $\mathcal{B} = \frac{\Gamma(1/3)\Gamma(11/12)}{\sqrt{1+\sqrt{3}}\,\Gamma(1/4)}
\approx 0.47186165345$ by constructing a holomorphic map showing $\mathcal{B} < 0.471861652113$.

This module registers our formally verified lower bounds in `#frontier`:

* $\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271$ (`BlochConstantCertifiedRationalBound`),
* $\mathcal{B} \ge \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154$
  (`BlochConstantImprovedRadicalBound`, exceeding Wikström's 2026 bound),
* $\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$ (`BlochConstantChenGauthierBound`,
  settling `Bloch.blochConstant_lower_bound` from `FormalConjectures/Wikipedia/Bloch.lean`),

together with the open next questions $\mathcal{B} \ge \frac{9}{20}$ and Rademacher's 1943
conjecture $\mathcal{L} = \frac{\Gamma(1/3)\Gamma(5/6)}{\Gamma(1/6)}$ for Landau's constant.
-/

set_option autoImplicit false

namespace TruthMines.BlochAndLandauConstants

/-! ## Settled questions -/

/-- **Chen–Gauthier Bloch Constant Lower Bound (`FormalConjectures/Wikipedia/Bloch.lean`)**:
$\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$. -/
@[open_question, search_keys "Bloch.blochConstant_lower_bound" "Bloch's constant" "Chen Gauthier 1996" "sqrt 3 / 4 + 2 * 10 ^ (-4)"]
def BlochConstantChenGauthierBound : Prop :=
  Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant

/-- Proof of `BlochConstantChenGauthierBound` from `blochConstant_lower_bound`. -/
theorem blochConstantChenGauthierBound_proved : BlochConstantChenGauthierBound :=
  blochConstant_lower_bound

/-- **Improved Radical Bloch Constant Lower Bound (`√3 / 4 + 77 / 5000`)**:
$\mathcal{B} \ge \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154$, strictly
exceeding Wikström's 2026 bound $\frac{\sqrt{3}}{4} + 0.0153$. -/
@[open_question, search_keys "Bloch's constant lower bound" "blochConstant" "sqrt(3)/4 + 0.0154" "Wikstrom 2026" "arXiv:2608.17660"]
def BlochConstantImprovedRadicalBound : Prop :=
  Real.sqrt 3 / 4 + (77 : ℝ) / 5000 ≤ blochConstant

/-- Proof of `BlochConstantImprovedRadicalBound` from `blochConstant_lower_bound_improved`. -/
theorem blochConstantImprovedRadicalBound_proved : BlochConstantImprovedRadicalBound :=
  blochConstant_lower_bound_improved

/-- **Certified Rational Bloch Constant Lower Bound (`44841271 / 100000000`)**:
$\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271$. -/
@[open_question, search_keys "Bloch's constant" "blochConstant" "44841271/100000000" "0.44841271"]
def BlochConstantCertifiedRationalBound : Prop :=
  (44841271 : ℝ) / 100000000 ≤ blochConstant

/-- Proof of `BlochConstantCertifiedRationalBound` from `blochConstant_ge_rational`. -/
theorem blochConstantCertifiedRationalBound_proved : BlochConstantCertifiedRationalBound :=
  blochConstant_ge_rational

/-! ## Open next questions in the vein -/

/-- **Nine-Twentieths Lower Bound Question for Bloch's Constant**:
Does Bloch's constant satisfy $\mathcal{B} \ge \frac{9}{20} = 0.45$? -/
@[open_question, search_keys "Bloch's constant" "blochConstant" "0.45" "9/20"]
def BlochConstantNineTwentiethsBound : Prop :=
  (9 : ℝ) / 20 ≤ blochConstant

/-- **Rademacher's Hexagonal Lattice Conjecture for Landau's Constant (1943)**:
Does Landau's constant equal Rademacher's universal-covering constant
$\mathcal{L}_R = \frac{\Gamma(1/3)\Gamma(5/6)}{\Gamma(1/6)} \approx 0.5432589653$? -/
@[open_question, search_keys "Landau's constant" "Rademacher conjecture" "Bloch.landauConstant_exact_value" "Gamma(1/3)" "0.543258965"]
def LandauRademacherConjecture : Prop :=
  landauConstant = Real.Gamma ((1 : ℝ) / 3) * Real.Gamma ((5 : ℝ) / 6) / Real.Gamma ((1 : ℝ) / 6)

end TruthMines.BlochAndLandauConstants
