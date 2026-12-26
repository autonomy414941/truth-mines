module

public import TruthMines.Results.WilsonElectricTail.Statement.Torus

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Filter Topology Real

namespace Claim

/-- **The sharp single-link electric tail in four-dimensional SU(2) Wilson theory.**
The spin is n/2. Each direction is periodic, with either parity and independently
varying length. The measurement splits the spatial action symmetrically at a
single time slice. The constants are independent of all four periods. -/
def electricTail : Prop :=
  ∀ B : Box, ∀ b : ℝ, 0 < b →
    0 < B.Z b ∧ (∀ n, 0 < B.prob b n) ∧ HasSum (B.prob b) 1 ∧
    ∀ n : ℕ, 1 ≤ n → b ≤ n →
      let error := log (B.prob b n) - 2*(n : ℝ)*(1+log b - log n);
      -(70*b + b^2/4 + 2 + 16*log ((n : ℝ)+1)) ≤ error ∧
        error ≤ 72*b + 12*√(b*n) + 10*log ((n : ℝ)+1)

/-- In particular the linear term in the logarithm is sharp along *every*
sequence of volumes, even with couplings going to zero. -/
def uniformSlope : Prop :=
  ∀ B : ℕ → Box, ∀ b : ℕ → ℝ, ∀ M : ℝ, (∀ n, 0 < b n ∧ b n ≤ M) →
    Tendsto (fun n : ℕ =>
      log ((B n).prob (b n) n) / (n : ℝ) + 2*log n - 2*log (b n))
      atTop (𝓝 2)

end Claim

end TruthMines.Results.WilsonElectricTail
