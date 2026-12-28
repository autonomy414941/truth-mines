module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaRicci

/-! # Actual covectors in the constant-modulus orbit chart -/
@[expose] public noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.OrbitCovectors

abbrev CoV := OrbitSlot → ℝ
abbrev Mat := OrbitSlot → CoV
abbrev d (f : OrbitPlane→ℝ) (p : OrbitPlane) : CoV := fun i=>orbitD i f p

def dot (μ : ℝ) (u v : CoV) : ℝ:=μ⁻¹^2*(u 0*v 0)+u 1*v 1

theorem dot_forms (μ : ℝ) (f g : OrbitPlane→ℝ) (p : OrbitPlane) :
    conformalDot μ f g p=dot μ (d f p) (d g p) := rfl

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.OrbitCovectors
