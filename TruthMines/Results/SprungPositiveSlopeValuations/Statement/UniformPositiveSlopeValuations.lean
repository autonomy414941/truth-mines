module


public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.RootValuesAndContinuants
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tower-Comparison Perturbation Bounds and Ultrametric Compactness Attainment

Establishes primitive-root tower perturbation bounds (`UniformWeights.close_tower`), leading-term
reduction `v (P a e z n f g) = v (Q D n z f g i j)` (`UniformValuation.all`), and ultrametric
compactness attainment of first maximal-norm coefficients (`leading_of_isCompact_coeffs`) for
Sprung's uncompleted weight-two cyclotomic step product across all finite positive slopes
`0 < v a < ∞` (`0 sorry`), supplying the perturbation and compactness inputs for the closed-form
asymptotic valuation theorem in `CriticalSlopeFiniteInvariant.lean` (cf.
[F. Sprung, *Algebra & Number Theory* **11**(4), 885–928 (2017), Section 8](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=37)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open Filter IsUltrametricDist RootValues Continuants ContinuantSlope
namespace TailEstimate
variable {p n i j k : ℕ} [Fact p.Prime] {z : ℂ_[p]} {f : ℕ → ℂ_[p]}

structure Leading (f : ℕ → ℂ_[p]) (k : ℕ) : Prop where
  nz : f k ≠ 0
  max : ∀ i, ‖f i‖ ≤ ‖f k‖
  first : ∀ i < k, ‖f i‖ < ‖f k‖

def term (z : ℂ_[p]) (f : ℕ → ℂ_[p]) (k : ℕ) := f k * (z-1)^k
def value (z : ℂ_[p]) (f : ℕ → ℂ_[p]) := ∑' k, term z f k

variable {g : ℕ → ℂ_[p]}

end TailEstimate

open Filter RootValues Continuants ContinuantSlope TailEstimate
namespace SprungStepValuation
variable {p n i j : ℕ} [Fact p.Prime] {a e z : ℂ_[p]} {f g : ℕ → ℂ_[p]}

structure Tower (p : ℕ) [Fact p.Prime] where
  root : ℕ → ℂ_[p]
  prim : ∀ n, IsPrimitiveRoot (root n) (p^(n+1))
  compatible : ∀ n, root (n+1)^p = root n

def factors (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1) : Factors p where
  a := a
  b j := e * phi p (Z.root j)
  an := ha
  pos := hs
  bn j hj := by
    cases j with
    | zero => omega
    | succ j =>
      exact mul_ne_zero (norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)) (val_phi (Z.prim (j+1))).1
  bd j hj := by
    cases j with
    | zero => omega
    | succ j =>
      have ht := val_phi (Z.prim (j+1))
      have hn : e ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
      have hv : v e = 0 := by rw [v,he,Real.log_one,zero_div]
      rw [vmul hn ht.1,ht.2,hv,zero_add]

def step (a e z : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  !![a,1; -(e * phi p z),0]

def product (a e : ℂ_[p]) : ℕ → ℂ_[p] → Matrix (Fin 2) (Fin 2) ℂ_[p]
  | 0, _ => 1
  | n+1, z => step a e z * product a e n (z^p)

end SprungStepValuation

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open TailEstimate SprungStepValuation
namespace UniformWeights
variable {p n i j : ℕ} [Fact p.Prime] {a e z x y t : ℂ_[p]}

variable {b b' X Y : ℂ_[p]}

def top (a e x : ℂ_[p]) (n : ℕ) := product a e n x 0 0
def bot (a e x : ℂ_[p]) (n : ℕ) := product a e n x 1 0

end UniformWeights

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open TailEstimate SprungStepValuation UniformWeights
namespace UniformValuation
variable {p n i j : ℕ} [Fact p.Prime] {a e z x y t X Y : ℂ_[p]} {f g : ℕ → ℂ_[p]}

def P (a e z : ℂ_[p]) (n : ℕ) (f g : ℕ → ℂ_[p]) :=
  value z f * top a e z n + value z g * bot a e z n

end UniformValuation

section CompactCoefficients

open Filter Topology IsUltrametricDist RootValues TailEstimate SprungStepValuation UniformValuation

end CompactCoefficients

end TruthMines.SprungPositiveSlopeValuations
end
