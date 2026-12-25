module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statements for Korenblum Kernel Inequalities

Declares the Hardy kernel and sharp/three-circle tests (`hardy`, `chi`, `phi`,
`sigma`, `beta`, `sample`, `grid`, `KernelTests`, `CircleTests`, `ThreeCircleTests`,
`MomentCriterion`) and the eight main claims.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.KorenblumKernelInequalities

def chi (a : ℝ) := (1 - a) / (1 + a)

def phi (c a : ℝ) : ℝ := ∏' i : ℕ, chi (a * (c^2)^i)

/-- Equation (20) in arXiv:2611.39110, with the first factor of `Φ(t)` included. -/
def sigma (c t : ℝ) : ℝ := phi c c ^ 2 * phi c t * phi c (c^2 / t)

def beta (c t : ℝ) : ℝ := (1 - sigma c t) / (1 + sigma c t)

def hardy (c s : ℝ) (k : ℕ) := (1 + s) * (c^2)^k / ((c^2)^k + s)

def KernelTests (c : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → 0 ≤ ∑' k, d k * hardy c s k

def CircleTests (c : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, c^2 ≤ t → t < 1 →
    (∑' k, max (-d k) 0 * t^k) ≤ beta c t * ∑' k, max (d k) 0 * t^k

def sample (c t : ℝ) (j : ℤ) := c / t * (c^2)^j

def grid (c : ℝ) (k : ℕ) : ℝ := ((c^2)^k)⁻¹

def ThreeCircleTests (c : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, c^2 < t → t < 1 → ∀ s l : ℝ, 0 ≤ s → 0 ≤ l → 0 < s + l →
    (∑' k, max (-d k) 0 / (1 + s * grid c k + l * beta c t / t^k)) ≤
      ∑' k, max (d k) 0 / (1 + s * grid c k + l / t^k)

def MomentCriterion (c : ℝ) (μ ν : Measure ℝ) : Prop :=
  ∀ k : ℕ,
    (∫ t in Icc (c^2) 1, beta c t * t^k ∂μ) + (∫ s in Ioi 0, hardy c s k ∂ν) ≤
      1 / (k + 1 : ℝ) ∧
    1 / (k + 1 : ℝ) ≤
      (∫ t in Icc (c^2) 1, t^k ∂μ) + (∫ s in Ioi 0, hardy c s k ∂ν)

def Claim.sampled_variation : Prop :=
  ∀ {c t : ℝ} {d : ℕ → ℝ}, 0 < c → c < 1 → c^2 < t → t < 1 →
    Summable (fun k => d k * t^k) →
    (∀ j : ℤ, 0 ≤ ∑' k, d k * hardy c (sample c t j) k) →
    sigma c t * (∑' k, |d k| * t^k) ≤ ∑' k, d k * t^k

def Claim.kernel_iff_kernel_and_circle : Prop :=
  ∀ {c : ℝ} {d : ℕ → ℝ}, 0 < c → c < 1 →
    (∀ t : ℝ, c^2 < t → t < 1 → Summable (fun k => d k * t^k)) →
    (KernelTests c d ↔ KernelTests c d ∧ CircleTests c d)

def Claim.kernel_implies_three_circle : Prop :=
  ∀ {c t s l : ℝ} {d : ℕ → ℝ}, 0 < c → c < 1 → c^2 < t → t < 1 →
    Summable (fun k => d k * t^k) → KernelTests c d →
    0 ≤ s → 0 ≤ l → 0 < s + l →
    (∑' k, max (-d k) 0 / (1 + s * grid c k + l * beta c t / t^k)) ≤
      ∑' k, max (d k) 0 / (1 + s * grid c k + l / t^k)

def Claim.kernel_iff_all_tests : Prop :=
  ∀ {c : ℝ} {d : ℕ → ℝ}, 0 < c → c < 1 →
    (∀ t : ℝ, c^2 < t → t < 1 → Summable (fun k => d k * t^k)) →
    (KernelTests c d ↔ KernelTests c d ∧ CircleTests c d ∧ ThreeCircleTests c d)

def Claim.kernel_mono : Prop :=
  ∀ {c b : ℝ} {d : ℕ → ℝ}, 0 < c → c ≤ b → b < 1 →
    Summable (fun k => d k * (b^2)^k) → KernelTests c d → KernelTests b d

def Claim.cutoff_bounds : Prop :=
  (0.527557251 : ℝ) < 6911 / 13100 ∧
    (6911 / 13100 : ℝ) < 0.527557252 ∧ (6911 / 13100 : ℝ) < 0.527558

def Claim.coefficient_obstruction : Prop :=
  ∃ d : ℕ → ℝ, (∀ k, 30 < k → d k = 0) ∧ (∑' k, d k / (k + 1 : ℝ)) < 0 ∧
    ∀ c : ℝ, 6911 / 13100 ≤ c → c < 1 →
      KernelTests c d ∧ CircleTests c d ∧ ThreeCircleTests c d

def Claim.no_moment_criterion : Prop :=
  ∀ {c : ℝ}, 6911 / 13100 ≤ c → c < 1 →
    ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ {1} = 0 → ¬ MomentCriterion c μ ν

end TruthMines.Results.KorenblumKernelInequalities
