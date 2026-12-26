/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp escape estimate in a static optical metric

Consider a static Lorentzian metric in Fermi coordinates about a ray,

    h = dy² + J(s,y)² ds² − exp(2 l(s,y)) dφ².

The spatial metric G is the first two terms. Arclength s is measured in G.
The optical metric is exp(−2 l) G. We bound the initial lapse acceleration
|grad_G l| from one unit of optical-geodesic continuation, tangent initially
to a lapse level, and the integral of the Gaussian curvature of G on that ray.
No metric ball around the ray, rotational orbit bound or completeness is required.

This is the static geometry occurring locally on the positive ergoregion in
A. F. Radu, arXiv:2609.23872v3, §§3–4. The sharp examples range over static
metrics with positive Ricci form along the ray, without a vacuum lift.
-/

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

/-- Positive y is the chosen normal. -/
def normal (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0, 1)

/-- The coordinate functions on a neighborhood of the segment.
Values away from the neighborhood play no role. -/
structure Strip where
  J : ℝ × ℝ → ℝ
  l : ℝ × ℝ → ℝ

namespace Strip

/-- Arclength normalization and geodesic equation on the center line.
The normal derivative of exp(−l) J vanishes there. Tangency to a lapse
level is imposed at the initial point only. -/
def Ray (g : Strip) : Prop :=
  deriv (fun s => g.l (s, 0)) 0 = 0 ∧
  ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ᶠ z in 𝓝 (s, (0 : ℝ)),
      0 < g.J z ∧ ContDiffAt ℝ ∞ g.J z ∧ ContDiffAt ℝ ∞ g.l z) ∧
    g.J (s, 0) = 1 ∧ normal g.J (s, 0) = normal g.l (s, 0)

def along (g : Strip) : ℝ → ℝ := deriv fun s => g.l (s, 0)
def across (g : Strip) (s : ℝ) : ℝ := normal g.l (s, 0)

/-- Gaussian curvature −J_yy/J on the unit-speed center line. -/
def K (g : Strip) (s : ℝ) : ℝ := -normal (normal g.J) (s, 0)

/-- Entries of exp(−l) Hess_G exp(l) in the spatial orthonormal frame.
Along a ray J = 1, J_s = 0 and J_y = l_y. -/
def Hss (g : Strip) (s : ℝ) : ℝ :=
  deriv g.along s + g.along s ^ 2 + normal g.J (s, 0) * g.across s

def Hsy (g : Strip) (s : ℝ) : ℝ :=
  deriv g.across s + (g.across s - normal g.J (s, 0)) * g.along s

def Hyy (g : Strip) (s : ℝ) : ℝ :=
  normal (normal g.l) (s, 0) + g.across s ^ 2

/-- Nonnegative Ricci on all real vectors, evaluated along the ray.
The time entry is trace H, the spatial block is K I − H and the mixed
entries vanish. The three spatial inequalities are the principal minors. -/
def RicNonneg (g : Strip) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1,
    0 ≤ g.Hss s + g.Hyy s ∧ 0 ≤ g.K s - g.Hss s ∧ 0 ≤ g.K s - g.Hyy s ∧
    g.Hsy s ^ 2 ≤ (g.K s - g.Hss s) * (g.K s - g.Hyy s)

/-- Strict positivity on the segment guarantees it on an open tube. -/
def RicPos (g : Strip) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1,
    0 < g.Hss s + g.Hyy s ∧ 0 < g.K s - g.Hss s ∧ 0 < g.K s - g.Hyy s ∧
    g.Hsy s ^ 2 < (g.K s - g.Hss s) * (g.K s - g.Hyy s)

def total (g : Strip) : ℝ := ∫ s in (0 : ℝ)..1, g.K s
def acceleration (g : Strip) : ℝ := |g.across 0|

end Strip

/-- Parametrization of the optimal tradeoff. -/
def D (t : ℝ) : ℝ := t - sin t * cos t
def R (t : ℝ) : ℝ := √((sin t ^ 2) ^ 2 + D t ^ 2)
def scale (t : ℝ) : ℝ := -t * cos t / sin t ^ 3
def budget (t : ℝ) : ℝ := scale t * R t
def optimum (t : ℝ) : ℝ := t + scale t * D t

/-- Every nonnegative curvature budget occurs. For each budget we determine the
least upper bound on lapse acceleration and prove nonattainment. At positive
budget the examples can be taken with strict Ricci positivity and strict slack. -/
def Claim.sharp_optical_escape : Prop :=
  (∀ B : ℝ, 0 ≤ B → ∃ t ∈ Ico (π / 2) π, budget t = B) ∧
  ∀ t ∈ Ico (π / 2) π,
    (∀ g : Strip, g.Ray → g.RicNonneg → g.total ≤ budget t →
      g.acceleration < optimum t) ∧
    ∀ a < optimum t, ∃ g : Strip, g.Ray ∧ g.RicNonneg ∧
      g.total ≤ budget t ∧ a < g.acceleration ∧
      (0 < budget t → g.RicPos ∧ g.total < budget t)

end
end TruthMines.Results.SharpOpticalEscape
