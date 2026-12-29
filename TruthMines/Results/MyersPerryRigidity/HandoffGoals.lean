/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.MyersPerryRigidity.Continuation

/-! Internal proof targets only. These definitions specify what the
remaining geometric modules must prove; there is no proof of them in
this handoff, and none is a field of the public input or Claim. -/
@[expose] public noncomputable section
open Set
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
namespace TruthMines.Results.MyersPerryRigidity

/-- Exact Cartesian reference witness, including the rotation axes.
The polynomial check on the free chart is evidence, not a Lean proof. -/
def ReferenceVacuumGoal : Prop :=
  ∀ a b : ℝ, StationaryVacuum (reference a b) {x | 0 < r x}

/-- Uniform geometry for the actual metric, with tolerance selected
before the individual metric or its Killing germ. The horizon,
near-horizon collapsing cone and far region must all be accounted for. -/
def UniformGeometryGoal : Prop :=
  ∀ a b : ℝ, 0 < a^2 + b^2 → a^2*b^2 < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
      Close g (reference a b) (2+(1+a^2)*(1+b^2)) ε →
      (∀ x : Vec5, radius x = 1 → 0 < normal (g ∘ coords) x 0 ∧
        0 < ∑ i : Fin 4, x i.succ * pderiv5 i.succ
          (fun y => quadForm5 ((g ∘ coords) y) (normal (g ∘ coords) y)) x) ∧
      (∃ x : E, r x = 1 ∧ 0 < g x 0 0) ∧
      ∀ x : Vec5, 1 < radius x → strictLevel (g ∘ coords) x

/-- Stationary signed tube with an effective periodic action. The
tube need not be a radial band: in the paper construction it is a
common invariant transverse product. Only the exterior isometry is
required, while the fields and action are smooth through the horizon.
Primitivity is checked on the horizon itself. -/
def PeriodicCollar (g : MetricField) (U : Set E) : Prop :=
  ∃ (O : Set E) (F : ℝ → E → E),
    IsOpen O ∧ O ⊆ U ∧ (∀ x, r x = 1 → x ∈ O) ∧
    (∀ t, MapsTo (shift t) O O) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (univ ×ˢ O) ∧
    (∀ s, MapsTo (F s) O O) ∧
    (∀ s, MapsTo (F s) (O ∩ exterior) (O ∩ exterior)) ∧
    (∀ s, ∀ x, r x = 1 → r (F s x) = 1) ∧
    (∀ x ∈ O, F 0 x = x) ∧
    (∀ s t, ∀ x ∈ O, F (s+t) x = F s (F t x)) ∧
    (∀ x ∈ O, F 1 x = x) ∧
    (∀ s, (∀ x, r x = 1 → F s x = x) ↔ ∃ n : ℤ, s = n) ∧
    (∀ s t, ∀ x ∈ O, F s (shift t x) = shift t (F s x)) ∧
    ∀ s, ∀ x ∈ O ∩ exterior, ∀ u v,
      form (g (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v) = form (g x) u v

/-- Remaining compact torus and zero time-winding lift from a genuine
one-sided Killing germ. No action on the entire signed metric is assumed. -/
def TorusLiftGoal : Prop :=
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    (∃ x : E, r x = 1 ∧ 0 < g x 0 0) →
    (∃ δ : ℝ, 0 < δ ∧ band (1-δ) (1+δ) ⊆ coords ⁻¹' U ∧
      ∃ V : VecField5, ContDiffOn ℝ ∞ V (band (1-δ) (1+δ)) ∧
        stationaryOn V (band (1-δ) (1+δ)) ∧
        IsKillingField5 V (g ∘ coords) (band 1 (1+δ)) ∧
        ∀ x, radius x = 1 →
          (∃ h : ℝ, 0 < h ∧ V x = h • normal (g ∘ coords) x) ∧
          covDerivVec5 (g ∘ coords) V V x = V x) →
    PeriodicCollar g U

/-- Global radial continuation, completeness and exact period. The
full-shell continuation is an internal target still to be discharged,
not a hypothesis added to the public claim. -/
def GlobalRotationGoal : Prop :=
  ShellGoal →
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    (∀ x : Vec5, 1 < radius x → strictLevel (g ∘ coords) x) →
    (∃ R : ℝ, ∀ x : E, R ≤ r x → ∀ i j : I,
      |g x i j - (if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0)| < 1/20) →
    PeriodicCollar g U → ∃ F, Rotation g F

end TruthMines.Results.MyersPerryRigidity
