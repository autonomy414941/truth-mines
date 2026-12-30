module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Noisy

/-!
# A sharp rejection-odds inequality

The clean histories need not be eigenvectors. The cost of each trajectory
and record is its expectation with all fault labels set to zero. The sum
of their tilted weights times their rejection odds cannot exceed the
visible fault mass.
-/

@[expose] public section

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


def Run.mass (R : Run ι b d c q) (V : View b c q) (a : Bias c) (i : ι × Data c) : ℝ :=
  ‖tilt a V.reads i.2 * (R.amp i.1 * R.read i.1 i.2)‖^2

def Run.charge (R : Run ι b d c q) (H : Op (Space b d c q)) (i : ι × Data c) : ℝ :=
  energy H (fun p => if p.1 = 0 ∧ p.2.1 = i.2 then R.code i p.2.2 else 0)

def Run.budget (R : Run ι b d c q) (V : View b c q) (a : Bias c) : ℝ :=
  (∏ j ∈ V.reads, max 1 (‖a j‖^2)) * R.tail V.groups

/-- Terms of zero mass contribute zero. On every term of positive mass
the strict upper bound ensures an ordinary finite denominator. -/
def Claim.noisy_odds : Prop :=
  ∀ (ι : Type) [Fintype ι] (b d c q : ℕ) (R : Run ι b d c q), R.valid →
    ∀ (V : View b c q) (a : Bias c) (H : Op (Space b d c q)),
    effect H → V.supports H → R.corrects V.qubits →
    (∀ j, a j ≠ 0) → H *ᵥ R.history a = 0 →
    (∀ i, 0 < R.mass V a i → R.charge H i < 1) ∧
    (∑ i, R.mass V a i * (R.charge H i / (1 - R.charge H i))) ≤ R.budget V a ∧
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ R.price V a / (1 + R.price V a) ∧
      ∀ u, energy H (R.embed u) = e * vectorNormSq u

end
end TruthMines.Results.DistributedReadoutBarrier
