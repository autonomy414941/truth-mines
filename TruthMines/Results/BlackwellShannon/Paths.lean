module

public import TruthMines.Results.BlackwellShannon.Weights
public import TruthMines.Results.BlackwellShannon.Moments

/-!
# An overlap bound for each individual left message

The right terminal remembers its own input history and can compute
the corresponding active fraction. The left terminal's amplitudes
are fixed. This permits induction for each left message separately.
The child hypothesis applies because all right messages in the
current history class are decoded correctly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History
open TruthMines.BMC.Perfect (PowerBudget)

variable {A B J : Type}

def Funded (f : A → B → B) (L : A → B → ℝ) :=
  (∀ a b, 0 ≤ L a b) ∧ PowerBudget 3 f L

variable [Fintype B]

def Overlap (n : ℕ) (j : B → J) (f : A → B → B) (L : A → B → ℝ) (R : B → A → ℝ) : Prop :=
  ∀ a k, (∀ b ∈ group j k, f a b = b) →
    power (group j k).card * base^n ≤ ∑ b ∈ group j k, (L a b)^2 * R b a

def predict (rule : Rule) (j : B → J) (v : B → Bool) (b : B) :=
  rule.beta (Perfect.active j v (j b))

private def momentRule (rule : Rule) : Moments.Rule 3 where
  exponent := 10/9
  pos := by norm_num
  base := base
  nonneg := base_pos.le
  alpha := alpha
  beta := rule.beta
  fixed := alpha_valid
  valid := rule.valid
  bound := rule.bound

theorem paths (rule : Rule) {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (j : B → J) :
    ∃ (L : A → B → ℝ) (R : B → A → ℝ), Funded f L ∧ Funded (fun b a ↦ g a b) R ∧
      Overlap n j f L R :=
  Moments.paths (momentRule rule) talk j

end TruthMines.BMC.Asymmetric
