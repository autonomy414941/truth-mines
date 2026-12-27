module

public import TruthMines.Results.RingSpinMoments.Statement.Rotations
public import TruthMines.Results.RingSpinMoments.Statement.Spin
public import Mathlib.Data.Fintype.Pi

/-! Symbols of constant coefficient differential operators. The output has
one spatial index and one bivector index. The input has two extended
tensor slots and an arbitrary number of spatial derivatives. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev Word (d : ℕ) := Fin d → Axis

abbrev Operator (d : ℕ) :=
  Word d → Slot → Slot → Axis → Axis → Axis → ℂ

variable {d : ℕ}

/-- Contract only the tensor of derivative directions. -/
def monomial (n : Vec) (w : Word d) : ℂ := ∏ i, n (w i)

/-- Contraction with a one-form test vector and a decomposable
bivector, for one pair of input components. -/
def component (L : Operator d) (n z u v : Vec) (p q : Slot) : ℂ :=
  ∑ w, monomial n w * ∑ i, z i * ∑ j, ∑ k, L w p q i j k * (u j*v k-v j*u k)

/-- Symbol evaluated on a simple tensor of input vectors. -/
def symbol (L : Operator d) (n z u v : Vec) (a b : Lifted) : ℂ :=
  ∑ p, ∑ q, a p * b q * component L n z u v p q

/-- Invariance under the complexified spatial rotations on the symbol.
Only the rotations diagonal on a null pair are needed. No permutations
or trace restrictions on the operator are imposed. -/
def Isotropic (L : Operator d) : Prop :=
  ∀ (x y : Vec), Dual x y → ∀ (r : ℂ), r ≠ 0 →
    ∀ (n z u v : Vec) (a b : Lifted),
      symbol L (turn x y r n) (turn x y r z) (turn x y r u) (turn x y r v)
        (extendTurn x y r a) (extendTurn x y r b) = symbol L n z u v a b

end Kelvin

end TruthMines.Results.RingSpinMoments
