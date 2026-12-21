module

public import TruthMines.Estimation.Slopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A test along the affine multipliers of the algebra

Order at most two annihilates every triple commutator with
multiplications. Only the triples whose first two tests are the
same affine multiplier from the algebra are needed. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

/-- The order bound in the iterated commutator definition of
differential order. The three tests are arbitrary smooth functions. -/
def OrderTwo (E : Operators V) : Prop :=
  ∀ A ∈ E, ∀ g h k : Smooth V, ⁅⁅mult h, ⁅mult g, A⁆⁆, mult k⁆ = 0

def AffineTest (E : Operators V) : Prop :=
  ∀ v c, mult (affine v c) ∈ E → ∀ A ∈ E, ∀ g : Smooth V,
    ⁅⁅mult (affine v c), ⁅mult (affine v c), A⁆⁆, mult g⁆ = 0

variable {E : Operators V} {v : Space V} {c : ℝ} {a : E}

theorem OrderTwo.test (ho : OrderTwo E) : AffineTest E :=
  fun _ _ _ _ hA _ => ho _ hA _ _ _

theorem AffineTest.cube (ho : AffineTest E) (ha : a.val = mult (affine v c)) :
    ∀ b : E, ⁅a, ⁅a, ⁅a, b⁆⁆⁆ = 0 := by
  intro b
  rw [← lie_skew, neg_eq_zero]
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, ha]
  exact ho v c (ha ▸ a.property) b.val b.property _

theorem AffineTest.double (ho : AffineTest E) (ha : a.val = mult (affine v c)) (b : E) :
    ∃ g, (⁅a, ⁅a, b⁆⁆ : E).val = mult g := by
  refine ⟨_, mult_of_commuting _ ?_⟩
  intro g
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, ha]
  exact ho v c (ha ▸ a.property) b.val b.property _

variable [DecidableEq V] {L : Op V}

theorem Euclidean.first_affine (hL : Euclidean L) (v : Space V) (c : ℝ) (g : Smooth V) :
    ⁅⁅L, mult (affine v c)⁆, mult g⁆ = mult (D v g) := by
  rw [affine, mult_add, mult_const, lie_add, ← lie_skew L (c • 1), central, neg_zero,
    add_zero, hL.first]

/-- Apply the cube of ad a to [L,b]. Only the term with one
commutator on L and two on b survives the expansion. -/
theorem AffineTest.perpendicular (ho : AffineTest E)
    (hL : Euclidean L) (hl : L ∈ E) (ha : a.val = mult (affine v c))
    (b : E) {g : Smooth V} (hg : (⁅a, ⁅a, b⁆⁆ : E).val = mult g) : D v g = 0 := by
  let l : E := ⟨L, hl⟩
  have hc : ∀ y : E, ⁅⁅a, ⁅a, l⁆⁆, y⁆ = 0 := by
    intro y
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket,
      ha, ← lie_skew _ l.val, lie_neg, lie_skew]
    change ⁅⁅⁅L, mult (affine v c)⁆, mult (affine v c)⁆, y.val⁆ = 0
    rw [hL.first_affine, D_affine, mult_const, central]
  have hh := lower_commutator a l hc 2 b
  simp only [pow_succ', pow_zero, End.mul_apply, End.one_apply, ad_apply, ho.cube ha,
    lie_zero, zero_add] at hh
  have hz : ⁅⁅a, l⁆, ⁅a, ⁅a, b⁆⁆⁆ = 0 :=
    (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  rw [← lie_skew a l, neg_lie, neg_eq_zero] at hz
  have he := congrArg Subtype.val hz
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, ha, hg] at he
  apply mult_injective
  rw [mult_zero, ← hL.first_affine v c]
  exact he

end TruthMines.Estimation
