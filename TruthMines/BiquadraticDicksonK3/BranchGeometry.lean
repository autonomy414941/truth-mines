module

public import TruthMines.BiquadraticDicksonK3.Nodes
public import TruthMines.BiquadraticDicksonK3.Discriminant
public import TruthMines.BiquadraticDicksonK3.Hessian
public import TruthMines.BiquadraticDicksonK3.Rigidity
import Mathlib.Tactic.NormNum

/-!
# Branch geometry of the double planes

For each nonzero leading coefficient the marked branch pair recovers
both parameters up to simultaneous sign. We record the derivative
tests also on the critical lines, so no genericity assumption is needed
for the Hessian and contact statements.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K]

/-- A list of derivative and point-count conclusions. -/
structure BranchGeometry (b c : K) : Prop where
  affine_eq : ∀ x r : K, r * quintic b c x r 1 = rhs b c x r
  projective_equivalence : ∀ B C : K, B ≠ 0 →
    (Equivalent b c B C ↔ (B = b ∧ C = c) ∨ (B = -b ∧ C = -c))
  infinity : ∀ x r : K, quintic b c x r 0 = 0 →
    x = 0 ∧ (r = 0 ∨ dzQ b c x r 0 ≠ 0)
  hessian : ∀ x r : K, dxQ b c x r 1 = 0 → drQ b c x r 1 = 0 →
    dxxQ b c x r * drrQ b c x r - dxrQ b c x r ^ 2 ≠ 0
  contact : ∀ x : K, drQ b c x 0 1 ≠ 0 ∧ (dxQ b c x 0 1 = 0 → dxxQ b c x 0 ≠ 0)
  smooth : Good b c → ∀ x r z : K, quintic b c x r z = 0 →
    dxQ b c x r z = 0 → drQ b c x r z = 0 → dzQ b c x r z = 0 →
    x = 0 ∧ r = 0 ∧ z = 0
  transverse : Good b c → ∀ x : K, quintic b c x 0 1 = 0 → dxQ b c x 0 1 ≠ 0
  five : Good b c → {x : K | quintic b c x 0 1 = 0}.ncard = 5

theorem branch_geometry [CharZero K] [IsAlgClosed K] {b : K} (hb : b ≠ 0) (c : K) :
    BranchGeometry b c where
  affine_eq := line_times_quintic b c
  projective_equivalence _ _ hB := equivalent_iff hb hB
  infinity x r h := by
    have he : x = 0 := by simpa [quintic] using h
    subst x
    refine ⟨rfl, or_iff_not_imp_left.mpr ?_⟩
    intro hr
    rw [eval_dzQ]
    exact mul_ne_zero hb (pow_ne_zero _ hr)
  hessian _ _ := hessian_ne hb
  contact x := ⟨by rw [drQ_line]; exact mul_ne_zero (by norm_num) hb, critical_x_simple⟩
  smooth h _ _ _ := h.nonsingular
  transverse h _ := h.transverse
  five h := h.five


end TruthMines.BiquadraticDicksonK3
