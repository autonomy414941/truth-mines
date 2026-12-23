module

public import TruthMines.KugaSatakeContractions.Comparison
public import TruthMines.KugaSatakeContractions.FixedTensor

/-!
# Changing the polarization without changing the vector input

Combine all choices of polynomial square root to recover the exact tensor
for the first polarization from a single prescribed tensor for the second.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

open scoped Polynomial

variable [FiniteDimensional ℚ V] {A : Module.End ℚ V}

theorem roots_recover (D : P.Aligned T) (hp : P.NegativeComplement)
    (ht : T.NegativeComplement) (ha : Frame.Compares (realForm q) (realForm r) (A.baseChange ℝ))
    {d : V} (hd : r d ≠ 0) (p : ℝ[X])
    (hs : ∀ x, polynomial (A.baseChange ℝ) p (polynomial (A.baseChange ℝ) p x) =
      A.baseChange ℝ x) : polynomial (A.baseChange ℝ) p ∈ recovers P T d := by
  let g := ha.isometry ht p hs
  have eg (x : Space V) : g x = polynomial (A.baseChange ℝ) p x := rfl
  let N : Normalizer A g := {
    S := p.support
    t := p.coeff
    expand := fun x => by
      rw [eg, polynomial_apply]
      simp only [LinearMap.baseChange_pow]
    square := ⟨A, hs⟩ }
  have hA : ScalarAt T.x T.y A := ha.common_scalar D hp
  obtain ⟨a, hx, hy⟩ := N.scalar hA
  have hv := Frame.scalar_volume D g a hx hy
  have hm : Matches T P (Spin.evenEquiv g) := by
    intro φ
    rw [N.match_volume T hA φ, hv]
  exact recover_isometry g hm hd

/-- The canonical tensor for q is in the rational span of the one
fixed canonical tensor for r, using only rational Hodge maps on the
two weight-one factors. The map on V is exactly the identity. -/
theorem unchanged_input (D : P.Aligned T) (hp : P.NegativeComplement)
    (ht : T.NegativeComplement) {d : V} (hd : r d ≠ 0) (e : V) :
    (fun x c => Spin.kappa q e x c) ∈ fixed P T d := by
  obtain ⟨A, hA⟩ := rational_comparison hp r
  have ha : Frame.Compares (realForm q) (realForm r) (A.baseChange ℝ) := hA
  exact recover_id (ha.span D hp ht (recovers P T d) (roots_recover D hp ht ha hd)) e

end Descent

end KS

end TruthMines.KugaSatakeContractions
