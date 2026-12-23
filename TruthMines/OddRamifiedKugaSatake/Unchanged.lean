module

public import TruthMines.OddRamifiedKugaSatake.Adjoint
public import TruthMines.OddRamifiedKugaSatake.PolynomialIsometry
public import TruthMines.OddRamifiedKugaSatake.Recover

/-!
# Exact Kuga–Satake tensor compatibility for every change of polarization

The comparison of two polarizations of a K3-type Hodge structure
has positive spectrum. Each polynomial square root contributes a
rational tensor identity, and the span of these roots contains the
identity. The resulting compositions leave the vector input alone.
The theorem does not impose a similarity or real multiplication
hypothesis.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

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

/-- Rational compatibility is symmetric in the two polarizations. -/
theorem two_way (D : P.Aligned T) (hp : P.NegativeComplement)
    (ht : T.NegativeComplement) {e d : V} (he : q e ≠ 0) (hd : r d ≠ 0) :
    (fun x c => Spin.kappa q e x c) ∈ fixed P T d ∧
    (fun x c => Spin.kappa r d x c) ∈ fixed T P e :=
  ⟨unchanged_input D hp ht hd e, unchanged_input D.reverse ht hp he d⟩

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
