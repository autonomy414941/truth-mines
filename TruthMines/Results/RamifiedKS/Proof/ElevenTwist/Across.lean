module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.PartnerBasis
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Period
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SectionsExist

/-!
# Fixed-surface comparison at all the simultaneous obstruction primes

No local sign or splitting restriction on the weight-one comparison
is imposed. The Chern classes live on actual products of the given
smooth manifold and the two projective tori.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct
open Module

attribute [local instance] torusChartedSpace torus_isRealManifold
attribute [local instance] closedGroup

variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {I S : Type} [Fintype I] [Fintype S]
  (P : Coordinates I X) (β : S → DR T X 2) (z : S → Six)
attribute [local instance] finite_even

namespace Bend.Pencil

abbrev q (t n : ℕ) := form ℚ (firstForm t n)
abbrev r (t n : ℕ) := form ℚ (secondForm t n)

theorem compare (t n : ℕ) {v w : Six} (hv : q t n v ≠ 0) (hw : r t n w ≠ 0)
    {x y : ℝ ⊗[ℚ] Six} {u : ℝ} (hu : u^2 = 5)
    (hx : ElevenTwist.D.baseChange ℝ x = u • x) (hy : ElevenTwist.D.baseChange ℝ y = u • y)
    (hxy : UnitPlane (q t n) x y) :
    ∃ l : ℝ, 0 < l ∧ UnitPlane (r t n) (l • x) (l • y) ∧
      Nonempty (Marking (H (q t n)) (rotation (q t n) x y)) ∧
      Nonempty (Marking (H (r t n)) (rotation (r t n) (l • x) (l • y))) ∧
      ∀ (M : Marking (H (q t n)) (rotation (q t n) x y))
        (N : Marking (H (r t n)) (rotation (r t n) (l • x) (l • y))),
      Represents M P β (fun i => κ (q t n) v (z i)) ↔
        Represents N P β (fun i => κ (r t n) w (z i)) := by
  have he : Twists (q t n) (r t n) ElevenTwist.D ElevenTwist.C ElevenTwist.B 5 :=
    twist_pair _ _
  obtain ⟨b⟩ := signature (height t) (n^2*height t) (height_pos t)
  obtain ⟨_,j,_,_,_,_,hm⟩ := he.forward.compares he.backward he.left he.right he.pos hv hw
  obtain ⟨l,_,hr,_,hj,_⟩ := hm x y u (by push_cast;exact hu) hx hy hxy
  exact he.period P β z hv hw (by push_cast;exact hu) hx hy hxy
    ((b.polarizable hr).transfer j.symm hj)

end Bend.Pencil

end

end TruthMines.ElevenTwist
