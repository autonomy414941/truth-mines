module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Polar
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Action
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.IntegralRiemann
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Projectivity

/-!
# Projective tori in the two weight-one slots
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

variable {X : Type} [AddCommGroup X] [Module ℚ X]
  [FiniteDimensional ℚ X] {J : Module.End ℝ (ℝ ⊗[ℚ] X)}


/-- Projective presentations for a weight-one space and its twisted dual. -/
structure Marking (H : Type) [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (J : End ℝ (ℝ ⊗[ℚ] H)) where
  left : Frame H J
  right : Frame (Dual ℚ H) (dualJ J)
  P : left.Presentation
  Q : right.Presentation

omit [FiniteDimensional ℚ X] in
theorem exists_presentation (F : Frame X J) (h : Polarizable J) : Nonempty F.Presentation := by
  obtain ⟨R⟩ := F.riemann h
  exact F.projective R.toHermitianPolarization

theorem exists_marking (h : ∀ z, J (J z) = -z) (hp : Polarizable J) :
    Nonempty (Marking X J) := by
  obtain ⟨F⟩ := frame_exists (finBasis ℚ X) h
  obtain ⟨G⟩ := frame_exists (finBasis ℚ (Dual ℚ X)) (dualJ_sq h)
  obtain ⟨P⟩ := exists_presentation F hp
  obtain ⟨Q⟩ := exists_presentation G (polarizable_dual hp)
  exact ⟨F,G,P,Q⟩

end

end TruthMines.ElevenTwist
