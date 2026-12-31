module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
import TruthMines.Results.VacuumBlackLensNonexistence.Witnesses
import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Assembly

/-!
# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence: Exported Theorem

Exports the sole public theorem `vacuumBlackLensNonexistence : Claim.vacuumBlackLensNonexistence`:
* nondegenerate (`κ > 0`) witness: 5D Schwarzschild–Tangherlini (`mpWitness 0`);
* degenerate (`κ = 0`) witness: 5D extremal equal-spin Myers–Perry (`mpWitness 1`);
* unconditional horizon classification (`S³` or `S¹ × S²`) and nontrivial lens-space
  exclusion (`¬ Nonempty (S.H ≃ₜ LensSpace p q)` for coprime `p ≥ 2`) assembled from the
  four manifold-to-Weyl reduction seams and `TruthMines.Results.WeylBlackLens.vacuumLens`.
-/

namespace TruthMines.Results.VacuumBlackLensNonexistence

public theorem vacuumBlackLensNonexistence : Claim.vacuumBlackLensNonexistence :=
  ⟨⟨mpWitness 0 (Or.inl rfl), by simp [mpWitness], ⟨Homeomorph.refl S3⟩⟩,
   ⟨mpWitness 1 (Or.inr rfl), by simp [mpWitness], ⟨Homeomorph.refl S3⟩⟩,
   Reduction.vacuumBlackLensNonexistence_unconditional⟩

end TruthMines.Results.VacuumBlackLensNonexistence
