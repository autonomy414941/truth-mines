module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
import TruthMines.Results.VacuumBlackLensNonexistence.Witnesses
import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Assembly

/-!
# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence: Exported Theorem

Exports the sole public theorem `vacuumBlackLensNonexistence : Claim.vacuumBlackLensNonexistence`:
* nondegenerate (`κ > 0`) witness: 5D Schwarzschild–Tangherlini (`mpWitness 0`);
* degenerate (`κ = 0`) witness: 5D extremal equal-spin Myers–Perry (`mpWitness 1`);
* horizon classification (`S³` with no slice torus fixed points or `S¹ × S²` with one)
  and nontrivial lens-space exclusion (`¬ Nonempty (S.H ≃ₜ LensSpace p q)` for coprime `p ≥ 2`) assembled from the
  four manifold-to-Weyl reduction seams and `TruthMines.Results.WeylBlackLens.vacuumLens`.
-/

namespace TruthMines.Results.VacuumBlackLensNonexistence

public theorem vacuumBlackLensNonexistence : Claim.vacuumBlackLensNonexistence :=
  ⟨⟨mpWitness 0 (Or.inl rfl),
    by
      have hκ : (mpWitness 0 (Or.inl rfl)).κ = 1 := ite_eq_left rfl
      rw [hκ]
      exact zero_lt_one,
    ⟨Homeomorph.refl S3⟩⟩,
   ⟨mpWitness 1 (Or.inr rfl),
    ite_eq_right one_ne_zero,
    ⟨Homeomorph.refl S3⟩⟩,
   Reduction.vacuumBlackLensNonexistence_unconditional⟩

end TruthMines.Results.VacuumBlackLensNonexistence
