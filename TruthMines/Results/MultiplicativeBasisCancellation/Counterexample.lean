/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MultiplicativeBasisCancellation.Obstruction

@[expose] public section
namespace TruthMines.Results.MultiplicativeBasisCancellation

noncomputable section

/-- Adjoining a scalar idempotent gives a multiplicative basis in every
dimension at least three, although none exists before the adjunction. -/
theorem counterexamples (m : ℕ) :
    ∃ μ : BilinearProduct ℂ ((Fin 3 → ℂ) × (Fin m → ℂ)),
      ¬HasMultiplicativeBasis μ ∧ HasMultiplicativeBasis (directProduct μ (scalarProduct ℂ)) := by
  let z : BilinearProduct ℂ (Fin m → ℂ) := 0
  refine ⟨directProduct op3 z,fun hz => op3_noMB (zero_cancel op3 hz),?_⟩
  have h := directProduct_has op3_direct_has (zero_has (K := ℂ) m)
  let e : ((V3 × ℂ) × (Fin m → ℂ)) ≃ₗ[ℂ] ((V3 × (Fin m → ℂ)) × ℂ) :=
    (LinearEquiv.prodAssoc ℂ V3 ℂ (Fin m → ℂ)).trans
      ((LinearEquiv.refl ℂ V3).prodCongr (LinearEquiv.prodComm ℂ ℂ (Fin m → ℂ))) |>.trans
      (LinearEquiv.prodAssoc ℂ V3 (Fin m → ℂ) ℂ).symm
  exact transport e (fun _ _ => rfl) h

end
end TruthMines.Results.MultiplicativeBasisCancellation
