module

public import TruthMines.OddRamifiedKugaSatake.Retraction
public import TruthMines.OddRamifiedKugaSatake.TensorParts

/-!
# Exact rational transport of the standard Kuga–Satake tensors

For every oriented period frame in the distinguished eigenspace there
are four rational weight-one Hodge morphisms which recover the original
tensor for all auxiliary vectors and all inputs simultaneously. No
compatibility between rational Clifford centres is used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

variable {Q : QuadraticForm (E ℚ) V}

theorem tensor_real (Q : QuadraticForm (E ℚ) V) {N : ℚ} (w : Weights.Forward N)
    (e x : V) (c : even (original Q)) :
    backward Q w (realTensor (changed Q) w e x (direct Q w (realize (original Q) c))) =
      realize (original Q) (Spin.kappa (original Q) e x c) := by
  rw [realize_kappa]
  exact Spin.natural (normalize Q w) (inc e) (inc x) _

namespace Period

/-- The same four Hodge maps give a rational retraction and transport the
standard tensor with the prescribed auxiliary vector. -/
theorem rational_transport (D : Period Q) :
    ∃ F G : HodgeHom D.toFrame D.target, ∃ L M : HodgeHom D.target D.toFrame,
      (∀ c, L.rational (F.rational c) + (2 : ℚ) • M.rational (G.rational c) = c) ∧
      ∀ (e x : V) (c : even (original Q)),
        Spin.kappa (original Q) e x c =
          L.rational (tensorZero (changed Q) e x (F.rational c) +
            (2 : ℚ) • tensorOne (changed Q) e x (G.rational c)) +
          (2 : ℚ) • M.rational (tensorZero (changed Q) e x (G.rational c) +
            tensorOne (changed Q) e x (F.rational c)) := by
  obtain ⟨F, G, hf⟩ := D.direct_parts
  obtain ⟨L, M, hl⟩ := D.backward_parts
  refine ⟨F, G, L, M, hl.retraction hf (retract_real Q _) (retract_real Q _), ?_⟩
  intro e x c
  have pt := hl.compose ((tensor_parts (changed Q) e x).compose hf)
  exact pt.recover c (tensor_real Q _ e x c) (tensor_real Q _ e x c)

end Period

end KS

end TruthMines.OddRamifiedKugaSatake
