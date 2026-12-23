module

public import TruthMines.OddRamifiedKugaSatake.RealMultiplication
public import TruthMines.OddRamifiedKugaSatake.Ramification

/-!
# Diagonal coordinates on the rational trace space

The linear isometry is explicit over any characteristic-zero field.
The last coordinate is the negative unit direction used in the
representation of the even Clifford algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

variable {K : Type*} [Field K] [CharZero K]

/-- Coordinates which exhibit a hyperbolic plane and its four-dimensional
orthogonal complement. -/
def basisChange (u : K) : (Fin 3 → E K) ≃ₗ[K] (Fin 5 → K) × K where
  toFun v := (![(v 0).re + 2 * (v 0).im, 2 * (v 1).im, (v 1).re - 2 * (v 1).im,
    (v 2).re + (1 + 2 * u) / (1 + u) * (v 2).im, (v 2).im], (v 0).re - 2 * (v 0).im)
  invFun w := ![⟨(w.1 0 + w.2) / 2, (w.1 0 - w.2) / 4⟩,
    ⟨w.1 2 + w.1 1, w.1 1 / 2⟩, ⟨w.1 3 - (1 + 2 * u) / (1 + u) * w.1 4, w.1 4⟩]
  map_add' v w := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp <;> ring
    · simp
      ring
  map_smul' c v := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp <;> ring
    · simp
      ring
  left_inv v := by
    funext i
    fin_cases i <;> apply QuadraticAlgebra.ext <;> simp
    ring
  right_inv w := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp <;> ring
    · simp
      ring

/-- Identification of the original trace form with the form used for
the two local Clifford representations. -/
def diagonalize (u : K) (h : 1 + u ≠ 0) :
    (transfer u).IsometryEquiv (Spin.source u) where
  __ := basisChange u
  map_app' v := by
    change Spin.source u (basisChange u v) = transfer u v
    rw [Spin.source, Spin.six_apply, transfer_apply]
    simp [basisChange, Spin.disc]
    field_simp
    ring

end RM

end TruthMines.OddRamifiedKugaSatake
