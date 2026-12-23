module

public import TruthMines.OddRamifiedKugaSatake.RealMultiplication

/-!
# Explicit embedding of the twist in three hyperbolic planes and a line

We use the convention q(x,y) = 2xy on a hyperbolic plane. No
extension of the ground field or choice of square roots is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

variable {K : Type*} [Field K]

/-- Three hyperbolic planes and a line of norm -m. -/
def seven (m : K) : QuadraticForm K (Fin 7 → K) :=
  (2 : K) • (QuadraticMap.proj 0 1 + QuadraticMap.proj 2 3 + QuadraticMap.proj 4 5) -
    m • QuadraticMap.proj 6 6

theorem seven_apply (m : K) (w : Fin 7 → K) :
    seven m w = 2 * (w 0 * w 1 + w 2 * w 3 + w 4 * w 5) - m * (w 6 * w 6) := rfl

/-- Three hyperbolic planes and a negative unit line. -/
abbrev kummer (K : Type*) [Field K] := seven (1 : K)

theorem kummer_apply (w : Fin 7 → K) :
    kummer K w = 2 * (w 0 * w 1 + w 2 * w 3 + w 4 * w 5) - w 6 * w 6 := by
  rw [kummer, seven_apply, one_mul]

variable [CharZero K]

/-- A rational isometry of the twisted transfer into the seven-space. -/
@[simps apply]
def toKummer (u : K) : twist u →qᵢ kummer K where
  toFun v := ![2 * (v 0).im - ((v 2).re + 2 * u * (v 2).im),
    2 * (v 0).im + ((v 2).re + 2 * u * (v 2).im), -4 * ((v 1).re - (v 1).im),
    (v 1).re - 2 * (v 1).im, (v 2).im, -2 * (1 - 2 * u ^ 2) * (v 2).im,
    2 * ((v 0).re - 2 * (v 0).im)]
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a v := by
    funext i
    fin_cases i <;> simp <;> ring
  map_app' v := by
    rw [kummer_apply, twist_apply]
    simp
    ring

/-- Recovery of the three original elements of the quadratic algebra. -/
def recover (u : K) (w : Fin 7 → K) : Fin 3 → E K :=
  ![⟨(w 6 + w 0 + w 1) / 2, (w 0 + w 1) / 4⟩, ⟨-w 2 / 2 - w 3, -w 2 / 4 - w 3⟩,
    ⟨(w 1 - w 0) / 2 - 2 * u * w 4, w 4⟩]

theorem recover_left (u : K) : Function.LeftInverse (recover u) (toKummer u) := by
  intro v
  funext i
  fin_cases i <;> apply QuadraticAlgebra.ext <;> simp [recover] <;> ring

theorem toKummer_injective (u : K) : Function.Injective (toKummer u) :=
  (recover_left u).injective

end RM

end TruthMines.OddRamifiedKugaSatake
