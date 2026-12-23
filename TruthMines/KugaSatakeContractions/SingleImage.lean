module

public import TruthMines.KugaSatakeContractions.SignExpansion
public import TruthMines.KugaSatakeContractions.Normalize
public import TruthMines.KugaSatakeContractions.Nonisotropic

/-!
# The whole quadratic algebra from a single conjugation

For a fixed nonzero e exactly two coordinates of d matter.
They control the coefficients of the identity and the comparison
by an invertible system over the rationals.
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

variable {A : Module.End ℚ V}

namespace Quadratic

def factor (D : Quadratic A) (r : QuadraticForm ℚ V) : ℚ :=
  Module.finrank ℚ (even r) / (16 * D.t)

theorem factor_ne [FiniteDimensional ℚ V] (D : Quadratic A) (r : QuadraticForm ℚ V) :
    D.factor r ≠ 0 := by
  let : FiniteDimensional ℚ (even r) := even_finite r
  have ht := D.trace_pos
  have hm : 0 < Module.finrank ℚ (even r) := Module.finrank_pos
  unfold factor
  positivity

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

theorem single_formula (U : even q ≃ₗ[ℚ] even r)
    (hu : ∀ c, D.direct hp h (realize q c) = realize r (U c))
    (hi : ∀ c, D.reverse hp h (realize r c) = realize q (U.symm c))
    (ht : T.NegativeComplement) (hd : 6 ≤ Module.finrank ℚ V) (e d x y : V) :
    single U e d x y = D.factor r *
      ((D.t * QuadraticMap.polar r (A e) d + 2 * D.n * QuadraticMap.polar r e d) *
          QuadraticMap.polar r x y +
       (D.t * QuadraticMap.polar r e d + 2 * QuadraticMap.polar r (A e) d) *
          QuadraticMap.polar r (A x) y) := by
  let : FiniteDimensional ℚ (even r) := even_finite r
  let : FiniteDimensional ℝ (even (realForm r)) :=
    Module.Finite.equiv (scalarEquiv r).toLinearEquiv
  have hm : Module.finrank ℝ (even (realForm r)) = Module.finrank ℚ (even r) := by
    simpa only [Module.finrank_baseChange] using
      (scalarEquiv r).toLinearEquiv.finrank_eq.symm
  apply (Rat.cast_injective (α := ℝ))
  rw [← real_single U _ _ hu hi, D.expansion hp h ht hd, hm,
    D.polar_iso hp h, D.polar_iso hp h, D.polar_iso hp h, D.polar_iso hp h,
    D.cancel_scale D.delta_sq, D.cancel_scale D.neg_sq, D.sum_values]
  simp only [factor, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_div]

/-- The space of contractions, with neither sums nor rational rescaling
and only the target auxiliary varying. -/
def ExactImage (U : even q ≃ₗ[ℚ] even r) (A : Module.End ℚ V) : Prop :=
  ∀ e : V, e ≠ 0 → ∀ b : V → V → ℚ,
    (∃ d, r d ≠ 0 ∧ ∀ x y, single U e d x y = b x y) ↔
    ∃ a c : ℚ, ∀ x y, b x y = QuadraticMap.polar r (a • x + c • A x) y

theorem exact_image (U : even q ≃ₗ[ℚ] even r)
    (hu : ∀ c, D.direct hp h (realize q c) = realize r (U c))
    (hi : ∀ c, D.reverse hp h (realize r c) = realize q (U.symm c))
    (ht : T.NegativeComplement) (hd : 6 ≤ Module.finrank ℚ V) :
    ExactImage U A := by
  intro e he b
  have hf := D.single_formula hp h U hu hi ht hd e
  constructor
  · rintro ⟨d, _, hdb⟩
    refine ⟨D.factor r *
      (D.t * QuadraticMap.polar r (A e) d + 2 * D.n * QuadraticMap.polar r e d),
      D.factor r * (D.t * QuadraticMap.polar r e d + 2 * QuadraticMap.polar r (A e) d), ?_⟩
    intro x y
    rw [← hdb, hf, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul]
    ring
  · rintro ⟨a, c, hbc⟩
    obtain ⟨p, w, hp', hw⟩ := D.solve_pair (a / D.factor r) (c / D.factor r)
    simp only [smul_eq_mul] at hp' hw
    obtain ⟨d, hr, hd₁, hd₂⟩ := D.auxiliary (rational_nondegenerate ht) hd he p w
    refine ⟨d, hr, ?_⟩
    intro x y
    rw [hf, hd₁, hd₂, hp', hw, hbc, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul]
    have hn := D.factor_ne r
    field_simp

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
