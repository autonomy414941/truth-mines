module

public import TruthMines.OddRamifiedKugaSatake.Aligned
public import TruthMines.OddRamifiedKugaSatake.MetricSpectrum
public import TruthMines.OddRamifiedKugaSatake.SquareSpan

/-!
# The comparison of two polarized period metrics

The rational comparison on the indefinite forms also compares
their associated positive metrics. This forces a real positive
eigenbasis, independently of the Hodge endomorphism algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

variable {P : Frame q} {T : Frame r} {A : Module.End ℝ U}

/-- A represents the second polar form via the first. -/
def Compares (q r : QuadraticForm ℝ U) (A : Module.End ℝ U) : Prop :=
  ∀ x y, QuadraticMap.polar q (A x) y = QuadraticMap.polar r x y

namespace Compares

theorem swap (h : Compares q r A) (x y : U) :
    QuadraticMap.polar q x (A y) = QuadraticMap.polar r x y := by
  rw [QuadraticMap.polar_comm, h _ _, QuadraticMap.polar_comm]

theorem metric (h : Compares q r A) (D : Aligned P T) (x y : U) :
    P.metric (A x) y = T.metric x y := by
  rw [Frame.metric, Frame.metric, h.swap, h.swap, h _ _, ← D.pair_x y, ← D.pair_y y,
    D.first, D.second]
  simp only [QuadraticMap.polar_smul_left, smul_eq_mul]
  ring

theorem metric_symmetric (h : Compares q r A) (D : Aligned P T) (x y : U) :
    P.metric (A x) y = P.metric x (A y) := by
  rw [h.metric D, P.metric_comm x, h.metric D, T.metric_comm]

theorem metric_positive (h : Compares q r A) (D : Aligned P T)
    (hn : T.NegativeComplement) (z : U) (hz : z ≠ 0) : 0 < P.metric (A z) z := by
  rw [h.metric D]
  exact metric_pos hn hz

theorem injective (h : Compares q r A) (hn : T.NegativeComplement) :
    Function.Injective A := by
  intro x y e
  apply polar_detect hn
  intro w
  rw [← h _ _, ← h _ _, e]

theorem common_scalar (h : Compares q r A) (D : Aligned P T) (hn : P.NegativeComplement) :
    ∃ a : ℝ, A T.x = a • T.x ∧ A T.y = a • T.y := by
  refine ⟨(D.factor ^ 2)⁻¹, polar_detect hn ?_, polar_detect hn ?_⟩
  · intro w
    rw [h _ _, QuadraticMap.polar_smul_left, smul_eq_mul]
    have e : QuadraticMap.polar q T.x w = D.factor ^ 2 * QuadraticMap.polar r T.x w := by
      rw [D.first, QuadraticMap.polar_smul_left, smul_eq_mul, ← D.pair_x w, D.first]
      ring
    rw [e, inv_mul_cancel_left₀ (pow_ne_zero _ D.pos.ne')]
  · intro w
    rw [h _ _, QuadraticMap.polar_smul_left, smul_eq_mul]
    have e : QuadraticMap.polar q T.y w = D.factor ^ 2 * QuadraticMap.polar r T.y w := by
      rw [D.second, QuadraticMap.polar_smul_left, smul_eq_mul, ← D.pair_y w, D.second]
      ring
    rw [e, inv_mul_cancel_left₀ (pow_ne_zero _ D.pos.ne')]

/-- Every real submodule containing all polynomial square roots of
the comparison contains the identity. -/
theorem span [FiniteDimensional ℝ U] (h : Compares q r A)
    (D : Aligned P T) (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (M : Submodule ℝ (Module.End ℝ U))
    (hm : ∀ p, (∀ x, Descent.polynomial A p (Descent.polynomial A p x) = A x) →
      Descent.polynomial A p ∈ M) : (LinearMap.id : Module.End ℝ U) ∈ M := by
  obtain ⟨b, a, he, ha⟩ := P.eigenbasis hp A (h.metric_symmetric D)
    (h.metric_positive D ht)
  exact Descent.identity_of_roots b a he ha M hm

end Compares

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
