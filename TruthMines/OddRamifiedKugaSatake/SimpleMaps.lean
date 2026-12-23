module

public import TruthMines.OddRamifiedKugaSatake.Rotation
public import TruthMines.OddRamifiedKugaSatake.Full

/-!
# Simplicity for transcendental periods

A nonzero rational Hodge map between two periods with no rational
(1,1) classes is an isomorphism. Neither equal dimensions nor
compatibility of the polarizations is assumed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}


/-- Weight-two Hodge morphism on the rational vector spaces. -/
def HodgeMap (P : Frame (realForm q)) (T : Frame (realForm r)) (f : V →ₗ[ℚ] W) : Prop :=
  P.Morphism T (f.baseChange ℝ)

variable {f : V →ₗ[ℚ] W}

theorem invert_pair {a b x y : ℝ} (h : 0 < a ^ 2 + b ^ 2)
    (hx : a * x - b * y = 0) (hy : b * x + a * y = 0) : x = 0 ∧ y = 0 := by
  have ex : (a ^ 2 + b ^ 2) * x = 0 := by linear_combination a * hx + b * hy
  have ey : (a ^ 2 + b ^ 2) * y = 0 := by linear_combination a * hy - b * hx
  exact ⟨(mul_eq_zero.mp ex).resolve_left h.ne', (mul_eq_zero.mp ey).resolve_left h.ne'⟩

namespace HodgeMap

theorem nonzero_axes [FiniteDimensional ℚ V] (h : HodgeMap P T f)
    (hp : P.Full) (hf : f ≠ 0) :
    ∃ a b : ℝ, 0 < a ^ 2 + b ^ 2 ∧ f.baseChange ℝ P.x = a • T.x + b • T.y ∧
      f.baseChange ℝ P.y = (-b) • T.x + a • T.y := by
  obtain ⟨a, b, hx, hy⟩ := h.1
  refine ⟨a, b, ?_, hx, hy⟩
  by_contra! hn
  have ha : a = 0 := by nlinarith [sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  apply hf
  apply hp.maps
  · rw [hx, ha, hb, zero_smul, zero_smul, add_zero]
    simp
  · rw [hy, ha, hb, neg_zero, zero_smul, zero_smul, add_zero]
    simp

theorem injective [FiniteDimensional ℚ V] (h : HodgeMap P T f)
    (hp : P.Full) (hf : f ≠ 0) : Function.Injective f := by
  obtain ⟨a, b, hpos, hx, hy⟩ := h.nonzero_axes hp hf
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hc := Frame.Morphism.coordinates h hx hy (inc v)
  rw [show f.baseChange ℝ (inc v) = inc (f v) from LinearMap.baseChange_tmul _ _ _,
    hv, map_zero, QuadraticMap.polar_zero_right, QuadraticMap.polar_zero_right] at hc
  obtain ⟨hx', hy'⟩ := invert_pair hpos hc.1.symm hc.2.symm
  exact hp v hx' hy'

theorem surjective [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] (h : HodgeMap P T f)
    (hp : P.Full) (ht : T.Full) (hf : f ≠ 0) : Function.Surjective f := by
  obtain ⟨a, b, hpos, hx, hy⟩ := h.nonzero_axes hp hf
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  change g.comp f = 0 at hg
  have he (z : Space V) : evaluateReal g (f.baseChange ℝ z) = 0 := by
    rw [← evaluateReal_comp, hg, evaluateReal_zero]
  have ex := he P.x
  have ey := he P.y
  rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ex
  rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ey
  obtain ⟨hx', hy'⟩ := invert_pair (a := a) (b := -b)
    (x := evaluateReal g T.x) (y := evaluateReal g T.y) (by rwa [neg_sq])
    (by rw [neg_mul, sub_neg_eq_add, ex]) ey
  exact ht.functionals hx' hy'

theorem bijective [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] (h : HodgeMap P T f)
    (hp : P.Full) (ht : T.Full) (hf : f ≠ 0) : Function.Bijective f :=
  ⟨h.injective hp hf, h.surjective hp ht hf⟩

end HodgeMap
end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
