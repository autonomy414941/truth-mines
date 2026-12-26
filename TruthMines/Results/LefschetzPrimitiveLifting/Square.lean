module

public import TruthMines.Results.LefschetzPrimitiveLifting.Recurrence
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Rational correction of the lowering and of primitives

The rational double-commutator solution lets us correct primitives using
only the given operators. Uniqueness in the full algebra identifies the
corrected lowering with the ambient lowering.
-/

@[expose] public section

set_option autoImplicit false

open LinearMap LieAlgebra

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]

variable {h e f x : B}
variable [FiniteDimensional K B] {J : Ideal B} [J.IsTwoSided]

/-- In any sl₂ representation the double commutator is injective on
weight minus two, including for a trivial representation. -/
theorem exact_square_injective (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ = h) (hw : ⁅h, x⁆ = (-2 : K) • x) (heex : ⁅e, ⁅e, x⁆⁆ = 0) :
    x = 0 :=
  reflect_square he hf (J := ⊥) (by rw [hr, sub_self]; exact zero_mem _) hw heex

variable [Algebra ℚ B] [IsScalarTower ℚ K B] {R : Subalgebra ℚ B}

/-- For an exact triple a primitive class modulo a two-sided nilpotent
ideal admits an actual primitive lift in the same weight. -/
theorem exact_primitive_lift (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ = h) (hn : IsNilpotent J)
    (her : e ∈ R) (hfr : f ∈ R) (hxr : x ∈ R) (hx : ⁅h, x⁆ = 0) (hex : ⁅e, x⁆ ∈ J) :
    ∃ y ∈ R, ⁅h, y⁆ = 0 ∧ ⁅e, y⁆ = 0 ∧ x - y ∈ J := by
  have hx0 : ⁅h, x⁆ = (0 : K) • x := by rw [zero_smul, hx]
  have hzero : ⁅e, f⁆ - h ∈ J := by rw [hr, sub_self]; exact zero_mem _
  obtain ⟨z, hzr, hz, hz'⟩ := rational_solve_square he hf hzero hn her hfr (x := ⁅e, x⁆)
    (by simpa only [zero_add] using bracket_weight he hx0) (rational_bracket her hxr)
  refine ⟨x - ⁅e, z⁆, R.sub_mem hxr (rational_bracket her hzr), ?_, ?_, ?_⟩
  · rw [lie_sub, hx, bracket_weight he hz, neg_add_cancel, zero_smul, sub_zero]
  · rw [lie_sub, hz', sub_self]
  · rw [sub_sub_cancel]
    exact bracket_mem e (reflect_square he hf hzero hz (hz'.symm ▸ hex))

/-- An exact ambient lowering must lie in a subalgebra as soon as the
subalgebra admits a solution modulo a nilpotent ideal. -/
theorem lowering_of_approximation {C : Type*} [Ring C] [Algebra K C]
    [FiniteDimensional K C] (ρ : B →ₐ[K] C) {b : C}
    (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ - h ∈ J) (hn : IsNilpotent J)
    (her : e ∈ R) (hfr : f ∈ R)
    (hb : ⁅ρ h, b⁆ = (-2 : K) • b) (heb : ⁅ρ e, b⁆ = ρ h) :
    ∃ u ∈ R, ρ u = b := by
  obtain ⟨y, hyr, hy, hy'⟩ := rational_solve_square he hf hr hn her hfr he her
  have hρ : ∀ a d, ρ ⁅a, d⁆ = ⁅ρ a, ρ d⁆ := by
    intros; rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have he' : ⁅ρ h, ρ e⁆ = (2 : K) • ρ e := by rw [← hρ, he, map_smul]
  let u := (-2 : K) • y
  have hu : ⁅h, u⁆ = (-2 : K) • u := by
    unfold u
    rw [lie_smul, hy]
  have hue : ⁅e, ⁅e, u⁆⁆ = (-2 : K) • e := by
    unfold u
    rw [lie_smul, lie_smul, hy']
  refine ⟨u, ?_, sub_eq_zero.mp (exact_square_injective he' hb heb ?_ ?_)⟩
  · unfold u
    rw [neg_smul, two_smul]
    exact R.neg_mem (R.add_mem hyr hyr)
  · rw [lie_sub, ← hρ, hu, map_smul, hb, smul_sub]
  · rw [lie_sub, lie_sub, heb, ← hρ, ← hρ, hue, map_smul, ← lie_skew (ρ e) (ρ h),
      he', neg_smul, sub_self]

end
end TruthMines.Results.LefschetzPrimitiveLifting
