module

public import TruthMines.Results.LefschetzPrimitiveLifting.Strings
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Solving the double commutator

The two opposite squares are injective on their weight spaces. Their
composition on weight two is therefore surjective as well.
-/

@[expose] public section

set_option autoImplicit false

open LinearMap LieAlgebra

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]

local notation "D" => ad K B
variable {h e f x : B}

omit [CharZero K] in
theorem square_grade (hf : ⁅h, f⁆ = (-2 : K) • f) (hx : ⁅h, x⁆ = (2 : K) • x) :
    ⁅h, ⁅f, ⁅f, x⁆⁆⁆ = (-2 : K) • ⁅f, ⁅f, x⁆⁆ := by
  rw [bracket_weight hf (bracket_weight hf hx), add_neg_cancel, zero_add]

variable [FiniteDimensional K B] {J : Ideal B} [J.IsTwoSided]

/-- Numerically correct lowers already force a hard Lefschetz isomorphism
in the two adjoint weights on the entire associative algebra. -/
theorem solve_square (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ - h ∈ J) (hn : IsNilpotent J)
    (hx : ⁅h, x⁆ = (2 : K) • x) :
    ∃ y : B, ⁅h, y⁆ = (-2 : K) • y ∧ ⁅e, ⁅e, y⁆⁆ = x := by
  let W := Module.End.eigenspace (D h) (2 : K)
  let g := (D e ^ 2) * (D f ^ 2)
  have gmem (a : B) (ha : a ∈ W) : g a ∈ W := by
    replace ha : ⁅h, a⁆ = (2 : K) • a := Module.End.mem_eigenspace_iff.mp ha
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅h, ⁅e, ⁅e, ⁅f, ⁅f, a⁆⁆⁆⁆⁆ = (2 : K) • ⁅e, ⁅e, ⁅f, ⁅f, a⁆⁆⁆⁆
    rw [bracket_weight he (bracket_weight he (square_grade hf ha)), neg_add_cancel, zero_add]
  have ginj : Function.Injective (g.restrict gmem) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hz' : ⁅h, z.val⁆ = (2 : K) • z.val := Module.End.mem_eigenspace_iff.mp z.property
    apply Subtype.ext
    have hw : ⁅h, z.val⁆ = ((2 : ℕ) : K) • z.val := by simpa using hz'
    have hfz : ⁅-h, (D f ^ 2) z.val⁆ = ((2 : ℕ) : K) • (D f ^ 2) z.val := by
      simpa only [pow_two, Module.End.mul_apply, ad_apply, Nat.cast_ofNat]
        using swap_grade (square_grade hf hz')
    apply injective_power he hf hr hn hw le_rfl
    apply injective_power (swap_grade hf) (swap_grade' he) (swap_error hr) hn hfz le_rfl
    exact congrArg Subtype.val hz
  obtain ⟨a, ha⟩ := (IsArtinian.surjective_of_injective_endomorphism _ ginj)
    (⟨x, Module.End.mem_eigenspace_iff.mpr hx⟩ : W)
  have hw : ⁅h, a.val⁆ = (2 : K) • a.val := Module.End.mem_eigenspace_iff.mp a.property
  refine ⟨⁅f, ⁅f, a.val⁆⁆, square_grade hf hw, ?_⟩
  simpa only [g, restrict_apply, pow_two, Module.End.mul_apply, ad_apply]
    using congrArg Subtype.val ha

/-- In any sl₂ representation the double commutator is injective on
weight minus two, including for a trivial representation. -/
theorem exact_square_injective (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ = h) (hw : ⁅h, x⁆ = (-2 : K) • x) (heex : ⁅e, ⁅e, x⁆⁆ = 0) :
    x = 0 :=
  reflect_square he hf (J := ⊥) (by rw [hr, sub_self]; exact zero_mem _) hw heex

/-- For an exact triple a primitive class modulo a two-sided nilpotent
ideal admits an actual primitive lift in the same weight. -/
theorem exact_primitive_lift (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ = h) (hn : IsNilpotent J)
    (hx : ⁅h, x⁆ = 0) (hex : ⁅e, x⁆ ∈ J) :
    ∃ y : B, ⁅h, y⁆ = 0 ∧ ⁅e, y⁆ = 0 ∧ x - y ∈ J := by
  have hx0 : ⁅h, x⁆ = (0 : K) • x := by rw [zero_smul, hx]
  have hxr : ⁅e, f⁆ - h ∈ J := by rw [hr, sub_self]; exact zero_mem _
  obtain ⟨z, hz, hz'⟩ := solve_square he hf hxr hn (x := ⁅e, x⁆)
    (by simpa only [zero_add] using bracket_weight he hx0)
  refine ⟨x - ⁅e, z⁆, ?_, ?_, ?_⟩
  · rw [lie_sub, hx, bracket_weight he hz, neg_add_cancel, zero_smul, sub_zero]
  · rw [lie_sub, hz', sub_self]
  · rw [sub_sub_cancel]
    exact bracket_mem e (reflect_square he hf hxr hz (hz'.symm ▸ hex))

/-- An exact ambient lowering must lie in a subalgebra as soon as the
subalgebra admits a solution modulo a nilpotent ideal. -/
theorem lowering_of_approximation {C : Type*} [Ring C] [Algebra K C]
    [FiniteDimensional K C] (ρ : B →ₐ[K] C) {b : C}
    (he : ⁅h, e⁆ = (2 : K) • e) (hf : ⁅h, f⁆ = (-2 : K) • f)
    (hr : ⁅e, f⁆ - h ∈ J) (hn : IsNilpotent J)
    (hb : ⁅ρ h, b⁆ = (-2 : K) • b) (heb : ⁅ρ e, b⁆ = ρ h) :
    ∃ u : B, ρ u = b := by
  obtain ⟨y, hy, hy'⟩ := solve_square he hf hr hn he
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
  refine ⟨u, sub_eq_zero.mp (exact_square_injective he' hb heb ?_ ?_)⟩
  · rw [lie_sub, ← hρ, hu, map_smul, hb, smul_sub]
  · rw [lie_sub, lie_sub, heb, ← hρ, ← hρ, hue, map_smul, ← lie_skew (ρ e) (ρ h),
      he', neg_smul, sub_self]

end
end TruthMines.Results.LefschetzPrimitiveLifting
