module

public import TruthMines.Results.ReciprocalIsotropy.Strong

/-!
# Sharpness on two nonorthogonal normals

For arbitrary positive weights the product of the projections at a
critical direction satisfies a fixed quadratic. Its two roots give
exactly the constant in the two-sided strong polarization theorem.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement Bool E)

local notation "u" => A.v true
local notation "v₀" => A.v false
local notation "g" => ⟪u,v₀⟫
local notation "a" => A.w true
local notation "b" => A.w false

private lemma dual_sq {i j : Bool} (h : i ≠ j) :
    ‖A.dual i j‖ ^ 2 = (1 - ⟪A.v i,A.v j⟫ ^ 2)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold dual
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    A.dual_left, A.dual_right h, mul_zero, sub_zero, mul_one]

private lemma nonparallel : 0 < 1 - g ^ 2 := by
  have hn : A.dual true false ≠ 0 := by
    intro he
    have := A.dual_right (show true ≠ false by decide)
    simp [he] at this
  have ht := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  rwa [A.dual_sq (by decide : true ≠ false), inv_pos] at ht

private lemma two_flats : A.flats = {univ} := by
  have he : A.flat true false = univ := by
    ext i
    cases i <;> simp [A.flat_left, A.flat_right]
  ext B
  rw [A.mem_flats, mem_singleton]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    cases i <;> cases j <;> first | contradiction | exact he | exact (A.flat_swap _ _).trans he
  · rintro rfl
    exact ⟨true, false, by decide, he⟩

private lemma two_mass : a + b = 1 := (Fintype.sum_bool _).symm.trans A.mass

theorem two_imbalance : A.imbalance = a * b * g ^ 2 / (1 - g ^ 2) := by
  have hp := A.nonparallel
  rw [imbalance, defect, A.two_flats, sum_singleton, weight, A.mass, div_one, energy,
    Fintype.sum_bool]
  simp only [force, Fintype.sum_bool, A.dual_self, smul_zero, zero_add, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    A.dual_sq (by decide : false ≠ true), A.dual_sq (by decide : true ≠ false)]
  simp [gramOff, real_inner_comm u]
  field_simp
  linear_combination a * b * g ^ 2 * A.two_mass

private def product (x : E) := ⟪u,x⟫ * ⟪v₀,x⟫

private lemma product_ne {x : E} (h : A.Critical x) : A.product x ≠ 0 :=
  mul_ne_zero (h.2.1 true) (h.2.1 false)

private lemma product_eq {x : E} (h : A.Critical x) :
    A.product x ^ 2 - g * A.product x = a * b * (1 - g ^ 2) := by
  have ht := congrArg (fun z => ⟪u,z⟫) h.2.2
  have hf := congrArg (fun z => ⟪v₀,z⟫) h.2.2
  simp [field, inner_add_right, real_inner_smul_right,
    A.unit, real_inner_comm u] at ht hf
  have h₁ : (A.product x - b * g) * ⟪u,x⟫ = a * ⟪v₀,x⟫ := by
    field_simp [h.2.1 true, h.2.1 false] at ht
    unfold product
    linarith only [ht]
  have h₂ : (A.product x - a * g) * ⟪v₀,x⟫ = b * ⟪u,x⟫ := by
    field_simp [h.2.1 true, h.2.1 false] at hf
    unfold product
    linarith only [hf]
  have he : (A.product x - b * g) * (A.product x - a * g) = a * b := by
    apply mul_right_cancel₀ (A.product_ne h)
    conv_lhs => rhs; unfold product
    rw [mul_mul_mul_comm, h₁, h₂, product]
    ring
  linear_combination he + g * A.product x * A.two_mass

private lemma two_deviation {x : E} (h : A.Critical x) :
    1 - A.potential x = 2 * a * b * g / A.product x := by
  have he := A.interaction_gramOff h.2.1
  rw [A.height_of_critical h, mul_one] at he
  rw [← he]
  simp [interaction, edge, gramOff, eta, h.2.2, h.1,
    real_inner_comm u, product, div_eq_mul_inv]
  ring

/-- For **every** pair of nonorthogonal normals, any critical pair
straddling one realizes equality with a strictly positive defect. -/
theorem sharp_two (hg : g ≠ 0) {x y : E} (hx : A.Critical x) (hy : A.Critical y)
    (hx' : A.potential x ≤ 1) (hy' : 1 ≤ A.potential y) :
    0 < A.imbalance ∧ (1 - A.potential x) * (A.potential y - 1) = 4 * A.imbalance := by
  have ha := A.pos true
  have hb := A.pos false
  have hp := A.nonparallel
  rw [A.two_imbalance]
  refine ⟨by positivity, ?_⟩
  have hn : A.product x ≠ A.product y := by
    intro h
    have he := A.two_deviation hx
    rw [h, ← A.two_deviation hy] at he
    have hz : 1 - A.potential x = 0 := by linarith
    rw [A.two_deviation hx] at hz
    exact div_ne_zero (mul_ne_zero (by positivity) hg) (A.product_ne hx) hz
  have hs : A.product x + A.product y = g := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination A.product_eq hx - A.product_eq hy
  have hxy : A.product x * A.product y = -(a * b * (1 - g ^ 2)) := by
    linear_combination A.product x * hs - A.product_eq hx
  rw [← neg_sub 1 (A.potential y), A.two_deviation hx, A.two_deviation hy,
    mul_neg, div_mul_div_comm, hxy]
  field_simp
  ring

end TruthMines.ReciprocalIsotropy.Arrangement
