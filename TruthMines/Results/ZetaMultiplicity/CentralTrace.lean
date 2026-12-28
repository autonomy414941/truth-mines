module

public import TruthMines.Results.ZetaMultiplicity.OddOrder
public import TruthMines.Results.ZetaMultiplicity.Gelfand
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.OddOrder
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Trace coordinates on centralizers in even characteristic

For commuting matrices x and y the cross product of their two trace
coordinates, taken against 1 and g, is tr(x⁻¹y) tr(g). This gives a
projective coordinate on every centralizer of an element of odd
order greater than one. A coset missing all involutions omits one
of the projective coordinates.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [CharP F 2]

abbrev tr (x : SL(2,F)) : F := x.val.trace

theorem tr_zero (x : SL(2,F)) : tr x = 0 ↔ x*x = 1 := by
  rw [tr, trace_fin_two, involution_iff, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

omit [CharP F 2] in
theorem tr_sum (x : SL(2,F)) : tr x • (1 : Matrix (Fin 2) (Fin 2) F) = x.val + (x⁻¹).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr, trace_fin_two, SpecialLinearGroup.coe_inv, adjugate_fin_two, add_comm]

theorem tr_comm {x y : SL(2,F)} (hc : Commute x y) :
    tr y • x.val + tr x • y.val = tr (x⁻¹*y) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  calc
    _ = x.val * (tr y • (1 : Matrix (Fin 2) (Fin 2) F)) +
        (tr x • (1 : Matrix (Fin 2) (Fin 2) F)) * y.val := by simp
    _ = _ := by
      simp only [tr_sum, Matrix.mul_add, Matrix.add_mul, ← SpecialLinearGroup.coe_mul,
        _root_.mul_inv_rev, inv_inv, hc.inv_right.eq]
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add, add_comm]

theorem tr_cross {x y : SL(2,F)} (hc : Commute x y) (g : SL(2,F)) :
    tr y * tr (g*x) + tr x * tr (g*y) = tr (x⁻¹*y) * tr g := by
  have hh := congrArg (fun z => Matrix.trace (g.val * z)) (tr_comm hc)
  simpa only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Matrix.mul_one, tr, SpecialLinearGroup.coe_mul] using hh

theorem comm_trans {x y z : SL(2,F)} (hx : tr x ≠ 0) (hy : Commute x y) (hz : Commute x z) :
    Commute y z := by
  have he := tr_comm hy
  have hu := congrArg (fun m => m * z.val) he
  have hl := congrArg (fun m => z.val * m) he
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hu
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hl
  have hh := hu.trans hl.symm
  rw [← SpecialLinearGroup.coe_mul, hz.eq, SpecialLinearGroup.coe_mul] at hh
  exact Subtype.ext (smul_right_injective _ hx (add_left_cancel hh))

variable [Fintype F]

theorem tr_ne_of_comm {x y : SL(2,F)} (hx : tr x ≠ 0) (hy : Commute x y) (hn : y ≠ 1) :
    tr y ≠ 0 := fun h => hx ((tr_zero x).mpr
      (central_involution ((tr_zero y).mp h) hn hy))

omit [Fintype F] [CharP F 2] in
theorem det_add_scalar (m : Matrix (Fin 2) (Fin 2) F) (u : F) :
    (m + u • (1 : Matrix (Fin 2) (Fin 2) F)).det = m.det + u*(u+m.trace) := by
  simp [det_fin_two, trace_fin_two]
  ring

omit [Fintype F] in
theorem tr_eq_of_comm {x y : SL(2,F)} (hx : tr x ≠ 0) (hc : Commute x y) (h : tr y = tr x) :
    y = x ∨ y = x⁻¹ := by
  let u := tr (x⁻¹*y) / tr x
  have he := tr_comm hc
  rw [h, ← smul_add] at he
  have hh : y.val = x.val + u • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have hu : x.val + y.val = u • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply smul_right_injective _ hx
      dsimp only
      rw [he, smul_smul, show tr x * u = _ from mul_div_cancel₀ _ hx]
    rw [← hu, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hd := y.prop
  change y.val.det = 1 at hd
  rw [hh, det_add_scalar, x.prop, add_eq_left] at hd
  rcases mul_eq_zero.mp hd with hu|hu
  · left
    exact Subtype.ext (by rw [hh,hu,zero_smul,add_zero])
  · right
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hu
    change u = tr x at hu
    exact Subtype.ext (by rw [hh,hu,tr_sum,← add_assoc,CharTwo.add_self_eq_zero,zero_add])

end TruthMines.ZetaMultiplicity.Split
