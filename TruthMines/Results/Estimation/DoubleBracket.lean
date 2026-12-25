module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering an element from double brackets

The case of the Jacobson–Morozov image property needed here only
involves endomorphisms of cube zero. Construct the double bracket
explicitly in the endomorphism ring and transfer it by trace duality
to a Lie algebra with nondegenerate Killing form. -/

@[expose] public noncomputable section

open scoped Classical
open Finset LieAlgebra Module LinearMap
namespace TruthMines.Results.Estimation


attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem innerInverse (X : End ℝ V) : ∃ f : End ℝ V, X * f * X = X := by
  obtain ⟨g, hg⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  obtain ⟨p, hp⟩ := X.range.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr X.range.subtype_injective)
  refine ⟨g ∘ₗ p, ?_⟩
  ext v
  have hh (w : X.range) : X (g w) = w :=
    congrArg Subtype.val (LinearMap.congr_fun hg w)
  change X (g ((p ∘ₗ X.range.subtype) (X.rangeRestrict v))) = _
  rw [hp, id_apply, hh]
  rfl

private theorem matrix_double {X : End ℝ V} (hx : X * X * X = 0) :
    ∃ B : End ℝ V, ⁅X, ⁅X, B⁆⁆ = X := by
  obtain ⟨f, hf⟩ := innerInverse X
  obtain ⟨g, hg⟩ := innerInverse (X * X)
  let r := f + (1 - f * X) * X * g + g * X * (1 - X * f)
  have ha : X * r * X = X := by
    have hu : X * (1 - f * X) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hf, sub_self]
    have hv : (1 - X * f) * X = 0 := by rw [sub_mul, one_mul, hf, sub_self]
    unfold r
    rw [mul_add, add_mul, mul_add, add_mul, hf, ← mul_assoc X _ g,
      ← mul_assoc X _ X, hu, zero_mul, zero_mul, zero_mul, add_zero,
      ← mul_assoc X (g * X), mul_assoc _ (1 - X * f), hv, mul_zero, add_zero]
  have hb : X * X * r = X * X * g * X := by
    have hu : X * X * (1 - f * X) = 0 := by
      rw [mul_sub, mul_one, mul_assoc X X, ← mul_assoc X f X, hf, sub_self]
    unfold r
    rw [mul_add, mul_add, ← mul_assoc (X * X) _ g, ← mul_assoc (X * X) _ X, hu,
      zero_mul, zero_mul, add_zero, ← mul_assoc (X * X) (g * X),
      ← mul_assoc (X * X) g X, mul_sub, mul_one, ← mul_assoc _ X f,
      mul_assoc (X * X * g) X X, hg]
    abel
  have hc : r * (X * X) = X * g * (X * X) := by
    have hv : (1 - X * f) * (X * X) = 0 := by
      rw [← mul_assoc, sub_mul, one_mul, hf, sub_self, zero_mul]
    unfold r
    rw [add_mul, mul_assoc _ (1 - X * f), hv, mul_zero, add_zero, add_mul,
      mul_assoc _ g, mul_assoc (1 - f * X), sub_mul, one_mul,
      mul_assoc f X, ← mul_assoc X X, ← mul_assoc (X * X) g, hg]
    abel
  let z := r + X * g + g * X
  have hd : ⁅X, ⁅X, z⁆⁆ = -(X + X) := by
    simp only [Ring.lie_def]
    calc
      _ = X * X * r + r * (X * X) - (X * r * X + X * r * X)
          + X * X * X * g + g * (X * X * X) - X * X * g * X - X * g * (X * X) := by
            unfold z
            noncomm_ring
      _ = _ := by rw [ha, hb, hc, hx, zero_mul, mul_zero]; abel
  refine ⟨(-1 / 2 : ℝ) • z, ?_⟩
  rw [lie_smul, lie_smul, hd, ← two_smul ℝ, smul_neg, smul_smul]
  norm_num


variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]

private theorem trace_move (X B A : End ℝ V) :
    trace ℝ V (⁅X, B⁆ * A) = -trace ℝ V (B * ⁅X, A⁆) := by
  rw [← trace_lie_mul_eq, ← lie_skew B X, neg_mul, map_neg, neg_neg]

theorem killing_double [IsKilling ℝ G] (x : G) (hx : ∀ a : G, ⁅x, ⁅x, ⁅x, a⁆⁆⁆ = 0) :
    ∃ b : G, ⁅x, ⁅x, b⁆⁆ = x := by
  let X := ad ℝ G x
  have hn : X * X * X = 0 := by ext a; exact hx a
  obtain ⟨B, hb⟩ := matrix_double hn
  let l : Dual ℝ G :=
    { toFun := fun a => trace ℝ G (B * ad ℝ G a)
      map_add' := by intros; simp only [map_add, mul_add]
      map_smul' := by intros; simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
  have hk := IsKilling.killingForm_nondegenerate ℝ G
  obtain ⟨b, hb'⟩ := ((killingForm ℝ G).toDual hk).surjective l
  have he (a : G) : killingForm ℝ G b a = trace ℝ G (B * ad ℝ G a) :=
    LinearMap.congr_fun hb' a
  refine ⟨b, ?_⟩
  apply (ker_eq_bot.mp (IsKilling.ker_killingForm_eq_bot ℝ G))
  ext a
  rw [LieModule.traceForm_apply_lie_apply', LieModule.traceForm_apply_lie_apply', neg_neg]
  change killingForm ℝ G b _ = killingForm ℝ G x a
  rw [he, killingForm_apply_apply, LieHom.map_lie, LieHom.map_lie, ← Module.End.mul_eq_comp]
  change trace ℝ G (B * ⁅X, ⁅X, ad ℝ G a⁆⁆) = trace ℝ G (X * ad ℝ G a)
  conv_rhs => rw [← hb, trace_move, trace_move, neg_neg]

end TruthMines.Results.Estimation
