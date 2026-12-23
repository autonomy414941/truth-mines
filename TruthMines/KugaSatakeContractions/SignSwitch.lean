module

public import TruthMines.KugaSatakeContractions.TwoIsometries
public import TruthMines.KugaSatakeContractions.SignBlocks
public import Mathlib.LinearAlgebra.Trace

/-!
# The involution relating the two real isometries

After multiplication by the square root of the discriminant, the switch
of one sign is the rational operator 2A − t. Its trace is both integral
and a rational multiple of the inverse square root of the discriminant.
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

def radical (D : Quadratic A) := D.scale D.delta * D.scale (-D.delta)

theorem radical_ne (D : Quadratic A) : D.radical ≠ 0 :=
  mul_ne_zero (D.scale_ne D.delta_sq) (D.scale_ne D.neg_sq)

theorem radical_sq (D : Quadratic A) : D.radical ^ 2 = (D.t : ℝ) ^ 2 - 4 * D.n := by
  rw [radical, mul_pow, D.scale_sq D.delta_sq, D.scale_sq D.neg_sq, ← D.delta_sq]
  ring

theorem radical_irrational (D : Quadratic A) (b : ℚ) : D.radical ≠ (b : ℝ) := by
  intro hb
  apply D.nonsquare b
  have e := D.radical_sq
  rw [hb] at e
  exact_mod_cast e

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

/-- Change the sign on one of the two real summands. -/
def switch : (realForm r).IsometryEquiv (realForm r) :=
  (D.iso hp h D.delta_sq).symm.trans (D.iso hp h D.neg_sq)

theorem switch_apply (x : Space V) :
    D.switch hp h (D.iso hp h D.delta_sq x) = D.iso hp h D.neg_sq x :=
  congrArg (D.iso hp h D.neg_sq) ((D.iso hp h D.delta_sq).symm_apply_apply x)

theorem scaled_switch (x : Space V) :
    D.radical • D.switch hp h x = (2 : ℝ) • A.baseChange ℝ x - (D.t : ℝ) • x := by
  have hx : ∃ z, D.iso hp h D.delta_sq z = x := (D.iso hp h D.delta_sq).surjective x
  obtain ⟨x, rfl⟩ := hx
  rw [D.switch_apply hp h, iso_apply, iso_apply, radical, ← smul_smul,
    smul_inv_smul₀ (D.scale_ne D.neg_sq)]
  apply smul_right_injective _ (D.scale_ne D.delta_sq)
  dsimp only
  rw [smul_smul, ← sq, D.scale_sq D.delta_sq, smul_sub,
    smul_comm (D.scale D.delta) (2 : ℝ), ← map_smul,
    smul_inv_smul₀ (D.scale_ne D.delta_sq), smul_comm (D.scale D.delta) (D.t : ℝ),
    smul_inv_smul₀ (D.scale_ne D.delta_sq), map_add, map_smul,
    show A.baseChange ℝ (A.baseChange ℝ x) =
      (D.t : ℝ) • A.baseChange ℝ x - (D.n : ℝ) • x from
        eq_sub_of_add_eq (D.real_relation x), ← D.delta_sq]
  module

theorem switch_twice (x : Space V) : D.switch hp h (D.switch hp h x) = x := by
  apply smul_right_injective _ (pow_ne_zero 2 D.radical_ne)
  dsimp only
  rw [sq, ← smul_smul, D.scaled_switch hp h, smul_sub,
    smul_comm D.radical (2 : ℝ), ← map_smul, smul_comm D.radical (D.t : ℝ),
    D.scaled_switch hp h, ← sq, D.radical_sq, map_sub, map_smul, map_smul,
    show A.baseChange ℝ (A.baseChange ℝ x) =
      (D.t : ℝ) • A.baseChange ℝ x - (D.n : ℝ) • x from
        eq_sub_of_add_eq (D.real_relation x)]
  module

theorem rational_trace :
    ∃ b : ℚ, D.radical * LinearMap.trace ℝ (Space V)
      (D.switch hp h).toLinearEquiv.toLinearMap = b := by
  let f := (2 : ℚ) • A - D.t • (LinearMap.id : Module.End ℚ V)
  have he : D.radical • (D.switch hp h).toLinearEquiv.toLinearMap = f.baseChange ℝ := by
    apply LinearMap.ext
    intro x
    change D.radical • D.switch hp h x = _
    rw [scaled_switch]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, smul_add, smul_add, ← hx, ← hy]
      module
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← smul_inc, ← smul_inc,
        ← smul_inc]
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul inc, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_ofNat]
      module
  refine ⟨LinearMap.trace ℚ V f, ?_⟩
  rw [← smul_eq_mul, ← map_smul, he, LinearMap.trace_baseChange, eq_ratCast]

theorem trace_zero : LinearMap.trace ℝ (Space V)
    (D.switch hp h).toLinearEquiv.toLinearMap = 0 := by
  obtain ⟨b, hb⟩ := Switch.trace_rat (D.switch hp h) (D.switch_twice hp h)
  obtain ⟨c, hc⟩ := D.rational_trace hp h
  by_contra he
  rw [hb] at he hc
  apply D.radical_irrational (c / b)
  rw [Rat.cast_div]
  exact (eq_div_iff he).mpr hc

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
