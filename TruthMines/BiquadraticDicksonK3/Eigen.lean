module

public import TruthMines.BiquadraticDicksonK3.Characters
public import TruthMines.BiquadraticDicksonK3.Cyclotomic
import Mathlib.Tactic.Ring

/-!
# Two actions on the same two-form

Taking a rotation and its inverse leaves only the real cyclotomic
trace. The primitive four characters are distinct already on the two
chosen generators.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] {u v : K}

theorem phase_x (hu : IsPrimitiveRoot u 8) (j k : Bool) :
    phase j k (xDeck hu) = if j then u else u⁻¹ := by
  simp [phase]

theorem phase_v (hv : IsPrimitiveRoot v 10) (j k : Bool) :
    phase j k (vDeck hv) = if k then (v ^ 3)⁻¹ else v ^ 3 := by
  cases k <;> simp [phase, exponent, seventh hv]

theorem distinct_phases (hu : IsPrimitiveRoot u 8) (hv : IsPrimitiveRoot v 10) :
    Function.Injective (fun c : Bool × Bool =>
      (phase c.1 c.2 (xDeck hu), phase c.1 c.2 (vDeck hv))) := by
  have h := inv_distinct hu (by decide)
  have e := inv_distinct (hv.pow_of_coprime 3 (by decide)) (by decide)
  rintro ⟨j, k⟩ ⟨l, m⟩ eq
  rw [Prod.mk.injEq, phase_x hu, phase_x hu, phase_v hv, phase_v hv] at eq
  apply Prod.ext
  · cases j <;> cases l <;> simp_all only [↓reduceIte, Bool.false_eq_true, h.symm, false_and]
  · cases k <;> cases m <;> simp_all only [↓reduceIte, Bool.false_eq_true, e.symm, and_false]

namespace Parameters

variable [CharZero K] (p : Parameters K)

theorem x_action (hu : IsPrimitiveRoot u 8) :
    p.orbit (xDeck hu) 1 + p.orbit (xDeck hu)⁻¹ 1 = p.const (alpha u) • p.pulled := by
  apply p.eigen_of_phase
  intro j k
  rw [phase_inv, phase_x, alpha]
  cases j <;> simp [add_comm]

theorem v_action (hv : IsPrimitiveRoot v 10) :
    p.orbit (vDeck hv) 1 + p.orbit (vDeck hv)⁻¹ 1 = p.const (beta v) • p.pulled := by
  apply p.eigen_of_phase
  intro j k
  rw [phase_inv, phase_v, beta]
  cases k <;> simp [add_comm]

end Parameters


end TruthMines.BiquadraticDicksonK3
