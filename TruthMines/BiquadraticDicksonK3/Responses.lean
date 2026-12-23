module

public import TruthMines.BiquadraticDicksonK3.Correspondence
public import TruthMines.BiquadraticDicksonK3.Radicals
import Mathlib.Tactic.FinCases

/-!
# Four rationally independent responses on the plane

Evaluate the identity, the two radical actions and their composite
on the same rational volume form. The four images are linearly
independent over the rational numbers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem transfer_biquadratic {V : Type*} [AddCommGroup V] [Module L V] (i : K →+* L)
    {w : V} (hw : w ≠ 0) {x y : K} (hx : x ^ 2 = 2) (hy : y ^ 2 = 5) :
    let _ := Module.compHom V (algebraMap ℚ L)
    LinearIndependent ℚ ![w, i x • w, i y • w, i (x * y) • w] := by
  let _ := Module.compHom V (algebraMap ℚ L)
  let f : K →ₗ[ℚ] V :=
    { toFun := fun c => i c • w
      map_add' := by intros; rw [map_add, add_smul]
      map_smul' := by
        intro a c
        change i (a • c) • w = (a : L) • (i c • w)
        rw [Rat.smul_def, map_mul, map_ratCast, smul_smul] }
  have hi : Function.Injective f := fun _ _ h => i.injective (smul_left_injective L hw h)
  have e : f ∘ ![(1 : K), x, y, x * y] = ![w, i x • w, i y • w, i (x * y) • w] := by
    funext a
    fin_cases a <;> simp [f]
  rw [← e]
  exact (biquadratic_independent hx hy).map' f (LinearMap.ker_eq_bot.mpr hi)

namespace Parameters

variable [IsAlgClosed K] (p : Parameters K)

theorem independent_responses {u v : K} (hu : IsPrimitiveRoot u 8) (hv : IsPrimitiveRoot v 10) :
    let _ := Module.compHom p.Forms (algebraMap ℚ (Plane p.b p.c))
    let A := p.correspondence (xDeck hu)
    let B := p.complement (vDeck hv)
    let ω := Plane.omega p.b p.c
    LinearIndependent ℚ ![ω, A ω, B ω, A (B ω)] := by
  let _ := Module.compHom p.Forms (algebraMap ℚ (Plane p.b p.c))
  dsimp only
  rw [p.product_eigen hu hv, p.x_eigen hu, p.complement_eigen hv]
  exact transfer_biquadratic (Plane.ground p.b p.c) p.omega_ne (alpha_sq hu) (sqrtFive_sq hv)

end Parameters


end TruthMines.BiquadraticDicksonK3
