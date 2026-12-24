module

public import TruthMines.QuinticMass.Torsion
public import TruthMines.QuinticMass.Orbit
public import TruthMines.QuinticMass.IntegralDual

/-!
# The finite order action descends to the polarized discriminant group
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open Module

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

open Discriminant

omit [NormedSpace ℂ V] in
theorem Rotation.sum {T : V →ₗ[ℝ] V} {a : ℝ} {x : V} (h : Rotation T a x)
    (e : a^2+a=1) : x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0 := by
  have h4 : T (T (T (T x))) = a • x - T x := eq_sub_of_add_eq' (h.fourth e)
  rw [h4,h.reduce e]
  module

namespace Blocks
variable (s : Blocks V)

theorem cyclo : Cyclo s.T.toAddMonoidHom := by
  intro x
  change x + s.T x + s.T (s.T x) + s.T (s.T (s.T x)) + s.T (s.T (s.T (s.T x))) = 0
  conv_lhs => rw [← s.split x]
  simp only [map_add]
  calc
    _ = (s.P x + s.T (s.P x) + s.T (s.T (s.P x)) + s.T (s.T (s.T (s.P x))) +
          s.T (s.T (s.T (s.T (s.P x))))) +
        (s.Q x + s.T (s.Q x) + s.T (s.T (s.Q x)) + s.T (s.T (s.T (s.Q x))) +
          s.T (s.T (s.T (s.T (s.Q x))))) := by abel
    _ = 0 := by rw [(s.rotP x).sum s.eq_a,(s.rotQ x).sum s.eq_b,add_zero]

namespace Polarized
variable {s} {θ : V → V → ℝ} {L : Submodule ℤ V} (h : s.Polarized L θ)

def onL : L →ₗ[ℤ] L :=
  (AddMonoidHom.mk' (fun x : L => (⟨s.T x,h.stable _ x.property⟩ : L)) (by
    intro x y
    exact Subtype.ext (map_add s.T (x : V) (y : V)))).toIntLinearMap

theorem onL_cyclo : Cyclo h.onL.toAddMonoidHom :=
  fun x => Subtype.ext (s.cyclo (x : V))

theorem stable_range :
    LinearMap.range h.form.toDual ≤ (LinearMap.range h.form.toDual).comap h.onL.dualMap := by
  rintro _ ⟨x,rfl⟩
  refine ⟨h.onL (h.onL (h.onL (h.onL x))),?_⟩
  ext y
  rw [LinearMap.dualMap_apply]
  apply Int.cast_injective (α := ℝ)
  rw [h.form.cast_pair,h.form.cast_pair]
  change θ (s.T (s.T (s.T (s.T (x : V))))) y = θ x (s.T y)
  have e : s.T (s.T (s.T (s.T (s.T (x : V))))) = x := s.cyclo.five x
  rw [← h.fixed _ (y : V),e]

def action : h.form.Coker →ₗ[ℤ] h.form.Coker :=
  (LinearMap.range h.form.toDual).mapQ _ h.onL.dualMap h.stable_range

theorem action_cyclo : Cyclo h.action.toAddMonoidHom := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    have e : z + h.onL.dualMap z + h.onL.dualMap (h.onL.dualMap z) +
        h.onL.dualMap (h.onL.dualMap (h.onL.dualMap z)) +
        h.onL.dualMap (h.onL.dualMap (h.onL.dualMap (h.onL.dualMap z))) = 0 := by
      ext y
      simp only [LinearMap.add_apply,LinearMap.dualMap_apply,LinearMap.zero_apply,← map_add]
      exact (congrArg z (h.onL_cyclo y)).trans (map_zero z)
    simp only [LinearMap.toAddMonoidHom_coe,action,Submodule.mapQ_apply]
    exact (congrArg (LinearMap.range h.form.toDual).mkQ e).trans (map_zero _)

theorem divisibility [Finite h.form.Coker]
    (h2 : 2 ∣ Nat.card h.form.Coker) (h3 : 3 ∣ Nat.card h.form.Coker) :
    1296 ∣ Nat.card h.form.Coker :=
  both h.action_cyclo h2 h3

end Polarized
end Blocks

end

end TruthMines.QuinticMass
