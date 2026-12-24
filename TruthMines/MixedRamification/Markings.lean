module

public import TruthMines.MixedRamification.Marking
public import TruthMines.MixedRamification.Twisted
public import TruthMines.MixedRamification.TwistedDouble
public import TruthMines.MixedRamification.TwistedSextuple
public import TruthMines.MixedRamification.Comparison

/-!
# Seven exact markings with common local monodromy

All markings preserve the indicated rational form. They give common
finite local actions with integral lifts to the entire lattice. In
particular the norm-five twists need no separate change of periods.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

def AtGenerator (F : Six →ₗ[ℚ] (Fin 20 → ℚ)) (x : Sq 6) (a : Sq 20) : Prop :=
  Weyl k3 a ∧ a * a = 1 ∧ aᵀ * k3 * a = k3 ∧
    ∀ u, scalar ℚ a *ᵥ F u = F (action x u)

def Marked (A : Sq 6) : Prop :=
  ∃ (F : Six →ₗ[ℚ] (Fin 20 → ℚ)) (a b c : Sq 20),
    Function.Injective F ∧ (∀ x, form ℚ k3 (F x) = form ℚ A x) ∧
    AtGenerator F local1 a ∧ AtGenerator F local2 b ∧ AtGenerator F local3 c ∧
    (a * b * c)^10 = 1

theorem marked {A : Sq 6} {d : ℤ} (hd : d ≠ 0)
    (he : AdmitsLift (d^2 • A)) : Marked A := by
  obtain ⟨b,a₁,a₂,a₃,hinj,hg,h₁,h₂,h₃,hc⟩ := he
  have gen {x : Sq 6} {a : Sq 20} (h : FiniteLift b x a) :
      AtGenerator (rationalMark b d) x a :=
    ⟨h.weyl,h.order,h.preserves,intertwines h.agrees d⟩
  refine ⟨rationalMark b d,a₁,a₂,a₃,?_,gram_mark hd hg,gen h₁,gen h₂,gen h₃,hc⟩
  intro x y e
  rw [rationalMark, LinearMap.smul_apply, LinearMap.smul_apply] at e
  exact overQ_injective hinj (smul_right_injective _ (inv_ne_zero (Int.cast_ne_zero.mpr hd)) e)

theorem AdmitsLift.marked {A : Sq 6} (h : AdmitsLift A) : Marked A := by
  apply TruthMines.MixedRamification.marked (by decide : (1 : ℤ) ≠ 0)
  simpa only [one_pow, one_smul] using h

theorem twisted_marking {m : ℤ} (hm : m = 1 ∨ m = 2 ∨ m = 6) : Marked (m • twist) := by
  rcases hm with rfl | rfl | rfl
  · rw [one_smul]
    exact marked (by decide : (2 : ℤ) ≠ 0) Twisted.exists_lift
  · exact TwistedDouble.exists_lift.marked
  · exact TwistedSextuple.exists_lift.marked

theorem seven_markings {m : ℤ} (hm : m = 1 ∨ m = 2 ∨ m = 6) :
    Marked (m • source) ∧ Marked (m • twist) ∧ Marked partner :=
  ⟨(mixed_lifts hm).1.marked, twisted_marking hm, Eleven.exists_lift.marked⟩

end

end TruthMines.MixedRamification
